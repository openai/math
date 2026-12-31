module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pebble.Pebbles
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
Pebble maps and cuts, length calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open scoped ENNReal

variable {E : Point} {A B C : Type}
  [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
  [AddCommGroup C] [Module E.R C]
  [Clear E A] [Clear E B] [Clear E C]

namespace Pebble

variable (f : A →ₗ[E.R] B) {x y : Pebble E A}

omit [Clear E A] in
theorem send_mono : Monotone (send f) := fun _ _ h => sub_le.mp (Submodule.map_mono h)

omit [Clear E A] in
theorem send_bot : send f ⊥ = ⊥ := ext_sub (Submodule.map_bot f)

theorem send_sup (x y) : send f (x ⊔ y) = send f x ⊔ send f y := ext_sub (Submodule.map_sup ..)

omit [Clear E A] in
theorem send_comp (g : B →ₗ[E.R] C) (x) : send (g.comp f) x = send g (send f x) :=
  ext_sub (Submodule.map_comp ..)

theorem shade_mono {N P} (h : N ≤ P) (k : x ≤ y) : shade N x ≤ shade P y :=
  sub_le.mp (inf_le_inf k (E.close_mono h))

theorem shade_close (N) (x : Pebble E A) : shade (E.close N) x = shade N x :=
  ext_sub (by rw [sub_shade,E.close_close,sub_shade])

theorem shade_small (x y : Pebble E A) : shade x.sub y = y ⊓ x := ext_sub (close_rel ..)

theorem shade_bot (x : Pebble E A) : shade ⊥ x = ⊥ := by
  rw [← sub_bot, shade_small, inf_bot_eq]

theorem shade_ker (x) : (shade f.ker x).sub = x.sub ⊓ f.ker := by
  rw [sub_shade, close_ker]

theorem send_rk (x) : rk (send f x) + rk (shade f.ker x) = rk x := by
  rw [rk_eq, rk_eq, rk_eq, ← ENNReal.toReal_add (finite _) (finite _),
    sub_send, shade_ker, E.length_map_add_length]

theorem send_gap (x y) : gap (send f x) (send f y) ≤ gap x y := by
  rw [gap_eq, gap_eq, ← send_sup]
  linarith [send_rk f (x ⊔ y), send_rk f y,
    rk_mono (shade_mono (le_refl f.ker) (show y ≤ x ⊔ y from le_sup_right))]

theorem shade_ker_eq_bot (x) :
    shade f.ker x = ⊥ ↔ Set.InjOn f x.sub := by
  rw [← ext_sub.eq_iff, shade_ker, sub_bot]
  constructor
  · intro h a ha b hb eq
    have : a-b ∈ x.sub ⊓ f.ker :=
      ⟨x.sub.sub_mem ha hb, LinearMap.mem_ker.mpr (by rw [map_sub, eq, sub_self])⟩
    rw [h] at this
    exact sub_eq_zero.mp this
  · intro h; apply bot_unique
    rintro a ⟨ha,k⟩; exact h ha x.sub.zero_mem (by rw [map_zero]; exact k)

theorem send_rk_eq (x) : rk (send f x) = rk x ↔ Set.InjOn f x.sub := by
  rw [← shade_ker_eq_bot]
  have r := send_rk f x
  constructor
  · intro e; symm; exact eq_of_le_of_rk_ge bot_le (by rw [Valley.zero]; linarith)
  intro e; rwa [e, Valley.zero, add_zero] at r

theorem send_rk_le (x) : rk (send f x) ≤ rk x := by
  linarith [send_rk f x, rk_nn (shade f.ker x)]

/-- Preimage in x of send(y). -/
def lane (x y) := x ⊓ (y ⊔ shade f.ker (x ⊔ y))

theorem sub_lane (x y) : (lane f x y).sub = x.sub ⊓ (y.sub.map f).comap f := by
  rw [lane, sub_inf, sub_sup, shade_ker, sub_sup, Submodule.comap_map_eq]
  -- modularity
  rw [inf_comm (x.sub ⊔ y.sub), ← sup_inf_assoc_of_le _ le_sup_right, ← inf_assoc,
    inf_eq_left.mpr (inf_le_left.trans le_sup_left)]

theorem send_lane (x y) : send f (lane f x y) = send f x ⊓ send f y :=
  ext_sub (by rw [sub_send,sub_lane]; exact Submodule.map_inf_eq_map_inf_comap.symm)

theorem send_inf_inj (inj : Set.InjOn f (x ⊔ y).sub) :
    send f (x ⊓ y) = send f x ⊓ send f y := by
  rw [← send_lane, lane, (shade_ker_eq_bot ..).mpr inj, sup_bot_eq]

theorem send_le_inj (inj : Set.InjOn f (x ⊔ y).sub) (h : send f x ≤ send f y) : x ≤ y := by
  rw [← inf_eq_left]
  apply eq_of_le_of_rk_ge inf_le_left
  apply le_trans _ (send_rk_le f _)
  rw [send_inf_inj f inj, inf_eq_left.mpr h,
    (send_rk_eq ..).mpr (inj.mono (sub_le.mpr le_sup_left))]

variable {ι : Sort*} [Nonempty ι]

/-- Even without injectivity, maps preserve codirected meets. -/
theorem send_meet (u : ι → Pebble E A) (stable : ∀ i j, ∃ k, u k = u i ⊓ u j) :
    send f (iInf u) = ⨅ i, send f (u i) := by
  apply le_antisymm (le_ciInf fun i => send_mono f (meet_le u i))
  rw [← gap_nonpos]
  apply le_of_forall_pos_le_add
  intro ε he
  rw [zero_add]
  have := exists_near_inf (f := u) (fun x => ∃ i, u i = x)
    (by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact stable i j) (fun i => ⟨i,rfl⟩) ε he
  obtain ⟨_,⟨i,rfl⟩,_,hi⟩ := this
  exact (gap_mono_left (meet_le _ i) _).trans ((send_gap f _ _).trans
    ((gap_le_rdist _ _).trans hi.le))

theorem send_meet_inj (u : ι → Pebble E A) (bd : ∀ i, u i ≤ x) (inj : Set.InjOn f x.sub) :
    send f (iInf u) = ⨅ i, send f (u i) := by
  apply le_antisymm (le_ciInf fun i => send_mono f (meet_le u i))
  apply sub_le.mp
  rw [sub_send,sub_meet,sub_meet]
  intro b hb
  obtain ⟨i⟩ := ‹Nonempty ι›
  have m (j) : b ∈ (u j).sub.map f := (Submodule.mem_iInf _).mp hb j
  obtain ⟨a,h,e⟩ := m i
  refine ⟨a,(Submodule.mem_iInf _).mpr fun j => ?_,e⟩
  obtain ⟨c,h',e'⟩ := m j
  rwa [inj ((sub_le.mpr (bd i)) h) ((sub_le.mpr (bd j)) h') (e.trans e'.symm)]

omit [Nonempty ι] in
theorem send_isLUB {u : ι → Pebble E A} (lub : IsLUB (Set.range u) x) :
    IsLUB (Set.range fun i => send f (u i)) (send f x) := by
  constructor
  · rintro _ ⟨i,rfl⟩; exact send_mono f (lub.1 ⟨i,rfl⟩)
  intro z hz
  -- local preimage x ∩ sat
  let a := shade (z.sub.comap f) x
  have xa : x ≤ a := by
    refine lub.2 ?_
    rintro _ ⟨i,rfl⟩
    exact sub_le.mp (le_inf (lub.1 ⟨i,rfl⟩)
      ((Submodule.map_le_iff_le_comap.mp (sub_le.mpr (hz ⟨i,rfl⟩))).trans (E.le_close _)))
  apply in_closed
  rw [sub_send, Submodule.map_le_iff_le_comap, ← E.close_comap]
  exact (sub_le.mpr xa).trans inf_le_right

end Pebble
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
