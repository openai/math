module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Loc
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Costs of submodule inclusions

A calculus of relative lengths (gaps), and a width comparison lemma.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open scoped ENNReal Topology
open Filter

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]

def gap (p q : Submodule E.R X) := E.h (p : Set X) q

variable {p q p' q' k : Submodule E.R X}

@[simp] theorem gap_bot (p : Submodule E.R X) : gap p ⊥ = wt p :=
  (E.length_submodule p).symm

theorem gap_mono (hp : p ≤ p') (hq : q' ≤ q) : gap p q ≤ gap p' q' := E.h_mono hp hq

@[simp] theorem gap_sup (p q : Submodule E.R X) : gap (p ⊔ q) q = gap p q :=
  E.h_sup_left p q

@[simp] theorem gap_inf (p q : Submodule E.R X) : gap p (p ⊓ q) = gap p q :=
  (E.stable_submodule p).h_local _

theorem gap_mono' (hp : p ≤ p') (hq : p ⊓ q' ≤ q) : gap p q ≤ gap p' q' :=
  (gap_mono le_rfl hq).trans ((gap_inf ..).le.trans (gap_mono hp le_rfl))

theorem gap_map (p : Submodule E.R X) (q : Submodule E.R Y) (f : X →ₗ[E.R] Y) :
    gap (p.map f) q = gap p (q.comap f) :=
  ((E.equivar_linearMap f).h_preimage _ _).symm

theorem gap_wt (p q : Submodule E.R X) : gap p q = wt (p.map q.mkQ) :=
  (E.length_map_mkQ p q).symm

theorem gap_zero [Loc E X] (h : Shut q) (e : gap p q = 0) : p ≤ q := by
  let := h.quotient
  rw [gap_wt, wt_eq_zero] at e
  have : p ≤ q.mkQ.ker := Submodule.map_le_iff_le_comap.mp e.le
  simpa using this

theorem gap_cut (h : q ≤ p) (k) : gap p (q ⊔ k) + gap q k = gap p k := by
  have t := E.h_add_length (Submodule.map_mono (f := k.mkQ) h)
  change gap _ _ + wt _ = wt _ at t
  rw [gap_map, Submodule.comap_map_eq, Submodule.ker_mkQ, ← gap_wt, ← gap_wt] at t
  exact t

theorem gap_add (hk : k ≤ q) (hp : q ≤ p) : gap p q + gap q k = gap p k := by
  rw [← gap_cut hp k, sup_eq_left.mpr hk]

theorem gap_same [Loc E X] (h : Shut q) (hk : k ≤ q) (hp : q ≤ p) (hf : gap p k ≠ ⊤)
    (e : gap p k ≤ gap q k) : q = p := by
  apply le_antisymm hp (gap_zero h _)
  refine (ENNReal.add_right_inj (a := gap q k)
    (ne_top_of_le_ne_top hf (gap_mono hp le_rfl))).mp ?_
  rw [add_zero, add_comm, gap_add hk hp]
  exact le_antisymm e (gap_mono hp le_rfl)

/-- Left-width criterion. z may be formed with a projector; only
the part of the condition visible modulo z is tested. -/
theorem width_left [Loc E X] (p k q z : Submodule E.R X) (hz : Shut z)
    {ι : Type*} (l : Filter ι) [l.NeBot] (v : ι → Submodule E.R X)
    (lim : Tendsto (fun i => gap (v i) k) l (𝓝 (gap p k))) (hf : gap p k ≠ ⊤)
    (hk : k ≤ z)
    (h : ∀ᶠ i in l, v i ≤ p ∧ v i ⊓ (q ⊔ k) ≤ z) :
    p ⊓ (q ⊔ k) ≤ z := by
  let g := gap (p ⊓ (q ⊔ k)) z
  apply gap_zero hz
  change g = 0
  suffices g + gap p k ≤ gap p k by
    exact le_bot_iff.mp ((ENNReal.add_le_add_iff_left hf).mp (by
      simpa [add_comm] using this))
  apply le_of_tendsto (tendsto_const_nhds (x := g) |>.add lim)
  filter_upwards [h] with i hi
  rw [← gap_cut hi.1 k]
  refine add_le_add (gap_mono' inf_le_left ?_) le_rfl
  rintro x ⟨⟨-,hx⟩,hvk⟩
  obtain ⟨y,hy,t,ht,rfl⟩ := Submodule.mem_sup.mp hvk
  have hq : y ∈ q ⊔ k := by
    rw [← add_sub_cancel_right y t]
    exact Submodule.sub_mem _ hx ((show k ≤ q ⊔ k from le_sup_right) ht)
  exact z.add_mem (hi.2 ⟨hy,hq⟩) (hk ht)

/-- Right-width criterion. -/
theorem width_right [Loc E X] (p k q b : Submodule E.R X) (hk : k ≤ q) (hs : Shut (p ⊔ q))
    {ι : Type*} (l : Filter ι) [l.NeBot] (v : ι → Submodule E.R X)
    (lim : Tendsto (fun i => gap (v i) k) l (𝓝 (gap p k))) (hf : gap p k ≠ ⊤)
    (h : ∀ᶠ i in l, p ≤ v i ∧ b ≤ v i ⊔ q) : b ≤ p ⊔ q := by
  apply gap_zero hs
  suffices gap b (p ⊔ q) + gap p k ≤ gap p k by
    exact le_bot_iff.mp ((ENNReal.add_le_add_iff_left hf).mp (by
      simpa [add_comm] using this))
  apply ge_of_tendsto lim
  filter_upwards [h] with i hi
  rw [← gap_cut hi.1 k]
  refine add_le_add ?_ le_rfl
  calc
    gap b (p ⊔ q) ≤ gap (v i ⊔ (p ⊔ q)) (p ⊔ q) :=
      gap_mono (hi.2.trans (sup_le_sup_left le_sup_right _)) le_rfl
    _ = gap (v i) (p ⊔ q) := gap_sup ..
    _ ≤ _ := gap_mono le_rfl (sup_le_sup le_rfl hk)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
