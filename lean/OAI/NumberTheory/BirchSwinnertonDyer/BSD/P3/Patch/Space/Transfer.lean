module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Strict

/-!
# Unary transfer

One-axis modifications abstractly. After this we can specialize the
completed endomorphism to a lattice matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T}

variable {a : Cut T}

/-- Unary modification by the completed endomorphism M, via a completed
iso σ and a shift-isogeny η such that η̂ = M σ. These conditions are stable
under *every* slot. -/
structure Shell (η : Map Y X) (σ : WMap Y X a) (M : X.WOp a) : Prop where
  bijective : Bijective σ
  factor (y) : η.compAt a y = M (σ y)
  back : ∃ (n : ℕ) (β : Map X Y), η.comp β = X.shift (n • a) ∧ β.comp η = Y.shift (n • a)

namespace Shell

variable {η : Map Y X} {σ : WMap Y X a} {M : X.WOp a} (h : Shell η σ M)
include h

theorem slot (ps) : Shell (η.slot ps) (σ.wslot ps) (M.wslot ps) where
  bijective := Map.bijective_wslot h.bijective ps
  factor y := by
    have he : η.compAt a = M.comp σ := Map.ext h.factor
    rw [← Map.wslot_compAt, he, Map.wslot_comp, Map.comp_apply]
  back := by
    obtain ⟨n, β, e₁, e₂⟩ := h.back
    exact ⟨n, β.slot ps, by rw [← Map.slot_comp, e₁, Map.slot_shift],
      by rw [← Map.slot_comp, e₂, Map.slot_shift]⟩

/-- Range detected on completion. -/
theorem range (x) : x ∈ Set.range η ↔ X.toComp a x ∈ Set.range M := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Map.compAt_toComp, h.factor]
    exact ⟨_, rfl⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := h.bijective.2 v
    rw [← h.factor] at hv
    obtain ⟨n, β, e, -⟩ := h.back
    obtain ⟨y, hy⟩ := Y.surjective_π _ (Y.ev a n w)
    have : X.π [n • a] (x - η y) = 0 := by
      rw [map_sub, ← Map.slot_π, hy, ← Map.ev_compAt, hv, ev_toComp, sub_self]
    obtain ⟨z, hz⟩ := (π_singleton_eq_zero _).mp this
    rw [← e, Map.comp_apply] at hz
    exact ⟨β z + y, by rw [map_add, hz, sub_add_cancel]⟩

theorem comp_injective (hi : Injective (X.shift a)) : Injective (η.compAt a) := by
  have hj := σ.injective_shift h.bijective.1 (injective_shift_compAt hi)
  obtain ⟨n, β, -, e⟩ := h.back
  intro y z hy
  apply injective_shift_nsmul hj n
  rw [← Map.compAt_shift, ← e, Map.compAt_comp, Map.comp_apply, Map.comp_apply, hy]

theorem injective_matrix (hi : Injective (X.shift a)) : Injective M := by
  intro x y he
  obtain ⟨x, rfl⟩ := h.bijective.2 x
  obtain ⟨y, rfl⟩ := h.bijective.2 y
  rw [← h.factor, ← h.factor] at he
  rw [h.comp_injective hi he]

theorem injective (hi : Injective (X.shift a)) : Injective η := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hz : Y.toComp a y = 0 :=
    h.comp_injective hi (by rw [Map.compAt_toComp, hy, map_zero, map_zero])
  obtain ⟨n, β, -, e⟩ := h.back
  have : Y.π [n • a] y = 0 := by rw [← ev_toComp, hz, map_zero]
  obtain ⟨v, rfl⟩ := (π_singleton_eq_zero _).mp this
  rw [η.map_shift, map_eq_zero_iff _ (injective_shift_nsmul hi n)] at hy
  rw [← e, Map.comp_apply, hy, map_zero]

theorem injective_shift_complete {b} (hx : X.Complete a) (hy : Y.Complete a)
    (hi : Injective (X.shift b)) : Injective (Y.shift b) :=
  (Y.toComp a).injective_shift hy.1
    (σ.injective_shift h.bijective.1
      (((X.toComp a).inverse hx).injective_shift ((X.toComp a).bijective_inverse hx).1 hi))

theorem range_preserved (f : Map X X)
    (hf : ∀ x, M (f.compAt a x) = f.compAt a (M x)) (y) : f (η y) ∈ Set.range η := by
  rw [h.range, ← Map.compAt_toComp, ← Map.compAt_toComp, h.factor, ← hf]
  exact ⟨_, rfl⟩

end Shell

theorem Map.range_compAt {f : Map Y X} (hi : ∀ n : ℕ, Injective (f.slot [n • a]))
    (x : X.compAt a) (hx : ∀ n, X.ev a n x ∈ Set.range (f.slot [n • a])) :
    x ∈ Set.range (f.compAt a) := by
  choose y hy using hx
  refine ⟨Y.compMk a y ?_, comp_ext hy⟩
  intro m n h
  apply hi
  rw [slot_res, hy, hy, res_ev h]

theorem WComm.eq {g k : X.WOp a} (he : WComm g k) (x) : g (k x) = k (g x) := by
  apply comp_ext; intro n
  have hh := he.eval (X.isSlot_π [n • a]) (n := n) (m := n)
    (slot_shift_zero _ (by simp)) (slot_shift_zero _ (by simp))
  rw [IsSlot.eval_π, IsSlot.eval_π] at hh
  simp only [← opEv_ev]
  exact Map.congr_fun hh.eq _

/-- Situation for transfer: shell, regular window structure, compatibility
of the completed endomorphism with all windows. -/
structure Transfer (u : Win N X) (i : I) (η : Map Y X) (d : T)
    (σ : WMap Y X (N.c i)) (M : X.WOp (N.c i)) : Prop extends Shell η σ M where
  degree : η.Degree d
  comm (j r) : WComm M ((u.w j).act r)

namespace Transfer

variable {u : Win N X} {i : I} {η : Map Y X} {d : T}
    {σ : WMap Y X (N.c i)} {M : X.WOp (N.c i)}
    (h : Transfer u i η d σ M)
include h

theorem box : BoxReg N Y := by
  intro j L hL k
  have s := h.toShell.slot (N.box L k)
  by_cases hi : i ∈ L
  · apply s.injective_shift_complete _ _ (u.box j L hL k)
    · exact (X.isSlot_π _).complete_mem (k i) (N.mem_box hi k)
    · exact (Y.isSlot_π _).complete_mem (k i) (N.mem_box hi k)
  · have hx := u.box i L (List.nodup_cons.mpr ⟨hi, (List.nodup_cons.mp hL).2⟩) k
    exact (η.slot _).injective_shift (s.injective hx) (u.box j L hL k)

variable {j : I} {f : X.WOp (N.c j)}

theorem inj_slot (hne : i ≠ j) (m : ℕ) : Injective (η.slot [m • N.c j]) :=
  (h.toShell.slot _).injective (u.box.pair hne m)

theorem inj (j) : Injective (η.compAt (N.c j)) := by
  by_cases he : i = j
  · subst j
    exact h.toShell.comp_injective (u.box.one i)
  · exact Map.injective_compAt (h.inj_slot he)

theorem range (hf : WComm M f) (y) :
    f (η.compAt (N.c j) y) ∈ Set.range (η.compAt (N.c j)) := by
  by_cases he : i = j
  · subst j
    obtain ⟨z, hz⟩ := h.bijective.2 (f (σ y))
    exact ⟨z, by rw [h.factor, h.factor, hz, hf.eq]⟩
  · apply Map.range_compAt (h.inj_slot he)
    intro m
    rw [← opEv_ev, Map.ev_compAt]
    exact (h.toShell.slot _).range_preserved _ (hf.cross m) _

/-- Lift a commuting window operator. -/
def lift (hf : WComm M f) : Y.WOp (N.c j) :=
  (η.compAt _).lift (h.inj j) (f.comp (η.compAt _)) (h.range hf)

theorem degree_lift (hf : WComm M f) {e} (hd : f.Degree e) : (h.lift hf).Degree e := by
  refine (h.degree.compAt _).lift (h.inj j) ?_ _
  rw [add_comm e d]
  exact hd.comp (h.degree.compAt _)

theorem apply_lift (hf : WComm M f) (y) :
    η.compAt (N.c j) (h.lift hf y) = f (η.compAt (N.c j) y) := Map.apply_lift ..

theorem bijective_lift (hf : WComm M f) (hb : Bijective f) : Bijective (h.lift hf) := by
  constructor
  · intro x y e
    exact h.inj j (hb.1 (by rw [← h.apply_lift hf, ← h.apply_lift hf, e]))
  · intro y
    exact ⟨h.lift (hf.symm.inverse hb).symm y,
      h.inj j (by rw [apply_lift, apply_lift, Map.apply_inverse])⟩

theorem sigma {f : X.WOp (N.c i)} (hf : WComm M f) (y) :
    σ (h.lift hf y) = f (σ y) := by
  apply h.toShell.injective_matrix (u.box.one i)
  rw [hf.eq, ← h.factor, ← h.factor, apply_lift]

theorem cross (hf : WComm M f) : WCross σ (h.lift hf) f := by
  by_cases he : i = j
  · subst j
    exact .same (h.sigma hf)
  · have hi (m : ℕ) := (h.toShell.slot _).injective_matrix (u.box.pair he m)
    apply hf.cross.of_comp hi
    rw [show M.comp σ = η.compAt (N.c i) from (Map.ext h.factor).symm]
    exact .compAt (h.apply_lift hf) _

theorem duration_lift (hf : WComm M f) (hd : f.HasDuration (N.c j)) :
    (h.lift hf).HasDuration (N.c j) := by
  obtain ⟨g, hb, hg, hz⟩ := hd
  have hc : WComm g M := by
    by_cases he : i = j
    · subst j
      apply WComm.same
      apply Map.ext
      intro x
      rw [Map.mul_apply, Map.mul_apply]
      apply injective_shift_compAt (u.box.one i)
      rw [← M.map_shift, ← Map.mul_apply, ← hz, ← hf.eq, hz, Map.mul_apply]
    · apply WComm.of_shift (n := 1) (u.box.pair (Ne.symm he))
      rw [one_nsmul, ← hz]
      exact hf.symm
  refine ⟨_, h.bijective_lift hc.symm hb, h.degree_lift hc.symm hg, ?_⟩
  ext y
  apply h.inj j
  rw [apply_lift, hz, Map.mul_apply, Map.mul_apply, (η.compAt _).map_shift, apply_lift]

def w (j : I) : WAct Y (N.c j) N.P.A where
  act :=
    { toFun := fun r => h.lift (h.comm j r)
      map_zero' := by
        ext x; apply h.inj j; simp [apply_lift]
      map_one' := by
        ext x; apply h.inj j; simp [apply_lift]
      map_add' := by
        intro r s; ext x; apply h.inj j; simp [apply_lift]
      map_mul' := by
        intro r s; ext x; apply h.inj j; simp [apply_lift] }
  degree r := h.degree_lift (h.comm j r) ((u.w j).degree r)

theorem respects_w (j) : (h.w j).Respects (u.w j) η := fun r => h.apply_lift (h.comm j r)

theorem joint_main (j) : (h.w i).Joint (h.w j) :=
  (u.joint i j).cross h.bijective (fun r => h.sigma (h.comm i r)) (fun r => h.cross (h.comm j r))

def win : Win N Y where
  w := h.w
  dur j := h.duration_lift (h.comm j _) (u.dur j)
  box := h.box
  joint j k := by
    classical
    by_cases hj : i = j
    · subst j; exact h.joint_main _
    by_cases hk : i = k
    · subst k; exact (h.joint_main _).symm
    by_cases he : j = k
    · subst k; exact (h.w j).joint_self
    apply (u.joint j k).reflect (h.respects_w j) (h.respects_w k)
    intro n m
    apply (h.toShell.slot _).injective
    have eq : N.box [j, k] (fun x => if x = j then n else m) = [n • N.c j, m • N.c k] := by
      simp [Ne.symm he]
    rw [← eq]
    exact u.box i [j, k] (by simp [hj, hk, he]) _

theorem respects : h.win.Respects u η := h.respects_w

end Transfer
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
