module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalSection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Cartier

/-!
# Divisor of a rational frame

On integral X, we assign to a nonzero rational section (rational frame) s
of L a Cartier divisor `L.div s`, with local equation given by the ratio to
an arbitrary frame in the local ring. This is effective if and only if s
is regular; equality means there is an isomorphism matching the sections.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common.LineBundle

open Sch

variable {R : Type} [CommRing R] {X Y : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]

abbrev RFrame (L : LineBundle X) := (L.fiber X.eta).Frame

variable {L M : LineBundle X} {p : X.scheme.left}

def divAt (s : L.RFrame) (p : X.scheme.left) : Equation p :=
  eqn p (s.ratio ((L.germFF p).frame Classical.ofNonempty))

theorem divAt_eq (s : L.RFrame) (e : (L.fiber (X.localPt p)).Frame) :
    divAt s p = eqn p (s.ratio ((L.germFF p).frame e)) := by
  unfold divAt
  rw [← s.ratio_trans ((L.germFF p).frame e), eqn_mul, LineMod.Frame.ratio_frame]
  exact (congrArg (_ + ·) (eqn_ffUnit p (e.ratio Classical.ofNonempty))).trans (add_zero _)

theorem divAt_smul (s : L.RFrame) (u : X.ffˣ) :
    divAt (u • s) p = eqn p u + divAt s p := by
  simp only [divAt, LineMod.Frame.ratio_smul_left, eqn_mul]

theorem divAt_dual (s : L.RFrame) :
    divAt (L := L⁻¹) s.dual p = -divAt s p := by
  let e : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  rw [divAt_eq (L := L⁻¹) _ e.dual, divAt_eq s e]
  change eqn p (s.dual.ratio ((L.germFF p).dual.frame e.dual)) = _
  rw [(L.germFF p).dual_frame, s.ratio_dual, eqn_inv]

theorem divAt_nonneg (s : L.RFrame) :
    0 ≤ divAt s p ↔ RegularAt s.val p := by
  let e : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  rw [divAt_eq s e, eqn_nonneg, regularAt_iff_coord _ e]
  rfl

theorem divAt_zero (s : L.RFrame) :
    divAt s p = 0 ↔ BasisAt s.val p := by
  rw [basisAt_frame_iff, ← divAt_nonneg, ← divAt_nonneg (L := L⁻¹),
    divAt_dual, neg_nonneg, and_comm, ← le_antisymm_iff]

def div (L : LineBundle X) (s : L.RFrame) : X.Cartier :=
  .mk (divAt s) (by
    intro p
    obtain ⟨f,hf⟩ := eqn_surjective p (divAt s p)
    have hz (q) : eqn q f = divAt s q ↔ BasisAt (f⁻¹ • s).val q := by
      rw [← divAt_zero, divAt_smul, eqn_inv]
      exact (neg_add_eq_zero).symm
    exact ⟨f, mem_of_superset ((isOpen_basisAt _).mem_nhds ((hz _).mp hf)) (fun _ => (hz _).mpr)⟩)

theorem div_apply (s : L.RFrame) (e : (L.fiber (X.localPt p)).Frame) :
    L.div s p = eqn p (s.ratio ((L.germFF p).frame e)) :=
  divAt_eq s e

theorem div_nonneg (s : L.RFrame) :
    0 ≤ L.div s ↔ ∃ t : L.Section, t.app X.eta = s.val := by
  rw [Cartier.le_def, exists_section_iff]
  exact forall_congr' (fun _ => divAt_nonneg _)

theorem div_apply_zero (s : L.RFrame) :
    L.div s p = 0 ↔ BasisAt s.val p :=
  divAt_zero s

theorem exists_frame_of_div_zero {s : L.RFrame} (h : L.div s = 0) :
    ∃ t : L.Section, t.IsFrame ∧ t.app X.eta = s.val := by
  obtain ⟨t,e⟩ := (div_nonneg s).mp h.ge
  refine ⟨t,(t.isFrame_iff_basisAt).mpr (fun p => ?_),e⟩
  rw [e, ← div_apply_zero,h]
  rfl

theorem div_smul (s : L.RFrame) (u : X.ffˣ) :
    L.div (u • s) = Cartier.principal u + L.div s :=
  Cartier.ext (fun _ => divAt_smul s u)

theorem div_dual (s : L.RFrame) :
    (L⁻¹).div s.dual = -L.div s :=
  Cartier.ext (fun _ => divAt_dual s)

theorem div_mul (s : L.RFrame) (t : M.RFrame) :
    (L*M).div (s.mul t) = L.div s + M.div t := by
  apply Cartier.ext
  intro p
  let e : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  let f : (M.fiber (X.localPt p)).Frame := Classical.ofNonempty
  rw [Cartier.add_apply, div_apply (L := L*M) _ (e.mul f), div_apply s e, div_apply t f,
    show ((L*M).germFF p).frame (e.mul f) =
         ((L.germFF p).frame e).mul ((M.germFF p).frame f)
      from LineMod.Trans.frame_tensor .., LineMod.Frame.ratio_mul, eqn_mul]

theorem div_o : (1 : LineBundle X).div .o = 0 := by
  apply Cartier.ext
  intro p
  rw [div_apply (L := 1) _ .o,
      show ((1 : LineBundle X).germFF p).frame .o = .o from LineMod.Trans.frame_one,
      LineMod.Frame.ratio_self]
  rfl

theorem div_pow (s : L.RFrame) (n : ℕ) : (L^n).div (s.pow n) = n • L.div s := by
  induction n with
  | zero => exact div_o.trans (zero_smul ..).symm
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    exact div_mul (L := L^n) (s.pow n) s

theorem Iso.div_map (a : L.Iso M) (s : L.RFrame) :
    M.div (s.map (a.app X.eta)) = L.div s := by
  apply Cartier.ext
  intro p
  let e : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  rw [div_apply _ (e.map (a.app _)), div_apply s e,
      show (M.germFF p).frame (e.map (a.app _)) = ((L.germFF p).frame e).map (a.app _)
        from LineMod.Frame.ext (a.naturality _ _ _ _), LineMod.Frame.ratio_map]

theorem pull_div [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (i : Y ⟶ X) [IsDominant i.scheme.left] (s : L.RFrame) :
    Cartier.pull i (L.div s) = (L.pull i).div ((L.pullFF i).frame s) := by
  apply Cartier.ext
  intro q
  let e : (L.fiber (X.localPt (i.scheme.left q))).Frame := Classical.ofNonempty
  rw [Cartier.pull_apply _ _ rfl, div_apply s e,
    div_apply _ ((L.pullGerm i (q := q) rfl).frame e), Equation.pull_eqn]
  congr 1
  exact Units.ext (pullFF_coord i rfl s.val e).symm


private theorem aux {T : Type} [CommRing T] (M N : LineMod T)
    (s : M.Frame) (t : N.Frame) (b : (1 : LineMod T).LEq (M⁻¹*N))
    (g : b (1:T) = (s.dual.mul t).val) :
    N.lid ((LineMod.tcongr M.mulInv (.refl ..))
      ((M.assoc _ _).symm ((LineMod.tcongr (.refl ..) b) (M.rid.symm s.val)))) = t.val := by
  rw [show M.rid.symm s.val = LineMod.tmul s.val (1 : T) by
        rw [LinearEquiv.symm_apply_eq, LineMod.rid_tmul, one_smul],
    LineMod.tcongr_tmul, g, LinearEquiv.refl_apply, LineMod.Frame.val_mul,
    ← LineMod.assoc_tmul, LinearEquiv.symm_apply_apply, LineMod.tcongr_tmul,
    LinearEquiv.refl_apply, LineMod.mulInv_tmul, s.pair_dual, s.coord_val,
    LineMod.lid_tmul, one_smul]

theorem exists_iso_of_div_eq {s : L.RFrame} {t : M.RFrame} (h : L.div s = M.div t) :
    ∃ a : L.Iso M, a.app X.eta s.val = t.val := by
  have k : (L⁻¹*M).div (s.dual.mul t) = 0 := by
    rw [div_mul (L := L⁻¹), div_dual, h, neg_add_cancel]
  obtain ⟨v,hv,e⟩ := exists_frame_of_div_zero k
  let b := hv.trivialize.symm
  have g : b.app X.eta (1 : X.ff) = (s.dual.mul t).val := by
    rw [← e]
    exact (hv.trivialize.app X.eta).symm_apply_eq.mpr (hv.trivialize_val _).symm
  let a := ((((Iso.rid L).symm.trans ((Iso.refl L).tensor b)).trans
    (Iso.assoc _ _ _).symm).trans ((Iso.mulInv L).tensor (Iso.refl M))).trans (Iso.lid M)
  refine ⟨a, ?_⟩
  exact aux _ _ s t (b.app _) g

theorem div_eq_iff {s : L.RFrame} {t : M.RFrame} :
    L.div s = M.div t ↔ ∃ a : L.Iso M, a.app X.eta s.val = t.val := by
  refine ⟨exists_iso_of_div_eq, ?_⟩
  rintro ⟨a,h⟩
  have e : s.map (a.app X.eta) = t := LineMod.Frame.ext h
  rw [← e, a.div_map]

end BSD.Common.LineBundle

namespace BSD.Common

variable {R : Type} [CommRing R] {X : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]

namespace Sch.Cartier

/-- Space of rational functions with poles bounded by D. -/
def sections (D : X.Cartier) : Submodule R X.ff where
  carrier := {x | ∀ p f, eqn p f = D p → RegularFnAt (x * f.val) p}
  zero_mem' _ _ _ := ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy p f e
    obtain ⟨a,ha⟩ := hx p f e
    obtain ⟨b,hb⟩ := hy p f e
    exact ⟨a+b, by rw [map_add, ha, hb, add_mul]⟩
  smul_mem' := by
    intro c x hx p f e
    obtain ⟨a,ha⟩ := hx p f e
    exact ⟨c • a, by rw [map_smul, ha, smul_mul_assoc]⟩

theorem val_mem_sections (D : X.Cartier) (x : X.ffˣ) :
    x.val ∈ D.sections ↔ 0 ≤ principal x + D := by
  constructor
  · intro h p
    obtain ⟨f,hf⟩ := eqn_surjective p (D p)
    rw [zero_apply, add_apply, principal_apply, ← hf, ← eqn_mul, eqn_nonneg]
    exact h p f hf
  · intro h p f hf
    exact (eqn_nonneg (f := x*f)).mp (by rw [eqn_mul,hf]; exact h p)

theorem one_mem_sections (D : X.Cartier) :
    1 ∈ D.sections ↔ 0 ≤ D := by
  simpa using D.val_mem_sections 1

theorem sections_mono {D E : X.Cartier} (h : D ≤ E) :
    D.sections ≤ E.sections := by
  rintro x
  by_cases hx : x = 0
  · simp [hx]
  lift x to X.ffˣ using isUnit_iff_ne_zero.mpr hx
  rw [val_mem_sections, val_mem_sections]
  exact fun k => k.trans (by gcongr)

theorem mul_mem_sections {D E : X.Cartier} {x y}
    (hx : x ∈ D.sections) (hy : y ∈ E.sections) :
    x*y ∈ (D+E).sections := by
  by_cases h : x = 0 ∨ y = 0
  · simp [mul_eq_zero.mpr h]
  push Not at h
  lift x to X.ffˣ using isUnit_iff_ne_zero.mpr h.1
  lift y to X.ffˣ using isUnit_iff_ne_zero.mpr h.2
  rw [val_mem_sections] at hx hy
  exact (val_mem_sections _ (x*y)).mpr (by
    rw [principal_mul, add_add_add_comm]
    exact add_nonneg hx hy)

theorem mul_mem_sections_principal (D : X.Cartier) (x : X.ff) (f : X.ffˣ) :
    x * f.val ∈ D.sections ↔ x ∈ (principal f + D).sections := by
  by_cases hx : x = 0
  · simp [hx]
  lift x to X.ffˣ using isUnit_iff_ne_zero.mpr hx
  change (x*f).val ∈ D.sections ↔ _
  rw [val_mem_sections, principal_mul, add_assoc, val_mem_sections]

end Sch.Cartier

namespace LineBundle
variable {L : LineBundle X}

def toRat (s : L.RFrame) : L.Section →ₗ[R] X.ff where
  toFun t := s.coord (t.app X.eta)
  map_add' _ _ := map_add _ _ _
  map_smul' c t := by
    rw [Section.smul_app, map_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem toRat_injective (s : L.RFrame) : Function.Injective (toRat s) :=
  fun _ _ e => L.eval_eta_injective (s.coord.injective e)

theorem range_toRat (s : L.RFrame) : (toRat s).range = (L.div s).sections := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  lift x to X.ffˣ using isUnit_iff_ne_zero.mpr hx
  rw [Sch.Cartier.val_mem_sections, ← div_smul, div_nonneg]
  exact exists_congr (fun t => eq_comm.trans ((s.eq_coord_iff _ _).trans eq_comm))

def sectionsEquiv (s : L.RFrame) : L.Section ≃ₗ[R] (L.div s).sections :=
  (LinearEquiv.ofInjective _ (toRat_injective s)).trans (LinearEquiv.ofEq _ _ (range_toRat s))

@[simp] theorem sectionsEquiv_apply (s : L.RFrame) (t : L.Section) :
    (sectionsEquiv s t).val = toRat s t := rfl

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
