module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HodgeMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PsiAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Evaluations

/-!
# Arch slot evaluation, in a fixed bead gauge

We obtain real arrows by focusing at hard precision `δ * j`.
Thus (by the meaning of precision) matrix decay on comparing
evaluations and the effect on each fixed wide section page.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 P3.Vol Log _root_.CategoryTheory CategoryTheory Filter WX

variable {C : Context}

namespace Scroll

/-! ## Concrete gauges -/

variable (S : Scroll C) (s : Spec)

lemma slate_concrete (τ w) : (S.slate s τ w).IsConcrete :=
  S.W.beadVP_concrete S.light () s w τ 0 (gq C)

lemma leaf_concrete {w} (A : Book C s w) (P) : ((S.via (gq C)).obj (A.vp P)).IsConcrete := by
  have k : (S.page A P).IsConcrete :=
    (A.vp P).license_pull (A.concrete P) _ S.stem.linLe.le
  change (S.leafVP s A P).IsConcrete
  exact (gq C).map.isConcrete _ k

lemma Run.sliver_concrete {S} (n : Run (C := C) S) (h) : (n.sliver h).IsConcrete :=
  (gq C).map.isConcrete _ (n.paneVP_concrete h)

end Scroll

namespace EvaluationImpl

open Scroll

variable (B : Bead C)

/-- The evaluation plot. Single bead. -/
abbrev paper : Scroll C where
  α := ℕ
  b := .basic (fun j => ell j)
  x _ := B.x
  light := Budget.light_basic _

abbrev test : (paper B).Run where
  j := id
  ctrl := (paper B).b.v_lin

abbrev tomorrow : (paper B).Batch where
  β := ℕ
  c := (paper B).b
  r := Nat.succ
  light := (paper B).light
  linLe := by
    have k : ExpLin (paper B).b.u (fun j : ℕ => j.succ) :=
      ((test B).ctrl.add (ExpLin.const _ 1)).congr (fun j => (Nat.cast_succ j).symm)
    exact (paper B).light.linLe_iff.mpr (((Lin.const _ 1).add k.ell.abs).congr
      (fun j => (Budget.basic_u _ _).symm))

abbrev plusRun : (paper B).Run :=
  (tomorrow B).run (test B)

/-- Precision to use. -/
def clarity (δ : ℝ) (j : ℕ) := δ * j

variable {δ : ℝ}

lemma radiant (pos : 0 < δ) : (paper B).W.Radiant (clarity δ) :=
  ⟨(paper B).light, fun _ => mul_nonneg pos.le (Nat.cast_nonneg _),
    (ExpLin.const ..).mul (test B).ctrl⟩

variable {B}
variable {x y : (paper B).W.vpG (Glass.rat C.R)}

lemma tame (f : (paper B).W.RayHom x y) (hx : x.IsConcrete) (hy : y.IsConcrete) :
    MWeight (fun j : ℕ => ell j) (fun _ => 0) (fun j => (f.raw j).matrix) := by
  have k := (VP.good_iff_concrete ((paper B).W.toReal_concrete hx)
    ((paper B).W.toReal_concrete hy) _).mp f.good
  exact k.tame

lemma decay {f g : (paper B).W.RayHom x y}
    (eq : (paper B).W.portray (clarity δ) f = (paper B).W.portray (clarity δ) g)
    (pos : 0 < δ) (hx : x.IsConcrete) (hy : y.IsConcrete) :
    EDecays (R := C.R) fun j => f.raw j - g.raw j :=
  ⟨δ, pos, ((paper B).W.portray_eq_iff (clarity δ) f g hx hy).mp eq⟩

variable (B)

abbrev Speck (τ : ℕ) (h : ℝ) :=
  (paper B).W.RayHom ((test B).sliver h) ((paper B).slate B.toSpec τ 1)

variable {B} {τ : ℕ} {h : ℝ} {f : Speck B τ h}

def evaluation (f : Speck B τ h) : B.Evaluation τ h where
  E j := f.raw j

lemma evaluation_tame (f : Speck B τ h) :
    MWeight (fun j : ℕ => ell j) (fun _ => 0) (fun j => ((evaluation f).E j).matrix) :=
  tame f ((test B).sliver_concrete h) ((paper B).slate_concrete ..)

abbrev Clear (δ : ℝ) {P} (hP : nominal C ≤ P) (e : P infinity = h) (f : Speck B τ h) :=
  (test B).Focus B.toSpec τ (clarity δ) hP e f

variable {P : Width} {e : P infinity = h}

variable {hP : nominal C ≤ P}

/-- Consecutive evaluations. -/
lemma diff (pos : 0 < δ) (k : Clear δ hP e f) :
    EDecays fun j => (evaluation f).E (j+1) -
      (B.paneCrop h (j+1) j).real ≫ (evaluation f).E j := by
  have l : (test B).j ≤ (plusRun B).j := fun j => Nat.le_succ j
  have day : (plusRun B).Focus B.toSpec τ (clarity δ) hP e
      ((tomorrow B).step.pullReal f) :=
    k.batch (tomorrow B) (fun j => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ j)) pos.le)
      (((plusRun B).chisel_crop _ _ l).trans k.chisel)
  exact decay (day.cropped l k) pos ((plusRun B).sliver_concrete h)
    ((paper B).slate_concrete ..)

/-- Scalar section expansion. -/
lemma scalar (pos : 0 < δ) (k : Clear δ hP e f) (hp : B.roofS ≤ P) :
    EDecays fun j => (B.restrictS P τ).toReal - (B.expandS P h j).real ≫ (evaluation f).E j :=
  decay (k.scalar hp) pos ((paper B).leaf_concrete ..) ((paper B).slate_concrete ..)

/-- Sector action. -/
lemma sector (pos : 0 < δ) (k : Clear δ hP e f) (φ) :
    EDecays fun j => (B.paneSector h j φ).real ≫ (evaluation f).E j -
      (evaluation f).E j ≫ B.scope φ τ := by
  have pane (j : ℕ) : B.paneSector h j φ = ((test B).paint h φ).raw j :=
    ((test B).paint_raw h φ B.toSpec j).symm
  simp_rw [B.scope_access, pane]
  exact decay (k.sector (radiant B pos) φ) pos ((test B).sliver_concrete h)
    ((paper B).slate_concrete ..)

/-- Primary expansion. -/
lemma primary (pos : 0 < δ) (k : Clear δ hP e f) (V : Primary) (hp : B.roof V ≤ P) (i) :
    EDecays fun j =>
      (B.restrict V P τ).toReal ≫ (B.asc V τ).real ≫ B.psi V i τ -
      (B.expand V i P h j).real ≫ (evaluation f).E j := by
  have page (j : ℕ) :
      B.expand V i P h j = ((test B).readPrimary B.toSpec V i hp e).raw j :=
    ((test B).readPrimary_raw B.toSpec V i hp e j).symm
  simp_rw [B.psi_access, page]
  exact decay (k.primary (radiant B pos) V hp i) pos ((paper B).leaf_concrete ..)
    ((paper B).slate_concrete ..)

theorem available_clear (B : Bead C) (τ : ℕ) (ok : C.R.b ≤ h) :
    ∃ f : Speck B τ h, (evaluation f).Good ∧
      ∀ (P : Width) (hp : nominal C ≤ P) (e : P infinity = h),
        Clear ((B.toSpec.beamCost C)⁻¹) hp e f := by
  let δ := (B.toSpec.beamCost C)⁻¹
  have fee := B.toSpec.beamCost_pos C
  have pos : 0 < δ := inv_pos.mpr fee
  let p : Width := Finsupp.single infinity h
  have hp : nominal C ≤ p := Finsupp.single_mono ok
  have e : p infinity = h := Finsupp.single_eq_same
  have ex : ∃ f : Speck B τ h, Clear δ hp e f := by
    refine Run.focus_of hp e (Run.chisel_of (radiant B pos) (fun j => ?_))
    exact (mul_inv_cancel_left₀ fee.ne' _).le
  have le (Q : Width) (l : nominal C ≤ Q) (j : Q infinity = h) : p ≤ Q := by
    intro i
    by_cases hi : i = infinity
    · exact hi ▸ (e.trans j.symm).le
    · refine le_trans ?_ (l i)
      exact ((Finsupp.single_eq_of_ne hi).trans (Finsupp.single_eq_of_ne hi).symm).le
  obtain ⟨f,k⟩ := ex
  have t (Q) (l) (j) : Clear δ (P := Q) l j f := k.change_width (le Q l j) j
  exact ⟨f, ⟨evaluation_tame f, diff pos k,
    fun Q hq j => scalar pos (t Q (B.nominal_roofS.trans hq) j) hq,
    fun V i Q hq j => primary pos (t Q ((B.nominal_roof V).trans hq) j) V hq i,
    sector pos k⟩, t⟩

/-- Good evaluation exists at every fixed arch pole above nominal. -/
theorem available (B : Bead C) (τ : ℕ) (ok : C.R.b ≤ h) :
    ∃ v : B.Evaluation τ h, v.Good := by
  obtain ⟨f,g,-⟩ := available_clear B τ ok
  exact ⟨evaluation f,g⟩

theorem exists_evaluation (B : Bead C) (τ : ℕ) (_ht : τ = 1 ∨ τ = 2) :
    ∀ᶠ h in atTop, ∃ v : B.Evaluation τ h, v.Good :=
  (eventually_ge_atTop _).mono (fun _ => available B τ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.EvaluationImpl
