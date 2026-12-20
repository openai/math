module
public import OAI.NumberTheory.BSD.AG.Rel.Forms
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.Curve.Monomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast

variable {X Y : Shape}

/-- A hom on k points admitting a right inverse as a morphism. -/
structure SplitAdd (q : Map X Y) : Prop where
  add (x y : X.K) : q (x + y) = q x + q y
  split : ∃ j : Map Y X, q.comp j = Map.id

/-- Sections of the pullback come from downstairs. -/
theorem SplitAdd.descend [Basic] [Good X] [Good Y]
    {q : Map X Y} (hq : SplitAdd q) {L : Line Y.sp} (hL : Rigid L)
    {s : Val X.sp} (hs : (L.pull q.hom).Section s) :
    ∃ t, L.Section t ∧ s = q.hom.val t := by
  obtain ⟨j, hj⟩ := hq.split
  have inv (y) : q (j y) = y := by rw [← Map.comp_apply, hj]; rfl
  have ht := hs.pull j.hom
  rw [← Line.pull_comp, ← Map.comp_hom, hj] at ht
  refine ⟨_, ht, atK_ext hs (ht.pull q.hom) (fun x => ?_)⟩
  let r : Map X X := Map.id + Map.const (j (q x)) - j.comp q
  have qr : q.comp r = Map.const (q x) := by
    apply Map.ext
    intro z
    simp only [r, Map.comp_apply, Map.sub_apply, Map.add_apply, Map.id_apply, Map.const_apply]
    apply add_right_cancel (b := q (j (q z)))
    rw [← hq.add, sub_add_cancel, hq.add, inv, inv, add_comm]
  have h := hs.pull r.hom
  rw [← Line.pull_comp, ← Map.comp_hom, qr, hL.pull_const] at h
  obtain ⟨a, ha⟩ := Basic.constants X (Line.zero_section_iff.mp h)
  have eq (z) (hz : q z = q x) : atK z s = algebraMap Kalg Kalg a := by
    have rz : r z = z := by simp [r, hz]
    rw [← rz, ← atK_pull, ha, AlgHom.commutes]
  rw [atK_pull, atK_pull, eq x rfl, eq _ (inv _)]

lemma SplitAdd.row {ι : Type} [Fintype ι] {w : ι → ℤ} (h : ∃ z, w ⬝ᵥ z = 1) :
    SplitAdd (Map.row w) where
  add x y := by
    simp only [Map.row_apply]
    change ∑ i, w i • (x i + y i) = _
    simp only [smul_add, Finset.sum_add_distrib]
  split := by
    obtain ⟨z, hz⟩ := h
    refine ⟨Map.pi (fun i => z i • Map.id), ?_⟩
    simp only [Map.row, Map.sum_comp, Map.zsmul_comp, Map.proj_pi,
      smul_smul, ← Finset.sum_smul]
    rw [show ∑ i, w i * z i = 1 from hz, one_smul]

end OAI.NumberTheory.BSD.C11.AuxGeom

namespace OAI.NumberTheory.BSD.C11.Axis
open AG AuxGeom
open scoped AuxFast

variable {X Y : Shape}

@[implicit_reducible] def xVal (r : Map X M) : Val X.sp :=
  r.raw.val (Curve.X auxCurve)
@[implicit_reducible] def yVal (r : Map X M) : Val X.sp :=
  r.raw.val (Curve.Y auxCurve)

lemma section_xVal [Curve.ThetaAPI] (r : Map X M) :
    (2 • θ r).Section (xVal r) :=
  Curve.section_pull_X _

lemma section_yVal [Curve.ThetaAPI] (r : Map X M) :
    (3 • θ r).Section (yVal r) :=
  Curve.section_pull_Y _

open RankCircuits.EC (Weight xpow ypow)

lemma theta_expand [Basic] [Curve.MonomialAPI] [AuxGeom.Good X]
    {q : Map X M} (hq : SplitAdd q) {m : ℕ}
    {s : Val X.sp} (hs : (m • θ q).Section s) :
    ∃ c : Weight m → Kalg,
      s = ∑ i : Weight m,
        c i • (zetaVal q ^ (m - i) * xVal q ^ xpow i * yVal q ^ ypow i) := by
  obtain ⟨t, ht, e⟩ := hq.descend ((rigid_θ (X := M) .id).nsmul m) (s := s)
    (by rw [Line.nsmul_pull]; exact hs)
  obtain ⟨c, hc⟩ := (Curve.mon_expansion (E := auxCurve) (A := Kalg) ht).exists
  refine ⟨c, ?_⟩
  rw [e, hc, map_sum]
  rfl

lemma theta_expand_one [Basic] [Curve.MonomialAPI] [AuxGeom.Good X]
    {q : Map X M} (hq : SplitAdd q) {s : Val X.sp} (hs : (θ q).Section s) :
    ∃ c : Kalg, s = c • zetaVal q := by
  obtain ⟨c, hc⟩ := theta_expand hq (m := 1) (s := s) (by rwa [one_smul])
  let i : Weight 1 := ⟨0, RankCircuits.EC.mem_weights.mpr (by decide)⟩
  refine ⟨c i, ?_⟩
  rw [hc, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [i, xpow, ypow]
  · rintro ⟨j, hj⟩ _ ne
    exact False.elim <| ne <| Subtype.ext (show j = 0 by
      rw [RankCircuits.EC.mem_weights] at hj; omega)

/-- X-coordinate difference. -/
def dx (r q : Map X M) : Val X.sp :=
  xVal r * zetaVal q ^ 2 - zetaVal r ^ 2 * xVal q

def dy (r q : Map X M) : Val X.sp :=
  yVal r * zetaVal q ^ 3 - zetaVal r ^ 3 * yVal q

lemma section_dx [Curve.ThetaAPI] (r q : Map X M) :
    (2 • θ r + 2 • θ q).Section (dx r q) :=
  ((section_xVal r).mul ((section_zetaVal q).pow 2)).sub
    (((section_zetaVal r).pow 2).mul (section_xVal q))

lemma section_dy [Curve.ThetaAPI] (r q : Map X M) :
    (3 • θ r + 3 • θ q).Section (dy r q) :=
  ((section_yVal r).mul ((section_zetaVal q).pow 3)).sub
    (((section_zetaVal r).pow 3).mul (section_yVal q))

private lemma parallelogram [Curve.CubeAPI] (r q : Map X M) :
    Pic.cl (2 • θ r + 2 • θ q - θ (r - q)) = Pic.cl (θ (r + q)) := by
  have c :
      Pic.cl (θ (r + q + -q) + θ r + θ q + θ (-q)) =
      Pic.cl (θ (r + q) + θ (r + -q) + θ (q + -q)) :=
    Pic.cl_eq.mpr (Curve.CubeAPI.cube r.raw q.raw (-q).raw)
  have even : Pic.cl (θ (-q)) = Pic.cl (θ q) :=
    Pic.cl_eq.mpr (Curve.CubeAPI.even q.raw)
  rw [add_assoc r, add_neg_cancel, add_zero, θ_zero, add_zero, ← sub_eq_add_neg] at c
  rw [map_sub, sub_eq_iff_eq_add]
  simpa only [two_smul, map_add, even, add_assoc] using c

section Surface

local notation "Q" => (M ×ₛ M)
local notation "u" => (Map.fst : Map Q M)
local notation "v" => (Map.snd : Map Q M)

private lemma divide_diag [Curve.DivisorAPI] [Curve.CoordAPI]
    {L : Line (Q).sp} {s : Val (Q).sp} (hs : L.Section s)
    (hz : (Map.id.pair Map.id).hom.val s = 0) :
    ∃ t, (L - θ (v - u)).Section t ∧ s = zetaVal (v - u) * t := by
  let p := Hom.snd (Spec Kalg) M.bare
  let e : Hom (Curve.over auxCurve M.sp) (Q).sp :=
    ((Hom.fst _ _).comp (Hom.fst _ _)).pair
      ((p.comp (Hom.fst _ _)).pair (Hom.snd _ _))
  let i : Hom (Q).sp (Curve.over auxCurve M.sp) :=
    (u).hom.pair (v).raw
  obtain ⟨t, ht, eq⟩ :=
    Curve.divide_point (Curve.good_over auxCurve Kalg M.sp) p (hs.pull e) hz
  refine ⟨i.val t, ?_, congrArg i.val eq⟩
  exact ht.pull i

private lemma dx_ne [Curve.CoordAPI] [Tors.PtAPI] : dx v u ≠ 0 := by
  intro e
  obtain ⟨r, hr⟩ := exists_ne (0 : Tors)
  have nz : r.pt ≠ 0 := by simpa using Tors.pt_injective.ne hr
  have h :
      Curve.X auxCurve (0 : M.K) * zeta r.pt ^ 2 -
        zeta 0 ^ 2 * Curve.X auxCurve r.pt = (0 : Kalg) :=
    congrArg (atK (X := Q) (r.pt, 0)) e
  rw [Curve.CoordAPI.X_zero, zeta_one nz, zeta_zero] at h
  simp at h

private lemma diag_dx : (Map.id.pair Map.id).hom.val (dx v u) = 0 :=
  show xVal (X := M) .id * zetaVal .id ^ 2 - zetaVal .id ^ 2 * xVal .id = 0 from
    sub_eq_zero.mpr (mul_comm _ _)

private lemma diag_dy : (Map.id.pair Map.id).hom.val (dy v u) = 0 :=
  show yVal (X := M) .id * zetaVal .id ^ 3 - zetaVal .id ^ 3 * yVal .id = 0 from
    sub_eq_zero.mpr (mul_comm _ _)

private lemma split_add : SplitAdd (v + u) where
  add x y := add_add_add_comm x.2 y.2 x.1 y.1
  split := ⟨Map.id.pair 0, by simp [Map.add_comp]⟩

end Surface

variable [_root_.OAI.NumberTheory.BSD.C11.AuxGeom.Basic]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CoordAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.ThetaAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CubeAPI] [_root_.OAI.NumberTheory.BSD.C11.Tors.PtAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.DivisorAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.MonomialAPI]

section

local notation "u" => (Map.fst : Map (M ×ₛ M) M)
local notation "v" => (Map.snd : Map (M ×ₛ M) M)

private lemma dx_factor_aux :
    ∃ a, IsUnit a ∧
      (2 • θ v + 2 • θ u - θ (v - u) - θ (v + u)).Section a ∧
      dx v u = zetaVal (v - u) * (a * zetaVal (v + u)) := by
  obtain ⟨t, ht, eq⟩ := divide_diag (section_dx v u) diag_dx
  obtain ⟨e⟩ := Pic.cl_eq.mp (parallelogram v u)
  obtain ⟨c, hc⟩ := theta_expand_one split_add (e.transport ht)
  have ht' : t = (c • e.symm.val) * zetaVal (v + u) := by
    rw [smul_mul_assoc, ← mul_smul_comm, ← hc, ← mul_assoc, e.val_symm_mul, one_mul]
  have nz : c ≠ 0 := by
    intro hz
    rw [ht', hz, zero_smul, zero_mul, mul_zero] at eq
    exact dx_ne eq
  refine ⟨_, ?_, e.symm.isSection.smul c, by rw [eq, ht']⟩
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr nz).map _).mul e.symm.isUnit

private lemma chord_aux :
    ∃ c, (θ (v + u) + θ v + θ u).Section c ∧
      dx v u * c = dy v u * zetaVal (v + u) := by
  obtain ⟨t, ht, eq⟩ := divide_diag (section_dy v u) diag_dy
  obtain ⟨_, ⟨a, rfl⟩, ha, he⟩ := dx_factor_aux
  refine ⟨↑(a⁻¹) * t, ?_, ?_⟩
  · rw [show θ (v + u) + θ v + θ u =
        -(2 • θ v + 2 • θ u - θ (v - u) - θ (v + u)) +
        (3 • θ v + 3 • θ u - θ (v - u)) by abel]
    exact ha.inv_unit.mul ht
  · rw [he, eq, mul_comm _ (zetaVal (v + u)), mul_assoc]
    rw [mul_assoc, ← mul_assoc a.val, Units.mul_inv, one_mul]
    ac_rfl
end

lemma dx_factor (r q : Map X M) :
    ∃ a,
      (2 • θ r + 2 • θ q - θ (r + q)).Section a ∧
      dx r q = zetaVal (r + q) * a := by
  obtain ⟨a, -, ha, eq⟩ := dx_factor_aux
  have hp := ha.pull (q.pair r).hom
  simp only [Line.sub_pull, Line.add_pull, Line.nsmul_pull, θ_pull, Map.add_comp, Map.sub_comp,
    Map.fst_pair, Map.snd_pair] at hp
  refine ⟨zetaVal (r - q) * (q.pair r).hom.val a, ?_, ?_⟩
  · convert (section_zetaVal _).mul hp using 1
    abel
  · rw [mul_comm, mul_assoc]
    exact congrArg (q.pair r).hom.val eq

lemma exists_chord (r q : Map X M) :
    ∃ c, (θ (r + q) + θ r + θ q).Section c ∧
      dx r q * c = dy r q * zetaVal (r + q) := by
  obtain ⟨c, hc, eq⟩ := chord_aux
  exact ⟨(q.pair r).hom.val c, hc.pull (q.pair r).hom, congrArg (q.pair r).hom.val eq⟩

end OAI.NumberTheory.BSD.C11.Axis
