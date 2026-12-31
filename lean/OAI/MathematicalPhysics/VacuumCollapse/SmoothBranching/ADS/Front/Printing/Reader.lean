module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVPocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVFrozen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Reading packets across a printing tile

Contract proof for `PocketAPI`.
The printing tile freezes on packets by composing label-side actions.
The spectral window has a matrix action on labels; two such actions
cancel the TT twist, including with scalar label actions in between.
Finally the scalar coefficient is precisely the one in the Fourier
interpolation formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix FilterAll Ultra.Auction
open Ultra hiding CIdx
open RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Action WGeo
open scoped Years.TimePrice

/-! ## Display of a window -/

section
variable [SpectralAPI]

theorem jaw_herm (b ξ) : (jawMat b ξ)ᴴ = jawMat b ξ := by
  cases b <;> simp [jawMat, ttMat_herm]

omit [SpectralAPI] in
theorem sense_herm (s) : (senseMat s)ᴴ = senseMat s := by
  rw [senseMat, senseDiag, Matrix.diagonal_conjTranspose]
  congr 1; funext j; simp

theorem nib_herm (s b ξ) : (nib s b ξ)ᴴ = nib s b ξ := by
  nth_rw 1 [nib]
  rw [Matrix.conjTranspose_mul, jaw_herm, sense_herm, nib_eq]

end

variable [Request] [Design]

section
variable [Moment] (r : Rake) (t p : ℝ) (i : Tile)

/-- Matrix display. -/
def glimpse : MatOp r.Label r.Label :=
  r.display t Prod.fst p (fun _ => corePad.tip i)

def seen (j : r.Label) : ℂ :=
  if i.sg = r.side j then (shelf (rad (p⁻¹ • r.mom t j)) : ℂ)^2 else 0

variable [SpectralAPI]

theorem glimpse_eq : glimpse r t p i =
    MatOp.mmul (fun k => corePad.tip i (p⁻¹ • r.freq t i.sg k)) := by
  apply MatOp.ext
  rintro ⟨k,j⟩ ⟨l,m⟩
  simp only [glimpse, Rake.display_get, MatOp.mmul_get, unit_apply]
  split
  · subst l; simp only [mul_one]
    by_cases e : m.1 = i.sg
    · rw [e]
    have z (ξ) : corePad.tip i ξ j m = 0 :=
      by_contra fun g => e (corePad.tip_sense _ _ g).2
    rw [z, z]
  · simp [*]

theorem dag_glimpse : (glimpse r t p i)† = glimpse r t p i := by
  rw [glimpse_eq, MatOp.dag_mmul]
  congr 1; funext k
  simp only [Pad.tip, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, nib_herm]

theorem glimpse_sq : glimpse r t p i ⊚ glimpse r t p i = MatOp.diag (seen r t p i) := by
  rw [glimpse_eq, MatOp.mmul_mul_mmul]
  apply MatOp.ext
  rintro ⟨k,j⟩ ⟨l,m⟩
  rw [MatOp.mmul_get, Pad.sq_tip, senseMat, senseDiag]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, MatOp.diag_get,
    unit_apply, Prod.mk.injEq]
  by_cases e : k = l
  · subst l
    by_cases f : j = m
    · subst m
      by_cases g : j.1 = i.sg
      · simp [seen, Rake.side, Rake.mom, corePad, g]
      · simp [seen, Rake.side, g, Ne.symm g]
    · simp [f]
  · simp [e]

theorem mbd_glimpse : MBd 1 1 (glimpse r t p i) 1 := by
  apply Rake.mbd_of_gram
  rw [dag_glimpse, glimpse_sq]
  apply MBd.diag zero_le_one
  intro j
  rw [Wt.one_apply, one_mul, one_mul, seen]
  split
  · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (shelf_small _).1]
    exact pow_le_one₀ (shelf_small _).1 (shelf_small _).2
  · norm_num

theorem glimpse_diag {f : Arr r.Label} (hf : ∀ j k : r.Label, j.1 = k.1 → r.side j = r.side k →
    f j = f k) :
    sandwich (glimpse r t p i) (MatOp.diag f) =
      MatOp.diag (f * seen r t p i) := by
  have e : glimpse r t p i ⊚ MatOp.diag f = MatOp.diag f ⊚ glimpse r t p i := by
    apply MatOp.ext; intro j k
    rw [MatOp.diag_mul_get, MatOp.mul_diag_get, glimpse, Rake.display_get]
    split
    · rename_i g
      generalize p⁻¹ • (_ : V 3) = ξ
      by_cases h : corePad.tip i ξ j.2 k.2 = 0
      · rw [h, zero_mul, mul_zero]
      obtain ⟨h₁,h₂⟩ := corePad.tip_sense _ _ h
      rw [hf j k g (h₁.trans h₂.symm), mul_comm]
    · rw [zero_mul, mul_zero]
  rw [sandwich, ← (Rake.finite_rowFin _).mul_assoc, e,
    (Rake.finite_rowFin _).mul_assoc, glimpse_sq, MatOp.diag_mul_diag]

end

open Mosaic

def shadow (r : Rake) (t : ℝ) (o : Bool) (u : V 3) (j : r.Label) : ℂ :=
  rotor (u ⬝ᵥ spin o (r.center t j) (r.mom t j))

omit [Request] [Design] in
theorem spin_true (r : Rake) (t) (j : r.Label) :
    spin true (r.center t j) (r.mom t j) = -r.leftFreq t (r.side j) j.1 := by
  rw [spin, Reflection.rot, Matrix.neg_mulVec]; rfl

theorem shadow_sq [Moment] (r : Rake) (t p) (i : Tile) (j : r.Label) :
    shadow r t i.o (motion p i) j ^ 2 =
      rotor (i.h ⬝ᵥ spin i.o (r.center t j) (p⁻¹ • r.mom t j)) := by
  rw [shadow, sq, ← plus, motion, smul_dotProduct]
  have e (o x c ζ) : spin o x (c • ζ) = (c:ℝ) • spin o x ζ := by
    cases o <;> simp [spin, Matrix.mulVec_smul]
  rw [e, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_inv]
  congr 1; ring

variable [Scene]

section
variable [BaseAPI] [LocalGeoAPI]
variable [UIdx] (r : Rake) (t : ℝ) (v : PartVeil) (i : Tile)

def midMark (j : r.Label) : ℂ := stampAt v i t (r.center t j)
def halfMark := shadow r t i.o (motion v.p i)
def mark (j : r.Label) :=
  markTile v i (t,r.center t j) (v.p⁻¹ • r.mom t j) (r.side j)

theorem mark_eq [SpectralAPI] :
    sandwich (glimpse r t v.p i)
        (sandwich (MatOp.diag (halfMark r t v i)) (MatOp.diag (midMark r t v i))) =
      MatOp.diag (mark r t v i) := by
  nth_rw 2 [sandwich]
  rw [MatOp.diag_mul_diag, MatOp.diag_mul_diag]
  rw [glimpse_diag]
  · congr 1; funext j
    simp only [Pi.mul_apply, halfMark]
    rw [mul_left_comm (shadow ..), ← sq, shadow_sq, mark, markTile, seen]
    split
    · rfl
    · rw [mul_zero]
  · intro j k e d
    simp only [Pi.mul_apply, halfMark, shadow, midMark, Rake.center, Rake.mom, e, d]

end

/-! ## Label calculus -/

structure Echo (r : Hy Rake) (t A : Hy ℝ) (X : Hy InkS) (Y : [UIdx] → MatOp r.Label r.Label) :
    Prop where
  source : OMB faint 1 1 X A
  target : OMB faint 1 1 Y A
  echo : OMB faint 1 1 (r.matrix t ⊚ X - Y ⊚ r.matrix t) (A * N ^ (-0.1:ℝ))

section
variable {r : Hy Rake} {t A B : Hy ℝ} {X X' : Hy InkS} {Y Y' : [UIdx] → MatOp r.Label r.Label}

theorem Echo.mul (h : Echo r t A X Y) (g : Echo r t B X' Y') (hr : Ev (r.matrix t).RowFin) :
    Echo r t (A * B) (X ⊚ X') (Y ⊚ Y') where
  source := h.source.mul g.source
  target := h.target.mul g.target
  echo := by
    have p := h.echo.mul g.source
    have q := h.target.mul g.echo
    simp only [← mul_assoc] at q
    refine ((p.trans (by aprice [])).add q).congr ?_
    filter_upwards [hr] with _ hr
    rw [MatOp.sub_mul, MatOp.mul_sub, hr.mul_assoc,
      (Rake.finite_rowFin _).mul_assoc, (Rake.finite_rowFin _).mul_assoc]
    abel
end

abbrev WaveProfile (r : Hy Rake) (w t : Hy ℝ) :=
  RakeProfile r w t (I := WaveIx) Prod.fst

section
variable {r : Hy Rake} {w t : Hy ℝ}

theorem reading_motor [TranslateAPI] (hr : WaveProfile r w t)
    (o : Hy Bool) (u : Hy (V 3)) :
    OMB faint 1 1
      (r.matrix t ⊚ motor o (S3.exp u) - MatOp.diag (shadow r t o u) ⊚ r.matrix t)
      (‖u‖/w) := by
  obtain ⟨b,hb⟩ := lock o
  cases b
  · have h := (hr.left (-u)).dag_one
    simp only [norm_neg] at h
    apply h.congr
    filter_upwards [hb] with _ hb
    rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_diag, MatOp.dag_dag,
      dag_leftShift, S3.exp_neg, inv_inv, hb]
    unfold Rake.matrix
    congr 3
    funext j
    rw [Pi.star_apply, Complex.star_def, ← rotor, conjugate, neg_dotProduct, neg_neg]
    rfl
  · apply (hr.right u).dag_one.congr
    filter_upwards [hb] with _ hb
    rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_diag, MatOp.dag_dag,
      dag_rightShift, hb]
    unfold Rake.matrix
    congr 3
    funext j
    rw [Pi.star_apply, Complex.star_def, ← rotor, conjugate, shadow, spin_true, dotProduct_neg]

theorem reading_scalar (hr : WaveProfile r w t)
    {f : Hy (S3 → ℂ)} {L : Hy ℝ} (hL : Ev (0 ≤ L))
    (hf : Ev (∀ x y, ‖f x - f y‖ ≤ L * dist x y)) :
    OMB faint 1 1
      (r.matrix t ⊚ sscalarOp f - MatOp.diag (fun j => f (r.center t j)) ⊚ r.matrix t)
      (L * w) := by
  have he : Ev (∀ x y, ‖conj (f x) - conj (f y)‖ ≤ L * dist x y) := by
    simpa only [← map_sub, Complex.norm_conj] using hf
  refine (hr.scalar (fun x => conj (f x)) hL he).dag_one.congr (.of_forall ?_)
  intro _
  rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_dag, MatOp.dag_diag,
    dag_sscalarOp]
  simp only [starRingEnd_self_apply]
  congr 3
  funext j
  rw [Pi.star_apply, Complex.star_def, starRingEnd_self_apply]

end

structure Hear (r : Hy Rake) (w t : Hy ℝ) (v : Hy PartVeil) : Prop where
  profile : WaveProfile r w t
  row : Ev (r.matrix t).RowFin
  bound : OMB faint 1 1 (r.matrix t) 1
  veil : PartVeil.Basic v
  pos : Ev (0 < w)
  size : w / v.R ≲[faint] N ^ (-0.2 : ℝ)
  freq : N ^ (0.2 : ℝ) ≲[faint] v.p * w

namespace Hear
variable {r : Hy Rake} {w t : Hy ℝ} {v : Hy PartVeil}

theorem small (h : Hear r w t v) : w ≲[faint] N ^ (-0.2:ℝ) := by
  aprice [h.size, h.veil.R_le, h.veil.R_pos]

variable [BaseAPI]

theorem glide [TranslateAPI] [JointAPI] (h : Hear r w t v) (i : Pieces) :
    Echo r t 1 (slide i.o (knob v.p i)) (MatOp.diag (halfMark r t v i)) where
  source := .of_mbd (.of_forall (mbd_slide _ _))
  target := .of_mbd (.of_forall (MBd.diag zero_le_one fun _ => by
    simp only [halfMark, shadow, rot_norm, Wt.one_apply]; exact le_rfl))
  echo := by
    have he := reading_motor h.profile i.o (motion v.p i)
    have hf := h.bound.mul (price_slide i.o (knob v.p i))
    simp only [MatOp.mul_sub] at hf
    refine ((hf.trans ?_).add (he.trans ?_)).congr (.of_forall (sub_add_sub_cancel ..))
    · aprice [knob_price v.p i, h.freq, h.small, big, h.pos, h.veil.p_pos]
    · aprice [motion_price v.p i, h.freq, big, h.pos, h.veil.p_pos]

variable [LocalGeoAPI] [KernelAPI] [GlideAPI] [TimeAPI] [RoughAPI]

theorem inked (h : Hear r w t v) (i : Pieces) :
    Echo r t (N^(0.001:ℝ)) (sscalarOp (stampAt v i t)) (MatOp.diag (midMark r t v i)) where
  source := (price_stampAt h.veil i t).trans (by aprice [big])
  target := by
    have hi : Ev (∀ x, ‖stamp v i x‖ ≤ N^(0.001:ℝ)) := by
      refine ev_forall'.mpr fun x => ?_
      aprice [big, vast, stamp_bound h.veil i x]
    apply RMB.of_mbd
    filter_upwards [hi, big] with _ hi hn
    refine MBd.diag (Real.rpow_nonneg (by linarith) _) fun j => ?_
    rw [Wt.one_apply, one_mul, mul_one]
    exact hi _
  echo := by
    have hR := h.veil.R_pos
    have hf : Ev (∀ x y, ‖stampAt v i t x - stampAt v i t y‖ ≤
        N^(0.022:ℝ)/v.R * dist x y) := by
      refine ev_forall'.mpr fun x => ev_forall'.mpr fun y => ?_
      have hd : Ev (0 ≤ dist x y) := .of_forall dist_nonneg
      aprice [big, vast, hR, hd, stampAt_lip h.veil i t x y]
    exact (reading_scalar h.profile (by aprice [big, hR]) hf).trans (by aprice [big, hR, h.size])

variable [JointAPI] [TranslateAPI] [SpectralAPI]

theorem tile (h : Hear r w t v) (i : Pieces)
    (g : Echo r t 1 (sSlot shelf v.p i) (glimpse r t v.p i)) :
    OMB faint 1 1
      (r.matrix t ⊚ sTile v.p v.R i v.sym t - MatOp.diag (mark r t v i) ⊚ r.matrix t)
      (N ^ (-0.09:ℝ)) := by
  have a := h.glide i
  have b := a.mul ((h.inked i).mul a h.row) h.row
  refine ((g.mul (b.mul g h.row) h.row).echo.trans (by aprice [big])).congr (.of_forall ?_)
  intro _
  rw [sTile_eq, ← mark_eq]
  rfl

end Hear

/-! ## Summation and packet conclusion -/

attribute [local instance] pressData

def light (r : Rake) (t : ℝ) (v : PartVeil) (j : r.Label) :=
  v.val (r.side j) t (r.center t j) (r.mom t j)

section
variable [BaseAPI] [LocalGeoAPI] [KernelAPI] [GlideAPI] [TimeAPI] [RoughAPI]
variable {r : Hy Rake} {w t : Hy ℝ} {v : Hy PartVeil}

theorem Hear.marks (h : Hear r w t v) :
    OMB faint 1 1
      (MatOp.diag (ratio v.p v.R • ∑ i, mark r t v i) - MatOp.diag (light r t v))
      (N ^ (-0.0008:ℝ) / v.R) := by
  apply RMB.of_mbd
  filter_upwards [active h.veil.toScale, h.veil.R_pos, coat_fit h.veil, big] with _ e hr hi hn
  rw [← map_sub, e]
  have : 0 < N := by linarith
  refine MBd.diag (by positivity) fun j => ?_
  rw [Wt.one_apply, one_mul, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, light, PartVeil.val]
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul, mul_assoc, ← mul_sub,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hi (t,r.center t j) _ _) (by positivity)

theorem Hear.sum [JointAPI] [TranslateAPI] [SpectralAPI] (h : Hear r w t v)
    (g : ∀ i : Pieces, Echo r t 1 (sSlot shelf v.p i) (glimpse r t v.p i)) :
    OMB faint 1 1
      (r.matrix t ⊚ v.space t - MatOp.diag (light r t v) ⊚ r.matrix t)
      (N ^ (-0.0005:ℝ) / v.R) := by
  have ha := tile_sum
    (F := fun i => r.matrix t ⊚ sTile v.p v.R i v.sym t - MatOp.diag (mark r t v i) ⊚ r.matrix t)
    h.veil.toScale (fun i => h.tile i (g i))
  have hb := h.marks.mul h.bound
  refine ((ha.trans ?_).add (hb.trans ?_)).congr (.of_forall ?_) <;> try aprice [big]
  intro _
  rw [Finset.sum_sub_distrib, ← MatOp.mul_sum, ← MatOp.sum_mul, ← map_sum,
      smul_sub, ← MatOp.mul_smul, ← MatOp.smul_mul, ← map_smul, MatOp.sub_mul,
      sub_add_sub_cancel, sheet_eq, sheet_apply]

end

variable [BaseAPI] [LocalGeoAPI] [KernelAPI] [GlideAPI] [TimeAPI] [RoughAPI] [SnapAPI]
variable [JointAPI] [TranslateAPI] [SpectralAPI]
variable [RakeData] [Kit] [Yard] [RakeDynamics] [RakeBasic] [FreezeAPI]

theorem providePocket : PocketAPI where
  packet {p R tc t} hp ht {v} hv hx hξ := by
    have hr := RakeBasic.structured hp tc
    have h : Hear (rake p R tc) (rakeWidth p R) t v :=
      ⟨RakeDynamics.profile hp ht _, hr.mono (fun g => g.toTight.matrix_rowFin _),
        .of_mbd (hr.mono (fun g => g.toTight.matrix_mbd _)), hv,
        filter_all _ => rakeWidth_pos ¡(hp.p_pos) ¡(hp.R_pos), hx, hξ⟩
    refine h.sum fun i => ⟨.of_mbd (.of_forall (mbd_sSlot _ _)),
      .of_mbd (.of_forall (mbd_glimpse ..)), ?_⟩
    have s := range_one hv.toScale
    refine (FreezeAPI.snap hp ht (.of_forall zero_le_one) s.hp s.hr s.hrp
      (corePad.snap_space i s.hp (by decide)) Prod.fst Prod.fst ?_).1.trans ?_
    · refine .of_forall ?_
      intro _ x ξ j k e
      obtain ⟨l,r⟩ := corePad.tip_sense _ _ e
      exact l.trans r.symm
    · aprice [h.freq, h.small, big, h.pos, hv.p_pos]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Printing.providePocket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
