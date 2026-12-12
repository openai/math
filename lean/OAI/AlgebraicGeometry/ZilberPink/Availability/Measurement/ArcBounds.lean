module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.FractionalIsomorphism
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.LowEnergyCriterion

/-! Measuring a represented analytic arc on a tiny disk. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

open Transport
namespace OrientationData

section
variable [M : World] [Arith M]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {p : ★ℝ → Prop} [Alcove p]
variable {u g g₀ v : GL I (★ℂ)}

lemma brace {d} (c : ModuleFlag (★ℂ) I) (q : Shows c d g₀.val)
    {P} (w : Fits P c)
    (gu : Both p g₀) (du : Both p u) (low : BoundLE Limited p) :
    ∃ (d' : I → ℤ) (v : GL I (★ℂ)), Both p v ∧ InScale P d' ∧
      ShiftGE d d' 0 v.val ∧ ShiftGE d' d 0 v⁻¹.val ∧
      ∀ (g : GL I (★ℂ)) F, Shows F d g.val → Pert (Mist p) (g*g₀⁻¹) →
        Shows F d' (g*v).val ∧ GaugeClose Limited u (g*v) := by
  obtain ⟨e,t,m,a⟩ := limited_frame (good_of_fits (w.push u⁻¹.isUnit))

  have h : Shows c e (u*t).val := by
    simpa [← push_mul] using m.push u.isUnit
  refine ⟨e,g₀⁻¹*(u*t),gu.inv.mul (du.mul (a.relax low)),h.fits_iff.mp w, ?_,?_, ?_⟩
  · simpa using (h.maps_iff q).mp (maps_one_iff.mpr le_rfl)
  · rw [_root_.mul_inv_rev,inv_inv]
    simpa [Matrix.mul_inv_rev] using (q.maps_iff h).mp (maps_one_iff.mpr le_rfl)
  intro g F r b
  rw [← _root_.mul_assoc]
  refine ⟨?_,?_⟩
  · have k := q.push (g*g₀⁻¹).isUnit
    rw [← Units.val_mul,inv_mul_cancel_right] at k
    rw [← r.eq,k.eq]
    exact h.push (g*g₀⁻¹).isUnit
  · rw [GaugeClose, ← _root_.mul_assoc, ← _root_.mul_assoc]
    have b := b.conj du.inv
    rw [inv_inv] at b
    exact (b.both (q := Limited) (fun _ n h => AddCut.mono n h.lt_one.le OneCut.one)).mul a
end

open scoped LaurentSeries

lemma window : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B}, ComesFromEngine a → 1 ≤ c → X.Costs k P → Wide k (margin P) B →
    ∀ {K : Type} [Field K] [CharZero K]
      {p : ★ℝ → Prop} [Alcove p] {σ : K →+* ★ℂ}
      (l : SmallDisc p σ) {Y : ModuleFlag K⸨X⸩ I} {u : GL I (★ℂ)},
      Y.Good → l.d.DescendsToFractionField Y → Y.Griff (cov dsLaurent 0) →
      BoundLE Limited p → Holds p k → Both p u → Both p X.rack →
      X.F = push u.val (l.view Y (wet_zero p)) →
    ∀ {s}, InSmallDisc p s → ∀ {F : ★ℂ → ModuleFlag (★ℂ) I},
    (∀ z, cnorm z ≤ 1 → ∀ h : InSmallDisc p (s*z), F z = push u.val (l.view Y h)) →
    e.DiskRep (1/2) (fun z => e.meter.run B {X with F := F z}) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B warm cb hb w K _ _ p _ σ l Y u
    yg yr yh low sk su sd cen s hw F eqf

  obtain ⟨d,R,sc⟩ := yr.showcase yg
  let T := sc.unit.unit
  have sc : l.d.FrameExists Y d T.val := sc
  let g {z} (h : InSmallDisc p z) := u * l.readGL T h

  have sh {z} (h : InSmallDisc p z) :
      Shows (push u.val (l.view Y h)) d (g h).val := by
    have t : Shows (l.view Y h) d (l.readGL T h).val :=
      ⟨Units.isUnit _, (l.show_GL sc h).symm⟩
    exact t.push u.isUnit

  have s0 : Shows X.F d (g (wet_zero p)).val := cen.symm ▸ sh _
  have gp {z} (h : InSmallDisc p z) : Both p (g h) := su.mul (l.read_both ..)
  obtain ⟨d',v,sv,t,r,j,N⟩ := brace X.F s0 hb.active (gp _) sd low
  have pert {z} (h : InSmallDisc p z) : Pert (Mist p) (g h * (g (wet_zero p))⁻¹) :=
    Pert.rel (by
      unfold g
      rw [Units.val_mul,Units.val_mul,← Matrix.mul_sub]
      exact su.val.mul (l.read_near T h h)) (gp _) (gp _)

  obtain ⟨f,o⟩ := ‡walk I l T
  obtain ⟨y,yb⟩ := ‡retime I f s u v
  have wet z (hz : cnorm z ≤ 1) : InSmallDisc p (s*z) :=
    hw.mul (Holds.of_le (p := p) OneCut.one hz)
  have path z (hz : cnorm z ≤ 1) : stroll y z = (g (wet z hz) * v).val := by
    obtain ⟨i,h,_⟩ := o _ (wet z hz)
    rw [(yb z h).1,i]
    rfl

  have := e.giant
  have H : ∃ q, Codes I d' q ∧ Enough k y q := by
    apply ‡calm I e.huge_k sk
    intro z hz
    obtain ⟨_,h,b⟩ := o _ (wet z hz)
    obtain ⟨_,a,c⟩ := yb z h
    refine ⟨a,by rw [path z hz]; exact GeneralLinearGroup.det_ne_zero _, ?_, ?_⟩
    · rw [c,b]
      have t : ShiftGE d d (-1) (T.val⁻¹ * T.val.map l.d.D) :=
        fun _ _ h => sc.horizontal.mp yh _ _ (by omega)
      exact ((j.zero_mul (t.map' _ (map_zero _))).mul_zero r).smul s
    · rw [c,b]
      exact MaxEntry.smul hw ((sv.back.mul (q := p) (fun _ _ => l.soft _ _)).mul sv.val)
  obtain ⟨_,q,h⟩ := H
  refine ‡disk e warm cb hb w t q h ?_
  intro z hz
  rw [eqf z hz (wet z hz)]
  obtain ⟨m,n⟩ := N _ _ (sh (wet z hz)) (pert _)
  exact ⟨_,(path z hz).symm,m,n.both.relax .subpower⟩

lemma interpolate : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B}, ComesFromEngine a → 1 ≤ c → X.Costs k P → Wide k (margin P) B →
    ∀ {K : Type} [Field K] [CharZero K]
      {p : ★ℝ → Prop} [Alcove p] {σ : K →+* ★ℂ}
      (l : SmallDisc p σ) {Y : ModuleFlag K⸨X⸩ I} {u : GL I (★ℂ)},
      Y.Good → l.d.DescendsToFractionField Y → Y.Griff (cov dsLaurent 0) →
      BoundLE Limited p → Holds p k → Both p u → Both p X.rack →
      X.F = push u.val (l.view Y (wet_zero p)) →
    ∀ {r}, Mist p r → ∀ {F : ★ℂ → ModuleFlag (★ℂ) I},
    (∀ z (h : InSmallDisc p z), F z = push u.val (l.view Y h)) →
    ∀ {g}, Both Limited g →
    e.DiskRep r (fun z => untwist g (e.meter.run B {X with F := F z})) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B warm cb hb w K _ _ p _ σ l Y u
    yg yr yh low sk su sd cen r hw F eqf g bg
  simp only [untwist_push bg]
  refine Grid.RegisterModel.DiskRep.push_iso ?_ (twist_kernel e.toValuedLattice bg.inv)
  rcases le_or_gt r 0 with n|n
  · exact Grid.RegisterModel.diskRep_nonpos n
  let s : ★ℂ := ((r+r : ★ℝ) : ★ℂ)

  have se : cnorm s = r+r := by
    unfold s
    transfer [n]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos n n)]
  have sn : s ≠ 0 := by
    intro h
    rw [h,ComplexAPI.cnorm_zero] at se
    linarith
  have wet : InSmallDisc p s := by
    change Mist p (cnorm s)
    rw [se]; exact AddCut.add n.le n.le hw hw
  have price : cnorm (s⁻¹) * r ≤ 1/2 := by
    rw [ComplexAPI.cnorm_inv,se,inv_mul_le_iff₀ (add_pos n n)]; linarith
  simpa only [mul_inv_cancel_left₀ sn] using
    (‡window e warm cb hb w l yg yr yh low sk su sd cen wet
      (F := fun z => F (s*z)) (fun _ _ => eqf _)).rescale _ price

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
