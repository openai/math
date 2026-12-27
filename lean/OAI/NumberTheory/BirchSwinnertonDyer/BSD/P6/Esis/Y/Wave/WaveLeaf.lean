module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave.Wave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave.Crest

/-!
# Cubic uniformization

We give a leaf structure: the uniformization data of the
family from our packet cubic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave

open BSD.Modular GF
open BSD.Common Cubic
open Edge Polar UpperHalfPlane
open Garden (Tall)

variable {D : ℕ} [Tall D]

def unif (τ : ℍ) : Tor →+ (Ell.short τ).toAffine.Point where
  toFun t := Ell.point τ (rep t τ)
  map_zero' := Ell.point_zero.mpr ((rep_mem _ _).mpr rfl)
  map_add' a b := by
    rw [← map_add, Ell.point_inj, ← per_lattice,map_sub,map_add,per_rep _ τ.im_pos,
      per_rep _ τ.im_pos,per_rep _ τ.im_pos,sub_self]

lemma unif_per (τ : ℍ) (w) : unif τ (per τ w) = Ell.point τ w :=
  Ell.point_inj.mpr (rep_sub τ w)

lemma unif_bij (τ : ℍ) : Function.Bijective (unif τ) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr
    (fun t e => (rep_mem _ _).mp (Ell.point_zero.mp e)),fun p => ?_⟩
  obtain ⟨w,rfl⟩ := Ell.point_surjective τ p
  exact ⟨_,unif_per τ w⟩

def x (M : Label D) (z : ℂ) (t : Tor) :=
  scale M (ofComplex z) ^ 2 * tx z t

def y (M : Label D) (z : ℂ) (t : Tor) :=
  scale M (ofComplex z) ^ 3 * ty z t

lemma x_per (M : Label D) (τ : ℍ) (w) :
    x M τ (per τ w) = scale M τ ^ 2 * Ell.x τ w := by
  rw [x, ofComplex_apply,tx_per]

lemma y_per (M : Label D) (τ : ℍ) (w) :
    y M τ (per τ w) = scale M τ ^ 3 * Ell.y τ w := by
  rw [y, ofComplex_apply,ty_per]

lemma x_spot (M : Label D) (τ : ℍ) (P : Tile D) :
    x M τ (spot M P) = Shore.eval M τ (markX P) := by
  rw [eval_markX,Ell.X_apply,← x_per,per_loc]; rfl

lemma y_spot (M : Label D) (τ : ℍ) (P : Tile D) :
    y M τ (spot M P) = Shore.eval M τ (markY P) := by
  rw [eval_markY,Ell.Y_apply,← y_per,per_loc]; rfl

lemma xy_switch (M : Label D) (γ : Mob) (τ : ℍ) (w) :
    x (tag γ M) (γ • τ : ℍ) (per (γ • τ : ℍ) (w / den γ τ)) = x M τ (per τ w) ∧
    y (tag γ M) (γ • τ : ℍ) (per (γ • τ : ℍ) (w / den γ τ)) = y M τ (per τ w) := by
  rw [x_per,x_per,y_per,y_per,scale_switch,Ell.x_slash,Ell.y_slash]
  constructor <;> field_simp [den_nz]

def fib (M : Label D) (z : ℂ) :
    Tor →+ (grp (model D)).pt (Shore.eval M z) :=
  if hz : 0 < z.im then
    (ofPt ..).toAddMonoidHom.comp
      ((scaling M ⟨z,hz⟩).hom.comp (unif ⟨z,hz⟩))
  else 0

lemma fib_apply (M : Label D) (τ : ℍ) (t) :
    fib M τ t = ofPt _ _ ((scaling M τ).hom (unif τ t)) := by
  rw [fib,_root_.dite_eq_left (show 0 < (τ:ℂ).im from τ.im_pos)]
  rfl

lemma fib_aff (M : Label D) {z : ℂ} (hz : 0 < z.im) {t : Tor} (ht : t ≠ 0) :
    ∃ h, fib M z t = aff _ _ (x M z t) (y M z t) h := by
  let τ : ℍ := ⟨z,hz⟩
  obtain ⟨w,rfl⟩ := per_surjective hz t
  rw [x_per M τ,y_per M τ,fib_apply M τ,unif_per,
    Ell.point_eq (mt (per_lattice τ w).mpr ht),(scaling M τ).some, ofPt_some]
  exact ⟨_,rfl⟩

lemma fib_bij (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    Function.Bijective (fib M z) := by
  rw [fib,_root_.dite_eq_left hz]
  let τ : ℍ := ⟨z,hz⟩
  have h : Function.Bijective (scaling M τ).hom :=
    ⟨(scaling M τ).injective, (scaling M τ).surjective (fun x => ⟨x,rfl⟩)⟩
  exact (ofPt ..).bijective.comp (h.comp (unif_bij τ))

lemma fib_square {M N : Label D} {z u : ℂ} (e : Shore.eval M z = Shore.eval N u)
    (hz : 0 < z.im) (hu : 0 < u.im) {r s : Tor} (h0 : r = 0 ↔ s = 0)
    (h : x M z r = x N u s ∧ y M z r = y N u s) :
    (grp (model D)).map (.id ℂ) e (fib M z r) = fib N u s := by
  by_cases hr : r = 0
  · rw [hr,h0.mp hr,map_zero,map_zero,map_zero]
  obtain ⟨_,a⟩ := fib_aff M hz hr
  obtain ⟨_,b⟩ := fib_aff N hu (mt h0.mpr hr)
  rw [a,b,map_aff,aff_eq_aff]
  exact h

lemma fib_switch (γ : Mob) (M : Label D) {z : ℂ} (hz : 0 < z.im) (w : ℂ) :
    (grp (model D)).map (.id ℂ) (Shore.eval_switch γ M hz)
      (fib (tag γ M) (mz γ z) (per (mz γ z) (w / md γ z))) =
    fib M z (per z w) := by
  let τ : ℍ := ⟨z,hz⟩
  have e : md γ z = den γ τ := (den_apply γ τ).symm
  refine fib_square _ (by rw [mz_smul γ τ]; exact im_pos _) hz ?_ ?_
  · rw [mz_smul γ τ,e,per_lattice,per_lattice τ,Ell.lat_div]
  · rw [mz_smul γ τ,e]
    exact xy_switch M γ τ w

def sec (P : Tile D) : (grp (model D)).pt (.id (Shore D)) :=
  if h : P ≠ 0 then aff _ _ _ _ (mark_eq h) else 0

lemma sec_eval (M : Label D) {z : ℂ} (hz : 0 < z.im) (P : Tile D) :
    (grp (model D)).map (g := Shore.eval M z) (Shore.eval M z) rfl (sec P) = fib M z (spot M P) := by
  rcases eq_or_ne P 0 with rfl|h
  · simp [sec]
  obtain ⟨_,e⟩ := fib_aff M hz ((map_ne_zero_iff _ (spot_injective M)).mpr h)
  rw [sec,_root_.dite_eq_left h,map_aff,e,aff_eq_aff]
  exact ⟨(x_spot M ⟨z,hz⟩ P).symm,(y_spot M ⟨z,hz⟩ P).symm⟩

lemma xy_hol (M : Label D) {z : ℂ} (hz : 0 < z.im) {w : ℂ} (hw : per z w ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => x M v.1 (per v.1 v.2)) (z,w) ∧
    AnalyticAt ℂ (fun v : ℂ × ℂ => y M v.1 (per v.1 v.2)) (z,w) := by
  have a : AnalyticAt ℂ (fun v : ℂ × ℂ => scale M (ofComplex v.1)) (z,w) :=
    (analytic_scale M hz).comp_of_eq analyticAt_fst rfl
  unfold x y
  exact ⟨(a.pow 2).mul (analytic_tx hz hw),(a.pow 3).mul (analytic_ty hz hw)⟩

lemma x_frame (M : Label D) {p : Tor} (hp : p+p ≠ 0) :
    Frame p (fun z t => x M z t - x M z p) :=
  frame hp _ (fun _ hz => ⟨(analytic_scale M hz).pow 2,pow_ne_zero _ (scale_ne M _)⟩)

def leaf (D : ℕ) [Tall D] : Leaf D (model D) where
  base_dim := Shore.smooth
  pt := Shore.point
  fib := fib
  sec := sec
  x := x
  y := y
  pt_onto := Shore.point_surj
  pt_inj := pt_inj
  pt_hol M _ hz a := Shore.analytic M a hz
  fib_bij := fib_bij
  sec_eval := sec_eval
  pt_match := pt_match
  pt_switch := Shore.point_switch
  fib_switch := fib_switch
  fib_aff := fib_aff
  xy_hol := xy_hol
  frame := x_frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave
