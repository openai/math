module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Kernel
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Literal
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.WallSize
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Model
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GeoBound
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ModelWidth

/-!
# Geometric kernels for horizontal arguments

Generic test by rectangle; local base-point-free by dyadic reduction.
-/

namespace OAI.NumberTheory.BSD.RADCOM.LitKernel

open CategoryTheory Curve Curve.Kernel AG AG.Space AG.Kernel Filter LitMult

variable {E : Curve} {a : Color} {v : QRow ℕ} {s t : Finset ℕ}

section Local
open IsLocalRing
variable {p : Nat.Primes} (hp : E.Good p) (w : Abs (some p))
include hp

private theorem delta_unit (P : E.Point KB) :
    E.deltaV w P = 1 ↔ (E.liftV w P).map (residue w.V) ≠ 0 := by
  have : E.deltaV w P = w.abs (w.V.subtype (E.liftV w P).z) := by
    rw [E.deltaV_proj, Proj.map_z, map_liftV, map_mul, E.abs_factor_liftV w hp, mul_comm]
  have hz := (E.liftV w P).map_z (residue w.V)
  rw [Proj.factor_eq_one_of_local, Units.val_one, mul_one] at hz
  rw [this, Ne, ← Proj.z_eq_zero, ← hz, ← Ne.eq_def, residue_ne_zero_iff_isUnit, w.V_unit]
  rfl

private theorem theta_size (P : E.Point KB) :
    (E.theta KB).size w (LitMult.theta E KB) P.toProj = E.deltaV w P := by
  rw [LitMult.theta, Line.size_smul, E.size_sz,
    (w.nat_unit _).mpr (normScale_good E hp), one_mul]

private theorem theta_unit {P Q : E.Point KB}
    (hP : P ∈ E.dyadic) (hQ : Q ∈ E.dyadic) (hne : P ≠ Q)
    (x : E.Proj KB) :
    (E.theta KB).size w (LitMult.theta E KB) (x - P.toProj) = 1 ∨
    (E.theta KB).size w (LitMult.theta E KB) (x - Q.toProj) = 1 := by
  have h := E.deltaV_dyadic_good hp w (E.dyadic.sub_mem hP hQ) (sub_ne_zero.mpr hne)
  have := hp.smooth_V w
  have := E.smooth_map (residue w.V)
  obtain ⟨x,rfl⟩ := Point.toProj_bijective.2 x
  simp only [← Point.toProj_sub, theta_size hp, delta_unit hp, E.liftV_sub, Proj.map_sub,
    sub_ne_zero] at h ⊢
  exact or_iff_not_imp_left.mpr fun h1 h2 => h ((not_ne_iff.mp h1).symm.trans h2)

/-- Eventually the two walls have unit size between them. -/
private theorem wall_unit [CubeLaw]
    (hv : v.Integral True (fun _ => a) color)
    {P Q : (a.curve E).Point KB} (hP : P ∈ (a.curve E).dyadic) (hQ : Q ∈ (a.curve E).dyadic)
    (hne : P ≠ Q) {r t : ℚ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∀ᶠ D in divFilter, ∀ x,
      (E.dLine D (r • v.sq)).size w (wall E a v P r D) x = 1 ∨
      (E.dLine D (t • v.sq)).size w (wall E a v Q t D) x = 1 := by
  have := hp.smooth_V w
  have hp' := (a.curve E).good_of_smooth_V w
  filter_upwards [eventually_size_wall E hv ((a.curve E).dyadic_le_tors hP) hr,
    eventually_size_wall E hv ((a.curve E).dyadic_le_tors hQ) ht] with D h h' x
  rw [h w x, h' w x]
  exact (theta_unit hp' w hP hQ hne (E.row kbI a color v x)).imp
    (fun hh => by rw [hh,one_pow]) (fun hh => by rw [hh,one_pow])

end Local

private theorem fin_to_bool {p} {w : Abs (some p)} {b : ℝ}
    {A L : HMat ℕ} {m : LitMult E}
    {M : Bool → HMat ℕ} {u : Bool → LitMult E}
    (h : ImgLEAt w b A L m ![M false, M true] ![u false, u true]) :
    ImgLEAt w b A L m M u := by
  filter_upwards [h] with D h f hf
  obtain ⟨g,hg,e⟩ := h f hf
  refine ⟨fun i => if i then g 1 else g 0, ?_, ?_⟩
  · rintro (_|_)
    · exact hg 0
    · exact hg 1
  · rw [Fintype.sum_bool,add_comm]
    rw [Fin.sum_univ_two] at e
    exact e

private theorem axis_eq {R} {x y : E.world R} {i} (hi : color i = a)
    (h : E.row kbI a color (QMat.unitRow i) x = E.row kbI a color (QMat.unitRow i) y) :
    E.axis KB color i x = E.axis KB color i y := by
  subst a
  rwa [row_unitRow] at h

private theorem sends_matched (hc : ∀ i ∈ t, color i = a)
    (hv : v.Cols t) {P g} (hm : E.Matches a t v P g)
    {R} (x : E.world R)
    (hx : ∀ i : t, Sends (QMat.unitRow i.val) (g i) x) :
    Sends v P x := by
  obtain ⟨y,hg,hP⟩ := hm
  let o : pt KB R := ()
  have he (i) (hi : i ∈ t) : E.axis KB color i x = E.axis KB color i (y o) := by
    apply axis_eq (hc i hi)
    rw [← comp_apply, hg i hi, points_apply]
    exact hx ⟨i,hi⟩
  rw [Sends, ← points_apply P o, ← hP, comp_apply, E.row_of_cols kbI a color hv,
    Hom.sum_apply, Hom.sum_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [comp_apply, comp_apply, he i hi]

public theorem wallGeometry [CubeLaw] [RR] [DivLES] [Arithmetic] [LitMult.Pencil] :
    WallGeometry where
  imgLE_matched := by
    intro E A s t a v P g r d ht hc hv hvt hne hP hg hm hr hd hk hA _ hp
    have : Nonempty t := by
      by_contra hn
      apply hne
      refine QMat.ext fun i j => ?_
      exact not_ne_iff.mp fun h => hn ⟨⟨j,hvt h⟩⟩
    have hi (i : t) : (QMat.unitRow i.val).Integral True (fun _ => a) color := by
      rw [← hc i i.property]
      exact QMat.Graded.unitRow _
    have hk' : ∑ i : t, d i ≤ r := (t.sum_attach d).trans_le hk
    refine img_cuts hA.toWidth (.wall hv (hvt.mono ht) hP hr) (fun i =>
      .wall (hi i) (QMat.cols_unitRow (ht i.property)) (hg i i.property)
        (hd i i.property)) ?_ ?_
    · rw [← t.sum_attach] at hp
      exact hp.pd
    filter_upwards [wall_associated E hv hP hr,
      eventually_all.mpr (fun i : t =>
        wall_associated E (hi i) (hg i i.property) (hd i i.property)),
      eventually_thick (fun i : t => hd i i.property) hk'] with D hw hW hk
    constructor
    · refine cuts_axis Subtype.val_injective.injOn fun i _ => ?_
      refine ⟨a,(g i).toProj,k (d i) D,hc i i.property,?_⟩
      simpa only [param_eq,row_unitRow_any] using hW i
    · exact fun _ x => rect hw hW hk (fun _ => sends_matched hc hvt hm) x
  imgLEAt_cover := by
    intro E A s a v P r p w b hp hv hvs _ hP hne hr hA hpd
    have ht (i) : IsOfFinAddOrder (P i) := (a.curve E).dyadic_le_tors (hP i)
    have hL (i) := (Mult.wall hv hvs (ht i) (hr i)).width
    refine fin_to_bool (LitMult.Pencil.cover_at hp b hA.toWidth (hL false) (hL true) hpd.pd
      ?_ ?_ (wall_unit hp w hv (hP false) (hP true) hne (hr false) (hr true)))
    · exact (eventually_wall_small E hv (ht false) (hr false)).mono fun _ h => h w
    · exact (eventually_wall_small E hv (ht true) (hr true)).mono fun _ h => h w

end OAI.NumberTheory.BSD.RADCOM.LitKernel
