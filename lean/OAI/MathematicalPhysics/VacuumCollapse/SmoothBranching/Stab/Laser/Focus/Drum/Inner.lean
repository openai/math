module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Beam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat.Leaf

/-!
# Diffraction: supplying the inner solution

We take the axial profile from the piece's transport and amplitude
trace, apply `Flat.run`, and review its estimates in this geometry.
Here we finish the `Diffraction` interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {I : Type} [Fintype I]
local notation "V₀" => I → ℝ

variable {W : Scale} {B : Hy (Beam I)} {δ d s L m : Hy ℝ}
variable {clock : Hy (X → ℝ)} {w : Hy (X → I → ℝ)} {χ : Hy (X → ℝ)}
variable {x : Hy X} {z : Hy Z}

local notation "R₀" => rr W.K x
local notation "p₀" => pitch W x
open Flat

/-! ### Axial input -/

def address (t : ℝ) := tx t (0 : N)

lemma Studio.addressed (p : Studio W B δ d s clock w)
    {t : Hy ℝ} (k : t ≲ d) : Beam.At W B (address t) := by
  have e : Ev (‖address t‖ ≤ |t|) :=
    .of_forall (bound_x _ (by simp [address]) (by simp [address,radius]))
  exact p.data (by ugrow [e,k])

def glint (B : Beam I) (z : Z) := B.trace true (tau z,z.2.2)

def heart (B : Beam I) (d : ℝ) (w : X → V₀) (χ : X → ℝ) (z : Z) :=
  (basket B d w χ).profile z • glint B z

local notation "Y₀" => Basket.profile (basket B d w χ)
local notation "G₀" => heart B d w χ

lemma oo_congr {f g : Z → E} {z : Z} (e : f =ᶠ[𝓝 z] g) (i : Idx) :
    O i (O i f) z = O i (O i g) z :=
  dz_congr (e.eventuallyEq_nhds.mono fun _ a => dz_congr a)

lemma all_open : Open 1 1 1 := .of_forall (by simp)

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

lemma profile_sm (r : Ev (round z)) : Ev (sm Y₀ z) :=
  (p.trip.goods.and r).mono fun h => h.1.sm h.2

lemma profile_tail : Ev (∀ z, d < |tau z| → Y₀ =ᶠ[𝓝 z] 0) :=
  p.trip.goods.mono fun h _ b =>
    (tau_sm.continuousAt.abs.eventually (lt_mem_nhds b)).mono fun z a => h.tail z (.inr a)

lemma gleam (r : Ev (round z)) :
    ∃ f : Hy (Z → (V₀) × (V₀)), Lens W.sub 1 1 1 z 1 f ∧
      Ev (G₀ =ᶠ[𝓝 z] (fun u => Y₀ u • f u)) := by
  by_cases a : Ev (d < |tau z|)
  · exact ⟨fun _ => 0, JAt.zero,
      (p.profile_tail.and a).mono fun h => (h.1 z h.2).mono fun u e => by simp [heart,e]⟩
  refine ⟨glint B,?_,.of_forall (.of_forall fun _ => rfl)⟩
  have t := (p.addressed (t := tau z) (by ugrow [a])).trace true z.2.2 r
  unfold Lens glint
  apply JAt.comp_centered (g := B.trace true)
  · simpa [address] using t
  · simp only [zoomZ_zero,Prod.mk_sub_mk]
    exact (Lens.tau_shift (by ugrow []) (by ugrow [])).prodMk Lens.n_coord

lemma heart_book : Book W G₀ where
  field := by
    have t : Ev (∀ z, round z → sm G₀ z) := by
      refine ev_forall.mpr fun z => ev_imp.mpr fun r => ?_
      obtain ⟨_,f,e⟩ := p.gleam r
      filter_upwards [p.profile_sm r,f.sm all_open,e] with _ y g e
      exact (y.smul g).congr_of_eventuallyEq e
    exact (p.trip.goods.and t).mono fun h => h.1.field.derive h.2 fun z e => by
      simp [heart,e.self_of_nhds]
  tail := by
    have a : Ev (d ≤ 1) := by ugrow [p.P.area]
    exact (p.profile_tail.and a).mono fun h u _ b =>
      (h.1 (0,u) (by simpa [tau] using lt_of_le_of_lt h.2 b)).mono fun z e => by simp [heart,e]
  crude := by
    obtain ⟨A,c,k⟩ := p.trip.crude
    refine ⟨A,c,fun u r => ?_⟩
    obtain ⟨g,f,e⟩ := p.gleam (z := (0,u)) r
    have m : Grain W (0,u) 1 g := f.shrink all_open
      (by ugrow [axes W]) (by ugrow [axes W]) (by ugrow [axes W])
    have y := k (0,u) r (by unfold Belt; simpa using p.P.area.1.mono le_of_lt)
    exact Lens.localize ((y.smul m).mono (by ugrow [])) e

lemma heart_input : Input W s L G₀ where
  gain := p.P.gain
  width := ⟨p.P.extent.1,by ugrow [p.P.extent,axes W],p.P.extent.2.2⟩
  toBook := p.heart_book
  value := by
    majorize [p.trip.origin,slice_round] with u C k r
    obtain ⟨g,f,e⟩ := p.gleam (z := (0,u)) r
    vgrow [e.mono (fun e => e.eq_of_nhds),f.value,k.zero]
  speed := by
    majorize [p.trip.origin,slice_round] with u C k r
    obtain ⟨g,f,e⟩ := p.gleam (z := (0,u)) r
    have a := (e.and ((p.profile_sm (z := (0,u)) r).and (f.sm all_open))).mono fun h =>
      (dz_congr (v := vt) h.1).trans (dz_smul h.2.1 h.2.2)
    vgrow [a,f.value,(f.dt all_open).value,k.zero,k.time,p.P.gain,p.P.extent]
  first i := by
    majorize [p.trip.origin,slice_round] with u C k r
    obtain ⟨g,f,e⟩ := p.gleam (z := (0,u)) r
    have a := (e.and ((p.profile_sm (z := (0,u)) r).and (f.sm all_open))).mono fun h =>
      (dz_congr (v := vo i) h.1).trans (dz_smul h.2.1 h.2.2)
    vgrow [a,f.value,(f.angular all_open r (by ugrow []) i).value,k.zero,k.rot i,p.P.gain]
  second i := by
    majorize [p.trip.origin,slice_round] with u C k r
    obtain ⟨g,f,e⟩ := p.gleam (z := (0,u)) r
    have a := (e.and ((p.profile_sm (z := (0,u)) r).and (f.sm all_open))).mono fun h =>
      (oo_congr h.1 i).trans (oo_smul h.2.1 h.2.2 i)
    have v := f.angular all_open r (by ugrow []) i
    vgrow [a,f.value,v.value,(v.angular all_open r (by ugrow []) i).value,
      k.zero,k.rot i,k.twice i i,p.P.gain]

end Piece

/-! ### Comparison of the leading terms -/

lemma dock_pitch (P : Spacing W d s L m) (u : Dock m x) :
    (R₀ ≲[W.sub] W.a^2/s) ∧ W.a^2*s ≲[W.sub] p₀ := by
  unfold pitch
  unfold Dock at u
  constructor <;> ugrow [P.seam,P.gain,axes W,u,rr_size W x]

structure Match (W : Scale) (B : Hy (Beam I)) (s : Hy ℝ) (x : Hy X) (M : Hy ℝ)
    (v w : Hy (Jet2 (V₀))) : Prop where
  gap : ‖v-w‖ ≲[W.sub] W.a^2*s^3*M
  test : ‖(B.H x).resid w‖ ≲[W.sub] pitch W x *s*M

variable {M : Hy ℝ}

lemma Match.plus {u v f g : Hy (Jet2 (V₀))} (a : Match W B s x M u v) (b : Match W B s x M f g) :
    Match W B s x M (u+f) (v+g) where
  gap := by
    simp only [add_sub_add_comm]
    vgrow [a.gap,b.gap]
  test := by
    simp only [LC.resid_add]
    vgrow [a.test,b.test]

def rival (K : ℝ) (g : Z → E × E) (i : Bool) (x : X) :=
  sign i • ideal K i x (entry g i x)

local notation "V" => pair W.K G₀
local notation "U" => sketch B W.K d w χ

lemma ideal_minus (K : ℝ) (i : Bool) (x : X) (A B : E × E) :
    ideal K i x A - ideal K i x B = ideal K i x (A-B) := by
  have t (θ) : wavelet (A-B) θ = wavelet A θ - wavelet B θ := by
    simp only [wavelet,Prod.fst_sub,Prod.snd_sub,smul_sub]; abel
  ext <;> simp [ideal,modGrad,topHess,t,smul_sub] <;> abel

lemma face (o : Viewpoint W B x) (P : Spacing W d s L m) (u : Dock m x)
    (i : Bool) {v y : Hy ℝ} {e : Hy ((V₀) × (V₀))}
    (a : y ≲[W.sub] L*s^8*M) (b : y-v ≲[W.sub] W.a^2*s^3*M)
    (k : Ev (sign i • e = v • B.trace i (cone i x,dir (sp x)))) :
    Match W B s x M (sign i • ideal W.K i x e) (y • glance B W.K i x) := by
  obtain ⟨sm,n⟩ := dock_pitch P u
  constructor
  · let T : Hy ((V₀) × (V₀)) := B.trace i (cone i x,dir (sp x))
    have c : ‖B.amp i x - T‖ ≲[W.sub] R₀ + W.a^2 := o.axis o.exterior i
    have low : ‖T‖ ≲[W.sub] 1 := by
      vgrow! [c,o.little,(o.amp o.exterior i).value,axes W]
    let D : Hy ((V₀) × (V₀)) := -((y-v) • T + y • (B.amp i x - T))
    have delta : ‖D‖ ≲[W.sub] W.a^2*s^3*M := by
      unfold D
      vgrow [c,low,a,b,P.gain,P.extent,sm,pitches W x]
    have e' : Ev (sign i • ideal W.K i x e - y • glance B W.K i x = ideal W.K i x D) := by
      filter_upwards [k] with _ k
      rw [glance,ideal_carrier,ideal_carrier,← carrier_smul,← carrier_smul,k,
        ← ideal_carrier,← ideal_carrier,ideal_minus]
      congr 1
      simp only [D,T,sub_smul,smul_sub]
      abel
    have d : ‖ideal W.K i x D‖ ≲ ‖D‖ := by
      simp only [ideal_carrier]
      exact carrier_cost (cone_grad_cost o.pos i) _ _
    vgrow [e',d,delta]
  · have c : ‖(B.H x).resid (glance B W.K i x)‖ ≲[W.sub] W.a^2 + p₀ := o.ideal o.exterior i
    simp only [LC.resid_smul]
    vgrow [a,c,n,P.gain,P.extent,pitches W x]

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

lemma signed {i : Bool} (a : Page δ x) (hx : Ev (0 < radius x)) :
    Ev (sign i • entry G₀ i x = entry Y₀ i x • B.trace i (cone i x,dir (sp x))) := by
  have b : cone i x ≲ d := by
    unfold cone
    unfold Page at a
    ugrow [a,hx,p.area,p.patch.small,Ev.of_forall (coord_range x)]
  filter_upwards [(p.addressed b).matching,hx] with _ k h
  have r : circle (sign i • dir (sp x)) := eye_round h i
  simp only [address,tx_zero] at k
  simp only [entry,heart,glint,tau,add_zero,smul_comm (sign i)]
  congr 1
  cases i
  · rw [k _ r]; simp [sign]
  · simp [sign]

lemma against (i : Bool) :
    Disk W fun z M => Page δ (ray z) → Dock m (ray z) → Exterior W (ray z) →
      Match W B s (ray z) M (rival W.K G₀ i (ray z)) (scan B W.K d w χ i (ray z)) := by
  refine disk_side (σ := i) (P := fun x M => Page δ x → Dock m x → Exterior W x →
    Match W B s x M (rival W.K G₀ i x) (scan B W.K d w χ i x)) ?_
  drum [p.trip.disk,disk_round] with z M k r side a u ext
  have o : Viewpoint W B (ray z) := ⟨p.booth a,ext⟩
  have y : Ev (earing B d w χ i (ray z) = Y₀ z) :=
    side.mono fun h => congrArg Y₀ h.eye
  refine face o p.P u i ?_ ?_ (p.signed a o.pos)
  · ugrow [y,(k.1 (p.page a r).belt).zero]
  · have e : Ev (earing B d w χ i (ray z) - entry Y₀ i (ray z) =
          Y₀ z - returnWave Y₀ z) := by
      filter_upwards [y,side] with _ y side
      rw [y,entry_ray side]; rfl
    have n : Belt (4*m) z.1 := by
      filter_upwards [r,u] with _ r u
      rw [radius_ray r] at u; linarith [abs_nonneg z.1]
    ugrow [e,k.2 n]

lemma compared :
    Disk W fun z M => Page δ (ray z) → Dock m (ray z) → Exterior W (ray z) →
      Match W B s (ray z) M (V (ray z)) (U (ray z)) := by
  drum [p.against true,p.against false] with z M f g a u e
  simp only [pair,Fintype.sum_bool]
  have t := (f a u e).plus (g a u e)
  exact t

end Piece

/-! ### Converting the diffraction error to an angular divergence -/

def brim (K : ℝ) := 2 * (Real.log K)^2 / K

def veil (K : ℝ) := shell (brim K)

def pagePanel (B : Beam I) (K : ℝ) (q : Plate I) : Panel I :=
  ⟨q.wave,q.base,fun i x => veil K x • (B.H x).resid (q.ink i x)⟩

lemma lip_veil (W : Scale) :
    Ev (0 < brim W.K) ∧ brim W.K ≐[W.sub] W.K⁻¹ := by
  unfold brim
  constructor <;> ugrow [axes W,log_size W]

lemma veil_off (h : ¬ Exterior W x) :
    Ev (veil W.K =ᶠ[𝓝 x] 0) ∧ 1 ≲[W.sub] p₀ := by
  have n : Ev (W.K*radius x ≤ (Real.log W.K)^2) := by unfold Exterior at h; ugrow [h]
  have b : Ev (radius x < brim W.K) := by
    filter_upwards [n,W.K_pos,(lip_veil W).1] with _ n k p
    unfold brim at *
    rw [lt_div_iff₀ k] at *
    linarith
  refine ⟨(b.and (lip_veil W).1).mono (fun s =>
    (continuous_radius.continuousAt.eventually (gt_mem_nhds s.1)).mono fun _ u =>
      shell_zero s.2 u.le),?_⟩
  unfold pitch
  ugrow [b,lip_veil W,rr_size W x,axes W]

lemma veil_est (W : Scale) (x : Hy X) :
    (veil W.K x ≲[W.sub] 1) ∧ 1 - veil W.K x ≲[W.sub] pitch W x := by
  have k : Ev (0 ≤ veil W.K x ∧ veil W.K x ≤ 1) :=
    .of_forall ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨by ugrow [k], ?_⟩
  by_cases n : Ev (2*brim W.K ≤ radius x)
  · have e : Ev (1 - veil W.K x = 0) :=
      (n.and (lip_veil W).1).mono fun h => by rw [veil,shell_one h.2 h.1,sub_self]
    ugrow [e]
  · unfold pitch
    ugrow [k,n,lip_veil W,rr_size W x,axes W]

section
variable (B : Beam I) (K : ℝ) (q : Plate I) (x : X)

lemma page_off (h : veil K =ᶠ[𝓝 x] 0) :
    ∀ i, (pagePanel B K q).ink i =ᶠ[𝓝 x] 0 :=
  fun _ => h.mono fun _ e => by simp [pagePanel,e]

lemma mark_off (h : veil K =ᶠ[𝓝 x] 0) :
    (pagePanel B K q).mark x = 0 :=
  Finset.sum_eq_zero fun i _ =>
    (rot_congr _ _ (page_off B K q x h i)).trans (rot_nil ..)

lemma page_sm (b : ContDiffAt ℝ ∞ B.H x) (i : Idx)
    (c : ContDiffAt ℝ ∞ (q.ink i) x) :
    ContDiffAt ℝ ∞ ((pagePanel B K q).ink i) x :=
  (shell_info _).1.contDiffAt.smul (((LC.residL I ℝ).contDiff.contDiffAt.comp x b).clm_apply c)

def streak (i : Idx) := (Flat.spin i B.H x).resid (q.ink i x)

lemma ink_rot (b : ContDiffAt ℝ ∞ B.H x) (i : Idx)
    (c : ContDiffAt ℝ ∞ (q.ink i) x) :
    Flat.spin i ((pagePanel B K q).ink i) x =
    veil K x • (streak B q x i + (B.H x).resid (Flat.spin i (q.ink i) x)) := by
  have bh := b.differentiableAt (by decide)
  have ch := c.differentiableAt (by decide)
  let l := LC.residL I ℝ
  have d : DifferentiableAt ℝ (fun z => (l (B.H z)) (q.ink i z)) x :=
    (l.differentiableAt.comp x bh).clm_apply ch
  change rot _ _ (fun z => shell (brim K) z • (l (B.H z)) (q.ink i z)) x = _
  rw [rot_smul _ _ ((shell_info _).1.contDiffAt.differentiableAt (by decide)) d,
    (shell_info _).2.2,Pi.zero_apply,zero_smul,rot_bilinear _ _ l bh ch]
  rw [zero_add]
  rfl

lemma mark_eq (b : ContDiffAt ℝ ∞ B.H x)
    (c : ∀ i, ContDiffAt ℝ ∞ (q.ink i) x) :
    (pagePanel B K q).mark x =
      veil K x • ((∑ i, streak B q x i) + (B.H x).resid (scratch q.ink x)) := by
  change ∑ i, Flat.spin i ((pagePanel B K q).ink i) x = veil K x • (_ + (LC.residL I ℝ (B.H x)) _)
  rw [scratch,map_sum,← Finset.sum_add_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => ink_rot B K q x b i (c i)

end

lemma resid_cost (l : Hy (LC I ℝ)) (u : Hy (Jet2 (V₀))) :
    ‖l.resid u‖ ≲ ‖l‖ * ‖u‖ := by fvgrow []

lemma opening (e : Exterior W x) : Opened W x := by
  filter_upwards [rim e,W.K_pos] with _ n k
  rw [mul_comm,← mul_inv_le_iff₀ k]
  exact n.2.1.le

structure Spot (W : Scale) (B : Hy (Beam I)) (d s L m : Hy ℝ)
    (w : Hy (X → V₀)) (χ : Hy (X → ℝ)) (q : Hy (Plate I))
    (x : Hy X) (M : Hy ℝ) : Prop where
  P : Spacing W d s L m
  o : Booth W B x
  pos : Ev (0 < radius x)
  dock : Dock m x
  duel : Exterior W x → Match W B s x M
    (pair W.K (heart B d w χ) x) (sketch B W.K d w χ x)
  plate : Spread W s L (heart B d w χ) q x M
  ink : Ev (∀ i, ContDiffAt ℝ ∞ (q.ink i) x)

variable {q : Hy (Plate I)}
local notation "A₀" => pagePanel B W.K q

namespace Spot

variable (t : Spot W B d s L m w χ q x M)
include t

lemma jet :
    ‖paint W.K q.wave x‖ ≲[W.sub] s*M := by
  ugrow [t.P.gain,t.P.extent,t.plate.jet]

lemma wash_low :
    ‖wash B W.K q.wave x‖ ≲[W.sub] s*M := by
  unfold Drum.wash
  ugrow [t.jet,t.o.test (paint W.K q.wave x)]

lemma wave :
    W.a^2 * R₀^2 * ‖wc B.Q q.wave x‖ ≲[W.sub] s*M := by
  obtain ⟨a,_⟩ := dock_pitch t.P t.dock
  have c := t.plate.wave a (B.G x) 1 (by simp only [one_smul]; exact t.o.metric.value)
    (fun i => by
      have e := (t.o.optical.and t.pos).mono fun h => h.1 h.2 i
      ugrow [e])
  unfold Beam.G at c
  have b := cost_lower (B.Q x) (j1 q.wave x)
  unfold wc LC.resid j2 j1
  dsimp only
  unfold j1 at b
  vgrow [a,b,c,paint_raw W x q.wave,t.o.low.value,t.plate.jet,
    t.P.gain,t.P.extent,rr_size W x,axes W]

local notation "n₀" => scratch q.ink x

omit t [NormedSpace ℝ E] in
lemma triangle {u v : Hy E}
    (a : ‖u - v‖ ≲[W.sub] M) (b : ‖v‖ ≲[W.sub] M) :
    ‖u‖ ≲[W.sub] M := by vgrow! [a,b]

omit t [NormedSpace ℝ E] in
lemma regroup {u v h r : Hy E}
    (a : ‖u - v - r‖ ≲[W.sub] M) (b : ‖v - h‖ ≲[W.sub] M) :
    ‖u - (h + r)‖ ≲[W.sub] M := by
  have e : Ev (u - (h + r) = u - v - r + (v - h)) := .of_forall (by intro; abel)
  vgrow [a,b,e]

lemma rest (e : Exterior W x) :
    ‖paint W.K q.wave x - (U x + p₀ • n₀)‖ ≲[W.sub] W.a^2*s^3*M := by
  exact regroup ((t.plate.error (opening e)).trans (by ugrow [t.P.gain,axes W])) (t.duel e).gap

lemma sketch_gap (h : Sea m x) :
    ‖paint W.K q.wave x - U x‖ ≲[W.sub] W.a^2*s*M := by
  have e := spaced_rim t.P (x := x) (by unfold Sea at h; ugrow [h,t.P.seam])
  have k := t.rest e
  simp only [← sub_sub] at k
  refine triangle (k.trans (by ugrow [t.P.gain])) ?_
  vgrow [t.plate.scratch (opening e),t.P.pitch_low h,t.P.extent,t.P.gain,pitches W x]

lemma wash_rest (e : Exterior W x) :
    ‖wash B W.K q.wave x - p₀ • (B.H x).resid n₀‖ ≲[W.sub] p₀*s*M := by
  have lip := t.o.wash_lip (f := q.wave) (U x + p₀ • n₀)
  simp only [LC.resid_add,LC.resid_smul,sub_add_eq_sub_sub_swap] at lip
  have k := t.rest e
  simp only [sub_add_eq_sub_sub_swap] at k
  exact triangle (lip.trans (k.trans (by ugrow [dock_pitch t.P t.dock,t.P.gain]))) (t.duel e).test

lemma far (h : Far W s x) :
    ‖wash B W.K q.wave x‖ ≲[W.sub] W.a^2*s*M := by
  unfold Far Beam.seam at h
  have e := spaced_rim t.P (x := x) (by ugrow [h,t.P.seam,t.P.gain])
  have u : p₀ ≲[W.sub] W.a^2*s := by
    unfold pitch
    ugrow [h,t.P.gain,rr_size W x,axes W]
  vgrow! [t.wash_rest e,t.o.test n₀,t.plate.scratch (opening e),u,t.P.gain,t.P.extent]

lemma ink_cost (i : Idx) : ‖(A₀).ink i x‖ ≲[W.sub] s*M := by
  by_cases e : Exterior W x
  · simp only [pagePanel]
    vgrow [t.o.test (q.ink i x),t.plate.ink (opening e) i,t.P.gain,t.P.extent,veil_est W x]
  · have z : Ev ((A₀).ink i x = 0) :=
      (veil_off e).1.mono (fun h => (page_off B W.K q x h i).eq_of_nhds)
    vgrow [z]

lemma streaks (e : Exterior W x) :
    ‖∑ i, streak B q x i‖ ≲[W.sub] s*M := by
  have h : Ev (‖∑ i, streak B q x i‖ ≤ ∑ i, ‖streak B q x i‖) := .of_forall (norm_sum_le ..)
  suffices (∑ i, ‖streak B q x i‖) ≲[W.sub] s*M by ugrow [h,this]
  pick_terms with i a
  have c : ‖Flat.spin i B.H x‖ ≲[W.sub] 1/s := by
    unfold Flat.spin
    ugrow [t.o.ang (nxt i) (prv i),t.P.gain,dock_pitch t.P t.dock,axes W]
  have k := resid_cost (Flat.spin i B.H x) (q.ink i x)
  change ‖streak B q x i‖ ≲ _ at k
  ugrow [k,c,t.P.gain,t.P.extent,t.plate.ink (opening e) i,h,a]

lemma noise :
    ‖(A₀).noise B W.K x‖ ≲[W.sub] s*M := by
  have a : Ev (p₀ • (A₀).noise B W.K x = wash B W.K q.wave x - p₀ • (A₀).mark x) := by
    unfold pitch
    filter_upwards [W.K_pos,(pitches W x).1] with _ k r
    rw [Panel.noise,smul_sub,inv_smul_smul₀ (mul_pos k r.1).ne']; rfl
  by_cases e : Exterior W x
  · have b : Ev (p₀ • (A₀).noise B W.K x =
        (1 - veil W.K x) • wash B W.K q.wave x +
        veil W.K x • (wash B W.K q.wave x - p₀ • (B.H x).resid n₀) -
        p₀ • veil W.K x • (∑ i, streak B q x i)) := by
      filter_upwards [a,t.o.hnorm.1,t.ink] with _ a b c
      rw [a,mark_eq _ _ _ _ b c,smul_sub,smul_comm (veil W.K x) (pitch W x),
        smul_add,smul_add,sub_smul,one_smul]
      abel
    vgrow [b,t.wash_rest e,t.wash_low,veil_est W x,t.streaks e,pitches W x]
  · obtain ⟨k,n⟩ := veil_off e
    vgrow [a,k.mono (mark_off B W.K q x),t.wash_low,n]

lemma clean : Clean W B s x M A₀ 0 :=
  ⟨t.jet, by simpa [pagePanel] using t.wave,t.far,fun _ => t.ink_cost,fun _ => t.noise⟩

end Spot

/-! ### Assembly -/

lemma axis_dist {x : X} {m t : ℝ} (n : N) (h : radius x ≤ 2*m) (a : |t-x 0| < 4*m) :
    ‖ray (0,t,n) - x‖ ≤ 8*m := by
  have e : radius (ray (0,t,n)-x) = radius x := by
    unfold radius
    rw [show sp (ray (0,t,n)-x) = -sp x by ext; simp [sp,ray],rad_neg]
  refine bound_x _ (by simp [ray]; linarith [abs_nonneg (t-x 0)]) (by
    rw [e]; linarith [abs_nonneg (t-x 0)])

namespace Piece

variable (p : Piece W B δ d s L m clock w χ)
variable (k : Result W s L (heart B d w χ) q)
include p k

lemma plate_past (a : Page δ x) (u : Dock m x) :
    Ev (clock x ≤ 0 → q.wave x = 0) := by
  filter_upwards [p.early,a,u,p.P.seam.1,k.support,k.tone] with _ h a u pos sp tone b
  have z : q.base x = 0 := by
    apply sp x (4*m) (by linarith)
    intro t w n r
    simp [heart,h x a b (0,t,n) r rfl (axis_dist n u w)]
  rw [tone,z,wavelet_zero]

lemma fresh_ink (a : Page δ x) (i : Idx) : CD x ((A₀).ink i) := by
  by_cases e : Exterior W x
  · filter_upwards [(p.booth a).hnorm.1,k.ink,rim e] with _ b c r
    exact page_sm _ _ _ _ b _ (c i x r.1)
  · exact (veil_off e).1.mono fun h =>
      contDiffAt_const.congr_of_eventuallyEq (page_off B W.K q x h i)

lemma inserted : Insert W B δ d s m clock w χ A₀ where
  fresh := by
    obtain ⟨A,c,t⟩ := k.crude
    exact ⟨A,c,fun x a u => ⟨k.smooth.mono fun h => h.2.contDiffAt,p.plate_past k a u,
      k.tone.mono fun h => h x,t x,p.fresh_ink k a⟩⟩
  clean := by
    drum [p.compared,disk_pull k.bounds,disk_round,disk_ne] with z M f b r n a u
    have pos : Ev (0 < radius (ray z)) :=
      (r.and n).mono fun h => by rw [radius_ray h.1]; exact abs_pos.mpr h.2
    have band : Band (ray z) := by unfold Band; unfold Page at a; ugrow [a,p.patch.small]
    obtain ⟨C,c,g⟩ := b
    have back (e : Exterior W (ray z)) : C ≐ M := by ugrow [n,c,rim_ray r e]
    have t : Spot W B d s L m w χ q (ray z) C := by
      refine ⟨p.P,p.booth a,pos,u,fun e => ?_,g band,
        (k.ink.and pos).mono fun h i => h.1 i _ h.2⟩
      exact ⟨by ugrow [(f a u e).gap,back e],by ugrow [(f a u e).test,back e]⟩
    refine ⟨t.clean.mono (by unfold ringside; ugrow [n,c]), fun v => ?_⟩
    change ‖paint W.K q.wave _ - _‖ ≲[_] _
    ugrow [t.sketch_gap v,back (p.view a v).exterior]

end Piece

public theorem diffraction : Diffraction where
  through patch input := by
    apply finish patch input
    intro d L m χ p
    obtain ⟨q,k⟩ := Flat.run p.heart_input
    exact ⟨_,p.inserted k⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Focus.Drum.diffraction

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum
