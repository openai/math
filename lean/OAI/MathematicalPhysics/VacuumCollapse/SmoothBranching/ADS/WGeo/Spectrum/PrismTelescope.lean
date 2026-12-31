module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum.PrismColor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Comparing chords and telescoping

Following the displacement analysis of `Color`, we prove the
cut conclusions of the prism loop. Provides `LoopTheory`.

* Comparing two prisms: a precise
arrival-time match at a family of vertices implies a precise transfer
of the short flow, across an equatorial hit. Use high-jet interpolation
to differentiate the comparison in the endpoints. On the wall we can
test only tangentially: the remaining wall-normal covector matches
across the hit via the null equation and transversality.
Do this on both halves of a cycle; thus full displacements compare,
giving prism velocity rigidity.
* To see the radial action itself (for one prism), no need to vary
the endpoints in the observed cut data: we relate central cuts in
pairs via chords from slightly displaced vertices. The weighted
gaps telescope on the chord endpoints up to cubic error, leaving
just an endpoint tautological term. The weight is the wall energy
at the point of reflection.

A `Stamp` is a single pole-to-wall chord with timing and wall energy;
here the pole can be approximate, and can belong to either hemisphere.
`HalfWay` consists of two stamps, coming from opposite time and
space sides, joining up at the same wall phase point. For both
comparisons above we work first at this scale. Finally construct
these chords and run the comparisons over the cycle.

All chords here use the positive Hamiltonian. In particular it is
the same even for chords going backward in time.

Powers of M: coarse .48 (roughly linear perturbation); fine cut-data
1.35; desired derivative precision 1.25. At vertex/target probe scale
.1, using order 9, .48+9*.1 > 1.35 as needed. The single-prism comparison
has precision 1.44 (= three times .48) on half-cycles and 1.43 on
the final identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Ray

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

/-! ## Interpolation -/

variable [Request] [Design] [Scene]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y v : Hy E} {e d r : ℝ} {n : ℕ}

lemma size_between {t u a : Hy ℝ} (ht : Size 0 t) (hu : Size 0 u)
    (ha : Ev (a ∈ uIcc t u)) : Size 0 a :=
  (size_interior (hu.sub ht) ha).finish ht

omit [NormedSpace ℝ E] in
lemma Size.refl (x : Hy E) : Size e (x - x) := by
  simpa only [sub_self] using Size.zero (E := E) (e := e)

def Samples (f : Hy (ℝ → ℝ)) (r : ℝ) : Prop :=
  ∀ C : ℝ, ∃ t : Hy ℝ, Size 0 t ∧ Ev (C ≤ t) ∧ Size r (f t)

lemma Samples.deriv {f f' : Hy (ℝ → ℝ)} (h : Samples f r)
    (hd : ∀ a : Hy ℝ, Size 0 a → Ev (HasDerivAt f (f' a) a)) :
    Samples f' r := by
  intro C
  obtain ⟨t,ht,ht₁,ht₂⟩ := h C
  obtain ⟨D,_,hD⟩ := ht.bounded
  obtain ⟨u,hu,hu₁,hu₂⟩ := h (D+1)
  have hder : Ev (∀ a ∈ uIcc t u, HasDerivAt f (f' a) a) :=
    ev_forall.mpr fun a => ev_imp.mpr fun ha => hd a (size_between ht hu ha)
  have hall : Ev (∃ a ∈ uIcc t u, C ≤ a ∧ ‖f' a‖ ≤ ‖f u - f t‖) := by
    filter_upwards [ht₁,hD,hu₁,hder] with i ht hb hu hd
    have htu : 1 ≤ u - t := le_sub_iff_add_le'.mpr
      ((add_le_add_left ((le_abs_self t).trans hb) _).trans hu)
    have hlt : t < u := sub_pos.mp (zero_lt_one.trans_le htu)
    rw [uIcc_of_le hlt.le] at hd ⊢
    obtain ⟨a,ha,e⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    refine ⟨a,Ioo_subset_Icc_self ha,ht.trans ha.1.le,?_⟩
    rw [e,norm_div]
    exact div_le_self (norm_nonneg _) (htu.trans (le_abs_self _))
  obtain ⟨a,ha⟩ := ev_exists.mp hall
  exact ⟨a,size_between ht hu ha.left,ha.right.left,(hu₂.sub ht₂).smaller ha.right.right⟩

lemma Samples.fill {f f' : Hy (ℝ → ℝ)} (h : Samples f r)
    (hd : ∀ a : Hy ℝ, Size 0 a → Ev (HasDerivAt f (f' a) a))
    (hf' : ∀ a : Hy ℝ, Size 0 a → Size r (f' a)) (a : Hy ℝ) (ha : Size 0 a) :
    Size r (f a) := by
  obtain ⟨t,ht,_,hv⟩ := h 0
  have hg := size_deriv (f := f) (ha.sub ht) (fun b hb =>
    let h := size_between ht ha hb
    ⟨_,hf' b h,hd b h⟩)
  exact (hg.mono (add_zero _).ge).finish hv

variable [FiniteDimensional ℝ E] {f : Hy (E → ℝ)}

lemma Jet.d_step (h : Jet (n+1) e f x) (hv : Size d v) :
    Jet n (e+d) (fun y => fderiv ℝ f y v) x := by
  apply Jet.unshrink
  refine ((h.deriv.shrink.pair (.const hv.shrink)).post_all
    (contDiff_fst.clm_apply contDiff_snd)).congr (.of_forall ?_)
  intro i
  funext y
  rw [Function.comp_apply,Pi.smul_apply,Pi.smul_apply,_root_.smul_apply,map_smul,
    smul_smul,← μ_add,← neg_add]

omit [FiniteDimensional ℝ E] in
lemma line_deriv (h : ∀ a : Hy ℝ, Size 0 a → Jet (n+1) e f (x + a • v))
    (a : Hy ℝ) (ha : Size 0 a) :
    Ev (HasDerivAt (fun t => f (x+t • v)) (fderiv ℝ f (x+a • v) v) a) := by
  filter_upwards [(h a ha).cd] with i hi
  apply (hi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
  simpa only [one_smul] using ((hasDerivAt_id' a).smul_const v).const_add x

lemma line_fill (hv : Size d v) (h : ∀ a : Hy ℝ, Size 0 a → Jet n e f (x + a • v))
    (hs : Samples (fun a => f (x + a • v)) r) (hr : r ≤ e+n*d) :
    ∀ a : Hy ℝ, Size 0 a → Size r (f (x + a • v)) := by
  induction n generalizing f e with
  | zero =>
    intro a ha
    exact (h a ha).size.mono (by simpa using hr)
  | succ n ih =>
    apply hs.fill (f' := fun a => fderiv ℝ f (x+a • v) v) (line_deriv h)
    exact ih (fun a ha => (h a ha).d_step hv) (hs.deriv (line_deriv h))
      (hr.trans_eq (by push_cast; ring))

lemma interpolate (n : ℕ) (d e r : ℝ) (hr : r ≤ e + (n+1)*d)
    (h : ∀ z : Hy E, Size d (z-x) → Jet (n+1) e f z ∧ Size r (f z)) (hv : Size 0 v) :
    Size (r-d) (fderiv ℝ f x v) := by
  let w : Hy E := μ d • v
  have hw : Size d w := (Size.power d).smul_right hv
  have step (a : Hy ℝ) (ha : Size 0 a) : Size d (x + a • w - x) := by
    simpa only [add_sub_cancel_left] using ha.smul₀ hw
  have hs : Samples (fun a => f (x + a • w)) r := fun C =>
    ⟨C,.const _,.of_forall fun {_} => le_rfl,(h _ (step C (.const C))).2⟩
  have hj := fun a ha => (h _ (step a ha)).1
  have hd := line_fill hw (fun a ha => (hj a ha).d_step hw)
    (hs.deriv (line_deriv hj)) (hr.trans_eq (by ring)) 0 (.zero)
  refine (((Size.power (-d)).smul hd).mono (by rw [sub_eq_add_neg,add_comm])).congr
    (.of_forall ?_)
  intro i
  rw [zero_smul,add_zero,map_smul,smul_smul,μ_neg_mul,one_smul]

end

/-! ## Pole to wall -/

lemma sph_ne {n : ℕ} (q : sph n) : q.1 ≠ 0 :=
  rad_pos_iff.mp ((rad_eq_one.mpr q.2).symm ▸ zero_lt_one)

def pole : Sense → S3
  | .pos => 1
  | .neg => S3.mirror 1

lemma z_pole (σ) : S3.z (pole σ) = σ.val := by
  cases σ <;> simp only [pole,S3.z_one,S3.z_mirror,Sense.val]

lemma xyz_pole (σ) : S3.xyz (pole σ) = 0 := by
  cases σ <;> simp only [pole,S3.xyz_one,S3.xyz_mirror]

lemma mirror_pole (σ) : S3.mirror (pole σ) = pole (-σ) :=
  S3.ext_xyz_z (by rw [S3.xyz_mirror,xyz_pole,xyz_pole])
    (by rw [S3.z_mirror,z_pole,z_pole,Sense.val_neg])

lemma dot_pole (w : V 4) (σ) : w ⬝ᵥ (pole σ).1 = reQ w * σ.val := by
  rw [dot_Q]
  change _ + _ * S3.z _ = _
  rw [show imQ (pole σ).1 = 0 from xyz_pole σ,dotProduct_zero,zero_add,z_pole]

lemma unit_wall {w : V 4} (hw : w ≠ 0) (hz : reQ w = 0) : S3.z (unit w) = 0 := by
  rw [S3.z,unit_val hw]
  change _ * reQ w = 0
  rw [hz,mul_zero]

lemma mirror_wall {y : S3} (hy : S3.z y = 0) : S3.mirror y = y :=
  S3.ext_xyz_z (S3.xyz_mirror _) (by rw [S3.z_mirror,hy,neg_zero])

lemma sq_xyz {y : S3} (hy : S3.z y = 0) : S3.xyz y ⬝ᵥ S3.xyz y = 1 := by
  have h := y.2
  rw [dot_Q, show reQ y.1 = 0 from hy,mul_zero,add_zero] at h
  exact h

open Classical in
def label (y : S3) : S2 := if h : S3.z y = 0 then ⟨_,sq_xyz h⟩ else Classical.ofNonempty

lemma label_val {y : S3} (hy : S3.z y = 0) : (label y).1 = S3.xyz y := by
  simp only [label,dite_eq_left hy]

lemma label_polar {y : S3} (hy : S3.z y = 0) :
    S3.polar (π/2) (label y) = y :=
  S3.ext_xyz_z (by rw [S3.xyz_polar,Real.sin_pi_div_two,one_smul,label_val hy])
    (by rw [S3.z_polar,Real.cos_pi_div_two,hy])

def reL : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 3

def sheet : V 4 →L[ℝ] V 4 := pureQL.comp imQL

lemma re_sheet (w : V 4) : reQ (sheet w) = 0 := reQ_packQ _ _

lemma sheet_eq {w : V 4} (hw : reQ w = 0) : sheet w = w := by
  change packQ (imQ w) 0 = _
  rw [← hw]
  exact packQ_imQ_reQ _

lemma frame_z (q : V 4) (u : V 3) : reQ (frame q u) = -(u ⬝ᵥ imQ q) := by
  simp [frame,mulQ]

section
variable [Request] [Design] [Scene] {n : ℕ} {x y : Hy (V n)} {e r : ℝ}

lemma sph_size (q : Hy (sph n)) : Size 0 q.1 :=
  let ⟨_,hv⟩ := sphere_lim q
  Size.of_lim hv

lemma Size.radial (h : Size e x) : Size e (rad x) :=
  (h.norm.times √n).lower (.of_forall fun {_} => ⟨rad_nonneg _,rad_le _⟩)

lemma Size.dot (h : Size e x) (g : Size r y) : Size (e+r) (x ⬝ᵥ y) :=
  (h.radial.mul g.radial).above (.of_forall fun {_} => abs_dotProduct_le ..)

lemma Size.dot₀ (h : Size 0 x) (g : Size e y) : Size e (x ⬝ᵥ y) :=
  (h.dot g).mono (zero_add _).ge

lemma Size.test (h : ∀ z : Hy (V n), Size 0 z → Size e (x ⬝ᵥ z)) : Size e x := by
  have hs : Size 0 (dir x) := by
    refine of_bound 1 (.of_forall ?_)
    intro i
    by_cases hx : x = 0
    · rw [hx,dir_zero,norm_zero]; exact zero_le_one
    exact (norm_le_rad _).trans (rad_dir hx).le
  refine (h _ hs).above (.of_forall ?_)
  intro i
  by_cases hx : x = 0
  · rw [hx,zero_dotProduct,norm_zero]
  have hv : x ⬝ᵥ dir x = rad x := by
    calc
      _ = (rad x • dir x) ⬝ᵥ _ := by rw [rad_smul_dir]
      _ = _ := by rw [smul_dotProduct,rad_eq_one.mp (rad_dir hx),smul_eq_mul,mul_one]
  rw [hv]
  exact norm_le_rad _

lemma frame_size (q : Hy S3) {u : Hy (V 3)} (h : Size 0 u) : Size 0 (frame q.1 u) :=
  ((h.map pureQL).map mulQL).clm₀ (sph_size q)

end

abbrev Wall (y : Hy S3) : Prop := Ev (S3.z y = 0)

section
variable [Request] [Design] [Scene]

def AtPole (σ : Sense) (q : Hy S3) : Prop := Size 0.06 (q.1 - (pole σ).1)

lemma atPole (σ : Sense) : AtPole σ (pole σ) := .refl _

variable {σ : Sense} {q y : Hy S3}

namespace AtPole
variable (h : AtPole σ q)
include h

lemma size : Size 0.06 (q.1 - (pole σ).1) := h

lemma lim : Near (𝓝 (pole σ).1) q.1 := h.size.lim (by norm_num) tendsto_const_nhds

lemma z_lim : Near (𝓝 σ.val) (S3.z q) := by
  rw [← z_pole σ]
  exact h.lim.map reL.continuous.continuousAt

lemma xyz : Size 0.06 (S3.xyz q) := by
  refine (h.size.map imQL).congr (.of_forall ?_)
  intro i
  rw [map_sub,show imQL (pole σ).1 = 0 from xyz_pole σ,sub_zero]
  rfl

lemma z : Ev (0.5 ≤ |S3.z q|) :=
  h.z_lim.tendsto.abs.eventually_const_le (by rw [Sense.abs_val]; norm_num)

lemma mirror : AtPole (-σ) (S3.mirror q) := by
  unfold AtPole
  simp only [← mirror_pole]
  exact ((h.size.map conjQL.toContinuousLinearMap).neg).congr (.of_forall fun {_} => by
    rw [map_sub,neg_sub']; rfl)

lemma dot (hy : Wall y) : Size 0.06 (y.1 ⬝ᵥ q.1) := by
  refine ((sph_size y).dot₀ h.size).congr ?_
  filter_upwards [hy] with i hi
  rw [dotProduct_sub,dot_pole,show reQ y.1 = 0 from hi,zero_mul,sub_zero]

lemma angle (hy : Wall y) : Ev (arc q y ∈ Icc 0.5 2.3) := by
  have ht := ((h.dot hy).tiny (by norm_num)).tendsto.arccos
  rw [Real.arccos_zero] at ht
  simp only [arc_eq]
  exact ht (Icc_mem_nhds (by linarith [Real.two_le_pi])
    (by linarith [Real.pi_le_four]))

lemma ne (hy : Wall y) : Ev (q ≠ y) :=
  (h.angle hy).mono fun ha => arc_zero_iff.not.mp
    ((lt_of_lt_of_le (by norm_num) ha.1).ne')

lemma exp (he : σ = .pos) :
    Ev (S3.exp (S3.log q) = q ∧ rad (S3.log q) ≤ μ 0.04) := by
  subst σ
  have ht : Tendsto (fun i => S3.chi (@q i)) uf (𝓝 0) := by
    simpa only [S3.chi,Sense.val,Real.arccos_one] using h.z_lim.tendsto.arccos
  have hu := (Real.continuous_sinc.continuousAt.tendsto.comp ht).inv₀
    (by rw [Real.sinc_zero]; exact one_ne_zero)
  have hs : Size 0.06 (S3.log q) := (Size.of_lim hu).smul₀ h.xyz
  filter_upwards [ht.eventually (gt_mem_nhds Real.pi_pos),
    hs.radial.le (a := 0.04) (by norm_num)] with i hi he
  exact ⟨S3.exp_log hi,(le_abs_self _).trans he⟩

end AtPole
end

/-! ## Arrival times restricted to the wall

Parametrize both ends in ambient vectors, using the linear projection
`sheet` and the usual radial retraction. The error relative to empty
has small high jets, as this is a restriction to the wall.
-/

abbrev Pair := V 4 × V 4

def src (z : Pair) := unit z.1
def tgt (z : Pair) := unit (sheet z.2)
def castPair (t : ℝ) (z : Pair) : CutArgs := (t,(src z).1,(tgt z).1)

def tick (g : Metric) (s : Sense) (t : ℝ) (z : Pair) :=
  arrival g s t (src z) (tgt z)

def nominal (s : Sense) (t : ℝ) (z : Pair) := t + s.val * arc (src z) (tgt z)

def errTick (g : Metric) (s : Sense) (t : ℝ) :=
  tick g s t - nominal s t

lemma errTick_eq (g : Metric) (s : Sense) (t : ℝ) :
    errTick g s t = liftError g s ∘ castPair t := by
  funext z
  simp only [Function.comp_apply,liftError,castPair,unit_of_sphere,liftArrival_incl]
  rfl

lemma tgt_wall {z : Pair} (hz : sheet z.2 ≠ 0) : S3.z (tgt z) = 0 :=
  unit_wall hz (re_sheet _)

lemma tick_wall (g : Metric) (s : Sense) (t : ℝ) (q : S3) {y : S3}
    (hy : S3.z y = 0) :
    tick g s t (q.1,y.1) = arrival g s t q y := by
  rw [tick,src,tgt,sheet_eq hy,unit_of_sphere,unit_of_sphere]

section
variable [Request] [Design] [Scene]

structure Zone (σ : Sense) (z : Hy Pair) : Prop where
  vertex : Size 0.06 (z.1 - (pole σ).1)
  target : ∃ w : V 4, sheet w ≠ 0 ∧ Near (𝓝 w) z.2

variable {σ : Sense} {z : Hy Pair}

lemma zone_pair {q y : Hy S3} (hq : AtPole σ q) (hy : Wall y) :
    Zone σ (q.1,y.1) := by
  obtain ⟨w,hw⟩ := sphere_lim y
  have h : sheet w.1 = w.1 :=
    tendsto_nhds_unique_of_eventuallyEq (hw.map sheet.continuous.continuousAt) hw
      (hy.mono fun h => sheet_eq h)
  exact ⟨hq,_,h.symm ▸ sph_ne w,hw⟩

namespace Zone
variable (h : Zone σ z)
include h

lemma move {v : Hy Pair} {e : ℝ} (hs : Size e (v-z)) (he : 0.06 ≤ e) :
    Zone σ v := by
  obtain ⟨w,hn,ht⟩ := h.target
  have ha : Size 0.06 (v.1-z.1) := (hs.mono he).fst
  have hb : Size 0.06 (v.2-z.2) := (hs.mono he).snd
  exact ⟨ha.trans h.vertex,_,hn,hb.lim (by norm_num) ht⟩

lemma lim : Near (𝓝 (pole σ).1) z.1 :=
  h.vertex.lim (by norm_num) tendsto_const_nhds

lemma pole_src : AtPole σ (src z) := by
  have e := h.vertex.vary (by norm_num) h.lim (cd_unit contDiffAt_id (sph_ne _))
  simp only [id_eq,unit_of_sphere] at e
  exact e

lemma sheet_ne : Ev (sheet z.2 ≠ 0) :=
  let ⟨_,hn,ht⟩ := h.target
  (ht.map sheet.continuous.continuousAt).ev (eventually_ne_nhds hn)

lemma wall : Wall (tgt z) := h.sheet_ne.mono fun h => tgt_wall h

lemma cast_jet (t : Hy ℝ) : Jet 9 0 (fun v => castPair t v - (t,0)) z := by
  obtain ⟨w,hn,ht⟩ := h.target
  have hj : Jet 9 0 (castPair 0) z :=
    Jet.fixed (pair_lim h.lim ht) (contDiffAt_const.prodMk
      ((cd_unit contDiffAt_fst (sph_ne _)).prodMk
      (cd_unit (sheet.contDiff.comp contDiff_snd).contDiffAt hn)))
  exact hj.congr (.of_forall fun {_} => by
    funext v
    exact Prod.ext (sub_self t).symm (sub_zero _).symm)

lemma cast_cont (t : Hy ℝ) : Ev (ContinuousAt (castPair t) z) := by
  filter_upwards [(h.cast_jet t).cd] with i hi
  simpa only [sub_add_cancel] using hi.continuousAt.add_const (t,0)

lemma of_germ {t : Hy ℝ} {F : Hy (CutArgs → ℝ)} {e : ℝ} {b : Hy ℝ} (hb : Size e b)
    (hg : Ev (CutGerm F (castPair t z) 9 b)) :
    Jet 9 e (F ∘ castPair t) z := by
  have he : Ev (∃ G, JetOK 9 G (castPair t z) b ∧
      F ∘ castPair t =ᶠ[𝓝 z] G ∘ castPair t) := by
    filter_upwards [hg,h.cast_cont t,h.sheet_ne] with i hi hc hn
    obtain ⟨G,hb,hgerm⟩ := hi.extension .pos
    refine ⟨G,⟨hgerm.self_of_nhds.1.of_le (by norm_cast),hb⟩,?_⟩
    filter_upwards [hc.eventually hgerm,
      (sheet.continuous.comp continuous_snd).continuousAt.eventually_ne hn] with v hv hw
    exact hv.2 (by rw [show reQ (castPair t v).2.2 = 0 from tgt_wall hw,mul_zero])
  obtain ⟨G,hG⟩ := ev_exists.mp he
  have hj : Jet 9 e G (castPair t z) := ⟨_,hb,hG.left⟩
  exact (hj.comp_offset (h.cast_jet t)).germ hG.right

end Zone
end

/-! ## Tick calibration -/

structure Stamp (g : Metric) (s : Sense) (t : ℝ) (x : Point)
    (y : S3) (η : V 3) (b w : ℝ) : Prop where
  join : Join g t x.1 y b x.2 η
  short : Short s t b
  energy : Ham g .pos b (y,η) = w

structure ScaleMark (g : Metric) (s : Sense) (t : ℝ) (x : Point)
    (y : S3) (η : V 3) (b w : ℝ) : Prop where
  value : tick g s t (x.1.1,y.1) = b
  diff : DifferentiableAt ℝ (tick g s t) (x.1.1,y.1)
  d (u v : V 4) (hv : reQ v = 0) :
    w * fderiv ℝ (tick g s t) (x.1.1,y.1) (u,v) =
      -(x.2 ⬝ᵥ coframe x.1.1 u) + η ⬝ᵥ coframe y.1 v

section
variable {g : Metric} {s : Sense} {t : ℝ} {x : Point} {q y : S3} {η : V 3}
  {b w E : ℝ}

lemma stamp_exists [FlowTheory] (hg : Good g) (hc : Cut g s t q y E) (hw : 0 < w) :
    ∃ ξ η b, Stamp g s t (q,ξ) y η b w := by
  obtain ⟨ξ,η,hj,he⟩ := hc.join_one hg
  exact ⟨_,_,_,hj.smul hg hw,hc.short,
    (Ham_smul _ _ _ (y,η) hw.le).trans (by rw [he,mul_one])⟩

lemma Stamp.mark (h : Stamp g s t x y η b w) (hc : Cut g s t x.1 y E)
    (hy : S3.z y = 0) (hne : x.1 ≠ y) :
    ScaleMark g s t x y η b w := by
  obtain rfl := hc.unique h.join h.short
  have tan (u v : V 4) :
      HasTan (x.1.1,y.1) (u,v) (tick g s t)
        (fderiv ℝ (liftArrival g s) (t,x.1.1,y.1) (0,u,sheet v)) := by
    let hi := HasTan.id (x.1.1,y.1) (u,v)
    apply ((HasTan.const _ _ t).prod (hi.fst.prod (hi.snd.clm sheet))).comp
      (g := liftArrival g s)
    dsimp
    rw [sheet_eq hy]
    exact ⟨hc.diff hne,rfl⟩
  refine ⟨tick_wall _ _ _ _ hy,(tan 0 0).1,?_⟩
  intro u v hv
  rw [(tan u v).eq,sheet_eq hv,← h.energy,hc.d hne h.join,mul_zero,zero_sub]

lemma ScaleMark.frame_test (h : ScaleMark g s t x y η b w)
    (u v : V 3) (hv : v ⬝ᵥ S3.xyz y = 0) :
    w * fderiv ℝ (tick g s t) (x.1.1,y.1) (frame x.1.1 u,frame y.1 v) =
      -(x.2 ⬝ᵥ u) + η ⬝ᵥ v := by
  rw [h.d,coframe_frame (sph_ne _),coframe_frame (sph_ne _)]
  rw [frame_z,show v ⬝ᵥ imQ y.1 = 0 from hv,neg_zero]

end

variable [Request] [Design] [Scene]

structure InkWall (g : Hy Metric) : Prop where
  calm : Calm g
  cover : Ev (Cover (g-empty) 13 (μ 0.48))
  symmetric : Ev (∀ x, (ESU.mirrorRot x)ᵀ * g (ESU.mirror x) * ESU.mirrorRot x = g x)

lemma fades {ρ : ℝ} (h : 0 < ρ) : Ev (μ 0.48 ≤ ρ) :=
  (μ_tiny (by norm_num)).tendsto.eventually_le_const h

variable {g k : Hy Metric} {σ s : Sense} {q y : Hy S3} {t : Hy ℝ}

namespace InkWall

variable [CutTheory] (hg : InkWall g)
include hg

lemma cut (s : Sense) (t : Hy ℝ) (hq : AtPole σ q) (hy : Wall y) :
    Ev (∃ E, Cut g s t q y E) := by
  obtain ⟨ρ,C,h⟩ := CutTheory.radius
  filter_upwards [hg.calm,fades h.pos,hq.angle hy] with i hi hf ha
  exact ⟨_,h.precise hi hf s t ha.2⟩

lemma mirror [FlowTheory] [GaugeTheory] (s : Sense) (t : Hy ℝ)
    (hq : AtPole σ q) (hy : Wall y) :
    Ev (arrival g s t (S3.mirror q) y = arrival g s t q y) := by
  obtain ⟨ρ,C,h⟩ := CutTheory.radius
  filter_upwards [hg.calm,fades h.pos,hq.angle hy,hg.symmetric,hy] with i hi hf ha hm hw
  simpa only [mirror_wall hw] using h.mirror (hi.mono hf) hm s t ha.2

lemma from_pole [FlowTheory] [GaugeTheory] (σ s : Sense) (t : Hy ℝ) (hy : Wall y) :
    Ev (tick g s t ((pole σ).1,y.1) = arrival g s t 1 y) := by
  filter_upwards [hy,hg.mirror s t (atPole .pos) hy] with i hi hm
  rw [tick_wall _ _ _ _ hi]
  cases σ
  · rfl
  · exact hm

lemma mark {x : Hy Point} {η : Hy (V 3)} {b w : Hy ℝ} (hq : AtPole σ x.1) (hy : Wall y)
    (h : Ev (Stamp g s t x y η b w)) :
    Ev (ScaleMark g s t x y η b w) := by
  filter_upwards [hg.cut s t hq hy,h,hq.ne hy,hy] with i hi he hn hw
  obtain ⟨_,hc⟩ := hi
  exact he.mark hc hw hn

lemma stamp [FlowTheory] (s : Sense) (t : Hy ℝ) (hq : AtPole σ q) (hy : Wall y)
    {w : Hy ℝ} (hw : Ev (0 < w)) :
    ∃ ξ η : Hy (V 3), ∃ b : Hy ℝ, Ev (Stamp g s t (q,ξ) y η b w) := by
  have he : Ev (∃ ξ η b, Stamp g s t (q,ξ) y η b w) := by
    filter_upwards [hg.calm.good,hg.cut s t hq hy,hw] with i hi he hp
    obtain ⟨_,hc⟩ := he
    exact stamp_exists hi hc hp
  simpa only [ev_exists] using he

lemma jet (s : Sense) (t : Hy ℝ) {z : Hy Pair} (hz : Zone σ z) :
    Jet 9 0.48 (errTick g s t) z := by
  obtain ⟨ρ,C,hρ,_,h⟩ := CutTheory.germ 0.5 (by norm_num) 9
  simp only [errTick_eq]
  refine hz.of_germ ((Size.power _).times C) ?_
  filter_upwards [hg.calm,hg.cover,fades hρ,hz.pole_src.angle hz.wall,hz.pole_src.z] with
    i hi hc hf ha hz
  exact h hi hf hc s t ha hz

end InkWall

/-! ## Precise cut comparison -/

structure Blur (g k : Hy Metric) (s : Sense) (t : Hy ℝ) : Prop where
  base : InkWall g
  alt : InkWall k
  cuts : Ev (∀ (v : V 3), rad v ≤ μ 0.04 → ∀ y : S3, S3.z y = 0 →
    |arrival g s t (S3.exp v) y - arrival k s t (S3.exp v) y| ≤ μ 1.35)

namespace Blur
variable (h : Blur g k s t)
include h

lemma north (hq : AtPole .pos q) (hy : Wall y) :
    Size 1.35 (arrival g s t q y - arrival k s t q y) := by
  apply Size.of_le
  filter_upwards [h.cuts,hq.exp rfl,hy] with i hi he hw
  rw [← he.1]
  exact hi _ he.2 y hw

variable [CutTheory] [FlowTheory] [GaugeTheory]

lemma both (hq : AtPole σ q) (hy : Wall y) :
    Size 1.35 (arrival g s t q y - arrival k s t q y) := by
  cases σ
  · exact h.north hq hy
  · refine (h.north hq.mirror hy).congr ?_
    filter_upwards [h.base.mirror s t hq hy,h.alt.mirror s t hq hy] with i ha hb
    rw [ha,hb]

lemma time {z : Hy Pair} (hz : Zone σ z) :
    Size 1.35 (tick g s t z - tick k s t z) :=
  h.both hz.pole_src hz.wall

lemma test {z v : Hy Pair} (hz : Zone σ z) (hv : Size 0 v) :
    Size 1.25 (fderiv ℝ (tick g s t - tick k s t) z v) := by
  refine (interpolate 8 0.1 0.48 1.35 (by norm_num) (fun u hu => ?_) hv).mono (by norm_num)
  have hx := hz.move hu (by norm_num)
  refine ⟨?_,h.time hx⟩
  simpa only [errTick,sub_sub_sub_cancel_right] using
    (h.base.jet s t hx).sub (h.alt.jet s t hx)

variable {x : Hy Point} {ξ η ζ : Hy (V 3)} {b c w : Hy ℝ}

lemma chord (hq : AtPole σ x.1) (hy : Wall y) (hw : Size 0 w)
    (hp : Ev (Stamp g s t x y η b w))
    (hp' : Ev (Stamp k s t (x.1,ξ) y ζ c w)) :
    Size 1.35 (b-c) ∧ Size 1.25 (x.2-ξ) ∧
      ∀ v : Hy (V 3), Size 0 v → Ev (v ⬝ᵥ S3.xyz y = 0) →
        Size 1.25 ((η-ζ) ⬝ᵥ v) := by
  have hm := h.base.mark hq hy hp
  have hm' := h.alt.mark (x := (x.1,ξ)) hq hy hp'
  have hz := zone_pair hq hy
  refine ⟨(h.time hz).congr ((hm.and hm').mono fun i => congrArg₂ _ i.1.value i.2.value),?_⟩
  have aux (u v : Hy (V 3)) (hu : Size 0 u) (hv : Size 0 v)
      (ht : Ev (v ⬝ᵥ S3.xyz y = 0)) :
      Size 1.25 (-((x.2-ξ) ⬝ᵥ u) + (η-ζ) ⬝ᵥ v) := by
    have hd := h.test hz ((frame_size x.1 hu).pair (frame_size y hv))
    refine (hw.mul₀ hd).congr ?_
    filter_upwards [hm,hm',ht] with i h₁ h₂ ht
    have e₂ := h₂.frame_test u v ht
    dsimp only at e₂
    rw [fderiv_sub h₁.diff h₂.diff,_root_.sub_apply,mul_sub,
      h₁.frame_test u v ht,e₂,sub_dotProduct,sub_dotProduct]
    ring
  constructor
  · refine Size.test fun u hu => ?_
    simpa only [dotProduct_zero,add_zero,neg_neg] using
      (aux u 0 hu .zero (.of_forall fun {_} => zero_dotProduct _)).neg
  intro v hv ht
  simpa only [dotProduct_zero,neg_zero,zero_add] using aux 0 v .zero hv ht

end Blur

/-! ## The missing normal -/

section
variable {e : ℝ}

lemma transverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x z v : Hy E} {x₀ v₀ : E} {F : E → ℝ} (hd : ContDiffAt ℝ 1 F x₀)
    (hne : fderiv ℝ F x₀ v₀ ≠ 0)
    (hx : Near (𝓝 x₀) x) (hz : Near (𝓝 x₀) z) (hv : Near (𝓝 v₀) v)
    (he : 0 < e) (hf : Size e (F x - F z))
    {a : Hy ℝ} (ha : Near (𝓝 0) a) (hp : Size e (x - z - a • v)) :
    Size e (x-z) := by
  have hc : ContinuousAt (sl F) (x₀,v₀,0) :=
    (cd_sl (k := 0) (by decide) (by simpa using hd) v₀).continuousAt
  have hu := (pair_lim hz (pair_lim hv ha)).map hc
  have hn : sl F (x₀,v₀,0) ≠ 0 := by simpa only [sl,ite_true] using hne
  simp only [sub_sub] at hp
  have hg : Size e (a • sl F (z,v,a)) :=
    ((hp.vary he hx hd).symm.trans hf).congr (.of_forall fun {_} => (smul_sl ..).symm)
  have hs : Size e a := by
    refine (hg.mul_right (Size.of_lim (hu.tendsto.inv₀ hn))).congr ?_
    filter_upwards [hu.ev (eventually_ne_nhds hn)] with i hi
    rw [smul_eq_mul,mul_inv_cancel_right₀ hi]
  exact hp.trans (by simpa only [add_sub_cancel_left] using hs.smul_right (Size.of_lim hv))

lemma tangential {v n : Hy (V 3)} (hn : Size 0 n) (hu : Ev (n ⬝ᵥ n = 1))
    (h : ∀ u : Hy (V 3), Size 0 u → Ev (u ⬝ᵥ n = 0) → Size e (v ⬝ᵥ u)) :
    Size e (v - (v ⬝ᵥ n) • n) := by
  refine Size.test fun u hb => ?_
  have hz : Ev ((u - (u ⬝ᵥ n) • n) ⬝ᵥ n = 0) := by
    filter_upwards [hu] with i hi
    rw [sub_dotProduct,smul_dotProduct,hi,smul_eq_mul,mul_one,sub_self]
  refine (h _ (hb.sub ((hb.dot₀ hn).smul₀ hn)) hz).congr (.of_forall ?_)
  intro i
  rw [dotProduct_sub,sub_dotProduct,smul_dotProduct,dotProduct_smul,
    dotProduct_comm u n,smul_eq_mul,smul_eq_mul,mul_comm]

def energy (p : Mat 4 4 × V 3) := Sense.pos.val * hroot p.1 .pos p.2

lemma normal_energy {ξ η n : Hy (V 3)} {G H : Hy (Mat 4 4)} {u : S2}
    (hn : Near (𝓝 u.1) n) (hu : Ev (n ⬝ᵥ n = 1))
    (hx : Near (𝓝 u.1) ξ) (hy : Near (𝓝 u.1) η)
    (hg : Near (𝓝 ESU.eta) G) (he : 0 < e) (hm : Size e (G-H))
    (hf : Size e (energy (G,ξ) - energy (H,η)))
    (ht : ∀ v : Hy (V 3), Size 0 v → Ev (v ⬝ᵥ n = 0) → Size e ((ξ-η) ⬝ᵥ v)) :
    Size e (ξ-η) := by
  have hd : ContDiffAt ℝ 1 energy (ESU.eta,u.1) :=
    eta_reg.base.cd_signed .pos (sph_ne u)
  have hne : fderiv ℝ energy (ESU.eta,u.1) (0,u.1) ≠ 0 := by
    unfold energy
    rw [eta_reg.fderiv_signed .pos (sph_ne u) transpose_zero,readReal_zero,sub_zero,
      eta_reg.dot_space_rootRay .pos (sph_ne u),Sense.val,one_mul,hroot_eta,
      rad_eq_one.mpr u.2]
    exact one_ne_zero
  have ha : Near (𝓝 0) ((ξ-η) ⬝ᵥ n) := by
    have hh : Near (𝓝 (u.1-u.1)) (ξ-η) := hx.tendsto.sub hy.tendsto
    simpa only [sub_self,zero_dotProduct] using
      (pair_lim hh hn).map (continuous_fst.dotProduct continuous_snd).continuousAt
  refine (transverse hd hne (pair_lim hg hx) (pair_lim (hm.symm.lim he hg) hy)
    (pair_lim (u := n) (x := 0) tendsto_const_nhds hn) he hf ha ?_).snd
  simpa only [Prod.mk_sub_mk,Prod.smul_mk,smul_zero,sub_zero] using
    hm.pair (tangential (Size.of_lim hn) hu ht)

end

/-! ## Half-cycles -/

structure Aim (σ : Sense) (n : Hy S2) (x : Hy Point) : Prop where
  vertex : Size 0.48 (x.1.1 - (pole σ).1)
  direction : Size 0.48 (x.2 - n.1)

structure Hit (σ : Sense) (n : Hy S2) (y : Hy S3) (w : Hy ℝ) : Prop where
  wall : Wall y
  heading : Size 0.48 (S3.xyz y - σ.val • n.1)
  weight : Size 0.48 (w-1)

structure HalfWay (g : Hy Metric) (σ : Sense) (n : Hy S2) (t : Hy ℝ)
    (x x' : Hy Point) (y : Hy S3) (w : Hy ℝ) : Prop where
  start : Aim σ n x
  stop : Aim (-σ) n x'
  hit : Hit σ n y w
  meet : ∃ η : Hy (V 3), ∃ b : Hy ℝ, Ev (
    Stamp g .pos t x y η b w ∧ Stamp g .neg (t+π) x' y η b w)

/-- A half-chord in g can be shadowed by another one in k.
This controls also the actual k trajectory starting at x. -/
structure Shadow (k : Hy Metric) (n : Hy S2) (t : Hy ℝ)
    (x : Hy Point) (y : Hy S3) (η : Hy (V 3)) (b w : Hy ℝ)
    (ζ : Hy (V 3)) (c : Hy ℝ) : Prop where
  time : Size 1.25 (c-b)
  trace : Size 1.25 (pack (flow k .pos t b x) - pack (y,ζ))
  direction : Size 0.48 (ζ - n.1)
  energy : Ev (Ham k .pos c (y,ζ) = w)
  tangent (v : Hy (V 3)) : Size 0 v → Ev (v ⬝ᵥ S3.xyz y = 0) → Size 1.25 ((η-ζ) ⬝ᵥ v)

variable {x x' : Hy Point} {n : Hy S2} {w b : Hy ℝ} {η : Hy (V 3)}

lemma Aim.atPole (h : Aim σ n x) : AtPole σ x.1 := h.vertex.mono (by norm_num)

lemma Aim.strong (h : Aim σ n x) : Strong x :=
  let ⟨u,hu⟩ := sphere_lim n
  ⟨_,sph_ne u,h.direction.lim (by norm_num) hu⟩

lemma Hit.bounded (h : Hit σ n y w) : Size 0 w :=
  (h.weight.mono (by norm_num)).finish (.const _)

lemma Hit.pos (h : Hit σ n y w) : Ev (0 < w) :=
  (h.weight.lim (by norm_num) tendsto_const_nhds).ev (lt_mem_nhds zero_lt_one)

lemma Hit.normal (h : Hit σ n y w) : Size 0.48 (σ.val • S3.xyz y - n.1) := by
  simpa only [smul_sub,smul_smul,← sq,val_sq,one_smul] using
    (Size.const σ.val).smul₀ h.heading

lemma stamp_leg (h : Ev (Stamp g s t x y η b w)) (hx : Strong x) : Leg t b x :=
  ⟨Size.of_bound 2.6 (h.mono fun h => h.short.abs.trans_le h.short.2),hx⟩

lemma Shadow.align {t' : Hy ℝ} {ζ ζ' : Hy (V 3)} {c c' : Hy ℝ}
    (hk : Calm k) (hw : Hit σ n y w)
    (h : Shadow k n t x y η b w ζ c) (h' : Shadow k n t' x' y η b w ζ' c') :
    Size 1.25 (ζ - ζ') := by
  obtain ⟨u,hu⟩ := sphere_lim n
  have hc := h.time.trans h'.time.symm
  have hg := hk.vary (x := (c,y)) (y := (c',y))
    (pair_diff hc (Size.refl _)) (by norm_num)
  refine normal_energy (hw.normal.lim (by norm_num) hu) ?_
    (h.direction.lim (by norm_num) hu) (h'.direction.lim (by norm_num) hu)
    (hk.lim (c,y)) (by norm_num) (hg.mono (by norm_num)) ?_ ?_
  · filter_upwards [hw.wall] with i hi
    rw [smul_dotProduct,dotProduct_smul,smul_smul,← sq,val_sq,one_smul,sq_xyz hi]
  · refine Size.zero.congr ?_
    filter_upwards [h.energy,h'.energy] with i he he'
    exact (sub_eq_zero.mpr (he.trans he'.symm)).symm
  intro v hv ht
  have ht' : Ev (v ⬝ᵥ S3.xyz y = 0) := by
    filter_upwards [ht] with i hi
    rw [dotProduct_smul,smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (abs_pos.mp (by rw [Sense.abs_val]; norm_num))
  simpa only [← sub_dotProduct,sub_sub_sub_cancel_left] using
    (h'.tangent v hv ht').sub (h.tangent v hv ht')

variable [ShortTheory] [FlowTheory]

lemma Calm.aim (hk : Calm k) (hl : Leg t b x) :
    Size 0.48 ((flow k .pos t b x).2 - x.2) := by
  refine (hk.near .pos hl).snd.congr ?_
  filter_upwards [hl.start.ne] with i hi
  rw [flow_empty .pos _ _ hi]
  rfl

lemma Calm.glue (hk : Calm k) {t' : Hy ℝ} (hl : Leg t b x) (hr : Leg t' b x')
    {e : ℝ} (h : Size e (pack (flow k .pos t b x) - pack (flow k .pos t' b x'))) :
    Size e (pack (flow k .pos t t' x) - pack x') := by
  refine (hk.match_flow .pos ⟨hr.len.symm,hk.strong _ hl⟩ ⟨hr.len.symm,hk.strong _ hr⟩
    (.refl _) (.refl _) h).congr ?_
  filter_upwards [hk.good,hl.start.ne,hr.start.ne] with i hi hn hm
  rw [hi.flow_comp _ _ _ _ hn,hi.flow_cancel _ _ _ hm]

variable [CutTheory] [GaugeTheory]

lemma Blur.shadow (h : Blur g k s t) (hx : Aim σ n x)
    {τ : Sense} (hw : Hit τ n y w)
    (hp : Ev (Stamp g s t x y η b w)) :
    ∃ ζ : Hy (V 3), ∃ c : Hy ℝ, Shadow k n t x y η b w ζ c := by
  obtain ⟨ξ,ζ,c,hs⟩ := h.alt.stamp s t hx.atPole hw.wall hw.pos
  obtain ⟨ht,hξ,hv⟩ := h.chord hx.atPole hw.wall hw.bounded hp hs
  have hd : Size 1.25 (b-c) := ht.mono (by norm_num)
  have hg : Size 1.25 (pack x - pack (x.1,ξ)) := pair_diff (.refl _) hξ
  have hl := stamp_leg hp hx.strong
  have hl' := stamp_leg hs (hx.strong.change hg.symm (by norm_num))
  have hk := h.alt.calm
  have trace : Size 1.25 (pack (flow k .pos t b x) - pack (y,ζ)) := by
    refine (hk.match_flow .pos hl hl' (.refl _) hd hg).congr ?_
    filter_upwards [hs] with i hi
    rw [hi.join.flow]
  refine ⟨ζ,c,hd.symm,trace,?_,hs.mono fun h => h.energy,hv⟩
  refine Size.trans ?_ ((hk.aim hl).trans hx.direction)
  exact (trace.symm.mono (by norm_num)).snd

/-- Transfer a half-cycle to the other metric at fine precision. -/
lemma HalfWay.transfer (h : HalfWay g σ n t x x' y w)
    (h₁ : Blur g k .pos t) (h₂ : Blur g k .neg (t+π)) :
    Size 1.25 (pack (flow k .pos t (t+π) x) - pack x') := by
  obtain ⟨η,b,hb⟩ := h.meet
  obtain ⟨ζ,_,hl⟩ := h₁.shadow h.start h.hit hb.left
  obtain ⟨ζ',_,hr⟩ := h₂.shadow h.stop h.hit hb.right
  have hk := h₁.alt.calm
  refine hk.glue (stamp_leg hb.left h.start.strong) (stamp_leg hb.right h.stop.strong)
    (hl.trace.trans (Size.trans ?_ hr.trace.symm))
  exact pair_diff (.refl _) (Shadow.align hk h.hit hl hr)

end

open Ultra Ray

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Tick Taylor remainder

At a chord, move its vertex to the exact reference pole. The error
after subtracting the linear term is cubic. For the difference with
empty this is a second-derivative estimate; for empty itself the
linearization toward the pole is already accurate to cubic order.
-/

section
variable [Request] [Design] [Scene]

lemma jet_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Hy E} {f : Hy (E → F)} {e d : ℝ} (hs : Size d (y-x))
    (h : ∀ z : Hy E, Size d (z-x) → Jet 2 e f z) :
    Size (e+d+d) (f y - f x - fderiv ℝ f x (y-x)) := by
  let g : Hy (E → F) := fun u => f u - fderiv ℝ f x u
  have aux (z : Hy E) (hz : Size d (z-x)) :
      Ev (DifferentiableAt ℝ g z) ∧ Size (e+d) (fderiv ℝ g z) := by
    have hd : Ev (HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z) := by
      filter_upwards [(h z hz).cd] with i hi
      exact (hi.differentiableAt (by decide)).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
    exact ⟨hd.mono fun h => h.differentiableAt,
      (vary_jet hz (fun z hz => (h z hz).deriv)).congr (hd.mono fun h => h.fderiv.symm)⟩
  refine (size_segment hs aux).congr (.of_forall ?_)
  intro i
  rw [map_sub]
  exact sub_sub_sub_comm ..

end

def slopeA (r : ℝ) := (√(1-r^2))⁻¹

lemma tan_unit (q : S3) (v : V 4) :
    HasTan q.1 v (fun z => (unit z).1) (v - (q.1 ⬝ᵥ v) • q.1) := by
  have he : (fun z => (unit z).1) =ᶠ[𝓝 q.1] dir :=
    (eventually_ne_nhds (sph_ne q)).mono fun _ h => unit_val h
  have hr := rad_eq_one.mpr q.2
  exact ⟨(differentiableAt_dir (sph_ne q)).congr_of_eventuallyEq he, by
    rw [he.fderiv_eq,fderiv_dir (sph_ne q),dir_eq hr,hr,inv_one,one_smul]⟩

lemma nominal_value (s : Sense) (t : ℝ) (q : S3) {y : S3} (hy : S3.z y = 0) :
    nominal s t (q.1,y.1) = t + s.val * Real.arccos (y.1 ⬝ᵥ q.1) := by
  rw [nominal,src,tgt,sheet_eq hy,unit_of_sphere,unit_of_sphere,arc_eq]

lemma deriv_ac {r : ℝ} (hr : |r| < 1) : HasDerivAt Real.arccos (-slopeA r) r := by
  simpa only [slopeA,one_div] using Real.hasDerivAt_arccos (abs_lt.mp hr).1.ne'
    (abs_lt.mp hr).2.ne

lemma nominal_tan (s σ : Sense) (t : ℝ) (q : S3) {y : S3} (hy : S3.z y = 0)
    (ha : |y.1 ⬝ᵥ q.1| < 1) :
    HasTan (q.1,y.1) ((pole σ).1 - q.1,0) (nominal s t)
      (s.val * (y.1 ⬝ᵥ q.1) * (q.1 ⬝ᵥ (pole σ).1) * slopeA (y.1 ⬝ᵥ q.1)) := by
  let v := (pole σ).1 - q.1
  let z := (q.1,y.1)
  let hi := HasTan.id z (v,0)
  have hd : HasTan z (v,0) (fun w => (tgt w).1) 0 := by
    apply (hi.snd.clm sheet).comp (g := fun w => (unit w).1)
    simp only [z,sheet_eq hy,map_zero]
    simpa only [dotProduct_zero,zero_smul,sub_self] using tan_unit y 0
  have ey : tgt z = y := by simp only [tgt,z,sheet_eq hy,unit_of_sphere]
  have eqv : y.1 ⬝ᵥ (v - (q.1 ⬝ᵥ v) • q.1) =
      -(y.1 ⬝ᵥ q.1) * (q.1 ⬝ᵥ (pole σ).1) := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    unfold v
    rw [dotProduct_sub,dotProduct_sub,q.2,dot_pole y.1,show reQ y.1 = 0 from hy]
    ring
  have hs : HasTan z (v,0) (fun w => (tgt w).1 ⬝ᵥ (src w).1)
      (-(y.1 ⬝ᵥ q.1) * (q.1 ⬝ᵥ (pole σ).1)) := by
    have h := hd.dot (hi.fst.comp (tan_unit q v))
    rw [zero_dotProduct,zero_add,ey,eqv] at h
    exact h
  have hac := hs.chain (g := Real.arccos) (c := -slopeA (y.1 ⬝ᵥ q.1)) (by
    rw [ey,show src z = q from unit_of_sphere q]
    exact deriv_ac ha)
  have h := (HasTan.const _ _ t).add ((HasTan.const _ _ s.val).mul hac)
  rw [zero_add,zero_mul,zero_add] at h
  unfold nominal
  simp only [arc_eq]
  rw [show s.val * (y.1 ⬝ᵥ q.1) * (q.1 ⬝ᵥ (pole σ).1) * slopeA (y.1 ⬝ᵥ q.1) = s.val *
    (-slopeA (y.1 ⬝ᵥ q.1) * (-(y.1 ⬝ᵥ q.1) * (q.1 ⬝ᵥ (pole σ).1))) from by ring]
  exact h

variable [Request] [Design] [Scene]

section
variable {r : Hy ℝ}

lemma small48 (h : Size 0.48 r) : Ev (|r| < 1) :=
  ((h.tiny (by norm_num)).tendsto.abs).eventually (gt_mem_nhds (by simp))

lemma slope_est (h : Size 0.48 r) : Size 0.96 (slopeA r - 1) := by
  have hd : ContDiffAt ℝ 1 (fun x : ℝ => (√(1-x))⁻¹) 0 :=
    ((contDiffAt_const.sub contDiffAt_id).sqrt (by simp)).inv (by simp)
  have hx : Size 0.96 (0 - r^2) := by
    simpa only [zero_sub] using ((h.pow 2).mono (by norm_num : (0.96:ℝ) ≤ _)).neg
  simpa only [slopeA,sub_zero,Real.sqrt_one,inv_one] using
    (hx.vary (by norm_num) tendsto_const_nhds hd).symm

lemma acos_est (h : Size 0.48 r) :
    Size 1.44 (Real.arccos 0 - Real.arccos r - r) := by
  have hr : Size 0.48 (r-0) := by simpa
  have he : Size (0.96+0.48) (Real.arccos r + r - (Real.arccos 0 + 0)) := by
    refine size_deriv (f := fun t => Real.arccos t + t) hr (fun t ht => ?_)
    have hs := (size_interior hr ht).finish .zero
    refine ⟨_,(slope_est hs).neg,?_⟩
    filter_upwards [small48 hs] with i hi
    rw [neg_sub,sub_eq_add_neg,add_comm]
    exact (deriv_ac hi).add (hasDerivAt_id' t)
  simpa only [add_zero,sub_add_eq_sub_sub] using
    (he.symm.mono (by norm_num : (1.44:ℝ) ≤ _))

end

variable {g : Hy Metric} {s σ : Sense} {q y : Hy S3} {x x' : Hy Point}
  {t : Hy ℝ} {n : Hy S2}

lemma nominal_est (s : Sense) (t : Hy ℝ) (h : Size 0.48 (q.1-(pole σ).1)) (hy : Wall y) :
    Ev (DifferentiableAt ℝ (nominal s t) (q.1,y.1)) ∧
    Size 1.44 (nominal s t ((pole σ).1,y.1) - nominal s t (q.1,y.1) -
      fderiv ℝ (nominal s t) (q.1,y.1) ((pole σ).1-q.1,0)) := by
  have hp : Ev (y.1 ⬝ᵥ (pole σ).1 = 0) := by
    filter_upwards [hy] with i hi
    rw [dot_pole,show reQ y.1 = 0 from hi,zero_mul]
  have hr : Size 0.48 (y.1 ⬝ᵥ q.1) := by
    refine ((sph_size y).dot₀ h).congr ?_
    filter_upwards [hp] with i hi
    rw [dotProduct_sub,hi,sub_zero]
  refine ⟨((small48 hr).and hy).mono (fun h => (nominal_tan s σ _ _ h.2 h.1).diff), ?_⟩
  have hc : Size 0.96 (q.1 ⬝ᵥ (pole σ).1 - 1) := by
    refine (((h.dot h).times (-1/2)).mono (by norm_num)).congr (.of_forall ?_)
    intro i
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,q.2,(pole σ).2,
      dotProduct_comm (pole σ).1 q.1]
    ring
  have ha := hc.add (((sph_size q).dot₀ (sph_size (pole σ))).mul₀ (slope_est hr))
  refine (((acos_est hr).sub ((hr.mul ha).mono (by norm_num))).times s.val).congr ?_
  filter_upwards [hp,hy,small48 hr] with i he hi hv
  rw [nominal_value _ _ _ hi,nominal_value _ _ _ hi,he,
    (nominal_tan s σ t q hi hv).eq]
  ring

section
variable [CutTheory]

lemma tick_est (hg : InkWall g) (s : Sense) (t : Hy ℝ) (h : Aim σ n x) (hy : Wall y) :
    Size 1.44 (tick g s t ((pole σ).1,y.1) - tick g s t (x.1.1,y.1) -
      fderiv ℝ (tick g s t) (x.1.1,y.1) ((pole σ).1-x.1.1,0)) := by
  obtain ⟨hd,hn⟩ := nominal_est s t h.vertex hy
  have hz := zone_pair h.atPole hy
  have he := jet_remainder (pair_diff h.vertex.symm (Size.refl y.1)) (fun _ hv =>
    (hg.jet s t (hz.move hv (by norm_num))).order (by decide))
  refine (hn.add (he.mono (by norm_num))).congr ?_
  filter_upwards [hd,(hg.jet s t hz).cd] with i hd hc
  have e : tick g s t = nominal s t + errTick g s t := (add_sub_cancel ..).symm
  rw [Prod.mk_sub_mk,sub_self,e,fderiv_add hd (hc.differentiableAt (by decide)),
    _root_.add_apply,Pi.add_apply,Pi.add_apply]
  abel

/-! ## Telescope a half-cycle -/

def anchor (σ : Sense) (x : Point) :=
  x.2 ⬝ᵥ coframe x.1.1 ((pole σ).1 - x.1.1)

def gap (g : Metric) (t : ℝ) (y : S3) :=
  arrival g .pos t 1 y - arrival g .neg (t+π) 1 y

variable [FlowTheory] [GaugeTheory] {w : Hy ℝ}

lemma anchor_stamp (hg : InkWall g) (hx : Aim σ n x) (hy : Wall y) (hw : Size 0 w)
    {η : Hy (V 3)} {b : Hy ℝ} (h : Ev (Stamp g s t x y η b w)) :
    Size 1.44 (w * (arrival g s t 1 y - b) + anchor σ x) := by
  refine (hw.mul₀ (tick_est hg s t hx hy)).congr ?_
  filter_upwards [hg.mark hx.atPole hy h,hg.from_pole σ s t hy] with i hi he
  rw [he,hi.value,mul_sub,hi.d _ _ rfl,coframe_zero,dotProduct_zero,add_zero,sub_neg_eq_add]
  rfl

lemma HalfWay.telescope (h : HalfWay g σ n t x x' y w) (hg : InkWall g) :
    Size 1.44 (w * gap g t y + anchor σ x - anchor (-σ) x') := by
  obtain ⟨η,b,hb⟩ := h.meet
  refine ((anchor_stamp hg h.start h.hit.wall h.hit.bounded hb.left).sub
    (anchor_stamp hg h.stop h.hit.wall h.hit.bounded hb.right)).congr (.of_forall ?_)
  intro i
  unfold gap
  ring

end

/-! ## The actual half-cycles -/

def standard (σ : Sense) (n : S2) : Point := (pole σ,n.1)

def model (σ : Sense) (n : S2) (r : ℝ) : Point :=
  (S3.exp (r • n.1) * pole σ,n.1)

section
omit [Request] [Design] [Scene]

lemma pole_val (σ : Sense) : (pole σ).1 = σ.val • oneQ := by
  have e : (pole σ).1 = packQ (S3.xyz (pole σ)) (S3.z (pole σ)) :=
    (packQ_imQ_reQ _).symm
  rw [e,xyz_pole,z_pole]
  change _ = σ.val • packQ 0 1
  rw [← packQ_smul,smul_zero,mul_one]

lemma model_coord (σ : Sense) (n : S2) {r : ℝ} (hr : 0 ≤ r) :
    S3.z (model σ n r).1 = σ.val * Real.cos r ∧
    S3.xyz (model σ n r).1 = σ.val • Real.sin r • n.1 := by
  have hn : rad (r • n.1) = r := by
    rw [rad_smul,abs_of_nonneg hr,rad_eq_one.mpr n.2,mul_one]
  have e : (model σ n r).1.1 = σ.val • (S3.exp (r • n.1)).1 := by
    rw [model,S3.val_mul,pole_val,mulQ_smul,mulQ_one]
  constructor
  · rw [S3.z,e]
    change σ.val * S3.z _ = _
    rw [S3.z_exp,hn]
  · rw [S3.xyz,e,imQ_smul]
    change σ.val • S3.xyz _ = _
    rw [S3.xyz_exp,hn,smul_smul (Real.sinc r),sinc_mul_self]

lemma model_pi (σ : Sense) (n : S2) :
    model σ n π = standard (-σ) n := by
  refine Prod.ext ?_ rfl
  obtain ⟨hz,hx⟩ := model_coord σ n Real.pi_pos.le
  apply S3.ext_xyz_z
  · rw [hx,Real.sin_pi,zero_smul,smul_zero,standard,xyz_pole]
  · rw [hz,Real.cos_pi,mul_neg_one,standard,z_pole,Sense.val_neg]

lemma model_flow [FlowTheory] (σ : Sense) (n : S2) (t b : ℝ) :
    flow empty .pos t b (standard σ n) = model σ n (b-t) := by
  have hd : dir (standard σ n).2 = n.1 := dir_eq (rad_eq_one.mpr n.2)
  rw [flow_empty,Sense.val,hd,one_smul]
  · rfl
  exact sph_ne n

end

lemma standard_aim (σ : Sense) (n : Hy S2) : Aim σ n (standard σ n) :=
  ⟨.refl _,.refl _⟩

lemma Aim.pack_gap (h : Aim σ n x) : Size 0.48 (pack x - pack (standard σ n)) :=
  h.vertex.pair h.direction

lemma Aim.side (h : Aim σ n x) : Ev (0 < σ.val * S3.z x.1) := by
  have ht := h.atPole.z_lim.tendsto.const_mul σ.val
  rw [← sq,val_sq] at ht
  exact ht.eventually (lt_mem_nhds zero_lt_one)

lemma half_length (t : Hy ℝ) : Size 0 (t+π-t) := by
  simpa only [add_sub_cancel_left] using Size.const π

namespace Calm
variable (hg : Calm g)
include hg

lemma weight {η : Hy (V 3)} (b : Hy ℝ) (y : Hy S3) (h : Size 0.48 (η-n.1)) :
    Size 0.48 (Ham g .pos b (y,η) - 1) := by
  obtain ⟨u,hu⟩ := sphere_lim n
  have hd : ContDiffAt ℝ 1 energy (ESU.eta,u.1) :=
    eta_reg.base.cd_signed .pos (sph_ne u)
  have hs : Size 0.48 (g (b,y) - ESU.eta) := hg.soft.size _
  refine (((pair_diff hs h).symm.vary (by norm_num)
    (pair_lim tendsto_const_nhds hu) hd).symm).congr (.of_forall ?_)
  intro i
  have e : energy (ESU.eta,n.1) = 1 := by
    rw [energy,hroot_eta,rad_eq_one.mpr n.2,Sense.val,one_mul]
  rw [e]
  rfl

variable [FlowTheory] [ShortTheory] {b : Hy ℝ}

lemma model_match (hx : Aim σ n x) (hb : Size 0 (b-t)) :
    Size 0.48 (pack (flow g .pos t b x) - pack (model σ n (b-t))) := by
  have hl : Leg t b (standard σ n) := ⟨hb,(standard_aim ..).strong⟩
  simpa only [model_flow] using
    (hg.match_flow .pos ⟨hb,hx.strong⟩ hl (.refl _) (.refl _) hx.pack_gap).trans
      (hg.near _ hl)

lemma next (hx : Aim σ n x) (t : Hy ℝ) : Aim (-σ) n (flow g .pos t (t+π) x) := by
  have h := hg.model_match hx (half_length t)
  simp only [add_sub_cancel_left,model_pi] at h
  exact ⟨h.fst,h.snd⟩

lemma crossing (hx : Aim σ n x) (t : Hy ℝ) :
    ∃ b : Hy ℝ, Ev (b ∈ Icc t (t+π)) ∧ Wall (flow g .pos t b x).1 := by
  have he : Ev (∃ b ∈ Icc t (t+π), S3.z (flow g .pos t b x).1 = 0) := by
    filter_upwards [hg.good,hx.strong.ne,hx.side,(hg.next hx t).side] with i hi hn h₁ h₂
    have hc : Continuous (fun b => σ.val * S3.z (flow g .pos t b x).1) :=
      continuous_const.mul (reL.continuous.comp
        (hi.continuous_flow .pos continuous_const continuous_id continuous_const
          (fun _ => hn)).fst.subtype_val)
    rw [Sense.val_neg,neg_mul,neg_pos] at h₂
    have ht : 0 ≤ σ.val * S3.z (flow g .pos t t x).1 := by
      rw [hi.flow_self .pos _ hn]
      exact h₁.le
    obtain ⟨b,hb,e⟩ := intermediate_value_Icc'
      (le_add_of_nonneg_right Real.pi_pos.le) hc.continuousOn ⟨h₂.le,ht⟩
    exact ⟨b,hb,(mul_eq_zero.mp e).resolve_left
      (abs_pos.mp (by rw [Sense.abs_val]; norm_num))⟩
  obtain ⟨b,hb⟩ := ev_exists.mp he
  exact ⟨b,hb.left,hb.right⟩

lemma hit (hx : Aim σ n x) (hb : Ev (b ∈ Icc t (t+π))) (hy : Wall (flow g .pos t b x).1) :
    Hit σ n (flow g .pos t b x).1 (Ham g .pos b (flow g .pos t b x)) ∧
    Ev (Short .pos t b ∧ Short .neg (t+π) b) := by
  have hm := hg.model_match hx (size_interior (half_length t)
    (hb.mono fun h => Icc_subset_uIcc h))
  have hc : Size 0.48 (Real.cos (b-t)) := by
    refine ((hm.symm.fst.map reL).times σ.val).congr ?_
    filter_upwards [hb,hy] with i hi hw
    rw [Prod.fst_sub,map_sub]
    change σ.val * (S3.z (model _ _ _).1 - S3.z (flow ..).1) = _
    rw [(model_coord _ _ (sub_nonneg.mpr hi.1)).1,hw,sub_zero,← mul_assoc,← sq,val_sq,one_mul]
  have ht : Size 0.48 (b-t-π/2) := by
    have hd : ContDiffAt ℝ 1 Real.arccos 0 :=
      Real.contDiffAt_arccos (by norm_num) (by norm_num)
    refine ((hc.sub (.zero)).symm.vary (by norm_num) tendsto_const_nhds hd).symm.congr ?_
    filter_upwards [hb] with i hi
    rw [Real.arccos_zero,Real.arccos_cos (sub_nonneg.mpr hi.1) (sub_le_iff_le_add'.mpr hi.2)]
  refine ⟨⟨hy,?_,hg.weight b _ hm.snd⟩,?_⟩
  · have hs : Size 0.48 (Real.sin (b-t) - 1) := by
      simpa only [Real.sin_pi_div_two] using
        (ht.symm.vary (by norm_num) tendsto_const_nhds Real.contDiff_sin.contDiffAt).symm
    refine ((hm.fst.map imQL).add (((Size.const σ.val).smul₀
      (hs.smul_right (sph_size n))))).congr ?_
    filter_upwards [hb] with i hi
    rw [Prod.fst_sub,map_sub]
    change S3.xyz (flow ..).1 - S3.xyz (model _ _ _).1 + _ = _
    rw [(model_coord _ _ (sub_nonneg.mpr hi.1)).2,sub_smul,one_smul,smul_sub,
      sub_add_sub_cancel]
  · have he := ht.lim (by norm_num) tendsto_const_nhds
    have hs : Icc 0 2.6 ∈ 𝓝 (π/2) :=
      Icc_mem_nhds (by positivity) (by linarith only [Real.pi_le_four])
    have hu := he.tendsto.const_sub π
    rw [show π - π/2 = π/2 from by ring] at hu
    filter_upwards [he.tendsto hs,hu hs] with i hi hj
    rw [Short,Short,Sense.val,Sense.val,one_mul,
      show -1 * (b - (t + π)) = π - (b-t) from by ring]
    exact ⟨hi,hj⟩

lemma halfway (hx : Aim σ n x) (t : Hy ℝ) :
    ∃ y : Hy S3, ∃ w : Hy ℝ, HalfWay g σ n t x (flow g .pos t (t+π) x) y w := by
  obtain ⟨b,hb,hy⟩ := hg.crossing hx t
  obtain ⟨hh,hs⟩ := hg.hit hx hb hy
  refine ⟨_,_,hx,hg.next hx t,hh,(flow g .pos t b x).2,b,?_⟩
  filter_upwards [hg.good,hx.strong.ne,hs] with i hi hn h
  exact ⟨⟨⟨hn,rfl⟩,h.1,rfl⟩,⟨hi.flow_ne _ _ _ hn,hi.flow_comp _ _ _ _ hn⟩,h.2,rfl⟩

end Calm

/-! ## Full cycle -/

omit [Request] [Design] [Scene] in
lemma anchor_zero (σ : Sense) (n : S2) : anchor σ (standard σ n) = 0 := by
  rw [anchor,standard,sub_self,coframe_zero,dotProduct_zero]

lemma anchor_end {v : Hy Space} (hv : Size 0.96 v)
    (hs : Size 1.43 (pack x - pack (standard σ n) - v)) :
    Size 1.43 (anchor σ x + taut (pack (standard σ n)) v) := by
  have hm : Size 0.96 (pack x - pack (standard σ n)) :=
    (hs.mono (by norm_num)).finish hv
  obtain ⟨u,_,hu⟩ := (standard_aim σ n).strong.pack_lim
  have hd : ContDiffAt ℝ 1 tautL (pack u) := cd_taut (sph_ne _)
  have h₁ := (Size.of_lim (hu.map hd.continuousAt)).clm₀ hs
  have h₂ := (hm.symm.vary (by norm_num) hu hd).clm hm
  refine ((h₂.mono (by norm_num : (1.43:ℝ) ≤ _)).sub h₁).congr (.of_forall ?_)
  intro i
  rw [show anchor σ x = tautL (pack x) (pack (standard σ n) - pack x) from rfl,
    ← neg_sub (pack x),map_neg,_root_.sub_apply,
    map_sub _ (_ - _) v,← tautL_apply]
  abel

lemma Calm.travel [FlowTheory] (hg : Calm g) (t : Hy ℝ) (hx : Strong x) :
    Ev (move g t x =
      pack (flow g .pos (t+π) (t+π+π) (flow g .pos t (t+π) x)) - pack x) := by
  filter_upwards [hg.good,hx.ne] with i hi hn
  rw [hi.flow_comp _ _ _ _ hn,move,two_mul,add_assoc]

def PairBlur (g k : Hy Metric) (t : Hy ℝ) : Prop :=
  Blur g k .pos t ∧ Blur g k .neg (t+π)

section
variable [FlowTheory] [ShortTheory] [CutTheory] [GaugeTheory]
  {V V' : Hy Velocity}

lemma InkWall.telescope (hg : InkWall g) (hv : Gentle 0.96 V)
    (hs : Step g V 1.43 t) (n : Hy S2) :
    ∃ y z : Hy S3, ∃ u w : Hy ℝ, Hit .pos n y u ∧ Hit .neg n z w ∧
      Size 1.43 (u * gap g t y + w * gap g (t+π) z +
        taut (pack (standard .pos n)) (V t (standard .pos n))) := by
  have hx := standard_aim .pos n
  obtain ⟨y,u,h₁⟩ := hg.calm.halfway hx t
  obtain ⟨z,w,h₂⟩ := hg.calm.halfway h₁.stop (t+π)
  refine ⟨y,z,u,w,h₁.hit,h₂.hit,?_⟩
  have he := anchor_end (hv.size t hx.strong)
    (σ := .pos) (n := n)
    ((hs hx.strong).congr ((hg.calm.travel t hx.strong).mono fun he => congrArg (· - _) he))
  have ht := (h₁.telescope hg).add (h₂.telescope hg)
  refine ((ht.mono (by norm_num)).add he).congr (.of_forall ?_)
  intro i
  rw [anchor_zero, show - -Sense.pos = Sense.pos from rfl]
  abel

variable {k : Hy Metric}

lemma PairBlur.close (h₁ : PairBlur g k t) (h₂ : PairBlur g k (t+π))
    (hs : Step g V 1.43 t) (hs' : Step k V' 1.43 t) (hx : Aim σ n x) :
    Size 1.25 (V t x - V' t x) := by
  have hg := h₁.1.base.calm
  have hk := h₁.1.alt.calm
  obtain ⟨_,_,hp⟩ := hg.halfway hx t
  obtain ⟨_,_,hq⟩ := hg.halfway hp.stop (t+π)
  have hb := half_length (t+π)
  have hu := hk.strong .pos ⟨half_length t,hx.strong⟩
  have he := (hk.match_flow .pos ⟨hb,hu⟩ ⟨hb,hp.stop.strong⟩ (.refl _) (.refl _)
    (hp.transfer h₁.1 h₁.2)).trans (hq.transfer h₂.1 h₂.2)
  refine ((hs hx.strong).symm.mono (by norm_num)).trans
    (Size.trans ?_ ((hs' hx.strong).mono (by norm_num)))
  refine he.symm.congr ?_
  filter_upwards [hg.travel t hx.strong,hk.travel t hx.strong] with i hg hk
  rw [hg,hk,sub_sub_sub_cancel_right]

end

/-! ## Loop theory -/

open Wave Wave.WStable

lemma Pale.wall [DoubleTheory] {g : Hy Rep} (h : Pale g) : InkWall (doubled g) where
  calm := h.calm
  symmetric := h.even.mono fun h => h.mirror
  cover := by
    obtain ⟨C,hc⟩ := DoubleTheory.bounds 13
    filter_upwards [h.sub.even,h.sub.bound (b := 0.49) (by norm_num [tint]),
      μ_gap C (by norm_num : (0.48:ℝ) < 0.49)] with i hi hb he
    rw [← doubled_bg,← doubled_sub]
    exact (hc.cover hi (fun x hx => (jnorm_mono (by decide)).trans (hb x hx))).mono he.le

lemma Hit.label_dist {w : Hy ℝ} (h : Hit σ n y w) :
    Ev (‖(label y).1 - σ.val • n.1‖ ≤ μ 0.47 ∧ |w - 1| ≤ μ 0.47) := by
  have he : (0.47:ℝ) < 0.48 := by norm_num
  filter_upwards [h.wall,h.heading.le he,h.weight.le he] with i hi hd hw
  rw [label_val hi]
  exact ⟨hd,hw⟩

variable [SecMetric] [OptNorm] {p p' : Hy Prism}

omit [Request] [Design] [Scene] in
lemma label_gap (p : Prism) (t : ℝ) {y : S3} (hy : S3.z y = 0) :
    p.gap t (label y) = gap (doubled p.image) t y := by
  rw [Prism.gap,Prism.cut,Prism.cut,label_polar hy]
  rfl

variable [DoubleTheory] [Ward.DelayTheory] [Delay.API] [GaugeTheory]

lemma Active.blur (h : Active p) (h' : Active p') (hl : Ev (p.Like p' t))
    (u : Hy ℝ) (hu : Ev (u ∈ ({t,t+π} : Set ℝ))) :
    PairBlur (doubled p.image) (doubled p'.image) u := by
  have h₁ := h.pale_image.wall
  have h₂ := h'.pale_image.wall
  refine ⟨⟨h₁,h₂,?_⟩,h₁,h₂,?_⟩
  · filter_upwards [hl,hu] with i hi hj v hv y hy
    simpa only [Prism.cut,label_polar hy,μ] using (hi u hj v hv (label y)).1
  · filter_upwards [hl,hu] with i hi hj v hv y hy
    simpa only [Prism.cut,label_polar hy,μ] using (hi u hj v hv (label y)).2

variable [FlowTheory] [ShortTheory] [TaylorTheory] [Hyp.RealAPI] [Hyp.API]
  [GaugeBridge] [CutTheory]

lemma Active.rigid (h : Active p) (h' : Active p') (hl : Ev (p.Like p' t)) (n : Hy S2) :
    Ev (‖p.a^2 • p.velocity t (1,n.1) - p'.a^2 • p'.velocity t (1,n.1)‖ ≤ μ 1.22) := by
  have ha := h.blur h' hl t (.of_forall fun {_} => mem_insert _ _)
  have hb := h.blur h' hl (t+π) (.of_forall fun {_} => Or.inr rfl)
  exact (ha.close hb (h.step t) (h'.step t) (standard_aim .pos n)).le (by norm_num)

lemma Active.telescope (h : Active p) :
    Ev (∀ (t : ℝ) (n : S2), ∃ (y z : S2) (u v : ℝ),
      dist y n ≤ μ 0.47 ∧ dist z (-n) ≤ μ 0.47 ∧
      |u - 1| ≤ μ 0.47 ∧ |v - 1| ≤ μ 0.47 ∧
      |u * p.gap t y + v * p.gap (t+π) z - p.a^2 * p.action t (1,n.1)| ≤ μ 1.36) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun n => ?_
  obtain ⟨y,z,u,v,hy,hz,he⟩ := h.pale_image.wall.telescope h.speed_gentle (h.step t) n
  filter_upwards [h.models,hy.label_dist,hz.label_dist,hy.wall,hz.wall,
    he.le (a := 1.36) (by norm_num)] with i hm hd hd' hw hw' hg
  rw [Sense.val,one_smul] at hd
  rw [Sense.val,neg_one_smul] at hd'
  refine ⟨label y,label z,u,v,?_,?_,hd.2,hd'.2,?_⟩
  · rw [Subtype.dist_eq,dist_eq_norm]
    exact hd.1
  · rw [Subtype.dist_eq,dist_eq_norm]
    exact hd'.1
  rw [label_gap p _ hw,label_gap p _ hw']
  rw [speed,Pi.smul_apply,Pi.smul_apply,taut_smul,
    p.taut_velocity hm t (sph_ne n),mul_neg] at hg
  exact hg

lemma Active.loop (h : Active p) : Ev p.Loop := by
  have hs : Ev (∀ (t : ℝ) (x : Point), rad x.2 = 1 →
      ‖move (doubled p.image) t x - speed p t x‖ ≤ μ 1.4) :=
    ev_forall.mpr fun t => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (h.step t (Strong.unit hx)).le (by norm_num)
  have he : (0.49:ℝ) < tint := by norm_num [tint]
  have hp := h.pale_image
  filter_upwards [hp.even,h.period,hp.sub.bound he,hp.mild he,
    h.control 0.01 100 (by norm_num),hs,h.telescope] with i hd hp hb hm hc hs ht
  exact ⟨hd,hp,hb,hm,hc.1,hc.2,hs,ht⟩

omit [Request] [Design] [Scene] in
theorem makeLoopTheory : LoopTheory where
  input := input
  loop := ev_forall.mpr fun _ => ev_imp.mpr fun h => Active.loop h
  rigid := ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_imp.mpr fun h => ev_imp.mpr fun h' =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hl => ev_forall.mpr fun n =>
        Active.rigid h h' hl n
  yard := yard

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Spectrum.makeLoopTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum
