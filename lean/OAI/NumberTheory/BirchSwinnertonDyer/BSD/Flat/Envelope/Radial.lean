module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Zoom.Zoom

@[expose] public section
noncomputable section

/-!
# Geometry for the page argument

Work on disjoint pages of a tripod product. Full unit anchor distances
together with the within-page distances force full cross-page distances too.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Envelope
open H Real WithLp
open scoped NNReal

structure Fan (X : Type) where
  page : Fin 3
  base : X
  ht : ℝ≥0

abbrev Star (X : Type) := WithLp 2 (X × Tripod)

variable {K X : Type} [Field K]

namespace Fan

def point (p : Fan X) : Star X :=
  toLp 2 (p.base, Tripod.ray p.page p.ht)

def lift (p : Star X) : Fan X :=
  ⟨p.snd.leg,p.fst,p.snd.rad,p.snd.nonneg⟩

@[simp] lemma point_lift (p : Star X) : (lift p).point = p := by
  change toLp 2 (p.fst, Tripod.ray p.snd.leg p.snd.rad) = p
  rw [Tripod.ray_leg_rad]; rfl

variable [MetricSpace X] [Zero X]

instance : Zero (Fan X) := ⟨⟨0,0,0⟩⟩

instance : Dist (Fan X) := ⟨fun p q => dist p.point q.point⟩

def anchor (i : Fin 3) : Fan X := ⟨i,0,1⟩

def Straight (F : TF (Fan X) K) : Prop :=
  (∀ i x y (a b : ℝ≥0), F.dist ⟨i,x,a⟩ ⟨i,y,b⟩ = √(dist x y ^ 2 + ((a:ℝ) - b)^2)) ∧
  ∀ i j x, F.dist ⟨i,x,0⟩ ⟨j,x,0⟩ = 0

def Full (F : TF (Fan X) K) : Prop :=
  ∀ i j : Fin 3, i ≠ j → F.dist (anchor i) (anchor j) = 2

end Fan

lemma dist_prod {A B : Type} [Dist A] [Dist B] (x y : WithLp 2 (A × B)) :
    dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [prod_dist_eq_add (by norm_num),sqrt_eq_rpow]
  norm_num

lemma dist_sq_prod {A B : Type} [Dist A] [Dist B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [dist_prod, sq_sqrt (by positivity)]

lemma dist_sq_pi {I : Type} {A : I → Type} [Fintype I] [∀ i, Dist (A i)]
    (x y : PiLp 2 A) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  have : dist x y = √(∑ i, dist (x i) (y i) ^ 2) := by
    rw [PiLp.dist_eq_sum (by norm_num),sqrt_eq_rpow]
    norm_num
  rw [this]; exact sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

namespace Fan

variable [MetricSpace X]

lemma dist_eq (p q : Fan X) :
    dist p q = √(dist p.base q.base ^ 2 +
      (if p.page = q.page then (p.ht:ℝ) - q.ht else (p.ht:ℝ) + q.ht)^2) := by
  change dist p.point q.point = _
  rw [dist_prod]
  simp only [point, WithLp.fst, WithLp.snd, ofLp_toLp]
  rw [Tripod.dist_ray _ _ p.ht.coe_nonneg q.ht.coe_nonneg]
  split <;> simp

namespace Straight

variable {F : TF (Fan X) K} (h : Straight F)
include h

lemma vertical (i x a b) :
    F.dist ⟨i,x,a⟩ ⟨i,x,b⟩ = |(a:ℝ)-b| := by
  simp [h.1,sqrt_sq_eq_abs]

lemma up (i j x a b) :
    F.dist ⟨i,x,a⟩ ⟨j,x,b⟩ ≤ (a:ℝ) + b := by
  refine (F.dist_triangle _ ⟨i,x,0⟩ _).trans
    ((add_le_add le_rfl (F.dist_triangle _ ⟨j,x,0⟩ _)).trans ?_)
  simp [h.2,h.vertical]

variable [Zero X] (g : Full F)

lemma anchor_le (i j) : F.dist (anchor i) (anchor j) ≤ 2 :=
  (h.up ..).trans (by norm_num)

include g

lemma diam {i j} (hij : i ≠ j) (t : ℝ≥0) (ht : 1 ≤ (t:ℝ)) :
    (t:ℝ) + t ≤ F.dist ⟨i,0,t⟩ ⟨j,0,t⟩ := by
  have ht' : 0 < (t:ℝ) := by linarith
  have hb k : F.Between (t:ℝ)⁻¹ ⟨k,0,0⟩ ⟨k,0,t⟩ (anchor k) := by
    simp only [TF.Between,anchor,h.vertical]
    rw [NNReal.coe_zero, NNReal.coe_one, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      zero_sub,neg_neg,zero_sub,neg_neg, sub_mul, inv_mul_cancel₀ ht'.ne']
    constructor <;> linarith
  have hd := F.dist_convex ⟨by positivity, inv_le_one_of_one_le₀ ht⟩ (hb i) (hb j)
  rw [h.2, g _ _ hij,mul_zero,zero_add, ← div_eq_inv_mul, le_div_iff₀ ht'] at hd
  linarith

lemma opposite {i j} (hij : i ≠ j) (x : X) (a b : ℝ≥0) :
    F.dist ⟨i,x,a⟩ ⟨j,x,b⟩ = (a:ℝ)+b := by
  apply le_antisymm (h.up ..)
  refine le_of_forall_pos_le_add fun ε he => ?_
  let c := dist 0 x ^ 2 / ε
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hc : dist 0 x ^ 2 = c*ε := (div_mul_cancel₀ _ he.ne').symm
  obtain ⟨t,ht⟩ : ∃ t : ℝ≥0, 1 + c + ((a:ℝ) + b) ≤ t :=
    ⟨⟨_,by positivity⟩,le_rfl⟩
  have ha := a.coe_nonneg
  have hb := b.coe_nonneg
  have bound (k) (s : ℝ≥0) (hs : c + (s:ℝ) ≤ t) :
      F.dist ⟨k,0,t⟩ ⟨k,x,s⟩ ≤ t - (s:ℝ) + ε/2 := by
    rw [h.1,sqrt_le_iff]
    constructor
    · linarith
    · nlinarith only [hc,mul_le_mul_of_nonneg_right hs he.le,sq_nonneg ε]
  linarith only [h.diam g hij t (by linarith), bound i a (by linarith),
    bound j b (by linarith), F.dist_triangle ⟨i,0,t⟩ ⟨i,x,a⟩ ⟨j,0,t⟩,
    F.dist_triangle ⟨i,x,a⟩ ⟨j,x,b⟩ ⟨j,0,t⟩, F.dist_comm ⟨j,0,t⟩ ⟨j,x,b⟩]

lemma cross {i j} (hij : i ≠ j) (x y : X) (a b : ℝ≥0) :
    F.dist ⟨i,x,a⟩ ⟨j,y,b⟩ = √(dist x y^2 + ((a:ℝ) + b)^2) := by
  let d := a+b
  have hd : (d:ℝ) = (a:ℝ) + b := by simp [d]
  rw [← hd]
  have r : 0 ≤ (d:ℝ) := by positivity
  have hm : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  apply le_antisymm
  · refine (F.dist_convex hm (x := ⟨j,x,b⟩) (x' := ⟨j,y,b+d⟩)
      (y := ⟨i,x,a+d⟩) (y' := ⟨i,y,a⟩) ?_ ?_).trans ?_
    · rw [TF.Between,h.opposite g hij.symm,h.opposite g hij.symm,h.vertical,
        NNReal.coe_add, abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · rw [TF.Between,h.vertical,h.opposite g hij.symm,h.opposite g hij.symm,
        NNReal.coe_add, abs_of_nonneg (by linarith)]
      constructor <;> linarith
    · rw [h.1,h.1,NNReal.coe_add b d,NNReal.coe_add a d, sub_add_cancel_left,
        add_sub_cancel_left, neg_sq]
      linarith
  · have h1 : F.Between (1/2) ⟨i,x,a⟩ ⟨i,x,a+d+d⟩ ⟨i,x,a+d⟩ := by
      simp only [TF.Between,h.vertical,NNReal.coe_add]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      constructor <;> linarith
    have h2 : F.Between (1/2) ⟨j,y,b⟩ ⟨i,y,a+d⟩ ⟨i,y,a⟩ := by
      rw [TF.Between,h.opposite g hij.symm,h.opposite g hij.symm,h.vertical,
        NNReal.coe_add, abs_of_nonpos (by linarith)]
      constructor <;> linarith
    have := F.dist_convex hm h1 h2
    rw [h.1, h.1 i x y] at this
    simp only [NNReal.coe_add,add_sub_cancel_left] at this
    linarith only [this]

lemma realizes : F.Realizes := by
  rintro ⟨i,x,a⟩ ⟨j,y,b⟩
  rw [dist_eq]
  dsimp
  by_cases hij : i = j
  · subst j
    rw [h.1,_root_.ite_eq_left rfl]
  · rw [h.cross g hij, _root_.ite_eq_right hij]

end Straight
end Fan
end BSD.Flat.Envelope

/-!
# Radial limits for tensor functionals
-/

namespace BSD.Flat.Envelope
open H Real WithLp _root_.Filter Filter Topology

variable {K X : Type} [Field K]

/-- Existence of a balanced TF realizing the metric. -/
def Provides (K X : Type) [Field K] [NumberField K] [Places K]
    [Dist X] (strong : Prop := False) : Prop :=
  ∃ F : TF X K, F.Realizes ∧ HasBalance strong F

structure Radial [Zero X] [Dist X] (dil : ℝ → X → X) : Prop where
  zero (x) : dist (dil 0 x) 0 = 0
  ray (x : X) {r s} : 0 ≤ r → 0 ≤ s →
    dist (dil r x) (dil s x) = |r-s| * dist x 0
  dist_eq {r} : 0 ≤ r → ∀ x y, dist (dil r x) (dil r y) = r * dist x y

structure Tracks [Zero X] [Dist X] (dil : ℝ → X → X) (F : TF X K) : Prop where
  zero (x) : F.dist (dil 0 x) 0 = 0
  ray (x : X) {r s} : 0 ≤ r → 0 ≤ s →
    F.dist (dil r x) (dil s x) = |r-s| * dist x 0

abbrev Size := Set.Ioi (0:ℝ)

variable {dil : ℝ → X → X} {F : TF X K}

def lens (dil : ℝ → X → X) (F : TF X K) (r : Size) :=
  (F.pull (dil (r:ℝ)⁻¹)).scale r r.property

lemma lens_real (dil : ℝ → X → X) (F : TF X K) (r t) :
    (lens dil F r).real t = (r:ℝ)*F.real (t.push (dil (r:ℝ)⁻¹)) := by simp [lens]

def shrink (dil : ℝ → X → X) (n : ℕ) := dil ((n:ℝ)+1)⁻¹

namespace Tracks
variable [Zero X] [Dist X] (h : Tracks dil F) (ht : F.Triv)
include h ht

lemma zero_le (t : Ten X K) : F.real (t.push (dil 0)) ≤ 0 := by
  let G := F.pull (dil 0)
  have hG : G.Triv := (F.pull_triv _).mpr ht
  have hd (x y) : G.dist x y = 0 := by
    apply le_antisymm _ (G.dist_nonneg ..)
    rw [TF.pull_dist]
    refine (F.dist_triangle _ 0 _).trans ?_
    rw [h.zero, F.dist_comm, h.zero, zero_add]
  have hw s : G.width s = 0 :=
    le_antisymm ((G.width_le_sum s 0).trans (by simp [hd])) (G.width_nonneg s)
  exact (hG.real_bound t t.on_support).trans (by rw [hw, zero_mul])

lemma antitone (t : Ten X K) : Antitone fun r => (lens dil F r).real t := by
  rintro ⟨r,hr⟩ ⟨s,hs⟩ (hrs : r ≤ s)
  change 0 < r at hr; change 0 < s at hs
  have hc : r/s ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hs).mpr hrs⟩
  have hb x : F.Between (r/s) (dil 0 x) (dil r⁻¹ x) (dil s⁻¹ x) := by
    have hi := one_div_le_one_div_of_le hr hrs
    rw [one_div,one_div] at hi
    rw [TF.Between,h.ray _ le_rfl (by positivity),h.ray _ le_rfl (by positivity),
      h.ray _ (by positivity) (by positivity)]
    rw [abs_of_nonpos (sub_nonpos.mpr (by positivity)),
      abs_of_nonpos (sub_nonpos.mpr (by positivity)),abs_of_nonpos (sub_nonpos.mpr hi)]
    constructor <;> apply le_of_eq <;> field_simp <;> ring
  have hu := F.convex_of_between t hc hb
  simp only [lens_real]
  refine (mul_le_mul_of_nonneg_left ((hu.trans (add_le_add
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.2) (h.zero_le ht t)) le_rfl)))
    hs.le).trans ?_
  rw [zero_add,← mul_assoc,mul_div_cancel₀ _ hs.ne']

end Tracks

lemma lens_triv (h : F.Triv) (r : Size) : (lens dil F r).Triv :=
  ((F.pull_triv _).mpr h).scale ..

lemma limit_realizes [Dist X] {I : Type*} {l : Filter I} [l.NeBot] {f : I → TF X K}
    (hl : Tendsto f l (𝓝 F)) (h : ∀ i, (f i).Realizes) : F.Realizes :=
  fun x y => tendsto_nhds_unique_of_eventuallyEq
    (((TF.continuous_dist x y).tendsto _).comp hl) tendsto_const_nhds
    (Eventually.of_forall fun i => h i x y)

lemma limit_homog (hd : ∀ {a b}, 0 ≤ a → 0 ≤ b → ∀ x, dil a (dil b x) = dil (a*b) x)
    {G : TF X K} (hl : Tendsto (lens dil F) atTop (𝓝 G)) :
    G.Homogeneous dil := by
  intro a ha t
  let f (r : Size) : Size := ⟨r/a,div_pos r.property ha⟩
  have hf : Tendsto f atTop atTop := by
    rw [tendsto_atTop]
    intro b
    exact (eventually_ge_atTop (⟨b*a,mul_pos b.property ha⟩ : Size)).mono
      fun r h => (le_div_iff₀ ha).mpr h
  refine tendsto_nhds_unique_of_eventuallyEq (TF.tendsto_real_iff.mp hl (t.push _))
    ((TF.tendsto_real_iff.mp (hl.comp hf) t).const_mul a) (Eventually.of_forall fun r => ?_)
  simp only [lens_real,Ten.push_push,Function.comp_apply,f]
  rw [← mul_assoc,mul_div_cancel₀ _ ha.ne', inv_div, div_eq_inv_mul]
  simp only [hd (inv_nonneg.mpr (le_of_lt (show 0 < (r:ℝ) from r.property))) ha.le]

def natSize (n : ℕ) : Size := ⟨n+1,show 0 < (n:ℝ)+1 by positivity⟩

lemma Tracks.decreasing [Zero X] [Dist X] (h : Tracks dil F) (ht : F.Triv) :
    Zoom.Decreasing (shrink dil) F := by
  intro t m n e
  have hs : natSize m ≤ natSize n :=
    show (m:ℝ)+1 ≤ n+1 from add_le_add (Nat.cast_le.mpr e) le_rfl
  exact h.antitone ht t hs

namespace Radial
variable [Zero X] [Dist X] (h : Radial dil)
include h

lemma tracks (hf : F.Realizes) : Tracks dil F where
  zero x := (hf ..).trans (h.zero x)
  ray x _ _ hr hs := (hf ..).trans (h.ray x hr hs)

lemma lens_realizes (hf : F.Realizes) (r) : (lens dil F r).Realizes := by
  intro x y
  have hr : 0 < (r:ℝ) := r.property
  rw [lens, TF.scale_dist, TF.pull_dist, hf, h.dist_eq (by positivity),
    ← mul_assoc, mul_inv_cancel₀ hr.ne',one_mul]

variable [NumberField K] [Places K]

lemma homog (hd : ∀ {a b}, 0 ≤ a → 0 ≤ b → ∀ x, dil a (dil b x) = dil (a*b) x)
    {b : Prop} (hp : Provides K X b) :
    ∃ G : TF X K, G.Realizes ∧ HasBalance b G ∧ G.Homogeneous dil := by
  obtain ⟨G,hf,hb⟩ := hp
  obtain ⟨H,hl⟩ := Zoom.limit_exists (lens dil G) (lens_triv hb.triv)
    ((h.tracks hf).antitone hb.triv)
  refine ⟨H,limit_realizes hl (h.lens_realizes hf), ?_, limit_homog hd hl⟩
  exact HasBalance.limit (Ultrafilter.of atTop) (hl.mono_left (Ultrafilter.of_le _))
    fun _ => (hb.pull _).scale ..

lemma provides {C : Finset X → ℝ} {R : Rate (.trivial K) C}
    (hr : R.Root) (hb : R.Rich) (ht : ∀ F, R.Exposed F → Tracks dil F)
    (he : R.Exposed F) (hf : F.Realizes) : Provides K X := by
  have hdec G (e : R.Exposed G) := (ht G e).decreasing e.logVal
  obtain ⟨G,hl⟩ := Zoom.limit_exists (Zoom.focus (shrink dil) F)
    (Zoom.focus_triv _ he.logVal) (hdec F he)
  exact ⟨G,limit_realizes hl (fun n => h.lens_realizes hf (natSize n)),
    Zoom.balance hr he hdec hl hb⟩

end Radial

lemma Provides.pull [NumberField K] [Places K] {Y : Type} [Dist X] [Dist Y]
    {b : Prop} (h : Provides K X b) (f : Y → X) (hf : ∀ y z, dist (f y) (f z) = dist y z) :
    Provides K Y b := by
  obtain ⟨G,hg,hb⟩ := h
  exact ⟨G.pull f, fun y z => by rw [TF.pull_dist,hg,hf], hb.pull f⟩

namespace Fan

def scale (dil : ℝ → X → X) (r : ℝ) (p : Fan X) : Fan X :=
  ⟨p.page, dil r p.base, r.toNNReal * p.ht⟩

variable [MetricSpace X] [Zero X]

lemma dist_zero (p : Fan X) :
    dist p 0 = √(dist p.base 0 ^ 2 + (p.ht:ℝ)^2) := by
  change dist p ⟨0,0,0⟩ = _
  simp [dist_eq]

lemma radial (h : Radial dil) : Radial (scale dil) where
  zero x := by simp [dist_zero,scale,h.zero]
  ray x r s hr hs := by
    rw [dist_zero, dist_eq]
    simp only [scale, NNReal.coe_mul,coe_toNNReal _ hr,coe_toNNReal _ hs,
      _root_.ite_true, h.ray x.base hr hs]
    rw [← sub_mul,mul_pow,mul_pow,sq_abs,← mul_add,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  dist_eq {r} hr x y := by
    rw [dist_eq,dist_eq]
    simp only [scale,NNReal.coe_mul,coe_toNNReal _ hr,h.dist_eq hr]
    rw [← mul_sub, ← mul_add, ← apply_ite (r * ·),mul_pow,mul_pow,
      ← mul_add,sqrt_mul (sq_nonneg _),sqrt_sq hr]

lemma Straight.tracks {G : TF (Fan X) K} (hg : Straight G) (h : Radial dil) :
    Tracks (scale dil) G where
  zero x := by
    simp only [scale, toNNReal_zero,zero_mul, dist_eq_zero.mp (h.zero x.base)]
    exact hg.2 ..
  ray x r s hr hs := by
    rw [← (radial h).ray x hr hs, dist_eq]
    simp only [scale,hg.1, _root_.ite_true]

end Fan

variable {B D : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [Fintype D]

lemma space_radial : Radial (X := Space B D) Space.dilate where
  zero x := by
    obtain ⟨P,⟨a,rfl⟩,_⟩ := Pages.two x x
    simp [P.dilate_place le_rfl]
  ray x r s hr hs := by
    obtain ⟨P,⟨a,rfl⟩,_⟩ := Pages.two x x
    rw [P.dilate_place hr, P.dilate_place hs, ← P.place_zero, P.dist_place,P.dist_place,
      dist_eq_norm, ← sub_smul,norm_smul, dist_zero_right, Real.norm_eq_abs]
  dist_eq {r} hr x y := by
    obtain ⟨P,⟨a,rfl⟩,⟨b,rfl⟩⟩ := Pages.two x y
    rw [P.dilate_place hr,P.dilate_place hr,P.dist_place,P.dist_place,
      dist_eq_norm, ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,dist_eq_norm]

omit [Fintype D] in
lemma space_mul {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : Space B D) :
    Space.dilate r (Space.dilate s x) = Space.dilate (r*s) x := by
  obtain ⟨P,⟨a,rfl⟩,_⟩ := Pages.two x x
  rw [P.dilate_place hs,P.dilate_place hr,P.dilate_place (mul_nonneg hr hs), mul_smul]

end BSD.Flat.Envelope

end OAI.NumberTheory.BirchSwinnertonDyer
