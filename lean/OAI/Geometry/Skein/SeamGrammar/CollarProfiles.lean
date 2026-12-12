import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms

/-!
Smooth profiles prescribe how collar coordinates change under placement, composition and reflection.
-/

/-! Normalized smooth layouts for collar placements. -/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

structure CollarProfile extends Manifold.Collars.IncreasingDiffeo where
  low : -1 ≤ fn (-1)
  high : fn 1 ≤ 1

instance : CoeFun CollarProfile fun _ => ℝ → ℝ := ⟨fun p => p.fn⟩

def endpoint : Bool → ℝ | false => -1 | true => 1

namespace CollarProfile

variable (p q : CollarProfile)

def bandMap (x : Band) : Band :=
  ⟨p x.val, p.low.trans_lt (p.strict x.prop.1), (p.strict x.prop.2).trans_le p.high⟩

theorem bandMap_val (x : Band) : (p.bandMap x).val = p x.val := rfl

theorem bandMap_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation p.bandMap :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp p.positive)

theorem bandMap_strict : StrictMono p.bandMap := fun _ _ h => p.strict h

theorem range_bandMap : range p.bandMap = {x | x.val ∈ Ioo (p (-1)) (p 1)} := by
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨p.strict x.prop.1, p.strict x.prop.2⟩
  intro h
  exact ⟨⟨_, (p.maps_Ioo rfl rfl _).mp (by rw [p.right]; exact h)⟩, Subtype.ext (p.right _)⟩

instance : Monoid CollarProfile where
  one := ⟨.refl, le_rfl, le_rfl⟩
  mul a b := ⟨b.trans a.toIncreasingDiffeo, a.low.trans (a.mono b.low),
    (a.mono b.high).trans a.high⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

theorem one_apply (x : ℝ) : (1 : CollarProfile) x = x := rfl

theorem mul_apply (x : ℝ) : (p*q) x = p (q x) := rfl

@[ext] theorem ext {p q : CollarProfile} (h : ∀ x, p x = q x) : p = q := by
  rcases p with ⟨⟨p, _, _, _⟩, _, _⟩
  rcases q with ⟨⟨q, _, _, _⟩, _, _⟩
  obtain rfl : p = q := funext h
  rfl

theorem factor {p q : CollarProfile} (low : p (-1) ≤ q (-1)) (high : q 1 ≤ p 1) :
    ∃ r, p * r = q :=
  ⟨⟨q.trans p.symm,
    (p.left _).symm.le.trans (p.symm.mono low),
    (p.symm.mono high).trans (p.left _).le⟩, ext fun _ => p.right _⟩

def Before : Prop := p 1 ≤ q (-1)

variable {p q} {d : Bool} {a b r s : ℝ}

theorem Before.lt (h : p.Before q) (x y : Band) : p.bandMap x < q.bandMap y :=
  (p.strict x.prop.2).trans (lt_of_le_of_lt h (q.strict y.prop.1))

theorem Before.stretch (h : p.Before q) (t : CollarProfile) :
    (t*p).Before (t*q) := t.mono h

theorem Before.inset (h : p.Before q) (t u : CollarProfile) :
    (p*t).Before (q*u) := (p.mono t.high).trans (le_trans h (q.mono u.low))

/-- Germ affine at tip d, sending it to b, slope r. -/
def AffineAtEnd (p : CollarProfile) (d : Bool) (b r : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (endpoint d), p x - b = r * (x - endpoint d)

abbrev FixesEnd (p : CollarProfile) (d : Bool) (r : ℝ) : Prop :=
  p.AffineAtEnd d (endpoint d) r

theorem AffineAtEnd.endpoint_eq (h : p.AffineAtEnd d b r) : p (endpoint d) = b :=
  sub_eq_zero.mp (by simpa using h.self_of_nhds)

theorem AffineAtEnd.tendsto (h : p.AffineAtEnd d b r) : Tendsto p (𝓝 (endpoint d)) (𝓝 b) :=
  h.endpoint_eq ▸ p.continuous.continuousAt

theorem AffineAtEnd.mul (hp : p.AffineAtEnd d b r) (hq : q.FixesEnd d s) :
    (p*q).AffineAtEnd d b (r*s) := by
  filter_upwards [hq.tendsto hp, hq] with x hx hx'
  rw [mul_apply, hx, hx', mul_assoc]

theorem FixesEnd.of_mul (hp : p.AffineAtEnd d b r) (h : (p*q).AffineAtEnd d b (r*s))
    (hr : r ≠ 0) : q.FixesEnd d s := by
  have ht := h.endpoint_eq
  rw [mul_apply, ← hp.endpoint_eq] at ht
  have hq : Tendsto q (𝓝 (endpoint d)) (𝓝 (endpoint d)) := by
    nth_rw 2 [← p.inj ht]; exact q.continuous.continuousAt
  unfold FixesEnd AffineAtEnd
  filter_upwards [hq hp, h] with x hx hx'
  rw [mul_apply, hx, mul_assoc] at hx'
  exact mul_left_cancel₀ hr hx'

theorem fixesEnd_one (d : Bool) : (1 : CollarProfile).FixesEnd d 1 :=
  Eventually.of_forall fun _ => (one_mul _).symm

theorem fixesEnd_one_iff (p : CollarProfile) (d : Bool) :
    p.FixesEnd d 1 ↔ p.fn =ᶠ[𝓝 (endpoint d)] id := by
  simp [FixesEnd, AffineAtEnd, EventuallyEq]

theorem exists_affineAtEnd (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hr : 0 < r) (hs : 0 < s) :
    ∃ p : CollarProfile, p.AffineAtEnd false a r ∧ p.AffineAtEnd true b s := by
  let f := Manifold.Collars.IncreasingDiffeo.affine r (a+r) hr
  let g := Manifold.Collars.IncreasingDiffeo.affine s (b-s) hs
  have hf : f (-1) = a := by dsimp [f, Manifold.Collars.IncreasingDiffeo.affine]; ring
  have hg : g 1 = b := by dsimp [g, Manifold.Collars.IncreasingDiffeo.affine]; ring
  obtain ⟨p, l, u, hl, hu, hp, hq⟩ := f.splice g (show (-1 : ℝ) < 1 by norm_num)
    (by rw [hf, hg]; exact hab)
  refine ⟨⟨p,by rw [hp _ hl.le,hf]; exact ha,
    by rw [hq _ hu.le,hg]; exact hb⟩, ?_, ?_⟩
  · filter_upwards [eventually_lt_nhds hl] with x hx
    change p x - a = r * (x - -1)
    rw [hp _ hx.le]
    dsimp [f, Manifold.Collars.IncreasingDiffeo.affine]; ring
  filter_upwards [eventually_gt_nhds hu] with x hx
  change p x - b = s * (x - 1)
  rw [hq _ hx.le]
  dsimp [g, Manifold.Collars.IncreasingDiffeo.affine]; ring

end CollarProfile

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter

def contractProfile : CollarProfile where
  fn x := 3/4*x
  smooth := by fun_prop
  speed := fun _ => by rw [deriv_const_mul_field,deriv_id'']; norm_num
  onto y := ⟨4/3*y, by dsimp; ring⟩
  low := by norm_num
  high := by norm_num

def halfProfile (b : Bool) : CollarProfile where
  fn x := (x + endpoint b)/2
  smooth := by fun_prop
  speed := fun x => by rw [deriv_div_const,deriv_add_const,deriv_id'']; norm_num
  onto y := ⟨2*y - endpoint b, by dsimp; ring⟩
  low := by cases b <;> norm_num [endpoint]
  high := by cases b <;> norm_num [endpoint]

lemma contractProfile_apply (x) : contractProfile x = 3/4*x := rfl

lemma halfProfile_apply (b x) : halfProfile b x = (x + endpoint b)/2 := rfl

lemma halfProfile_fixesEnd (b) : (halfProfile b).FixesEnd b (1/2) :=
  Eventually.of_forall fun x => by rw [halfProfile_apply]; ring

lemma halfProfile_before : (halfProfile false).Before (halfProfile true) := by
  unfold CollarProfile.Before
  norm_num [halfProfile_apply, endpoint]

lemma halfProfile_neg (b x) : halfProfile (!b) (-x) = -halfProfile b x := by
  cases b <;> simp only [halfProfile_apply, Bool.not_false, Bool.not_true, endpoint] <;> ring

lemma west_coord (x : Band) : contractProfile (halfProfile false x.val) ∈ Ioo (-(3/4)) 0 := by
  rw [contractProfile_apply, halfProfile_apply, endpoint]
  constructor <;> linarith [x.prop.1, x.prop.2]

lemma east_coord (x : Band) : contractProfile (halfProfile true x.val) ∈ Ioo 0 (3/4) := by
  rw [contractProfile_apply, halfProfile_apply, endpoint]
  constructor <;> linarith [x.prop.1, x.prop.2]

def deep : Bool → Band → OpenUnit
  | false, x => ⟨-contractProfile (halfProfile false x.val),
      by obtain ⟨l,r⟩ := west_coord x; constructor <;> linarith⟩
  | true, x => ⟨contractProfile (halfProfile true x.val),
      (east_coord x).1,(east_coord x).2.trans (by norm_num)⟩

lemma deep_false (x) : (deep false x).val = -contractProfile (halfProfile false x.val) := rfl

lemma deep_true (x) : (deep true x).val = contractProfile (halfProfile true x.val) := rfl

lemma deep_val (b x) : (deep b x).val = |contractProfile (halfProfile b x.val)| := by
  cases b
  · exact (abs_of_neg (west_coord x).2).symm
  exact (abs_of_pos (east_coord x).1).symm

lemma deep_lt (b x) : (deep b x).val < 3/4 := by
  cases b
  · rw [deep_false]; linarith [(west_coord x).1]
  exact (east_coord x).2

lemma deep_reflect (b x) : deep (!b) (Band.reflect x) = deep b x := by
  apply Subtype.ext
  rw [deep_val, deep_val, show (Band.reflect x).val = -x.val from rfl, halfProfile_neg,
    contractProfile_apply, mul_neg, abs_neg]
  rfl

lemma deep_inj (b) : Function.Injective (deep b) := by
  intro x y h
  have e := congrArg Subtype.val h
  cases b
  · rw [deep_false, deep_false, neg_inj] at e
    exact Subtype.ext ((halfProfile _).inj (contractProfile.inj e))
  · exact Subtype.ext ((halfProfile _).inj (contractProfile.inj e))

lemma positive_deep_true :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.openIntervalOrientation (deep true) :=
  Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (contractProfile * halfProfile true).positive)

lemma positive_deep_false :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.openIntervalOrientation.neg (deep false) :=
  Manifold.Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective
    ((Manifold.Orientation.positive_band_val.comp (contractProfile *
            halfProfile false).positive).comp
      (Manifold.Orientation.negative_real (f := fun x => -x) (by fun_prop) (by simp)))

lemma range_deep (b) : range (deep b) = {t | t.val < 3/4} := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩; exact deep_lt b x
  intro h
  change t.val < _ at h
  have l := t.prop.1
  let x : Band := ⟨8/3*t.val - 1, by constructor <;> linarith⟩
  have e : deep true x = t := by
    apply Subtype.ext
    rw [deep_true, contractProfile_apply, halfProfile_apply, endpoint]
    dsimp [x]
    ring
  cases b
  · exact ⟨_, (deep_reflect true x).trans e⟩
  · exact ⟨_, e⟩

end

end OAI.Geometry.Skein.SeamGrammar

/-! Strip under reflection. -/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

open Manifold.Gluing Filter _root_.Topology

lemma endpoint_not (d : Bool) : endpoint (!d) = -endpoint d := by cases d <;> simp [endpoint]

namespace CollarProfile
variable (p q : CollarProfile)

def reversal : CollarProfile where
  fn x := -p (-x)
  smooth := (p.smooth.comp contDiff_id.neg).neg
  speed x := by simpa [deriv_comp_neg] using p.speed (-x)
  onto y := by
    obtain ⟨x, e⟩ := p.onto (-y)
    exact ⟨-x, by change -p (- -x) = y; rw [neg_neg, e, neg_neg]⟩
  low := by simpa using p.high
  high := by simpa using neg_le_neg p.low

lemma reversal_apply (x) : p.reversal x = -p (-x) := rfl

lemma reversal_neg (x) : p.reversal (-x) = -p x := by
  rw [reversal_apply, neg_neg]

lemma bandMap_reversal (x) :
    p.reversal.bandMap (Band.reflect x) = Band.reflect (p.bandMap x) :=
  Subtype.ext (p.reversal_neg _)

lemma reversal_reversal : p.reversal.reversal = p :=
  ext fun x => by rw [reversal_apply,reversal_neg,neg_neg]

lemma reversal_mul : (p*q).reversal = p.reversal * q.reversal :=
  ext fun x => by rw [reversal_apply,mul_apply,mul_apply,q.reversal_apply,p.reversal_neg]

variable {p q} {d : Bool} {b r : ℝ}

lemma Before.reversal (h : p.Before q) : q.reversal.Before p.reversal := by
  unfold Before
  rw [reversal_neg, reversal_apply]
  exact neg_le_neg h

lemma AffineAtEnd.reversal (h : p.AffineAtEnd d b r) : p.reversal.AffineAtEnd (!d) (-b) r := by
  have ht : Tendsto (fun x : ℝ => -x) (𝓝 (endpoint (!d))) (𝓝 (endpoint d)) := by
    simpa [ContinuousAt, endpoint_not] using continuous_neg.continuousAt (x := endpoint (!d))
  filter_upwards [ht.eventually h] with x hx
  rw [endpoint_not, reversal_apply]
  linarith

lemma FixesEnd.reversal (h : p.FixesEnd d r) : p.reversal.FixesEnd (!d) r := by
  unfold FixesEnd; rw [endpoint_not]
  exact AffineAtEnd.reversal h

end CollarProfile

lemma reversal_halfProfile (d) : (halfProfile d).reversal = halfProfile (!d) :=
  CollarProfile.ext fun x => by rw [CollarProfile.reversal_apply,halfProfile_apply,halfProfile_apply,endpoint_not]; ring

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

@[ext] structure SideAttachment (b : Bool) where
  profile : CollarProfile
  intervalProfile : CollarProfile
  fixesEnd : profile.FixesEnd b 1
  order : if b then intervalProfile.Before profile else profile.Before intervalProfile

lemma SideAttachment.west (s : SideAttachment false) : s.profile.Before s.intervalProfile := s.order

lemma SideAttachment.east (s : SideAttachment true) : s.intervalProfile.Before s.profile := s.order

def SideAttachment.reversal {b} (s : SideAttachment b) : SideAttachment (!b) where
  profile := s.profile.reversal
  intervalProfile := s.intervalProfile.reversal
  fixesEnd := CollarProfile.FixesEnd.reversal s.fixesEnd
  order := by
    cases b
    · exact s.west.reversal
    · exact s.east.reversal

@[ext] structure ClosingLayout where
  profiles : Bool → CollarProfile
  intervalProfile : CollarProfile
  fixesEnd (b) : (profiles b).FixesEnd b (1/2)
  west : (profiles false).Before intervalProfile
  east : intervalProfile.Before (profiles true)

lemma ClosingLayout.before (s : ClosingLayout) : (s.profiles false).Before (s.profiles true) :=
  le_trans s.west (le_trans (s.intervalProfile.mono (by norm_num)) s.east)

end

end OAI.Geometry.Skein.SeamGrammar
