import OAI.Geometry.Manifold.Collars.ComplementCompression
import OAI.Geometry.Skein.FramedFamily.AngularVelocity

/-!
Twists and angular coordinates describe embeddings of annular ends in tori. Varying the attachment
profiles gives isotopic embeddings.
-/

/-! ## Stack isotopy for three slope annuli -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open TorusGluing TangentOrientation
open Surface (smoothCircle)
open Skein.FramedFamily Skein.FramedCurve PlanarIsotopy ExoticSphere.PageFibration

namespace AnnulusInTorus

private lemma peel {a b c} {A : OpenManifold a} {B : OpenManifold b} {C : OpenManifold c}
    {f : A.X → B.X} {g : B.X → C.X} {x}
    (e : LocalDiffeoAt A B f x) (h : SmoothAt A C (g ∘ f) x) :
    SmoothAt B C g (f x) := by
  have k : SmoothAt A C (g ∘ f) (e.inv (f x)) := by rwa [e.at_inv]
  exact (k.comp e.localDiffeoAt_inv.smoothAt).congr (e.right.mono fun _ r => congrArg g r)

private lemma band_smoothAt {n} {A : OpenManifold n} {f : A.X → Band} {x}
    (h : SmoothAt A R (Subtype.val ∘ f) x) : SmoothAt A openBand f x :=
  let e : LocalDiffeoAt openBand R Subtype.val (f x) := Orientation.positive_band_val.regular _
  (e.localDiffeoAt_inv.smoothAt.comp h).congr
    ((h.continuous.eventually e.right).mono fun _ r => Subtype.ext r)

private lemma val_smoothAt {n} {A : OpenManifold n} {f : A.X → Band} {x}
    (h : SmoothAt A openBand f x) : SmoothAt A R (Subtype.val ∘ f) x :=
  (LocalDiffeoAt.smoothAt (Orientation.positive_band_val.regular _)).comp h

private def smoothBlend (a b t : ℝ) :=
  (1 - Real.smoothTransition t)*a + Real.smoothTransition t*b

private lemma smoothBlend_smoothAt {n} {A : OpenManifold n} {x} {u : A.X → ℝ} {a b : ℝ}
    (h : SmoothAt A R u x) :
    SmoothAt A R (smoothBlend a b ∘ u) x :=
  (smoothAt_real (f := smoothBlend a b)
    (by unfold smoothBlend; fun_prop)).comp h

private lemma smoothBlend_mem {s} (hs : Convex ℝ s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (t) : smoothBlend a b t ∈ s :=
  hs ha hb (sub_nonneg.mpr (Real.smoothTransition.le_one t))
    (Real.smoothTransition.nonneg t) (by ring)

@[ext]
structure ReversedHeight where
  speed : ℝ
  shift : ℝ
  pos : 0 < speed
  bounds : ∀ w : Band, shift - speed*w.val ∈ Ioo (-1) 1

namespace ReversedHeight
variable (d : ReversedHeight)

def height (w : Band) : Band :=
  ⟨_, d.bounds w⟩

lemma neg :
    Orientation.PreservesOrientation Orientation.bandOrientation Orientation.bandOrientation.neg
      d.height :=
  Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective (Orientation.positive_band_val.comp <|
    Orientation.negative_real (f := fun x => d.shift - d.speed*x) (by fun_prop)
      (by intro; simpa using d.pos))

lemma inj : Injective d.height := by
  intro x y e
  exact Subtype.ext ((mul_right_inj' d.pos.ne').mp
    (sub_right_injective (congrArg Subtype.val e)))

def mix (e : ReversedHeight) (t : ℝ) : ReversedHeight where
  speed := smoothBlend d.speed e.speed t
  shift := smoothBlend d.shift e.shift t
  pos := smoothBlend_mem (convex_Ioi _) d.pos e.pos t
  bounds w := by
    convert smoothBlend_mem (convex_Ioo ..) (d.bounds w) (e.bounds w) t using 1
    unfold smoothBlend; ring

lemma mix_zero (e) : d.mix e 0 = d := by
  ext <;> simp [ReversedHeight.mix, smoothBlend]

lemma mix_one (e) : d.mix e 1 = e := by
  ext <;> simp [ReversedHeight.mix, smoothBlend]

lemma mix_self (t) : d.mix d t = d := by
  ext <;> simp only [ReversedHeight.mix, smoothBlend] <;> ring

lemma smoothAt {n} {A : OpenManifold n} (e : ReversedHeight) {x} {u : A.X → ℝ} {w : A.X → Band}
    (hu : SmoothAt A R u x) (hw : SmoothAt A openBand w x) :
    SmoothAt A openBand (fun y => (d.mix e (u y)).height (w y)) x :=
  band_smoothAt ((smoothBlend_smoothAt hu).sub ((smoothBlend_smoothAt hu).mul (val_smoothAt hw)))

end ReversedHeight

@[ext]
structure AngleProfile where
  a : ℝ
  center : ℝ
  b : ℝ
  shear : ℝ
  good : a ∈ Ioc 0 (1/2)

namespace AngleProfile
variable (p : AngleProfile)

def offset (y : Band) := spin (p.a*y.val + p.center)

def aim (z : Circle × Band) :=
  (spin (p.b*z.2.val + p.shear) * z.1, p.offset z.2)

lemma mem (y : Band) :
    p.a*y.val + p.center ∈ Ioo (p.center - p.a) (p.center + p.a) := by
  constructor
  · linarith [mul_lt_mul_of_pos_left y.prop.1 p.good.1]
  · linarith [mul_lt_mul_of_pos_left y.prop.2 p.good.1]

lemma mem' (y : Band) :
    p.a*y.val + p.center ∈ Ico (p.center - p.a) (p.center - p.a + 1) :=
  ⟨(p.mem y).1.le, (p.mem y).2.trans_le (by linarith [p.good.2])⟩

lemma offset_injective : Injective p.offset := by
  intro x y e
  have h := (spin_bijIco _).injOn (p.mem' x) (p.mem' y) e
  exact Subtype.ext ((mul_right_inj' p.good.1.ne').mp (add_right_cancel h))

lemma inj : Injective p.aim := by
  rintro ⟨x, y⟩ ⟨z, w⟩ e
  have h : y = w := p.offset_injective (congrArg Prod.snd e)
  subst w
  exact Prod.ext (mul_left_cancel (congrArg Prod.fst e)) rfl

lemma positive : Orientation.PreservesOrientation annulus.orientation torus.orientation p.aim := by
  have q :
      Orientation.PreservesOrientation Orientation.bandOrientation Orientation.circleOrientation
        p.offset :=
    (Orientation.positive_band_val.comp (Orientation.positive_real (f := fun y => p.a*y + p.center)
      (by fun_prop) (by intro; simpa using p.good.1))).comp spin_positive
  refine Orientation.positive_of ?_
  rintro ⟨x, y⟩
  refine Orientation.positiveAt_skew_left (u := Orientation.circleOrientation)
    (u' := Orientation.circleOrientation) (B := openBand)
    (G := fun z => spin (p.b*z.2.val + p.shear) * (z.1 : Circle))
    ?_ ((Orientation.positive_rotation (spin (p.b*y.val + p.shear))).pointwise _) (q.pointwise _)
  exact (((smoothAt_const (B := R) p.b).mul (val_smoothAt smoothAt_snd)).add
    (smoothAt_const _)).wrap.mulCirc smoothAt_fst

def mix (q : AngleProfile) (t : ℝ) : AngleProfile where
  a := smoothBlend p.a q.a t
  center := smoothBlend p.center q.center t
  b := smoothBlend p.b q.b t
  shear := smoothBlend p.shear q.shear t
  good := smoothBlend_mem (convex_Ioc ..) p.good q.good t

lemma mix_zero (q) : p.mix q 0 = p := by
  ext <;> simp [AngleProfile.mix, smoothBlend]

lemma mix_one (q) : p.mix q 1 = q := by
  ext <;> simp [AngleProfile.mix, smoothBlend]

lemma mix_self (t) : p.mix p t = p := by
  ext <;> simp only [AngleProfile.mix, smoothBlend] <;> ring

lemma smoothAt {n} {A : OpenManifold n} (q : AngleProfile) {x} {u : A.X → ℝ}
    {z : A.X → Circle × Band} (hu : SmoothAt A R u x)
    (hz : SmoothAt A annulus.toOpenManifold z x) :
    SmoothAt A torus.toOpenManifold (fun y => (p.mix q (u y)).aim (z y)) x :=
  ((((smoothBlend_smoothAt hu).mul (val_smoothAt hz.snd)).add
        (smoothBlend_smoothAt hu)).wrap.mulCirc hz.fst).pair
    (((smoothBlend_smoothAt hu).mul (val_smoothAt hz.snd)).add (smoothBlend_smoothAt hu)).wrap

end AngleProfile

structure NegativeTorusMap where
  twist : TorusMatrix
  sign : twist.det = -1

namespace NegativeTorusMap
variable (m : NegativeTorusMap)

lemma neg :
    Orientation.PreservesOrientation torus.orientation torus.orientation.neg m.twist.act := by
  have h := (Orientation.negative_turn (P := m.twist) (by rw [m.sign]; decide)).neg
  have k : Orientation.torusOrientation = torus.orientation.neg := rfl
  simpa only [k, AtlasOrientation.neg_neg] using h

def insert (p : AngleProfile) (d : ReversedHeight) :
    OrientedEmbedding (slab annulus) (slab torus) where
  f := Prod.map (m.twist.act ∘ p.aim) d.height
  inj := (m.twist.diffeomorph.injective.comp p.inj).prodMap d.inj
  preservesOrientation := by
    have q := (p.positive.comp m.neg).prod d.neg
    rwa [Orientation.rightFirst_neg_left, Orientation.rightFirst_neg_right,
        AtlasOrientation.neg_neg,
      ← slab_dir, ← slab_dir] at q

lemma smoothAt (p q : AngleProfile) (d e : ReversedHeight) (z) :
    SmoothAt (R.prod (slab annulus).toOpenManifold) (slab torus).toOpenManifold
      (fun y => (m.insert (p.mix q y.1) (d.mix e y.1)).f y.2) z :=
  ((LocalDiffeoAt.smoothAt (m.neg.regular _)).comp (p.smoothAt q smoothAt_fst
        smoothAt_snd.fst)).pair
    (d.smoothAt e smoothAt_fst smoothAt_snd.snd)

end NegativeTorusMap

def leg : Fin 3 → Fin 2 := ![0, 1, 1]

variable (m : Fin 2 → NegativeTorusMap) (p : Fin 3 → AngleProfile) (d : Fin 3 → ReversedHeight)

def DisjointAngles : Prop := ∀ x y, (p 1).offset x ≠ (p 2).offset y

def DisjointHeights : Prop := ∀ x y, (d 1).height x ≠ (d 2).height y

def piece (i : Fin 3) : OrientedEmbedding (slab annulus) (slab torus) :=
  (m (leg i)).insert (p i) (d i)

lemma images_ne (h : DisjointAngles p ∨ DisjointHeights d) (x y) :
    (piece m p d 1).f x ≠ (piece m p d 2).f y := by
  intro e
  rcases h with h | h
  · exact h x.1.2 y.1.2 (congrArg Prod.snd
      ((m 1).twist.diffeomorph.injective (congrArg Prod.fst e)))
  · exact h x.2 y.2 (congrArg Prod.snd e)

lemma leg_eq (h : DisjointAngles p ∨ DisjointHeights d) {i j} (l : leg i = leg j) {x y}
    (e : (piece m p d i).f x = (piece m p d j).f y) :
    i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction | skip
  · exact False.elim (images_ne m p d h _ _ e)
  · exact False.elim (images_ne m p d h _ _ e.symm)

def embedding (h : DisjointAngles p ∨ DisjointHeights d) :
    OrientedEmbedding (slab threeAnnuli) twoTorusBands where
  f z := (leg z.1.1, (piece m p d z.1.1).f (z.1.2, z.2))
  inj := by
    rintro ⟨⟨i, x⟩, u⟩ ⟨⟨j, y⟩, v⟩ e
    obtain ⟨l, e'⟩ := Prod.mk.inj e
    cases leg_eq m p d h l e'
    cases (piece m p d i).inj e'
    rfl
  preservesOrientation := by
    refine Orientation.positive_of ?_
    rintro ⟨⟨i, x⟩, u⟩
    exact ((sweep (annulusInclusion i)).preservesOrientation.pointwise (x, u)).of_comp_right
      (((piece m p d i).preservesOrientation.comp (torusBandInclusion (leg i)).preservesOrientation).pointwise _)

lemma embedding_congr {p' d'} (ep : p = p') (ed : d = d') (h h') :
    embedding m p d h = embedding m p' d' h' := by
  cases ep; cases ed; rfl

variable {p d}

lemma mix {q : Fin 3 → AngleProfile} {e : Fin 3 → ReversedHeight}
    {h : DisjointAngles p ∨ DisjointHeights d} {k : DisjointAngles q ∨ DisjointHeights e}
    (r : ∀ t, DisjointAngles (fun i => (p i).mix (q i) t) ∨ DisjointHeights
        (fun i => (d i).mix (e i) t)) :
    IsotopicEmbedding (embedding m p d h) (embedding m q e k) := by
  refine ⟨fun t => embedding m _ _ (r t), ?_, ?_, SmoothAt.global ?_⟩
  · exact embedding_congr _ _ _ (funext fun i => AngleProfile.mix_zero ..)
      (funext fun i => ReversedHeight.mix_zero ..) ..
  · exact embedding_congr _ _ _ (funext fun i => AngleProfile.mix_one ..)
      (funext fun i => ReversedHeight.mix_one ..) ..

  rintro ⟨t, ⟨i, x⟩, u⟩
  apply peel (localDiffeoAt_id (A := R) (x := t) |>.prod
      ((sweep (annulusInclusion i)).preservesOrientation.regular (x, u)))
  exact (LocalDiffeoAt.smoothAt ((torusBandInclusion (leg i)).preservesOrientation.regular _)).comp
    ((m (leg i)).smoothAt (p i) (q i) (d i) (e i) (t, x, u))

lemma exchange {q : Fin 3 → AngleProfile} {e : Fin 3 → ReversedHeight}
    (h : DisjointAngles p) (k : DisjointHeights e) :
    IsotopicEmbedding (embedding m p d (.inl h)) (embedding m q e (.inr k)) := by
  apply IsotopicEmbedding.trans (j := embedding m p e (.inr k))
  · apply mix
    intro t
    simp only [AngleProfile.mix_self]
    exact .inl h
  · apply mix
    intro t
    simp only [ReversedHeight.mix_self]
    exact .inr k

def standard : AngleProfile where
  a := (2*Real.pi)⁻¹
  center := 0
  b := 0
  shear := 0
  good := ⟨by positivity, by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.two_le_pi])⟩

lemma aim (x y) : standard.aim (x, y) = (x, Circle.exp y.val) := by
  simp only [standard, AngleProfile.aim, AngleProfile.offset, zero_mul, add_zero, spin_zero,
    one_mul]
  rw [spin]
  rw [mul_inv_cancel_left₀ (by positivity : 2*Real.pi ≠ 0)]

def whole : ReversedHeight where
  speed := 1
  shift := 0
  pos := by norm_num
  bounds w := by obtain ⟨_,_⟩ := w.prop; constructor <;> linarith

def firstReversedHeight : ReversedHeight where
  speed := 1/2
  shift := 1/2
  pos := by norm_num
  bounds w := by obtain ⟨_,_⟩ := w.prop; constructor <;> linarith

def secondReversedHeight : ReversedHeight where
  speed := 1/2
  shift := -1/2
  pos := by norm_num
  bounds w := by obtain ⟨_,_⟩ := w.prop; constructor <;> linarith

def stack : Fin 3 → ReversedHeight := ![whole, firstReversedHeight, secondReversedHeight]

lemma disjointHeights : DisjointHeights stack := by
  intro x y e
  have h : 1/2-1/2*x.val = -1/2-1/2*y.val := congrArg Subtype.val e
  linarith [x.prop.2, y.prop.1]

def NegativeTorusMap.annulusAttachment (m : NegativeTorusMap) : AnnulusAttachment where
  twist := m.twist
  neg := m.sign
  embedding := m.insert standard whole
  angle_eq x y w := ⟨congrArg m.twist.act (aim x y), by
    change 0-1*w.val = -w.val
    ring⟩

def annulusAttachments : AnnulusAttachments where
  one := (m 0).annulusAttachment
  two := (m 1).annulusAttachment
  embedding := embedding m (fun _ => standard) stack (.inr disjointHeights)
  front _ _ := rfl
  mid z w := by
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    change 1/2-1/2*w.val = 0-1*((w.val-1)/2)
    ring
  upper_apply z w := by
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    change -1/2-1/2*w.val = 0-1*((w.val+1)/2)
    ring

lemma annulusAttachments_isotopic (h : DisjointAngles p) :
    IsotopicEmbedding (embedding m p d (.inl h)) (annulusAttachments m).embedding :=
  exchange m h disjointHeights

end AnnulusInTorus

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-! Exact cuff law of the cabling suspension. -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open TorusGluing Skein.FramedCurve PlanarIsotopy ExoticSphere.PageFibration AnnulusInTorus
open ExoticSphere.Pages.PlanarCurves (cuff)

namespace AttachmentCoordinates

def basis : Fin 2 → TorusMatrix := ![TorusMatrix.midpointReflection, TorusMatrix.swap]

/-- Slot angles in regular-frame coordinates. -/
def raw (i : Fin 3) (θ : Circle) (t : ℝ) :=
  ![(spin (t/2)*θ, (θ^2)⁻¹), (spin (t/2), θ⁻¹), (-spin (t/2), θ⁻¹)] i

def angleMap (i : Fin 3) (θ : Circle) (t : ℝ) :=
  ![((spin (t/2))⁻¹*θ⁻¹, spin t), (θ⁻¹, spin (t/2)), (θ⁻¹, -spin (t/2))] i

lemma send (i θ t) :
    (basis (leg i)).act (angleMap i θ t) = raw i θ t := by
  have h : spin t = spin (t/2)*spin (t/2) := by rw [← spin_add]; ring_nf
  fin_cases i <;>
    simp [basis, leg, TorusMatrix.act, TorusMatrix.midpointReflection, TorusMatrix.swap, angleMap,
        raw, h]
  constructor
  · exact mul_comm ..
  · rw [mul_comm (spin (t/2))⁻¹]
    first | rw [mul_pow]
    group

lemma angleMap_cover (j : Fin 2) (p : Circle × Circle) :
    ∃ i, leg i = j ∧ ∃ θ t, angleMap i θ t = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨t, rfl⟩ := spin_surj y
  fin_cases j
  · refine ⟨0, rfl, (spin (t/2)*x)⁻¹, t, Prod.ext ?_ rfl⟩
    change (spin (t/2))⁻¹ * ((spin (t/2)*x)⁻¹)⁻¹ = x
    rw [inv_inv, inv_mul_cancel_left]
  · refine ⟨1, rfl, x⁻¹, t*2, Prod.ext (inv_inv x) ?_⟩
    change spin (t*2/2) = spin t
    rw [mul_div_cancel_right₀ t (by norm_num : (2 : ℝ) ≠ 0)]

def angleProfile : Fin 3 → AngleProfile :=
  ![ ⟨3/8, 1/2, -3/16, -1/4, by constructor <;> norm_num⟩,
     ⟨3/16, 1/4, 0, 0, by constructor <;> norm_num⟩,
     ⟨3/16,3/4,0,0,by constructor <;> norm_num⟩ ]

lemma angleProfile_angleMap (i) (x : Circle) (y : Band) :
    (angleProfile i).aim (x, y) = angleMap i x⁻¹ (3*y.val/8+1/2) := by
  have k (z : Circle) : -z = spin (1/2)*z := by
    rw [spin_half]
    exact Subtype.ext (neg_one_mul (z : ℂ)).symm
  fin_cases i <;>
    simp [angleProfile, AngleProfile.aim, AngleProfile.offset, angleMap, k, spin_zero, ← spin_add, ← spin_neg] <;>
    ring_nf
  trivial

lemma disjointAngles : DisjointAngles angleProfile := by
  intro x y
  obtain ⟨_, _⟩ := x.prop
  obtain ⟨_, _⟩ := y.prop
  change spin (3/16*x.val+1/4) ≠ spin (3/16*y.val+3/4)
  exact spin_ne (by linarith) (by linarith)

def heightProfile : ReversedHeight where
  speed := 1/4
  shift := -15/32
  pos := by norm_num
  bounds w := by obtain ⟨_,_⟩ := w.prop; constructor <;> linarith

variable (k : Fin 2 → ℤ)

def negativeTorusMap (j : Fin 2) : NegativeTorusMap where
  twist := TorusMatrix.shear (-k j) * basis j
  sign := by
    fin_cases j <;> simp [TorusMatrix.det, TorusMatrix.shear, basis, TorusMatrix.midpointReflection, TorusMatrix.swap]

def twistedAngleMap (i θ t) :=
  (TorusMatrix.shear (-k (leg i))).act (raw i θ t)

lemma twistedAngleMap_eq (i θ t) :
    twistedAngleMap k i θ t = (negativeTorusMap k (leg i)).twist.act (angleMap i θ t) := by
  rw [twistedAngleMap, ← send, ← TorusMatrix.mul_act]
  rfl

lemma twistedAngleMap_cover (j : Fin 2) (p : Circle × Circle) :
    ∃ i, leg i = j ∧ ∃ θ t, twistedAngleMap k i θ t = p := by
  obtain ⟨x, e⟩ := (negativeTorusMap k j).twist.diffeomorph.surjective p
  obtain ⟨i, rfl, θ, t, rfl⟩ := angleMap_cover j x
  exact ⟨i, rfl, θ, t, (twistedAngleMap_eq ..).trans e⟩

def embedding : OrientedEmbedding (slab threeAnnuli) twoTorusBands :=
  AnnulusInTorus.embedding (negativeTorusMap k) angleProfile (fun _ => heightProfile)
    (.inl disjointAngles)

lemma at_embedding (i x y) :
    (AttachmentCoordinates.embedding k).f ((i, x, y), 0) =
      (leg i, twistedAngleMap k i x⁻¹ (3*y.val/8+1/2), heightProfile.height 0) := by
  rw [twistedAngleMap_eq, ← angleProfile_angleMap]
  rfl

variable {M : OrientedManifold 3}

/-- Suspension coordinates match slot bearings. -/
def Match (c : PageSuspension pantsEnds M) (s : OrientedEmbedding twoTorusBands M) : Prop :=
  ∀ i θ t (w : Band),
    c.view (cuff (pantsEnds.endIndex i) (θ, 1-w.val), t) =
      s.f (leg i, twistedAngleMap k i θ t, w)

namespace Match
variable {k} {c : PageSuspension pantsEnds M} {s : OrientedEmbedding twoTorusBands M}
variable (h : Match k c s)
include h

lemma depth (j p w) : c.depth (s.f (j, p, w)) = 1-w.val := by
  obtain ⟨i, rfl, θ, t, rfl⟩ := twistedAngleMap_cover k j p
  obtain ⟨_, _⟩ := w.prop
  rw [← h, c.depth_view, pantsEnds.minDepth_cuff, min_eq_left (by dsimp; linarith)]
  constructor <;> dsimp <;> linarith

def base : PageSuspension.TorusNeighborhood c where
  embedding := s
  shallow y := by
    constructor
    · rintro ⟨⟨j, p, w⟩, rfl⟩
      rw [h.depth]
      linarith [w.prop.1]

    intro d
    obtain ⟨⟨x, t⟩, rfl⟩ := c.onto y
    rw [c.depth_view, min_lt_iff] at d
    have d' : pantsEnds.minDepth x < 2 := d.resolve_right (by norm_num)
    obtain ⟨i, θ, e⟩ := pantsEnds.found (d'.le.trans (by norm_num))
    let w : Band := ⟨1-pantsEnds.minDepth x, by
      constructor <;> linarith [pantsEnds.minDepth_pos x]⟩
    exact ⟨(leg i, twistedAngleMap k i θ t, w), by
      rw [← h, show 1-w.val = pantsEnds.minDepth x by dsimp [w]; ring, e]⟩

lemma lift : IsotopicEmbedding h.base.capture (AttachmentCoordinates.embedding k) := by
  apply IsotopicEmbedding.foot (A := threeAnnuli)
  rintro ⟨i, x, y⟩
  apply h.base.embedding.inj
  rw [h.base.core, at_embedding,
    show (47/32 : ℝ) = 1-(heightProfile.height 0).val by
      change 47/32 = 1-(-15/32-1/4*(0 : ℝ)); norm_num]
  exact h i x⁻¹ _ _

def boundaryAttachment : BoundaryAttachment c.cylinderGluing :=
  h.base.boundaryAttachment (annulusAttachments (negativeTorusMap k))
    (h.lift.trans (annulusAttachments_isotopic (negativeTorusMap k) disjointAngles))

lemma ambientEmbedding_eq : h.boundaryAttachment.ambientEmbedding = s :=
  h.base.ambientEmbedding_eq ..

end Match
end AttachmentCoordinates

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
