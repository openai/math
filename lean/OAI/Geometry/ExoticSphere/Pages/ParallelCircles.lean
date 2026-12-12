import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.Manifold.PlanarMulticurve.CurveClasses

/-!
Heights prescribe parallel circles on the page and the parity of their complementary regions.
-/

/-!
## Parallel cores and ribbon placement geometry

In annular chamber `annulusSlab`, straight bundles indexed by words.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.PlanarCurves
open Set Function Filter _root_.Topology
open Manifold.PlanarMulticurve Manifold.Gluing Manifold.TangentOrientation Skein
open AnnularWords Skein.TangleCategory Skein.EnhancedSewing
open Real (pi)
open scoped Real

variable {n : ℕ}

/-- Annular chamber, coords ((x,y),w), positive orientation w,y,x. -/
abbrev annulusSlab := models.annulus.cylinder

abbrev annulusInterior := annulusSlab.inside

abbrev smoothAnnulus := annulusInterior.toOpenManifold

structure ParallelCircles (x : Signs) (s : Fin x.n → Band) (f : Frame smoothAnnulus) : Prop where
  mono : StrictMono s
  axis : TangleCategory.support f = {p | ∃ i z, p = ((z,0),s i)}
  form (i : Fin x.n) (z v) :
    f ((z, 0), s i) v 0 = v.2 ∧ f ((z, 0), s i) v 1 = if x.sign i then v.1.2 else -v.1.2

structure RotatedCircles (x : Signs) (s : Fin x.n → Band) (f : Frame smoothAnnulus) : Prop where
  mono : StrictMono s
  axis : TangleCategory.support f = {p | ∃ i z, p = ((z,0),s i)}
  form (i : Fin x.n) (z v) :
    f ((z, 0), s i) v 0 = v.1.2 ∧ f ((z, 0), s i) v 1 = if x.sign i then -v.2 else v.2

variable {h : PhaseMode}

lemma straight_iff (c : WordRealization h models.annulus) :
    HasStraightRows models c ↔ ∀ x, ∃ s, ParallelCircles x.toSigns s (c.obj x).tangle.w := by
  constructor <;> intro H x
  · obtain ⟨s, f, g, h⟩ := H x
    exact ⟨_, f, g, h⟩
  · obtain ⟨s, r⟩ := H x
    exact ⟨_, r.mono, r.axis, r.form⟩

/-- Vertical scale used in the placement. -/
def thin (y : Band) : Band :=
  ⟨(2 / π) * y.val, by
    obtain ⟨y, h⟩ := y
    obtain ⟨hy, hy'⟩ := h
    have lo : 0 < 2 / π := by positivity
    have hi : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
    constructor
    · exact lt_of_le_of_lt (neg_le_neg hi) (by simpa using mul_lt_mul_of_pos_left hy lo)
    · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_left hy' lo) hi⟩

lemma thin_zero : thin 0 = 0 := Subtype.ext (mul_zero _)

lemma thin_inj : Injective thin := fun _ _ h =>
  Subtype.ext (mul_left_cancel₀ (by positivity : (2 / π : ℝ) ≠ 0) (congrArg Subtype.val h))

lemma thin_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation thin :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
          (contDiff_const.mul contDiff_id) (fun x => by
      change 0 < deriv (fun y => (2 / π) * id y) x
      rw [deriv_const_mul_field, deriv_id, mul_one]; positivity)))

/-- Lift belt to page. -/
def liftBelt (b : AnnularChart n) (p : Circle × ℝ) : (page n).X :=
  ⟨b p, b.sub p⟩

lemma liftB_pos (b : AnnularChart n) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      (page n).orientation (liftBelt b) :=
  (positive_val n).of_comp_left Subtype.val_injective b.oriented

/-- Placement of the annular chamber in a page belt. -/
def ribbon (b : AnnularChart n) :
    Manifold.Collars.OrientedEmbedding annulusInterior (page n).cylinder.inside where
  f p := (liftBelt b (p.1.1⁻¹, p.2.val), thin p.1.2)
  inj _ _ h :=
    have k := b.inj (congrArg Subtype.val (congrArg Prod.fst h))
    Prod.ext (Prod.ext (inv_injective (congrArg Prod.fst k))
      (thin_inj (congrArg Prod.snd h))) (Subtype.ext (congrArg Prod.snd k))
  preservesOrientation := by
    let u :=
      Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation
    let v := Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation u
    let w :=
      Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst
          Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation)
        Manifold.Orientation.bandOrientation
    let j := Equiv.prodAssoc Circle Band Band
    have a : Manifold.Orientation.PreservesOrientation w v j :=
      Manifold.Orientation.positive_assoc ..
    have p : Manifold.Orientation.PreservesOrientation u u.neg Prod.swap :=
      Manifold.Orientation.positive_swap ..
    have k : Manifold.Orientation.PreservesOrientation v v (Prod.map Inv.inv Prod.swap) := by
      have m := Manifold.Orientation.negative_reflect_circ.prod p
      rwa [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
          AtlasOrientation.neg_neg] at m
    unfold annulusInterior annulusSlab
    rw [Manifold.Collars.cylinder_orientation, Manifold.Collars.cylinder_orientation]
    exact (((a.comp k).comp
      (a.inverse j.left_inv j.surjective)).comp
      ((((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod Manifold.Orientation.positive_band_val).comp (liftB_pos b)).prod thin_pos))

lemma ribbon_proj (b : AnnularChart n) {q} (hq : q ∈ range (ribbon b).f) :
    q.1.val ∈ range b := by
  obtain ⟨_, rfl⟩ := hq; exact mem_range_self _

lemma ribbon_sep {b c : AnnularChart n} (h : Disjoint (range b) (range c)) :
    Disjoint (range (ribbon b).f) (range (ribbon c).f) :=
  disjoint_left.mpr fun _ hb hc => disjoint_left.mp h (ribbon_proj b hb) (ribbon_proj c hc)

lemma ribbon_apart {ι : Type*} (C : DisjointAnnuli n ι) :
    Pairwise (fun i j => Disjoint (range (ribbon (C i)).f) (range (ribbon (C j)).f)) :=
  fun _ _ h => ribbon_sep (C.sep h)

/-! ## Words -/

open Classical in

def start (n : ℕ) (b : ClassMultiplicity) (k : CurveClass) : ZMod 2 :=
  if NonperipheralClass n k then b k + b (boundaryClass (none : Option (Fin n))) else 0

lemma start_congr {a b : ClassMultiplicity} (e : ∀ k, a k ≡ b k [MOD 2]) (k : CurveClass) :
    start n a k = start n b k := by
  have h (l : CurveClass) : (a l : ZMod 2) = b l := (ZMod.natCast_eq_natCast_iff ..).mpr (e l)
  unfold start; simp [h]

def alternate (c : ZMod 2) (m : ℕ) : Word .bare :=
  .ofSigns ⟨m, fun i => if c + i.val = 0 then true else false⟩

lemma alternate_0 (c : ZMod 2) : alternate c 0 = .nil :=
  (Word.n_eq_zero_iff _).mp rfl

lemma alternate_bit (c m) (i : Fin m) : (alternate c m).sign i ↔ c + i.val = 0 := by
  change (if _ then _ else _) = true ↔ _
  split <;> simp [*]

lemma alternate_step (c : ZMod 2) (m : ℕ) :
    (alternate c (m+1)).weight = (alternate c m).weight +
      (if c + m = 0 then 1 else -1) := by
  unfold Signs.weight
  change ∑ i : Fin (m+1), chargeSign ((alternate c (m+1)).sign i) = _
  rw [Fin.sum_univ_castSucc]
  simp [chargeSign, alternate_bit]
  rfl

lemma alternate_weight (c : ZMod 2) (m : ℕ) :
    (alternate c m).weight = if (m : ZMod 2) = 0 then 0 else if c = 0 then 1 else -1 := by
  induction m with
  | zero => simp [alternate_0, Word.weight_nil]
  | succ m ih =>
    rw [alternate_step, ih, Nat.cast_succ]
    generalize (m : ZMod 2) = k
    fin_cases c <;> fin_cases k <;> decide

def alternatingWord (n : ℕ) (b : ClassMultiplicity) (k : CurveClass) : Word .bare :=
  alternate (start n b k) (b k)

lemma alternatingWord_eq_blank {b : ClassMultiplicity} {k} (e : b k = 0) :
    alternatingWord n b k = .nil :=
  (Word.n_eq_zero_iff _).mp e

lemma alternatingWord_bit {b k} (i : Fin (b k)) :
    (alternatingWord n b k).sign i ↔ start n b k + i.val = 0 := alternate_bit ..

lemma alternatingWord_weight (b : ClassMultiplicity) (k) :
    (alternatingWord n b k).weight =
      if (b k : ZMod 2) = 0 then 0 else if start n b k = 0 then 1 else -1 := alternate_weight ..

lemma alternatingWord_mass_eq {a b : ClassMultiplicity} (e : ∀ k, a k ≡ b k [MOD 2]) (k) :
    (alternatingWord n a k).weight = (alternatingWord n b k).weight := by
  rw [alternatingWord_weight, alternatingWord_weight,
    (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (e k), start_congr e k]

/-- The levels as a finite set, ignoring the range condition. -/
def lines {m : ℕ} (s : Fin m → Band) : Set ℝ :=
  range (fun i => (s i).val)

lemma lines_finite {m} (s : Fin m → Band) : (lines s).Finite := finite_range _

lemma lines_count {m} {s : Fin m → Band} (h : StrictMono s) :
    (lines s).ncard = m := by
  let t : Fin m → ℝ := fun i => (s i).val
  have ht : Injective t := Subtype.val_injective.comp h.injective
  rw [show lines s = t '' univ from (image_univ).symm, ncard_image_of_injective _ ht]
  simp

lemma lines_rank {m} {s : Fin m → Band} (h : StrictMono s) (j : Fin m) :
    (lines s ∩ Iio (s j).val).ncard = j.val := by
  let t : Fin m → ℝ := fun i => (s i).val
  have ht : Injective t := Subtype.val_injective.comp h.injective
  have aux : lines s ∩ Iio (s j).val = t '' Iio j := by
    apply Subset.antisymm
    · rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, h.lt_iff_lt.mp hi, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, h hi⟩
  rw [aux, ncard_image_of_injective _ ht]
  simp [ncard_eq_toFinset_card']

lemma lines_near {m} {s : Fin m → Band} (h : StrictMono s) (j : Fin m) :
    ∀ᶠ t in 𝓝 (s j).val,
      (lines s ∩ Iio t).ncard = j.val + (if (s j).val < t then 1 else 0) ∧
      (t ∈ lines s ↔ t = (s j).val) := by
  let q := (s j).val
  have gap : ∀ᶠ t in 𝓝 q, ∀ r ∈ lines s, (r < q → r < t) ∧ (q < r → t < r) := by
    rw [eventually_all_finite (lines_finite s)]
    intro r hr
    simp only [eventually_and]
    exact ⟨(eventually_imp_distrib_left ..).mpr (fun h => eventually_gt_nhds h),
      (eventually_imp_distrib_left ..).mpr (fun h => eventually_lt_nhds h)⟩
  have mem : q ∈ lines s := ⟨j, rfl⟩
  filter_upwards [gap] with t ht
  constructor
  · split
    · rename_i hq
      have eq : lines s ∩ Iio t = insert q (lines s ∩ Iio q) := by
        ext r; simp only [mem_inter_iff, mem_insert_iff, mem_Iio]
        change q < t at hq
        specialize ht r
        grind
      rw [eq, ncard_insert_of_notMem (by simp) ((lines_finite s).inter_of_left _), lines_rank h]
    · rename_i hq
      have eq : lines s ∩ Iio t = lines s ∩ Iio q := by
        ext r; simp only [mem_inter_iff, mem_Iio]
        change ¬ q < t at hq
        specialize ht r
        grind
      rw [eq, lines_rank h, add_zero]
  · change _ ↔ t = q
    specialize ht t
    grind

def ParityLaw (n : ℕ) : Prop :=
  ∀ {ι : Type} [Finite ι] (C : DisjointAnnuli n ι) (D : ι → Set ℝ),
    (∀ i, (D i).Finite) →
    let b := C.classMultiplicity (fun i => (D i).ncard)
    EvenAtPunctures n b → ∀ i θ t, t ∉ D i →
    insideParity (C.union D) (C i (θ, t)) =
      start n b (C i).curveClass + (D i ∩ Iio t).ncard

def Spans {ι : Type*} (C : DisjointAnnuli n ι) (b : ClassMultiplicity) : Prop :=
  ∀ k ∈ b.support, ∃ i, (C i).curveClass = k

variable {ι : Type} {C : DisjointAnnuli n ι} {b : ClassMultiplicity}

structure Heights (C : DisjointAnnuli n ι) (b : ClassMultiplicity) where
  height : ∀ i, Fin (b (C i).curveClass) → Band
  mono : ∀ i, StrictMono (height i)

namespace Heights
variable (R : Heights C b)

def levels (i : ι) : Set ℝ := lines (R.height i)

lemma count (i) : (R.levels i).ncard = b (C i).curveClass :=
  lines_count (R.mono i)

lemma finite (i) : (R.levels i).Finite := lines_finite _

def draw := C.union R.levels

variable [Finite ι]

lemma batch_eq (hs : Spans C b) :
    C.classMultiplicity (fun i => (R.levels i).ncard) = b :=
  C.classMultiplicity_eq_of _ (fun i => (R.count i).symm) hs

variable (L : ParityLaw n) (hs : Spans C b) (hq : EvenAtPunctures n b)
include L hs hq

lemma black_law (i θ t) (ht : t ∉ R.levels i) :
    insideParity R.draw (C i (θ, t)) = start n b (C i).curveClass + (R.levels i ∩ Iio t).ncard := by
  simpa only [draw, R.batch_eq hs] using L C R.levels R.finite ((R.batch_eq hs).symm ▸ hq) i θ t ht

lemma black_right (i j) :
    ∀ᶠ t in 𝓝[>] (R.height i j).val, ∀ θ,
      C i (θ, t) ∉ R.draw ∧
      insideParity R.draw (C i (θ, t)) = if (alternatingWord n b (C i).curveClass).sign j then 1
        else 0 := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [lines_near (R.mono i) j] with t ht gt θ
  change _ < t at gt
  have ne : t ∉ R.levels i := ht.2.not.mpr gt.ne'
  refine ⟨(C.union_iff _).not.mpr ne, ?_⟩
  rw [R.black_law L hs hq i θ t ne, levels, ht.1, ite_eq_left gt, Nat.cast_add, ← add_assoc]
  simp only [alternatingWord_bit, Nat.cast_one]
  generalize start n b (C i).curveClass + (j.val : ZMod 2) = v
  fin_cases v <;> decide

lemma black_left (i j) :
    ∀ᶠ t in 𝓝[<] (R.height i j).val, ∀ θ,
      C i (θ, t) ∉ R.draw ∧
      insideParity R.draw (C i (θ, t)) = if (alternatingWord n b (C i).curveClass).sign j then 0
        else 1 := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [lines_near (R.mono i) j] with t ht lt θ
  change t < _ at lt
  have ne : t ∉ R.levels i := ht.2.not.mpr lt.ne
  refine ⟨(C.union_iff _).not.mpr ne, ?_⟩
  rw [R.black_law L hs hq i θ t ne, levels, ht.1, ite_eq_right lt.not_gt, add_zero]
  simp only [alternatingWord_bit]
  generalize start n b (C i).curveClass + (j.val : ZMod 2) = v
  fin_cases v <;> rfl

end Heights
end Pages.PlanarCurves

end

end OAI.Geometry.ExoticSphere
