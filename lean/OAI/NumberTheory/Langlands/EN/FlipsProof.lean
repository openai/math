module

public import OAI.NumberTheory.Langlands.EN.Flips.Flip
public import OAI.NumberTheory.Langlands.EN.Replication
import OAI.NumberTheory.Langlands.EN.RepGroup.RepCenter
import OAI.NumberTheory.Langlands.EN.Motion.MotionKit
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0Projection
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# From flips to replication

Choose finitely many late flips. Their orbit centers are metric projections
to simultaneous fixed loci, converging to the projection to the intersection
as we increase the finite family. The intersection forces splitting. We can
choose how late to start so that the intersection contains good approximants
to the split projections.
-/

namespace OAI.NumberTheory.Langlands.EN.FlipsProof

open Lab _root_.Filter Topology
variable {K : LabelKit} {V ι : Type} {W : World K V}

section Algebra
variable {l : Filter ι} {m : ι → Motions W}
variable (hp : ∀ i, Preserves W (m i))
  (hf : ∀ p, Flips l (fun i => m i p))

include hf in
lemma compatible {a b : Motions W}
    (ha : a ∈ Submonoid.closure (Set.range m))
    (hb : b ∈ Submonoid.closure (Set.range m)) (p : RefSite V) :
    (a p).Compatible (b p) := by
  induction ha, hb using Submonoid.closure_induction₂ with
  | mem a b ha hb =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact (hf p).compatible i j
  | one_left => exact Motion.Compatible.one_left
  | one_right => exact Motion.Compatible.one_right
  | mul_left _ _ _ _ _ _ h₁ h₂ => exact h₁.mul_left h₂
  | mul_right _ _ _ _ _ _ h₁ h₂ => exact h₁.mul_right h₂

include hf in
lemma lawful {a : Motions W}
    (ha : a ∈ Submonoid.closure (Set.range m)) (p : RefSite V) :
    (a p).Lawful := by
  induction ha using Submonoid.closure_induction with
  | mem _ ha =>
    obtain ⟨i, rfl⟩ := ha
    exact (hf p).lawful i
  | one => exact Motion.Lawful.one
  | mul _ _ ha hb h₁ h₂ => exact h₁.mul h₂ (compatible hf hb ha p)

include hp in
lemma preserves {a : Motions W}
    (ha : a ∈ Submonoid.closure (Set.range m)) :
    Preserves W a := by
  induction ha using Submonoid.closure_induction with
  | mem _ ha =>
    obtain ⟨i, rfl⟩ := ha
    exact hp i
  | one => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | mul _ _ _ _ h₁ h₂ =>
    refine ⟨fun _ _ => ?_, fun _ => ?_⟩
    · rw [Pi.mul_apply, Motion.mul_left, h₁.sun, h₂.sun]
      rfl
    · rw [Pi.mul_apply, Motion.mul_left, h₁.height, h₂.height]

structure Generated (m : ι → Motions W) (s : Finset ι) (R : RepGroup W) : Prop where
  sq : ∀ g : R, g * g = 1
  mem : ∀ g : R, R.act g ∈ Submonoid.closure (m '' s)
  hit : ∀ i ∈ s, ∃ g : R, R.act g = m i

local instance : Group Bool where
  mul := Bool.xor
  one := false
  inv := id
  mul_assoc _ _ _ := Bool.xor_assoc ..
  mul_one a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

include hp hf in
lemma exists_group (s : Finset ι) :
    ∃ R, Generated m s R := by
  classical
  let φ (i : s) : Bool →* Motions W :=
    { toFun := fun b => if b then m i else 1
      map_one' := rfl
      map_mul' := by
        rintro (_|_) (_|_)
        · exact (one_mul _).symm
        · exact (one_mul _).symm
        · exact (mul_one _).symm
        · exact (funext fun p => ((hf p).involution i).symm : (1 : Motions W) = m i * m i) }
  let f := MonoidHom.noncommPiCoprod φ (by
    rintro i j _ (_|_) (_|_)
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact (funext fun p => (hf p).commute i j : m i * m j = m j * m i))
  have hm : MonoidHom.mrange f ≤ Submonoid.closure (m '' s) := by
    erw [MonoidHom.noncommPiCoprod_mrange]
    refine iSup_le fun i => ?_
    rintro _ ⟨(_|_), rfl⟩
    · exact (Submonoid.closure (m '' s)).one_mem
    · exact Submonoid.subset_closure ⟨i, i.property, rfl⟩
  have hm' : MonoidHom.mrange f ≤ Submonoid.closure (Set.range m) :=
    hm.trans (Submonoid.closure_mono (Set.image_subset_range ..))
  let R : RepGroup W :=
    { carrier := s → Bool
      act := f
      lawful g := lawful hf (hm' ⟨g, rfl⟩)
      preserves g := preserves hp (hm' ⟨g, rfl⟩) }
  refine ⟨R, ?_, fun g => hm ⟨g, rfl⟩, fun i hi => ?_⟩
  · change ∀ g : s → Bool, g * g = 1
    intro g
    funext i
    rw [Pi.mul_apply, Pi.one_apply]
    cases g i <;> rfl
  · refine ⟨Pi.mulSingle (⟨i, hi⟩ : s) true, ?_⟩
    change f _ = _
    erw [MonoidHom.noncommPiCoprod_mulSingle]
    rfl

variable {s : Finset ι} {R : RepGroup W} {p : RefSite V} {A B : Lab K}

lemma Generated.mem_all (h : Generated m s R) (g : R) :
    R.act g ∈ Submonoid.closure (Set.range m) :=
  Submonoid.closure_mono (Set.image_subset_range ..) (h.mem g)

lemma Generated.whole (h : Generated m s R)
    (x : State (W.geo p) A) (hx : ∀ i ∈ s, (m i p).whole x = x)
    (g : R) : (R.act g p).whole x = x := by
  refine Submonoid.closure_induction (motive := fun a _ => (a p).whole x = x)
    ?_ (Motion.one_whole _) ?_ (h.mem g)
  · rintro _ ⟨i, hi, rfl⟩
    exact hx i hi
  · intro _ _ _ _ h₁ h₂
    rw [Pi.mul_apply, Motion.mul_whole, h₂, h₁]

lemma Generated.fixed_iff (h : Generated m s R)
    (x : State (W.geo p) (A.prod B)) :
    (∀ g : R, (R.act g p).left x = x) ↔ ∀ i ∈ s, (m i p).left x = x := by
  refine ⟨fun hx i hi => ?_, fun hx g => ?_⟩
  · obtain ⟨g, hg⟩ := h.hit i hi
    rw [← hg, hx]
  · refine Submonoid.closure_induction (motive := fun a _ => (a p).left x = x)
      ?_ rfl ?_ (h.mem g)
    · rintro _ ⟨i, hi, rfl⟩
      exact hx i hi
    · intro _ _ _ _ h₁ h₂
      rw [Pi.mul_apply, Motion.mul_left, h₂, h₁]

end Algebra

lemma tendsto_proj {X T : Type*} [MetricSpace X] [CompleteSpace X]
    [Preorder T] [IsDirectedOrder T] [Nonempty T]
    (x y : X) (s : T → Set X) (hs : Antitone s) (hy : ∀ i, y ∈ s i)
    (f : T → X) (hf : ∀ i, IsGeoProj (s i) x (f i)) :
    ∃ z, Tendsto f atTop (𝓝 z) := by
  let d i := dist x (f i) ^ 2
  have hb : BddAbove (Set.range d) := by
    use dist x y ^ 2
    rintro _ ⟨i, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg ((hf i).min (hy i)) _
  refine cauchy_map_iff_exists_tendsto.mp <| Metric.cauchy_iff.mpr
    ⟨by infer_instance, fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup
    (show (⨆ j, d j) - (ε/2) ^ 2 < ⨆ j, d j from sub_lt_self _ (by positivity))
  refine ⟨{a | dist (f i) a < ε/2}, ?_, fun a ha b hb' => ?_⟩
  · refine mem_map.mpr <| mem_of_superset (mem_atTop i) (fun j hj => ?_)
    change dist (f i) (f j) < ε/2
    have hd : d i + dist (f i) (f j) ^ 2 ≤ d j :=
      (hf i).obtuse _ (hs hj (hf j).mem)
    nlinarith [le_ciSup hb j]
  · change dist _ _ < _ at ha hb'
    linarith [dist_triangle a (f i) b, dist_comm a (f i)]

variable {l : Filter ι} {m : ι → Motions W} {p : RefSite V}
  {A B : Lab K} {ε : ℝ}

lemma exists_competitor (hf : Flips l (fun i => m i p))
    (x : State (W.geo p) (A.prod B)) (hε : 0 < ε) :
    ∃ y, (∀ᶠ i in l, (m i p).left y = y) ∧
      dist x y ^ 2 < dist x (splitProj x) ^ 2 + ε ^ 2 := by
  let U := {a | dist x (a ⊗ₑ (split x).2) ^ 2 < dist x (splitProj x) ^ 2 + ε ^ 2}
  have hopen : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨a, ha, hy⟩ := (hf.dense A).exists_mem_open hopen
    ⟨(split x).1, lt_add_of_pos_right (dist x (splitProj x) ^ 2) (sq_pos_of_pos hε)⟩
  refine ⟨_, ?_, hy⟩
  change ∀ᶠ i in l, (m i p).whole a = a at ha
  filter_upwards [ha] with i hi
  rw [(hf.lawful i).left_tens, hi]

lemma eventually_center (hf : Flips l (fun i => m i p))
    (x y : State (W.geo p) (A.prod B)) (hε : 0 < ε)
    (hy : dist x y ^ 2 < dist x (splitProj x) ^ 2 + ε ^ 2)
    (T : Set ι) [DecidablePred (· ∈ T)] (hT : T ∈ l)
    (hfix : ∀ i ∈ T, (m i p).left y = y)
    (R : Finset ι → RepGroup W)
    (hR : ∀ s, Generated m (s.filter (· ∈ T)) (R s)) :
    ∀ᶠ s in atTop, dist ((R s).center p x) (splitProj x) ≤ ε := by
  let f s := (R s).center p x
  let C (s : Finset ι) : Set (State (W.geo p) (A.prod B)) :=
    {z | ∀ i ∈ s.filter (· ∈ T), (m i p).left z = z}
  have hC : Antitone C := fun _ _ h _ hz i hi =>
    hz i (Finset.filter_subset_filter _ h hi)
  have hyC : ∀ s, y ∈ C s := fun _ i hi => hfix i (Finset.mem_filter.mp hi).2
  have hproj (s) : IsGeoProj (C s) x (f s) := by
    rw [← show {z | ∀ g : R s, ((R s).act g p).left z = z} = C s from
      Set.ext fun z => (hR s).fixed_iff z]
    exact (R s).proj_center p x
  obtain ⟨z, hz⟩ := tendsto_proj x y C hC hyC f hproj
  have hs : IsSplit z := by
    refine hf.split z ?_
    filter_upwards [hT] with i hi
    have hi' : Isometry ((m i p).left (A := A) (B := B)) :=
      isometry_iff_dist_eq.mpr (hf.lawful i).dist_left
    refine (isClosed_eq hi'.continuous continuous_id).mem_of_tendsto hz ?_
    filter_upwards [eventually_finset_mem_atTop i] with s hs'
    exact (hproj s).mem i (Finset.mem_filter.mpr ⟨hs', hi⟩)
  have hd : dist z (splitProj x) < ε := by
    rw [dist_comm]
    have h : dist x z ≤ dist x y := le_of_tendsto (tendsto_const_nhds.dist hz)
      (Eventually.of_forall fun s => (hproj s).min (hyC s))
    nlinarith [splitProj_obtuse x hs, dist_nonneg (x := x) (y := z)]
  exact ((hz.dist tendsto_const_nhds).eventually (gt_mem_nhds hd)).mono fun _ h => h.le

lemma exists_whole {b : Prop} (hf : Flips l (fun i => m i p))
    (x : State (W.geo p) A) (he : b → ∀ᶠ i in l, (m i p).whole x = x)
    (hε : 0 < ε) :
    ∃ y, (∀ᶠ i in l, (m i p).whole y = y) ∧ dist x y ≤ ε ∧ (b → y = x) := by
  by_cases hb : b
  · exact ⟨x, he hb, by simpa using hε.le, fun _ => rfl⟩
  · obtain ⟨y, h, h'⟩ := (hf.dense A).exists_dist_lt x hε
    exact ⟨_, h, h'.le, fun a => (hb a).elim⟩

public theorem flips_replication (W : World K V) (b : Prop) (l : Filter ι)
    (m : ι → Motions W) (hp : ∀ i, Preserves W (m i))
    (hf : ∀ p, Flips l (fun i => m i p))
    (he : b → ∀ p (A : Lab K) (x : State (W.geo p) A),
      ∀ᶠ i in l, (m i p).whole x = x) :
    ∃ F, RepFamily W Set.univ b F ∧ ∀ R ∈ F, ∀ g : R, g * g = 1 := by
  classical
  refine ⟨{R | ∃ s, Generated m s R}, ⟨?_, ?_⟩, ?_⟩
  · rintro R ⟨_, h⟩ S ⟨_, h'⟩ g g' p
    exact compatible hf (h.mem_all g) (h'.mem_all g') p
  · intro ε hε J _ p A x J' _ q _ B C z
    choose y hy hyd hye using fun j => exists_whole (hf (p j)) (x j)
      (fun h => he h _ _ _) (half_pos hε)
    choose w hw hwd using fun j => exists_competitor (hf (q j)) (z j) hε
    let T := {i | (∀ j, (m i (p j)).whole (y j) = y j) ∧
      (∀ j, (m i (q j)).left (w j) = w j)}
    have hT : T ∈ l := (eventually_all.mpr hy).and (eventually_all.mpr hw)
    choose R hR using fun s : Finset ι => exists_group hp hf (s.filter (· ∈ T))
    have : ∀ᶠ s in atTop, ∀ j, dist ((R s).center (q j) (z j)) (splitProj (z j)) ≤ ε :=
      eventually_all.mpr fun j =>
        eventually_center (hf (q j)) _ _ hε (hwd j) T hT (fun _ hi => hi.2 j) R hR
    obtain ⟨s, hs⟩ := this.exists
    have hm j := (hR s).whole (p := p j) (y j)
      (fun _ hi => (Finset.mem_filter.mp hi).2.1 j)
    refine ⟨R s, ⟨_, hR s⟩, fun j g => ?_, fun hb j g => ?_, hs⟩
    · refine (dist_triangle _ (y j) _).trans ?_
      have hd := ((R s).lawful g (p j)).dist_whole (x j) (y j)
      rw [hm] at hd
      linarith [hyd j, dist_comm (x j) (y j)]
    · rw [← hye j hb]
      exact hm j g
  · rintro R ⟨_, h⟩
    exact h.sq

public theorem single_geo {G : Geo K} {m : ι → Motion G}
    (hf : Flips l m) :
    ∃ W : World K Empty, W.geo .gen = G ∧ ∃ F, RepApprox W Set.univ False F := by
  let W : World K Empty := {
    gen := G
    loc := Empty.elim
    sun v := v.elim
    wt := Empty.elim
    height := fun _ => 0 }
  let m' (i : ι) : Motions W
    | .gen => m i
    | .loc v => v.elim
  have hf' (p) : Flips l (fun i => m' i p) := by
    cases p with
    | gen => exact hf
    | loc v => exact v.elim
  obtain ⟨F, hF, _⟩ := flips_replication W False l m'
    (fun _ => ⟨fun v => v.elim, fun _ => rfl⟩) hf' False.elim
  exact ⟨W, rfl, F, hF.approx⟩

end OAI.NumberTheory.Langlands.EN.FlipsProof
