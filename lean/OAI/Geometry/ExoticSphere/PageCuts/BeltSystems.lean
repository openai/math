import OAI.Geometry.ExoticSphere.PageCuts.NormalizedBelts
import OAI.Geometry.Manifold.PlanarMulticurve.DisjointAnnuli

/-!
Distinct normalized belts can be chosen so that only nonperipheral curves meet, away from the
cutting axis.
-/

/-! Systems of distinct normalized belts (`BeltSystem`). -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

structure BeltSystem (n : ℕ) (ι : Type) where
  belt : ι → NormalizedBelt n
  inj : Injective (fun i => (belt i).belt.curveClass)
  meet {i j} : i ≠ j → ∀ z : ℂ, z ∈ range (belt i).belt → z ∈ range (belt j).belt →
    NonperipheralClass n (belt i).belt.curveClass ∧ z.im ≠ 0

instance {n ι} : CoeFun (BeltSystem n ι) (fun _ => ι → NormalizedBelt n) := ⟨BeltSystem.belt⟩

variable {n : ℕ} {ι : Type}

private lemma exists_reduced_family {k : ι → CurveClass} (t : ∀ i, EssentialClass n (k i))
    (s : Set ι) (f : s.Finite) :
    ∃ c : ι → Set ℂ, (∀ i ∈ s, ReducedCut n (c i) ∧ isotopyClass n (c i) = k i) ∧
      s.Pairwise (fun i j => Disjoint (tracks (c i)) (tracks (c j))) := by
  classical
  induction s, f using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, by simp⟩
  | @insert a s m f ih =>
    obtain ⟨c, n, d⟩ := ih
    obtain ⟨r, h, e, g⟩ := minimalCut_avoids (t a)
      (f.biUnion (fun i hi => (n i hi).1.finite))
    let u i := if i = a then r else c i
    have ua : u a = r := ite_eq_left rfl
    have us : EqOn u c s := fun i hi => ite_eq_right (fun j : i = a => m (j ▸ hi))
    refine ⟨u, ?_, pairwise_insert.mpr ⟨?_, ?_⟩⟩

    · intro i hi
      rcases hi with rfl|hk
      · rw [ua]; exact ⟨h.reducedCut, e⟩
      · rw [us hk]; exact n i hk
    · intro i hi j hj ij
      rw [us hi, us hj]
      exact d hi hj ij
    · intro i hi _
      rw [ua, us hi]
      have z : Disjoint (tracks r) (tracks (c i)) :=
        disjoint_left.mpr fun _ h k => disjoint_left.mp g h (mem_iUnion₂.mpr ⟨i, hi, k⟩)
      exact ⟨z, z.symm⟩

private lemma exists_peripheral_belt (b : OneToThree n) (j : RadialEmbedding) (i : Option (Fin n)) :
    ∃ A : NormalizedBelt n, A.belt.curveClass = boundaryClass i ∧ range A.belt ⊆
      range (j.annularChart b.2 i) := by
  have p := j.span 0
  let B := j.annularChart b.2 i
  have pearl : EssentialCurve n (B.levelCircle 0) := leg_essentialCurve b i p
  obtain ⟨z, r, e⟩ : ∃ z r, B.levelCircle 0 = Metric.sphere z r := by
    change ∃ z r, endCircle i (j 0) = Metric.sphere z r
    cases i
    · exact ⟨_, _, endCircle_none n p.1⟩
    · exact ⟨_, _, endCircle_some _ p.1⟩
  rw [e] at pearl
  obtain ⟨c, h, u, s⟩ := minimalCut_sphere pearl B.open_range
    (e ▸ B.levelCircle_sub 0) B.range_sub
  obtain ⟨A, a, t⟩ := h.reducedCut.normalizedBelt (B.open_range.mem_nhdsSet.mpr u)
  exact ⟨A, by rw [AnnularChart.curveClass, a, s, ← e]; exact j.curveClass_annularChart b.2 i, t⟩

/-- Normalized general position. -/
lemma beltSystem [Finite ι] (b : OneToThree n) {k : ι → CurveClass}
    (t : ∀ i, EssentialClass n (k i)) (inj : Injective k) :
    ∃ C : BeltSystem n ι, ∀ i, (C i).belt.curveClass = k i := by
  obtain ⟨c, p, d⟩ := exists_reduced_family t univ finite_univ
  have nrm i := (p i trivial).1
  have pearl i := (nrm i).pearl
  obtain ⟨K, ck, safe, w⟩ := exists_compact_between
    (isCompact_iUnion fun i => (pearl i).smoothJordanCurve.compact)
    (open_puncturedPlane n) (iUnion_subset fun i => (pearl i).sub)
  obtain ⟨r, y, body⟩ := in_compactCore n ck w

  obtain ⟨j, sm⟩ := RadialEmbedding.small y

  obtain ⟨U, op, sub, sep⟩ := disjoint_windows
    (fun i => ((nrm i).finite.image Complex.ofReal).isClosed)
    (fun i => (tracks_ne (pearl i)).image _)
    (fun _ _ h => disjoint_image_of_injective Complex.ofReal_injective
      (d trivial trivial h))

  have pick i : ∃ A : NormalizedBelt n, A.belt.curveClass = k i ∧
      ∀ z ∈ range A.belt,
        (NonperipheralClass n (k i) ∧ z ∈ compactCore n r ∧ (z.im = 0 → z ∈ U i)) ∨
        ∃ e : Option (Fin n), k i = boundaryClass e ∧ z ∈ range (j.annularChart b.2 e) := by
    rcases (t i).cases with ⟨a,e⟩|h
    · obtain ⟨A, s, r⟩ := exists_peripheral_belt b j a
      exact ⟨A, s.trans e.symm, fun _ m => .inr ⟨a, e, r m⟩⟩
    · obtain ⟨A, core, span⟩ := (nrm i).normalizedBelt (inter_mem
        (isOpen_interior.mem_nhdsSet.mpr (fun _ m => safe (mem_iUnion.mpr ⟨i, m⟩)))
        (((op i).union (isOpen_ne_fun Complex.continuous_im continuous_const (g := fun _ => 0))).mem_nhdsSet.mpr
          (by
            intro z m
            by_cases e : z.im = 0
            · have q : (z.re : ℂ) = z := Complex.ext rfl e.symm
              exact .inl (sub i ⟨z.re, q.symm ▸ m, q⟩)
            · exact .inr e)))
      refine ⟨A,by rw [AnnularChart.curveClass,core]; exact (p i trivial).2,
        fun z m => .inl ⟨h, body (interior_subset (span m).1), ?_⟩⟩
      exact fun e => (span m).2.resolve_right (fun g => g e)

  choose A eqn guard using pick
  refine ⟨⟨A, by simpa only [eqn] using inj, ?_⟩, eqn⟩
  intro i l ne z m k
  rw [eqn]
  rcases guard i z m with ⟨h,u,c⟩ | ⟨e,h,u⟩ <;>
    rcases guard l z k with ⟨h',v,f⟩ | ⟨a,h',v⟩
  · exact ⟨h, fun e => disjoint_left.mp (sep ne) (c e) (f e)⟩
  · exact False.elim (disjoint_left.mp (j.avoid_body b.2 _ sm) v u)
  · exact False.elim (disjoint_left.mp (j.avoid_body b.2 _ sm) u v)
  · have : e ≠ a := fun eq => ne (inj (h.trans (eq.symm ▸ h'.symm)))
    exact False.elim (disjoint_left.mp (j.sep b.2 this) u v)

namespace BeltSystem

variable (C : BeltSystem n ι)

/-- Track set. -/
abbrev Track := Σ i, (C i).T

/-- Cell set (on each side). -/
abbrev Cell := Σ i, (C i).Cell

def mark (d : Bool) (x : C.Track) : C.Track :=
  ⟨x.1, (C x.1).mark d x.2⟩

def incidentArc (d : Bool) (x : C.Track) : C.Cell :=
  ⟨x.1, (C x.1).incidentArc d x.2⟩

def sign (x : C.Track) := (C x.1).sign x.2

lemma incidentArc_ext {d x y} (e : C.incidentArc d x = C.incidentArc d y)
    (s : C.sign x = C.sign y) :
    x = y := by
  let f (q : C.Cell) b : C.Track := ⟨q.1, (C q.1).endpoint d q.2 b⟩
  have l (z : C.Track) : f (C.incidentArc d z) (C.sign z) = z :=
    congrArg (Sigma.mk z.1) ((C z.1).endpoint_incidentArc d z.2)
  exact (l x).symm.trans ((congrArg₂ f e s).trans (l y))

def pos (x : C.Track) : ℝ := x.2.val

def window (x : C.Track) := (C x.1).window x.2

def reach (x : C.Track) := (C x.1).reach x.2

lemma reach_mem (x : C.Track) {u} (h : |u| ≤ 1) :
    C.reach x u ∈ C.window x :=
  (C x.1).reach_window x.2 h

lemma window_sub (x) : C.window x ⊆ portInterval n (portIndex n (C.pos x)) :=
  (C x.1).window_sub x.2

lemma window_unique {x y} {a} (h : a ∈ C.window x) (k : a ∈ C.window y) : x = y := by
  obtain ⟨i, r⟩ := x
  obtain ⟨j, s⟩ := y
  by_cases e : i = j
  · subst j
    exact congrArg (Sigma.mk i) ((C i).windows_unique h k)
  obtain ⟨_, _, u⟩ := (C i).exists_ribbonCoordinate h
  obtain ⟨_, _, v⟩ := (C j).exists_ribbonCoordinate k
  exact False.elim ((C.meet e _ ⟨_, u⟩ ⟨_, v⟩).2 rfl)

lemma reach_inj (x) : Injective (C.reach x) :=
  fun _ _ e => mul_left_cancel₀ (C x.1).width_pos.ne' (add_left_cancel e)

lemma reach_unique {x y} {u v} (h : |u| ≤ 1) (k : |v| ≤ 1)
    (e : C.reach x u = C.reach y v) : x = y ∧ u = v := by
  obtain rfl := C.window_unique (C.reach_mem x h) (e.symm ▸ C.reach_mem y k)
  exact ⟨rfl, C.reach_inj _ e⟩

def itinerary (x : C.Track) := (C x.1).cut.alternatingItinerary.route x.2

lemma start (x) : C.itinerary x [] = portIndex n (C.pos x) := by
  rw [itinerary, AlternatingItinerary.route]; rfl

lemma step (x d w) : C.itinerary x (d::w) = C.itinerary (C.mark d x) w := by
  rw [itinerary, AlternatingItinerary.route]; rfl

lemma itinerary_inj : Injective C.itinerary := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl : i = j := C.inj ((C i).cut.identify (C j).cut x y h)
  exact congrArg (Sigma.mk i) ((C i).cut.alternatingItinerary.injective h)

lemma leaves (d x) : portIndex n (C.pos (C.mark d x)) ≠ portIndex n (C.pos x) :=
  (C x.1).cut.leaves d x.2

structure SeamWidth where
  width : ℝ
  pos : 0 < width
  lt (i) : 2*width < (C i).height
  beltParametrization (i d) : (C i).ArcParametrization d width

lemma seamWidth [Finite ι] : Nonempty C.SeamWidth := by
  have p : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 2*t < (C i).height := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Ioo_mem_nhdsGT (half_pos (C i).height_pos)] with _ h
    linarith [h.2]
  have g : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i d, Nonempty ((C i).ArcParametrization d t) :=
    eventually_all.mpr fun i => eventually_all.mpr (C i).arcParametrization
  obtain ⟨t, ⟨m, k⟩, s⟩ := ((p.and g).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨⟨t, s, m, fun i d => (k i d).some⟩⟩

namespace SeamWidth

variable {C} (T : C.SeamWidth)

lemma inner (i) : T.width < (C i).height :=
  by linarith [T.pos,T.lt i]

lemma bound (i) {s} (h : |s| ≤ 1) : |-T.width*s| < (C i).height := by
  rw [abs_mul, abs_neg, abs_of_pos T.pos]
  exact (mul_le_of_le_one_right T.pos.le h).trans_lt (T.inner _)

lemma away {i j} (ne : i ≠ j) {θ φ r s} (k : |r| ≤ 1) (l : |s| ≤ 1)
    (e : (C i).belt (θ, r) = (C j).belt (φ, s)) :
    2*T.width < |((C i).belt (θ,r)).im| := by
  by_contra! h
  let z := (C i).belt (θ, r)
  have win (p) (ψ t) (m : |t| ≤ 1) (eq : (C p).belt (ψ,t) = z) :
      ∃ x, z.re ∈ C.window ⟨p, x⟩ := by
    have sm : |z.im| < (C p).height := h.trans_lt (T.lt _)
    obtain ⟨x, u⟩ := (C p).taps_of m (eq.symm ▸ sm)
    rw [eq] at u
    rw [u, (C p).hit _ sm m] at eq
    exact ⟨x, eq ▸ (C p).reach_window x (by rwa [orientHeight_abs])⟩
  obtain ⟨x, m⟩ := win i θ r k rfl
  obtain ⟨y, n⟩ := win j _ _ l e.symm
  exact ne (congrArg Sigma.fst (C.window_unique m n))

/-- Through angle at a track, argument through-coordinate. -/
def angle (x : C.Track) (t : ℝ) :=
  (C x.1).tap x.2 (-T.width*t)

lemma formula (x : C.Track) {t r} (h : |t| ≤ 1) (k : |r| ≤ 1) :
    (C x.1).belt (T.angle x t, r) =
      ⟨C.reach x (orientHeight (C.sign x) r), -T.width*t⟩ :=
  (C x.1).hit x.2 (T.bound _ h) k

lemma sweep {i θ r} (k : |r| ≤ 1)
    (h : |((C i).belt (θ,r)).im| ≤ T.width) :
    ∃ x t, |t| ≤ 1 ∧ θ = T.angle ⟨i,x⟩ t := by
  obtain ⟨x, u⟩ := (C i).taps_of k (h.trans_lt (T.inner i))
  refine ⟨x, ((C i).belt (θ, r)).im / (-T.width), ?_, ?_⟩
  · rw [abs_div, abs_neg, abs_of_pos T.pos]
    exact (div_le_one T.pos).mpr h
  · rw [angle, mul_div_cancel₀ _ (neg_ne_zero.mpr T.pos.ne')]
    exact u

end SeamWidth

def ribbonLabel (i) := (C i).belt.curveClass

def covers (b : ClassMultiplicity) : Prop :=
  ∀ k ∈ b.support, ∃ i, C.ribbonLabel i = k

def used (b : ClassMultiplicity) : Set ι := {i | C.ribbonLabel i ∈ b.support}

lemma used_iff (b : ClassMultiplicity) (i) : i ∈ C.used b ↔ b (C.ribbonLabel i) ≠ 0 :=
  Finsupp.mem_support_iff

def span (i) := range (C i).belt

def Separate (J : Set ι) := J.Pairwise (fun i j => Disjoint (C.span i) (C.span j))

lemma ribbonLabel_essentialClass (i) : EssentialClass n (C.ribbonLabel i) :=
  (C i).cut.pearl.essentialClass

lemma separate_of {J : Set ι}
    (u : ∀ i ∈ J, ∀ j ∈ J, NonperipheralClass n (C.ribbonLabel i) → NonperipheralClass n
        (C.ribbonLabel j) → i = j) :
    C.Separate J :=
  fun _ h _ k ne => disjoint_left.mpr fun _ m p => ne
    (u _ h _ k (C.meet ne _ m p).1 (C.meet ne.symm _ p m).1)

lemma separate {b} (g : CompatibleClasses n b) : C.Separate (C.used b) :=
  C.separate_of fun _ m _ p h k => C.inj (g.uniq m p h k)

def parts {δ : Type} (f : δ → ι) (hf : Injective f)
    (g : C.Separate (range f)) : DisjointAnnuli n δ where
  annularChart i := (C (f i)).belt
  sep _ _ ne := g (mem_range_self _) (mem_range_self _) (hf.ne ne)
  inj := C.inj.comp hf
  preferred i := (C (f i)).pref
  essentialClass _ := C.ribbonLabel_essentialClass _

def slice {b} (g : CompatibleClasses n b) : DisjointAnnuli n (C.used b) :=
  C.parts _ Subtype.val_injective (by rw [Subtype.range_val]; exact C.separate g)

def whole (s : C.Separate univ) : DisjointAnnuli n ι :=
  C.parts id injective_id (by rw [range_id]; exact s)

structure HeightChoice where
  high : ι → Bool
  clear {i j} : i ≠ j → high i = high j → Disjoint (C.span i) (C.span j)

def flat (s : C.Separate univ) : C.HeightChoice where
  high _ := false
  clear ne _ := s trivial trivial ne

lemma heightChoice {a b} (ga : CompatibleClasses n a) (gb : CompatibleClasses n b)
    (full : ∀ i, i ∈ C.used a ∨ i ∈ C.used b) : Nonempty C.HeightChoice := by
  classical
  refine ⟨⟨fun i => decide (i ∈ C.used a), ?_⟩⟩
  intro i j ne e
  have ht : i ∈ C.used a ↔ j ∈ C.used a := by simpa using e
  by_cases h : i ∈ C.used a
  · exact C.separate ga h (ht.mp h) ne
  · exact C.separate gb ((full i).resolve_left h)
      ((full j).resolve_left (ht.not.mp h)) ne

end BeltSystem

lemma common_beltSystem (b : OneToThree n) {a c} (ga : CompatibleClasses n a)
    (gc : CompatibleClasses n c) :
    ∃ (ι : Type), Finite ι ∧ ∃ C : BeltSystem n ι,
      C.covers a ∧ C.covers c ∧ Nonempty C.HeightChoice := by
  let s : Set CurveClass := ↑a.support ∪ ↑c.support
  have : Finite s := a.support.finite_toSet.union c.support.finite_toSet
  obtain ⟨C, e⟩ := beltSystem (k := fun i : s => i.val) b
    (fun i : s => i.property.elim (fun m => ga.essentialClass m) (fun m => gc.essentialClass m)) Subtype.val_injective
  refine ⟨s, this, C, fun _ m => ⟨⟨_, .inl m⟩, e _⟩, fun _ m => ⟨⟨_, .inr m⟩, e _⟩,
    C.heightChoice ga gc fun i => ?_⟩
  change (C i).belt.curveClass ∈ s
  rw [e]
  exact i.property

lemma beltSystem_joint [Finite ι] (b : OneToThree n) {k : ι → CurveClass}
    (t : ∀ i, EssentialClass n (k i)) (inj : Injective k)
    (uniq : ∀ i j, NonperipheralClass n (k i) → NonperipheralClass n (k j) → i = j) :
    ∃ C : BeltSystem n ι, (∀ i, C.ribbonLabel i = k i) ∧ C.Separate univ := by
  obtain ⟨C, e⟩ := beltSystem b t inj
  exact ⟨C, e, C.separate_of fun i _ j _ m n => uniq _ _ (e i ▸ m) (e j ▸ n)⟩

end PageCuts

end

end OAI.Geometry.ExoticSphere
