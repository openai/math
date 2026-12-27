module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Arena.Mute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Continuous

/-!
Compatible values on time opens. Local generation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM

namespace Arena

/-- Family of slot shapes in one frame (face and root of `T`), with compatibility pattern.
Examples are a single slot, or all slots, or a grid. -/
structure Panel (T : Shape) where
  ι : Type
  cap : ι → ℝ → Window
  edge : ι → ι → Prop
  refl : ∀ i, edge i i
  le : ∀ i j, edge i j → (T.atW (cap j)).Over (cap i)

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {Y : Fielding} {A : Arena C Y}

variable [limits : HasLimitsOfSize.{0,0} C] [exactLim : AB5StarOfSize.{0,0} C]
  [pres : PreservesLimitsOfSize.{0,0} (FM.embedding C)]
omit limits exactLim pres

include limits exactLim pres in
/-- Compactness for simultaneous reading prescriptions. -/
lemma scatter {T : Shape}
    {ι : Type} (w : ι → ℝ → Window) (x : ι → A.E T.face)
    (h : ∀ s : Finset ι, ∃ z : A.E T.face, ∀ i ∈ s,
      A.read (T.atW (w i)) ⊤ (x i) = A.read (T.atW (w i)) ⊤ z) :
    ∃ z : A.E T.face, ∀ i,
      A.read (T.atW (w i)) ⊤ (x i) = A.read (T.atW (w i)) ⊤ z := by
  obtain ⟨z, hz⟩ := compact_solve (X := A.F.obj T.face)
    (fun i => A.π (T.atW (w i)) ⊤) (fun i => A.read (T.atW (w i)) ⊤ (x i)) (fun s =>
      (h s).imp fun _ e i hi => (e i hi).symm)
  exact ⟨z, fun i => (hz i).symm⟩

namespace Panel

variable {T : Shape} {P : Panel T} {i j : P.ι}
variable {v w : ℝ → Window} {D E : (ℝ → ℝ) → Prop} {t : ℝ → ℝ}
variable {x y : A.E T.face}

/-- Tests at i with closed footprint in D. -/
def Test (P : Panel T) (D : (ℝ → ℝ) → Prop) (i : P.ι) (v : ℝ → Window) : Prop :=
  (T.atW (P.cap i)).Over v ∧ ∀ t, (T.atW v).Foot t → D t

/-- Representatives for values on tests. -/
abbrev Data (P : Panel T) (A : Arena C Y) :=
  P.ι → (ℝ → Window) → A.E T.face

/-- Constant data from a single ambient element. -/
def pure (P : Panel T) (x : A.E T.face) : Data P A := fun _ _ => x

variable {f g h : Data P A}

/-- Compatible values on all tests in D.
Think “a section of the test sheaf.” -/
def Values (D : (ℝ → ℝ) → Prop) (f : Data P A) : Prop :=
  ∀ i j, P.edge i j → ∀ v, P.Test D i v → ∀ w, P.Test D j w → (T.atW w).Over v →
    A.read (T.atW v) ⊤ (f i v) = A.read (T.atW v) ⊤ (f j w)

/-- Equality as sections over D. -/
def Agree (D : (ℝ → ℝ) → Prop) (f g : Data P A) : Prop :=
  ∀ i v, P.Test D i v →
    A.read (T.atW v) ⊤ (f i v) = A.read (T.atW v) ⊤ (g i v)

lemma Test.mono (le : ∀ t, D t → E t) (h : P.Test D i v) : P.Test E i v :=
  ⟨h.1, fun t ht => le t (h.2 t ht)⟩

lemma Test.shrink (h : P.Test D i v) (le : (T.atW v).Over w) : P.Test D i w :=
  ⟨fun j hj => (le j hj).trans (h.1 j hj), fun t ht => h.2 t (le.foot ht)⟩

lemma Values.restrict (le : ∀ t, D t → E t) (h : Values E f) : Values D f :=
  fun i j p v hv w hw => h i j p v (hv.mono le) w (hw.mono le)

lemma values_pure (x : A.E T.face) : Values D (P.pure x) :=
  fun _ _ _ _ _ _ _ _ => rfl

lemma Agree.symm (a : Agree D f g) : Agree D g f := fun i v hv => (a i v hv).symm

lemma Agree.trans (a : Agree D f g) (b : Agree D g h) : Agree D f h :=
  fun i v hv => (a i v hv).trans (b i v hv)

lemma Agree.restrict (le : ∀ t, D t → E t) (a : Agree E f g) : Agree D f g :=
  fun i v hv => a i v (hv.mono le)

/-!
### Local generation
-/

/-- Input: compatible values on capped slots after multiplying all caps by a common
cutoff can be simultaneously realized by one ambient element. -/
def Full (P : Panel T) (A : Arena C Y) : Prop :=
  ∀ q : ℝ → Window, (∀ i x, q i x ≤ 1) → ∀ z : P.ι → A.E T.face,
    (∀ i j, P.edge i j →
      A.read (T.atW (P.cap i * q)) ⊤ (z i) = A.read (T.atW (P.cap i * q)) ⊤ (z j)) →
    ∃ x : A.E T.face, ∀ i,
      A.read (T.atW (P.cap i * q)) ⊤ (z i) = A.read (T.atW (P.cap i * q)) ⊤ x

/-- Cutoff window at plateau on the compact, supported in the open interval. -/
private lemma bar {K I : Set ℝ} (c : IsCompact K) (s : K ⊆ I)
    (op : IsOpen I) (ord : OrdConnected I) :
    ∃ q : Window, (∀ x, q x ≤ 1) ∧ tsupport q ⊆ I ∧ ∀ x ∈ K, q x = 1 := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · refine ⟨0, by simp, ?_, by simp⟩
    show tsupport (0 : ℝ → ℝ) ⊆ I
    simp
  obtain ⟨l, hl⟩ := c.exists_isLeast ne
  obtain ⟨r, hr⟩ := c.exists_isGreatest ne
  have L : ∀ᶠ ε in 𝓝 (0 : ℝ), l - ε ∈ I :=
    (continuous_const.sub continuous_id).continuousAt.eventually <|
      op.mem_nhds (by simpa using s hl.1)
  have R : ∀ᶠ ε in 𝓝 (0 : ℝ), r + ε ∈ I :=
    (continuous_const.add continuous_id).continuousAt.eventually <|
      op.mem_nhds (by simpa using s hr.1)
  obtain ⟨ε, ⟨le, re⟩, hε⟩ :=
    ((L.and R).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  refine ⟨_, fun _ => Window.plateau_le_one .., ?_,
    fun x h => Window.plateau_one hε ⟨hl.2 h, hr.2 h⟩⟩
  refine (closure_minimal ?_ isClosed_Icc).trans (ord.out le re)
  exact fun x hx => Ioo_subset_Icc_self ((Window.plateau_pos hε).mp
    ((Window.nonneg ..).lt_of_ne hx.symm))

/-- Set given by per-leaf lag conditions. -/
def rect (T : Shape) (I : ℝ → Set ℝ) (t : ℝ → ℝ) : Prop :=
  ∀ i ∈ T.leaves, t i - t T.root ∈ I i

/-- Test supports fit where required (test with nonempty footprint). -/
private lemma fits {I : ℝ → Set ℝ} (h : P.Test (rect T I) i v)
    (ht : (T.atW v).Foot t) (a) (ha : a ∈ T.leaves) :
    tsupport (v a) ⊆ I a := by
  intro x hx
  let s := Function.update t a (x + t T.root)
  have sr : s T.root = t T.root := Function.update_of_ne (Finset.mem_erase.mp ha).1.symm ..
  have lag : s a - s T.root = x := by rw [sr]; simp [s]
  have ft : (T.atW v).Foot s := by
    intro j hj
    change s j - s T.root ∈ tsupport (v j)
    obtain rfl | ne := eq_or_ne j a
    · rwa [lag]
    · rw [sr, show s j = t j from Function.update_of_ne ne ..]
      exact ht j hj
  exact lag ▸ h.2 s ft a ha

private structure Ink (P : Panel T) (D : (ℝ → ℝ) → Prop) where
  i : P.ι
  v : ℝ → Window
  test : P.Test D i v
  visible : ∃ t, (T.atW v).Foot t

include limits exactLim pres

/-- Exhaust by common cutoff multipliers: solve on any finite batch of tests
using a cutoff at plateau on all the requested supports.
Then solve simultaneously by arena compactness. -/
lemma Values.box (lt : Y.Live T) (full : P.Full A) (I : ℝ → Set ℝ)
    (op : ∀ i, IsOpen (I i)) (ord : ∀ i, OrdConnected (I i))
    (hf : Values (rect T I) f) :
    ∃ x, Agree (rect T I) f (P.pure x) := by
  suffices ∃ x : A.E T.face, ∀ l : Ink P (rect T I),
      A.read (T.atW l.v) ⊤ (f l.i l.v) = A.read (T.atW l.v) ⊤ x by
    obtain ⟨x, hx⟩ := this
    refine ⟨x, fun i v hv => ?_⟩
    by_cases h : ∃ t, (T.atW v).Foot t
    · exact hx ⟨i, v, hv, h⟩
    · exact read_empty (lt.atW v) (fun t ht => h ⟨_, ht.foot⟩) _ _
  refine scatter (T := T) _ _ (fun s => ?_)
  let K a := ⋃ l ∈ s, tsupport (l.v a)
  have comp a : IsCompact (K a) := s.isCompact_biUnion fun l _ => (l.v a).compact
  have sub (a) (ha : a ∈ T.leaves) : K a ⊆ I a := by
    refine iUnion₂_subset fun l _ => ?_
    obtain ⟨t, ht⟩ := l.visible
    exact fits l.test ht a ha
  have cut a : ∃ q : Window, (∀ x, q x ≤ 1) ∧ (a ∈ T.leaves →
      tsupport q ⊆ I a ∧ ∀ x ∈ K a, q x = 1) := by
    by_cases ha : a ∈ T.leaves
    · simpa [ha] using bar (comp a) (sub a ha) (op a) (ord a)
    · exact ⟨0, by simp, fun h => (ha h).elim⟩
  choose q bound good using cut
  have test i : P.Test (rect T I) i (P.cap i * q) :=
    ⟨fun a _ x => mul_le_of_le_one_right (Window.nonneg ..) (bound a x),
      fun t ht a ha => (good a ha).1 (tsupport_mul_subset_right (ht a ha))⟩
  obtain ⟨x, hx⟩ := full q bound (fun i => f i (P.cap i * q)) fun i j h =>
    hf i j h _ (test i) _ (test j) fun a ha t =>
      mul_le_mul_of_nonneg_right (P.le i j h a ha t) (Window.nonneg ..)
  refine ⟨x, fun l hl => ?_⟩
  have over : (T.atW (P.cap l.i * q)).Over l.v := by
    intro a ha t
    by_cases e : l.v a t = 0
    · rw [e]; exact Window.nonneg ..
    have one : q a t = 1 := (good a ha).2 t (mem_iUnion₂.mpr ⟨l, hl, subset_closure e⟩)
    simpa [one] using l.test.1 a ha t
  exact (hf l.i l.i (P.refl _) _ l.test _ (test l.i) over).trans
    (read_over (T := T.atW (P.cap l.i * q)) (lt.atW _) over (hx l.i))

/-- On the entire space. -/
lemma Values.global (lt : Y.Live T) (full : P.Full A) (hf : Values (fun _ => True) f) :
    ∃ x, Agree (fun _ => True) f (P.pure x) := by
  have h : rect T (fun _ => univ) = fun _ => True := by ext; simp [rect]
  rw [← h] at hf ⊢
  exact hf.box lt full _ (fun _ => isOpen_univ) (fun _ => ordConnected_univ)

omit limits exactLim pres

/-!
### Germs
-/

/-- Equality on a neighborhood. -/
def Same (t : ℝ → ℝ) (f g : Data P A) : Prop :=
  ∃ ε > 0, Agree (Near T.face t ε) f g

lemma Agree.same (a : Agree D f g) (s : ∀ᶠ u in lagFilter T.face t, D u) : Same t f g :=
  let ⟨_, r, le⟩ := s
  ⟨_, r, a.restrict le⟩

lemma Same.symm (s : Same t f g) : Same t g f :=
  let ⟨_, r, s⟩ := s
  ⟨_, r, s.symm⟩

lemma Same.trans (a : Same t f g) (b : Same t g h) : Same t f h :=
  let ⟨_, r, a⟩ := a
  let ⟨_, q, b⟩ := b
  ⟨_, lt_min r q, (a.restrict fun _ h => h.mono (min_le_left ..)).trans
    (b.restrict fun _ h => h.mono (min_le_right ..))⟩

lemma Same.eventually (a : Same t f g) :
    ∀ᶠ u in lagFilter T.face t, Same u f g := by
  obtain ⟨_, r, a⟩ := a
  exact (eventually_lagFilter (eventually_near r)).mono fun _ => a.same

include limits exactLim pres in
/-- Around each point of an open, any section is pure (one ambient representative). -/
lemma Values.local_rep (lt : Y.Live T) (full : P.Full A) (hf : Values D f)
    (op : Open T.face D) (ht : D t) :
    ∃ x, Same t f (P.pure x) := by
  obtain ⟨ε, hε, h⟩ := op t ht
  let I i := Metric.ball (t i - t T.root) (ε / 2)
  have sub : ∀ u, rect T I u → D u := fun u hu =>
    h u (Shape.near_of_leaves hε fun i hi => by
      rw [← Real.dist_eq]; exact hu i hi)
  obtain ⟨x, a⟩ := (hf.restrict sub).box lt full I (fun _ => Metric.isOpen_ball)
    (fun i => (convex_ball _ _).ordConnected)
  exact ⟨x, a.same ⟨_, half_pos hε, fun u hu i hi => by
    change dist _ _ < _
    rw [Real.dist_eq]
    exact hu i (Finset.mem_erase.mp hi).2 T.root lt.root⟩⟩

lemma Same.mute (s : Same t f g) (hf : Values D f) (hg : Values E g)
    (d : P.Test D i v) (e : P.Test E i v) : A.Mute (T.atW v) t (f i v) (g i v) := by
  obtain ⟨_, r, a⟩ := s
  exact ⟨_, half_pos r, fun w le ti =>
    (hf _ _ (P.refl i) _ (d.shrink le) _ d le).symm.trans <|
      (a i w ⟨(d.shrink le).1, fun _ => ti.mono_foot (half_lt_self r)⟩).trans <|
        hg _ _ (P.refl i) _ (e.shrink le) _ e le⟩

lemma Same.top (s : Same t (P.pure x) (P.pure y)) (i) :
    A.Mute (T.atW (P.cap i)) t x y :=
  have d : P.Test (fun _ => True) i (P.cap i) :=
    ⟨fun _ _ => le_rfl, fun _ _ => trivial⟩
  s.mute (values_pure _) (values_pure _) d d

/-- For a finite panel, germ agreement of global representatives amounts to
agreement on each slot germ. -/
lemma same_pure_iff [Finite P.ι] (lt : Y.Live T) :
    Same t (P.pure x) (P.pure y) ↔ ∀ i, A.Mute (T.atW (P.cap i)) t x y := by
  refine ⟨fun h => h.top, fun h => ?_⟩
  obtain ⟨_, r, g⟩ : ∀ᶠ u in lagFilter T.face t, ∀ i, A.Mute (T.atW (P.cap i)) u x y :=
    eventually_all.mpr fun i => (h i).eventually
  exact ⟨_, r, fun i v d => Mute.detect (lt.atW _) fun u hu =>
    (g u (d.2 u hu) i).over (T := T.atW (P.cap i)) d.1⟩

/-!
### Sheaf gluing
-/

/-- Cover the open, or at least the parts relevant to the panel. -/
def Cover (P : Panel T) {κ : Sort*} (D : (ℝ → ℝ) → Prop) (B : κ → (ℝ → ℝ) → Prop) :
    Prop :=
  ∀ i t, (T.atW (P.cap i)).Foot t → D t → ∃ k, B k t

section

variable (lt : Y.Live T) {κ : Sort*} (B : κ → (ℝ → ℝ) → Prop)
include lt

/-- Separatedness (also uniqueness in `glue`). -/
lemma separated (op : ∀ k, Open T.face (B k)) (cov : P.Cover D B)
    (hf : Values D f) (hg : Values D g)
    (h : ∀ k, Agree (B k) f g) : Agree D f g := by
  intro i v d
  refine Mute.detect (lt.atW _) (fun t ht => ?_)
  obtain ⟨k, hk⟩ := cov i t (d.1.foot ht) (d.2 t ht)
  exact ((h k).same ((op k).eventually hk)).mute hf hg d d

include limits exactLim pres

/-- Sheaf gluing for test sections on opens. -/
lemma glue (full : P.Full A) (op : ∀ k, Open T.face (B k))
    (cov : P.Cover D B) (sub : ∀ k t, B k t → D t)
    (p : κ → Data P A) (hp : ∀ k, Values (B k) (p k))
    (matchup : ∀ k l, Agree (fun t => B k t ∧ B l t) (p k) (p l)) :
    ∃ f, Values D f ∧ ∀ k, Agree (B k) f (p k) := by
  -- Represent patches on germs.
  have pick (t) : ∃ x, ∀ k, B k t → Same t (P.pure x) (p k) := by
    by_cases h : ∃ k, B k t
    · obtain ⟨k, hk⟩ := h
      obtain ⟨x, s⟩ := (hp k).local_rep lt full (op k) hk
      exact ⟨x, fun l hl => s.symm.trans
        ((matchup k l).same (((op k).eventually hk).and ((op l).eventually hl)))⟩
    exact ⟨0, fun k hk => (h ⟨k, hk⟩).elim⟩
  choose x hx using pick
  -- Glue at each test by the subdivision result.
  have one (i v) (d : P.Test D i v) :
      ∃ y : A.E T.face, ∀ t, A.Mute (T.atW v) t y (x t) := by
    refine Mute.paste (lt.atW v) x (fun t ht => ?_)
    obtain ⟨k, hk⟩ := cov i t (d.1.foot ht) (d.2 t ht)
    refine ⟨x t, ?_⟩
    filter_upwards [(hx t k hk).eventually, (op k).eventually hk] with u s hu
    exact (s.trans (hx u k hu).symm).mute (values_pure _) (values_pure _) d d
  choose! f hf using one
  -- Check compatibility and matching on germs.
  refine ⟨f, fun i j _ v d w e le => ?_, fun k i v d => ?_⟩
  · exact Mute.detect (lt.atW _) fun t _ =>
      (hf i v d t).trans ((hf j w e t).symm.over (T := T.atW w) le)
  · exact Mute.detect (lt.atW _) fun t ht =>
      (hf i v (d.mono (sub k)) t).trans
        ((hx t k (d.2 t ht)).mute (values_pure _) (hp k) d d)

/-- Glue representatives offered on opens. Enough to check coverage and matching
on the footprint of each slot. -/
lemma drivers (full : P.Full A) (p : κ → A.E T.face)
    (op : ∀ k, Open T.face (B k))
    (cov : ∀ i t, (T.atW (P.cap i)).Foot t → ∃ k, B k t)
    (matchup : ∀ i t, (T.atW (P.cap i)).Foot t → ∀ k l, B k t → B l t →
      A.Mute (T.atW (P.cap i)) t (p k) (p l)) :
    ∃ x : A.E T.face, ∀ k t, B k t → Same t (P.pure x) (P.pure (p k)) := by
  have m k l : Agree (fun t => B k t ∧ B l t) (P.pure (p k)) (P.pure (p l)) := by
    intro i v d
    refine Mute.detect (lt.atW _) (fun t ht => ?_)
    obtain ⟨hk, hl⟩ := d.2 t ht
    exact (matchup i t (d.1.foot ht) k l hk hl).over (T := T.atW (P.cap i)) d.1
  obtain ⟨f, h, hf⟩ := glue (D := fun _ => True) lt B full op
    (fun i t ht _ => cov i t ht) (fun _ _ _ => trivial) _ (fun _ => values_pure _) m
  obtain ⟨x, hx⟩ := h.global lt full
  exact ⟨x, fun k _ hk => ((hx.symm.same (.of_forall fun _ => trivial)).trans
    ((hf k).same ((op k).eventually hk)))⟩

end

/-!
### Slot and ambient panels
-/

/-- Slot panel. -/
def slot (T : Shape) : Panel T where
  ι := Unit
  cap _ := T.w
  edge _ _ := True
  refl _ := trivial
  le _ _ _ _ _ := le_rfl

lemma slot_full : (slot T).Full A := fun _ _ z _ => ⟨z (), by rintro ⟨⟩; rfl⟩

/-- Ambient panel: shape now arbitrary with given face and root.
Caps run through all windows, so this prescribes values on **all** tests.
Duplicates do not matter by compatibility (each test is itself a cap).
-/
def ambient (T : Shape) : Panel T where
  ι := ℝ → Window
  cap := id
  edge i j := (T.atW j).Over i
  refl _ _ _ := le_rfl
  le _ _ := id

include limits exactLim pres in
/-- After cutoff, finitely many desired values can be read from a common upper.
Simultaneous realization now follows by compactness. -/
lemma ambient_full : (ambient T).Full A := by
  intro q _ z h
  refine scatter (T := T) (fun i : ℝ → Window => i * q) z (fun s => ?_)
  change Finset (ℝ → Window) at s
  let m := ∑ i ∈ s, i
  exact ⟨z m, fun i hi => h i _ fun j _ =>
    (Finset.single_le_sum (f := id)
      (fun (_ : ℝ → Window) _ _ => Window.zero_le _) hi : i ≤ ∑ i ∈ s, i) j⟩

/-- Ambient germ agreement descends along face growth (and is independent of root).
Transfer by sufficiently thick local windows. -/
lemma Same.via {U : Shape} (lt : Y.Live T) (lu : Y.Live U) (sub : T.face ⊆ U.face)
    (s : Same t ((ambient T).pure x) ((ambient T).pure y)) :
    Same t ((ambient U).pure (A.via sub x)) ((ambient U).pure (A.via sub y)) := by
  obtain ⟨_, r, s⟩ := s
  obtain ⟨q, h⟩ := Shape.aperture lt.root t (half_pos r)
  obtain ⟨_, δ, g⟩ := h.plateau
  refine ⟨_, δ, fun i v d => ?_⟩
  obtain ⟨w, p⟩ := Shape.exists_source_one T (U.atW v) lt.root sub
  have eq := s (w * q) (w * q) ⟨fun _ _ => le_rfl,
    fun _ => (h.tighten (T := T.atW w)).mono_foot (half_lt_self r)⟩
  refine read_via (lt.atW (w * q)) (lu.atW v) ⟨sub, ?_⟩ eq
  intro u hu
  have route := Shape.Flat.route (T := T.atW w) (g u ((d.2 u hu.foot).sub sub))
  exact route.trans (U := T.atW w) lt.root lt.root Finset.Subset.rfl sub (p.pays u) hu

end Panel
end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
