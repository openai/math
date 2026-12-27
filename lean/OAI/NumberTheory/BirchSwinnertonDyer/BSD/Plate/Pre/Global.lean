module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull

/-!
# Sections by raw data

* `sectionOf`, `sectionOn` turn valid finite raw data into sections.
* `Glues` if such sections suffice.
* `Reading` criterion: data fields whose local equality is exact.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
open Filter Topology

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]
variable {P : Pre X A} {a b : A} {i : ℤ} {x : X} {U : Set X}

/-- Raw datum a finite sum of its parts. -/
def Small (P : Pre X A) (a : A) : Prop := ∃ s : Finset ℤ, (∑ i ∈ s, P.part i a) = a

lemma Deg.small (h : P.Deg i a) : P.Small a := ⟨{i},by simpa using h.eq⟩

@[simp] lemma small_part (P : Pre X A) (i a) : P.Small (P.part i a) := (P.deg_part i a).small
@[simp] lemma small_zero (P : Pre X A) : P.Small 0 := (P.deg_zero 0).small

namespace Small

lemma neg (h : P.Small a) : P.Small (-a) := by
  obtain ⟨s,e⟩ := h
  exact ⟨s,by simp [e]⟩

lemma add (h : P.Small a) (k : P.Small b) : P.Small (a+b) := by
  have mono (x : A) (s t : Finset ℤ) (hst : s ⊆ t) (e : ∑ i ∈ s, P.part i x = x) :
      ∑ i ∈ t, P.part i x = x := by
    refine Eq.trans (Finset.sum_subset hst ?_).symm e
    intro i _ hi
    rw [← e, map_sum]
    simp [part_part, hi]
  obtain ⟨s,e⟩ := h
  obtain ⟨t,f⟩ := k
  refine ⟨s ∪ t, ?_⟩
  simp only [map_add, Finset.sum_add_distrib]
  rw [mono a s _ Finset.subset_union_left e, mono b t _ Finset.subset_union_right f]

lemma sub (h : P.Small a) (k : P.Small b) : P.Small (a-b) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma smul {R : Type} [CommRing R] [Module R A] [P.Linear R] (h : P.Small a) (r : R) :
    P.Small (r • a) := by
  obtain ⟨s,e⟩ := h
  exact ⟨s,by simp [Linear.part_smul, ← Finset.smul_sum, e]⟩

end Small

lemma small_sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, P.Small (f i)) :
    P.Small (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Small.add) P.small_zero h

lemma Small.d (h : P.Small a) : P.Small (P.d a) := by
  obtain ⟨s,e⟩ := h
  rw [← e, map_sum]
  apply small_sum
  simp [d_part]

lemma Small.joint (h : P.Small a) : DG.Joint P.sheaf.stalk (fun x => P.germ x a) := by
  obtain ⟨s,e⟩ := h
  refine DG.joint_iff.mpr ⟨s,fun i hi x => ?_⟩
  by_cases hg : P.Good a x
  · rw [P.part_germ hg, ← e]
    simp [part_part, hi]
  · rw [P.germ_of_bad hg, map_zero]

lemma exists_small {ι : Type} (p : ι → X)
    (g : ∀ i, P.Good a (p i))
    (j : DG.Joint (fun i => P.sheaf.stalk (p i)) (fun i => P.germ (p i) a)) :
    ∃ b, P.Small b ∧ ∀ i, P.Rel (p i) b a := by
  obtain ⟨s,e⟩ := (DG.weakPi _).small_iff.mp j
  refine ⟨∑ n ∈ s, P.part n a, small_sum (fun _ _ => P.small_part ..), fun i => ?_⟩
  rw [← P.germ_eq (good_sum (fun _ _ => (g i).part _)) (g i),
    P.germ_sum (fun _ _ => (g i).part _)]
  simp only [← P.part_germ (g i)]
  simpa using! congrFun e i

/-- Global section by raw datum. -/
def sectionOf (P : Pre X A) (a : A) (g : ∀ x, P.Good a x) (h : P.Small a) : P.sheaf.Γ :=
  Sheaf.Γ.mk _ (fun x => (g x).germ) h.joint

@[simp] lemma sectionOf_apply (g h x) : P.sectionOf a g h x = P.germ x a := rfl

/-- Section on any subset by raw datum. -/
def sectionOn (P : Pre X A) (U : Set X) (a : A) (g : ∀ x ∈ U, P.Good a x) (h : P.Small a) :
    P.sheaf.ΓOn U :=
  Sheaf.Γ.mk (fun x => P.germ x a)
    (fun x => (P.sheaf.toPull (.subtype U)).good (y := x) (g x x.2).germ)
    (h.joint.comp Subtype.val)

@[simp] lemma sectionOn_apply (g h x) : P.sectionOn U a g h x = P.germ x a := rfl

lemma exists_germ_small (P : Pre X A) (z : P.sheaf.stalk x) :
    ∃ a, P.Good a x ∧ P.Small a ∧ P.germ x a = z := by
  obtain ⟨a,ha,rfl⟩ := P.exists_germ z
  obtain ⟨s,e⟩ := P.sum_part ha
  exact ⟨_, good_sum (fun _ _ => ha.part _),
    small_sum (fun _ _ => P.small_part ..), Rel.germ e⟩

lemma local_sectionOn (s : P.sheaf.ΓOn U) (x : U) :
    ∃ a, P.Good a x ∧ P.Small a ∧ ∀ᶠ y in 𝓝 (x:X), ∀ hy, P.germ y a = s ⟨y,hy⟩ := by
  obtain ⟨t,h,_,e⟩ := s.germ_joint x
  obtain ⟨a,ha,sa,ea⟩ := P.exists_germ_small (t x)
  refine ⟨a,ha,sa,?_⟩
  filter_upwards [ha.germ.eq h ea,e] with y hy ey using fun h => hy.trans (ey h)

/-- One raw datum can uniformly represent given stalk values at every
point near which those values are a section. -/
def Glues (P : Pre X A) : Prop :=
  ∀ s : ∀ x, P.sheaf.stalk x, ∃ a, ∀ x, P.sheaf.Good x s → P.Good a x ∧ P.germ x a = s x

namespace Glues

variable (h : P.Glues)
include h

lemma global (s : P.sheaf.Γ) :
    ∃ a, P.Small a ∧ ∀ x, P.Good a x ∧ P.germ x a = s x := by
  obtain ⟨a,k⟩ := h s
  have g x := (k x (s.good x)).1
  have e x := (k x (s.good x)).2
  have j : DG.Joint P.sheaf.stalk (fun x => P.germ x a) := by
    rw [funext e]
    exact s.joint
  obtain ⟨b,hb,r⟩ := exists_small id g j
  exact ⟨b,hb,fun x => ⟨(g x).congr (r x).symm, (r x).germ.trans (e x)⟩⟩

lemma on_open (hu : IsOpen U) (s : P.sheaf.ΓOn U) :
    ∃ a, P.Small a ∧ ∀ x (hx : x ∈ U), P.Good a x ∧ P.germ x a = s ⟨x,hx⟩ := by
  obtain ⟨a,k⟩ := h s.pad
  have g (x : U) := (k x (s.pad_good hu x.2)).1
  have e (x : U) := (k x (s.pad_good hu x.2)).2.trans (s.pad_coe x)
  have j : DG.Joint (fun x : U => P.sheaf.stalk x) (fun x => P.germ x a) := by
    rw [funext e]
    exact s.joint
  obtain ⟨b,hb,r⟩ := exists_small Subtype.val g j
  exact ⟨b,hb,fun x hx =>
    ⟨(g ⟨x,hx⟩).congr (r _).symm, (r ⟨x,hx⟩).germ.trans (e _)⟩⟩

lemma exists_sectionOf (s : P.sheaf.Γ) :
    ∃ a g d, P.sectionOf a g d = s := by
  obtain ⟨a,ha,e⟩ := h.global s
  exact ⟨a,fun x => (e x).1,ha,Sheaf.Γ.ext fun x => (e x).2⟩

lemma exists_sectionOn (hu : IsOpen U) (s : P.sheaf.ΓOn U) :
    ∃ a g d, P.sectionOn U a g d = s := by
  obtain ⟨a,ha,e⟩ := h.on_open hu s
  exact ⟨a,fun x hx => (e x hx).1,ha,Sheaf.Γ.ext fun x => (e x x.2).2⟩

lemma global_deg {s : P.sheaf.Γ} (ds : P.sheaf.Γ.Deg i s) :
    ∃ a, P.Deg i a ∧ ∀ x, P.Good a x ∧ P.germ x a = s x := by
  obtain ⟨a,_,e⟩ := h.global s
  refine ⟨P.part i a,P.deg_part ..,fun x => ⟨(e x).1.part i,?_⟩⟩
  rw [← P.part_germ (e x).1, (e x).2]
  exact ((P.sheaf.eval x).graded ds).eq

lemma on_open_deg (hu : IsOpen U) {s : P.sheaf.ΓOn U} (ds : (P.sheaf.ΓOn U).Deg i s) :
    ∃ a, P.Deg i a ∧ ∀ x (hx : x ∈ U), P.Good a x ∧ P.germ x a = s ⟨x,hx⟩ := by
  obtain ⟨a,_,e⟩ := h.on_open hu s
  refine ⟨P.part i a,P.deg_part ..,fun x hx => ⟨(e x hx).1.part i,?_⟩⟩
  rw [← P.part_germ (e x hx).1, (e x hx).2]
  exact (((P.sheaf.restrict U).eval ⟨x,hx⟩).graded ds).eq

end Glues

/-! ### Raw data given by fields -/

variable {ι : Type*} {M : ι → Type*}

/-- The raw data can be read as fields on `ι` over `X`, with local equality
as the equivalence relation on germs.

E.g. fields defined on the complement of a divisor. Only surjectivity needed:
we can have fields defined even on the divisor, but ignoring those values,
so as far as vanishing is concerned we only read at points of the complement.
-/
structure Reading (P : Pre X A) (p : ι → X) (read : A → ∀ i, M i) : Prop where
  surj : Function.Surjective read
  rel (x : X) (a b : A) : P.Rel x a b ↔ ∀ᶠ y in 𝓝 x, ∀ i, p i = y → read a i = read b i

variable {p : ι → X} {read : A → ∀ i, M i}

namespace Reading

variable (h : P.Reading p read)
include h

/-- Read a field value from the stalk. -/
def value (_ : P.Reading p read) (i : ι) (z : P.sheaf.stalk (p i)) : M i :=
  read (P.exists_germ z).choose i

lemma value_germ (i : ι) (ha : P.Good a (p i)) :
    h.value i (P.germ (p i) a) = read a i := by
  obtain ⟨hg,e⟩ := (P.exists_germ (P.germ (p i) a)).choose_spec
  exact ((h.rel _ _ _).mp ((P.germ_eq hg ha).mp e)).self_of_nhds i rfl

lemma represents_iff {s} (hs : P.sheaf.Good x s) :
    (P.Good a x ∧ P.germ x a = s x) ↔
    ∀ᶠ y in 𝓝 x, ∀ i, p i = y → read a i = h.value i (s (p i)) := by
  constructor
  · rintro ⟨g,e⟩
    filter_upwards [g.eventually,g.germ.eq hs e] with y gy ey i rfl
    rw [← ey, h.value_germ i gy]
  · obtain ⟨b,g,e⟩ := P.sheaf_good.mp hs
    intro ha
    have r : P.Rel x a b := by
      rw [h.rel]
      filter_upwards [ha,g.eventually,e] with y hy gy ey i rfl
      rw [hy i rfl, ← ey, h.value_germ i gy]
    exact ⟨g.congr r.symm, r.germ.trans e.self_of_nhds⟩

lemma glues : P.Glues := by
  intro s
  obtain ⟨a,e⟩ := h.surj (fun i => h.value i (s (p i)))
  exact ⟨a,fun x hs => (h.represents_iff hs).mpr
    (Eventually.of_forall fun y i _ => congrFun e i)⟩

lemma represents_on_iff (hu : IsOpen U) (s : P.sheaf.ΓOn U) :
    (∀ x (hx : x ∈ U), P.Good a x ∧ P.germ x a = s ⟨x,hx⟩) ↔
    ∀ i (hi : p i ∈ U), read a i = h.value i (s ⟨_,hi⟩) := by
  constructor
  · intro e i hi
    rw [← (e _ hi).2,h.value_germ i (e _ hi).1]
  · intro e x hx
    rw [← s.pad_of_mem hx, h.represents_iff (s.pad_good hu hx)]
    filter_upwards [hu.mem_nhds hx] with y hy i rfl
    rw [s.pad_of_mem hy, e i hy]

lemma global_ext {s t : P.sheaf.Γ}
    (e : ∀ i, h.value i (s (p i)) = h.value i (t (p i))) : s = t := by
  ext x
  obtain ⟨a,ha,ea⟩ := P.exists_germ (s x)
  have es := (h.represents_iff (s.good x)).mp ⟨ha,ea⟩
  have et : P.Good a x ∧ P.germ x a = t x := (h.represents_iff (t.good x)).mpr
    (es.mono fun _ hy i hi => (hy i hi).trans (e i))
  exact ea.symm.trans et.2

lemma on_ext (hu : IsOpen U) {s t : P.sheaf.ΓOn U}
    (e : ∀ i (hi : p i ∈ U), h.value i (s ⟨_,hi⟩) = h.value i (t ⟨_,hi⟩)) : s = t := by
  obtain ⟨a,_,eq⟩ := h.glues.on_open hu s
  have es := (h.represents_on_iff hu s).mp eq
  have et := (h.represents_on_iff (a := a) hu t).mpr fun i hi => (es i hi).trans (e i hi)
  exact Sheaf.Γ.ext fun x => (eq x x.2).2.symm.trans (et x x.2).2

end Reading

lemma reading_of_null [∀ i, AddCommGroup (M i)] (p : ι → X) (read : A →+ (∀ i, M i))
    (surj : Function.Surjective read)
    (h : ∀ x a, P.Null a x ↔ ∀ᶠ y in 𝓝 x, ∀ i, p i = y → read a i = 0) :
    P.Reading p read :=
  ⟨surj, fun x a b => by simp [rel_iff, h, sub_eq_zero]⟩

lemma reading_pi {F : X → Type} [∀ x, AddCommGroup (F x)]
    (P : Pre X (∀ x, F x)) (h : ∀ x a, P.Null a x ↔ ∀ᶠ y in 𝓝 x, a y = 0) :
    P.Reading id (M := F) id :=
  ⟨Function.surjective_id, fun x a b => by simp [rel_iff, h, sub_eq_zero]⟩

lemma reading_restrict {J : Type} {F : J → Type} [∀ j, AddCommGroup (F j)]
    (P : Pre X (∀ j, F j)) (p : ι → X) (e : ι → J) (he : Function.Injective e)
    (h : ∀ x a, P.Null a x ↔ ∀ᶠ y in 𝓝 x, ∀ i, p i = y → a (e i) = 0) :
    P.Reading p (fun a i => a (e i)) := by
  classical
  refine ⟨?_,fun x a b => by simp [rel_iff, h, sub_eq_zero]⟩
  intro g
  have (j : J) : ∃ z : F j, ∀ i (k : e i = j), k ▸ g i = z := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      refine ⟨g i,fun i' k => ?_⟩
      obtain rfl := he k
      rfl
    · exact ⟨0,fun i k => (hj ⟨i,k⟩).elim⟩
  choose a ha using this
  exact ⟨a,funext fun i => (ha (e i) i rfl).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
