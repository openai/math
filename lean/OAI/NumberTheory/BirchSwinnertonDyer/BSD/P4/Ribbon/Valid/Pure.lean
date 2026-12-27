module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Guard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Detector

/-!
# The purity test

Tests on shrinks. This is our specification of cuts, usable
during their incremental construction (Boolean operations and
limits via approximation).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic G Rays Log

namespace Valid

variable {X Y Z : Ribbon} {s t : Times} (hx : X.Valid C) (hy : Y.Valid C)
variable {R S : Raw C.R.A}

/-- Detection by shrinks on either side. -/
lemma detects (hs : IsSector X.star.face s) (x : hx.atl.G R)
    (k : ∀ {Y : Ribbon} hy g, Y.times.Nonempty → Y.times ⊆ s ∨ Y.times ⊆ sᶜ →
      act (hx.trim (Y:=Y) hy g) x = 0) : x = 0 := by
  exact hx.detect_global_zero x (both_safe _ hs (fun _ => k))

lemma detect_eq {A : Ocean C} {f g : A ⟶ hx.atl} (hs : IsSector X.star.face s)
    (k : ∀ {Y : Ribbon} hy q, Y.times.Nonempty → Y.times ⊆ s ∨ Y.times ⊆ sᶜ →
      f ≫ hx.trim (Y:=Y) hy q = g ≫ hx.trim hy q) : f = g := by
  refine act_ext (fun x => sub_eq_zero.mp (hx.detects hs _ (fun hy q ne e => ?_)))
  rw [map_sub,← act_comp,k hy q ne e,act_comp,sub_self]

/-- A would-be sector projector: test by shrinking, in either side. -/
structure Pure (s : Times) (f : hx.atl ⟶ hx.atl) : Prop where
  yes {Y : Ribbon} hy (g : X.Shrink Y) (ne : Y.times.Nonempty)
    (inside : Y.times ⊆ s) : f ≫ hx.trim hy g = hx.trim hy g
  no {Y : Ribbon} hy (g : X.Shrink Y) (ne : Y.times.Nonempty)
    (outside : Y.times ⊆ sᶜ) : f ≫ hx.trim hy g = 0

namespace Pure

lemma empty : hx.Pure ∅ 0 where
  yes _ _ ne e := (ne.mono e).ne_empty rfl |>.elim
  no _ _ _ _ := Limits.zero_comp

lemma univ : hx.Pure Set.univ (𝟙 _) where
  yes _ _ _ _ := Category.id_comp _
  no _ _ ne e := ((ne.mono e).ne_empty (by simp)).elim

variable {hx hy} {f g : hx.atl ⟶ hx.atl}

lemma swap (p : hx.Pure s f) (e : ∀ r ∈ X.times, (r ∈ s ↔ r ∈ t)) : hx.Pure t f where
  yes hy h ne k := p.yes hy h ne fun _ b => (e _ (h.times b)).mpr (k b)
  no hy h ne k := p.no hy h ne fun _ b c => k b ((e _ (h.times b)).mp c)

lemma unique (p : hx.Pure s f) (p' : hx.Pure s g) (hs : IsSector X.star.face s) : f = g := by
  apply hx.detect_eq hs
  rintro Y hy h ne (e|e)
  · exact (p.yes hy h ne e).trans (p'.yes hy h ne e).symm
  · exact (p.no hy h ne e).trans (p'.no hy h ne e).symm

lemma compl (p : hx.Pure s f) : hx.Pure sᶜ (𝟙 _ - f) where
  yes hy h ne e := by rw [Preadditive.sub_comp,p.no hy h ne e,sub_zero,Category.id_comp]
  no hy h ne e := by
    rw [compl_compl] at e
    rw [Preadditive.sub_comp,p.yes hy h ne e,Category.id_comp,sub_self]

lemma inter (p : hx.Pure s f) (p' : hx.Pure t g) (ht : IsSector X.star.face t) :
    hx.Pure (s ∩ t) (f ≫ g) where
  yes hy h ne e := by
    rw [Category.assoc,p'.yes hy h ne (fun _ z => (e z).2),
      p.yes hy h ne (fun _ z => (e z).1)]
  no hy h _ e := by
    apply hy.detect_eq (h.face ▸ ht)
    intro Z hz k ne b
    rw [Limits.zero_comp,Category.assoc,trim_comp,Category.assoc]
    rcases b with b|b
    · rw [p'.yes _ _ ne b]
      exact p.no _ _ ne (fun _ z hz => e (k.times z) ⟨hz,b z⟩)
    · rw [p'.no _ _ ne b, Limits.comp_zero]

lemma trim (p : hx.Pure s f) {k} (q : hy.Pure s k)
    (hs : IsSector X.star.face s) (h : X.Shrink Y) :
    f ≫ hx.trim hy h = hx.trim hy h ≫ k := by
  apply hy.detect_eq (h.face ▸ hs)
  intro Z hz t ne e
  rw [Category.assoc,trim_comp,Category.assoc]
  rcases e with e|e
  · rw [p.yes _ _ ne e,q.yes _ _ ne e,trim_comp]
  · rw [p.no _ _ ne e,q.no _ _ ne e,Limits.comp_zero]

lemma idem (p : hx.Pure s f) (hs : IsSector X.star.face s) : f ≫ f = f :=
  p.unique (by simpa using p.inter p hs) hs |>.symm

lemma agree_trim (p : hx.Pure s f) (p' : hx.Pure t g) (hs : IsSector X.star.face s)
    (h : X.Shrink Y) (e : ∀ r ∈ Y.times, (r ∈ s ↔ r ∈ t)) :
    f ≫ hx.trim hy h = g ≫ hx.trim hy h := by
  apply hy.detect_eq (h.face ▸ hs)
  intro Z hz k ne b
  rw [Category.assoc,Category.assoc,trim_comp]
  rcases b with b|b
  · rw [p.yes _ _ ne b,p'.yes _ _ ne (fun _ z => (e _ (k.times z)).mp (b z))]
  · rw [p.no _ _ ne b,p'.no _ _ ne (fun _ z a => b z ((e _ (k.times z)).mpr a))]

lemma add (p : hx.Pure s f) (p' : hx.Pure t g) (hs : IsSector X.star.face s)
    (d : Disjoint s t) :
    hx.Pure (s ∪ t) (f+g) where
  no hy h ne e := by
    rw [Preadditive.add_comp,p.no hy h ne (fun _ z a => e z (Or.inl a)),
      p'.no hy h ne (fun _ z a => e z (Or.inr a)),add_zero]
  yes hy h _ e := by
    apply hy.detect_eq (h.face ▸ hs)
    intro Z hz k ne b
    rw [Category.assoc,trim_comp,Preadditive.add_comp]
    rcases b with b|b
    · rw [p.yes _ _ ne b,p'.no _ _ ne (b.trans (Set.disjoint_left.mp d)),add_zero]
    · rw [p.no _ _ ne b,p'.yes _ _ ne (fun _ z => (e (k.times z)).resolve_left (b z)),zero_add]

lemma sum {ι : Type*} (d : Finset ι) (s : ι → Times) (f : ι → (hx.atl ⟶ hx.atl))
    (p : ∀ i ∈ d, hx.Pure (s i) (f i)) (hs : ∀ i ∈ d, IsSector X.star.face (s i))
    (dis : (d : Set ι).PairwiseDisjoint s) :
    hx.Pure (⋃ i ∈ d, s i) (∑ i ∈ d, f i) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using empty hx
  | insert i d hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi] at dis
    exact (p i (by simp)).add
      (ih (fun j hj => p _ (by simp [hj])) (fun j hj => hs _ (by simp [hj])) dis.1)
      (hs i (by simp)) (by simpa [Set.disjoint_iUnion_right] using dis.2)

end Pure

lemma Guarded.add {hx : X.Valid C} {f g : hx.atl ⟶ hx.atl}
    (a : hx.Guarded f) (b : hx.Guarded g) : hx.Guarded (f+g) :=
  fun _ _ p => by rw [act_add]; exact AddSubgroup.add_mem _ (a p) (b p)

lemma Guarded.sum {hx : X.Valid C} {ι : Type*} (d : Finset ι)
    (f : ι → (hx.atl ⟶ hx.atl)) (p : ∀ i ∈ d, hx.Guarded (f i)) :
    hx.Guarded (∑ i ∈ d, f i) :=
  fun _ _ h => by rw [act_sum]; exact AddSubgroup.sum_mem _ (fun i hi => p i hi h)

/-- Pure projectors available, with support. -/
def Gloss : Prop :=
  ∀ ⦃s⦄, IsSector X.star.face s → ∃ f, hx.Pure s f ∧ hx.Guarded f

lemma gloss_induction (p : ∀ i ∈ X.star.face, ∀ j ∈ X.star.face, ∀ a,
      ∃ f, hx.Pure {r | r i - r j ≤ a} f ∧ hx.Guarded f) : hx.Gloss := by
  intro s hs
  induction hs with
  | le hi hj a => exact p _ hi _ hj a
  | empty => exact ⟨_,.empty hx,.zero hx⟩
  | compl _ ih =>
    obtain ⟨_,p,h⟩ := ih
    exact ⟨_,p.compl,(Guarded.id hx).sub h⟩
  | inter _ ht ih ih' =>
    obtain ⟨_,p,h⟩ := ih
    obtain ⟨_,p',h'⟩ := ih'
    exact ⟨_,p.inter p' ht,h.comp h'⟩

variable {hx} (e : hx.Gloss)

namespace Gloss

open Classical in
def flash (e : hx.Gloss) (s : Times) : hx.atl ⟶ hx.atl :=
  if p : IsSector X.star.face s then (e p).choose else 0

lemma pure (hs : IsSector X.star.face s) : hx.Pure s (e.flash s) := by
  rw [flash,dite_eq_left hs]
  exact (e hs).choose_spec.1

lemma junk (n : ¬ IsSector X.star.face s) : e.flash s = 0 := dite_eq_right n

lemma guarded (s) : hx.Guarded (e.flash s) := by
  by_cases hs : IsSector X.star.face s
  · rw [flash,dite_eq_left hs]
    exact (e hs).choose_spec.2
  · rw [e.junk hs]
    exact .zero hx

lemma eq (hs : IsSector X.star.face s) {f} (p : hx.Pure s f) : e.flash s = f :=
  (e.pure hs).unique p hs

lemma univ : e.flash Set.univ = 𝟙 _ := e.eq .univ (.univ hx)

def proj (e : hx.Gloss) : SectorProj X.star.face hx.atl where
  cut := e.flash
  empty := e.eq .empty (.empty hx)
  univ := e.univ
  inter hs ht := e.eq (hs.inter ht) ((e.pure hs).inter (e.pure ht) ht)
  compl hs := by rw [e.univ]; exact e.eq hs.compl (e.pure hs).compl

/-- Vanishing for indicators zero a.e. on support. -/
lemma null (hs : IsSector X.star.face s)
    (h : ∀ᵐ x ∂X.beams, X.layTime x ∈ X.times → X.layTime x ∉ s) :
    e.flash s = 0 := by
  refine act_ext (fun x => ?_)
  rw [act_zero]
  apply hx.detect_global_zero
  filter_upwards [safe_here (hx.clearsGlobal (act (e.flash s) x)) hs,
    h, hx.beams_inside] with _ r n m
  refine r (fun Y hy g ne d => ?_)
  rw [clearsGlobal,← act_comp,(e.pure hs).no hy g ne (fun _ b t => n m ((d _ b).mp t)),act_zero]

lemma supported : e.proj.SupportedOn X.times :=
  fun _ hs d => e.null hs (.of_forall fun _ m b => Set.disjoint_left.mp d b m)

end Gloss
end Valid
/-! ## Exact filtration

At a short prime, a loss from ≥k to <k under a pure arrow
is seen already on a finite band and vanishes by joint
detection. -/

namespace Valid

variable {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
  {s : Times} {p : Nat.Primes} (hp : X.ShortAt p)

open RankCat MeasureTheory


lemma bandRank_le (hp : X.ShortAt p) {k l} {A Q : Raw C.R.A}
    {s} (hs : IsSector X.star.face s) {q : A ⟶ Q} {f : A ⟶ (X.raysBand C p).B k l}
    (h : ∀ {Y} (hy : Y.Valid C) (r : X.Shrink Y), Y.times.Nonempty →
      (Y.times ⊆ s ∨ Y.times ⊆ sᶜ) → ∃ g, q ≫ g = f ≫ hx.bandTrim hy p k l r) :
    rk f ≤ rk q := by
  have z := both_safe (hx.clearsBand f q) hs
    (fun _ hy g ne b => (h hy g ne b).imp fun _ => Eq.symm)
  have e := hx.detect_band hp f q
  rwa [measureReal_def,show X.beams (safe (hx.clearsBand f q))ᶜ = 0 from z,
    ENNReal.toReal_zero,mul_zero,add_zero] at e

/-- Shrinks detect short-band maps too. -/
lemma band_side {k l} {R : Raw C.R.A} (hp : X.ShortAt p)
    (f : R ⟶ (X.raysBand C p).B k l) (hs : IsSector X.star.face s)
    (h : ∀ Y hy g, Y.times.Nonempty → Y.times ⊆ s ∨ Y.times ⊆ sᶜ →
      f ≫ hx.bandTrim (Y:=Y) hy p k l g = 0) : f = 0 := by
  have e : rk f ≤ rk (0 : R ⟶ R) := hx.bandRank_le hp hs
    (fun _ _ ne b => ⟨0,by rw [Limits.comp_zero, h _ _ _ ne b]⟩)
  rw [rk_zero] at e
  exact (rk_eq_zero _).mp (e.antisymm (rk_nonneg _))

variable {hx}

open Band.Hom
include hp in
lemma Pure.strict {f} (q : hx.Pure s f) (hs : IsSector X.star.face s) :
    (atFinite f p).Fits 1 := by
  intro k
  rw [Toll.one_edge]
  obtain ⟨i,lo⟩ := (atFinite f p).low k
  obtain ⟨j,hi⟩ := (atFinite f p).high k
  refine (app_eq_zero _ lo hi).mp (hx.band_side hp _ hs (fun Y hy g ne d => ?_))
  have m (k : ℝ) : (atFinite (hx.trim hy g) p).Allows k k :=
    (g.restrict.fits hx hy _).refl k
  change _ ≫ (atFinite (hx.trim hy g) p).app (m i) (m k) = 0
  rw [app_app,app_eq_zero,atFinite,atFinite,← Atlantic.Hom.finiteMap_comp]
  rcases d with d | d
  · rw [q.yes _ _ ne d]; exact m _
  · rw [q.no _ _ ne d]
    simp

include hp in
lemma Gloss.strict (e : hx.Gloss) (s) : (atFinite (e.flash s) p).Fits 1 := by
  by_cases hs : IsSector X.star.face s
  · exact (e.pure hs).strict hp hs
  simp [e.junk hs,atFinite]

end Valid
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
