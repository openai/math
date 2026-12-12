import Mathlib.CategoryTheory.Monoidal.Types.Basic
import OAI.CategoryTheory.DG.SubsetProbe

/-!
Choices at single slots extend to object lifts compatible with every cut.
-/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open _root_.CategoryTheory DG

universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

structure UnaryData (X : J → Type) (x : J) where
  get {a : J} (p : x ⟶ a) (hp : Projects p) (ha : arity a = 1) : X a

namespace UnaryData
variable {X : J → Type} {x y z : J}

lemma ext {s t : UnaryData X x}
    (h : ∀ {a : J} (p : x ⟶ a) (hp : Projects p) (ha : arity a = 1),
      s.get p hp ha = t.get p hp ha) : s = t := by
  cases s; cases t
  congr; funext; exact h _ _ _

def restrict (s : UnaryData X x) {p : x ⟶ y} (hp : Projects p) : UnaryData X y where
  get q hq ha := s.get (p ≫ q) (proj_comp hp hq) ha

lemma restrict_comp (s : UnaryData X x) {p : x ⟶ y} {q : y ⟶ z}
    (hp : Projects p) (hq : Projects q) :
    s.restrict (proj_comp hp hq) = (s.restrict hp).restrict hq := by
  apply ext
  intros
  simp [restrict]

lemma restrict_id (s : UnaryData X x) :
    s.restrict (proj_id _) = s := by
  apply ext
  intros
  simp [restrict]

lemma sameTarget (p : x ⟶ y) (hp : Projects p) (e : arity y = arity x) :
    ∃ h : x = y, p = eqToHom h := by
  have : live p = live (𝟙 x) := by
    rw [live_id]
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      rw [(HasProjections.proj_inert hp).ncard_live, e, Set.ncard_univ]
      exact le_rfl)
  obtain ⟨h, he⟩ := HasProjections.proj_unique (proj_id _) hp this.symm
  exact ⟨h, by simpa using he.symm⟩

def empty (h : arity x = 0) : UnaryData X x where
  get _ hp ha := by have := (HasProjections.proj_inert hp).arity_le; omega

def singleton (h : arity x = 1) (v : X x) : UnaryData X x where
  get p hp ha := ((sameTarget p hp (ha.trans h.symm)).choose : x = _) ▸ v

lemma singleton_get (h : arity x = 1) (v : X x) :
    (singleton h v).get (𝟙 _) (proj_id _) h = v := rfl

section Cut
variable {p : x ⟶ y} {q : x ⟶ z}

lemma factored (c : Cuts p q)
    {a : J} (r : x ⟶ a) (hr : Projects r) (ha : arity a = 1) :
    (∃ f : y ⟶ a, Projects f ∧ p ≫ f = r) ∨
    (∃ g : z ⟶ a, Projects g ∧ q ≫ g = r) := by
  have : live r ⊆ live p ∨ live r ⊆ live q := by
    obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp ((HasProjections.proj_inert hr).ncard_live.trans ha)
    rw [hi, c.compl, Set.singleton_subset_iff, Set.singleton_subset_iff]
    exact em _
  exact this.imp
    (ProjectionFrom.exists_restrict ⟨_, _, c.fst⟩ ⟨_, _, hr⟩)
    (ProjectionFrom.exists_restrict ⟨_, _, c.snd⟩ ⟨_, _, hr⟩)

lemma factor_unique (c : Cuts p q)
    {a : J} {f : y ⟶ a} {g : z ⟶ a}
    (e : p ≫ f = q ≫ g)
    (hp : Projects (p ≫ f)) (ha : arity a = 1) : False := by
  obtain ⟨i, eq⟩ := Set.ncard_eq_one.mp ((HasProjections.proj_inert hp).ncard_live.trans ha)
  have hi : i ∈ live (p ≫ f) := eq.symm ▸ Set.mem_singleton i
  have h := live_comp_le p f hi
  rw [e] at hi
  have h' := live_comp_le q g hi
  rw [c.compl] at h'
  exact h' h

lemma cut_ext (c : Cuts p q) {s t : UnaryData X x}
    (h : s.restrict c.fst = t.restrict c.fst)
    (k : s.restrict c.snd = t.restrict c.snd) : s = t := by
  apply ext
  intro a r hr ha
  rcases factored c r hr ha with ⟨f,hf,rfl⟩|⟨g,hg,rfl⟩
  · exact congrArg (fun t => t.get f hf ha) h
  · exact congrArg (fun t => t.get g hg ha) k

lemma cut_exists (c : Cuts p q) (s : UnaryData X y) (t : UnaryData X z) :
    ∃ u : UnaryData X x, u.restrict c.fst = s ∧ u.restrict c.snd = t := by
  have pick (a : J) (r : x ⟶ a) (hr : Projects r) (ha : arity a = 1) :
      ∃ v : X a,
        (∀ f : y ⟶ a, ∀ hf, p ≫ f = r → v = s.get f hf ha) ∧
        (∀ g : z ⟶ a, ∀ hg, q ≫ g = r → v = t.get g hg ha) := by
    have := HasProjections.proj_epi c.fst
    have := HasProjections.proj_epi c.snd
    rcases factored c r hr ha with ⟨f,hf,rfl⟩|⟨g,hg,rfl⟩
    · refine ⟨s.get f hf ha, ?_, fun g _ e =>
        False.elim (factor_unique c e.symm hr ha)⟩
      intro f' _ e
      obtain rfl := (cancel_epi p).mp e
      rfl
    · refine ⟨t.get g hg ha, fun f _ e =>
        False.elim (factor_unique c.flip e.symm hr ha), ?_⟩
      intro g' _ e
      obtain rfl := (cancel_epi q).mp e
      rfl
  choose v h k using pick
  exact ⟨⟨fun r hr ha => v _ r hr ha⟩,
    ext fun f hf ha => h _ _ (proj_comp c.fst hf) ha f hf rfl,
    ext fun g hg ha => k _ _ (proj_comp c.snd hg) ha g hg rfl⟩

def pair (c : Cuts p q) (s : UnaryData X y) (t : UnaryData X z) : UnaryData X x :=
  (cut_exists c s t).choose

lemma pair_fst (c : Cuts p q) (s : UnaryData X y) (t : UnaryData X z) :
    (pair c s t).restrict c.fst = s := (cut_exists c s t).choose_spec.1

lemma pair_snd (c : Cuts p q) (s : UnaryData X y) (t : UnaryData X z) :
    (pair c s t).restrict c.snd = t := (cut_exists c s t).choose_spec.2

end Cut

instance : Small.{0} (UnaryData X x) := by
  have : Small.{0} (ProjectionFrom x) :=
    small_of_injective (f := fun p => live p.map) (fun _ _ => ProjectionFrom.ext)
  refine small_of_injective (f := fun s (q : {p : ProjectionFrom x // arity p.obj = 1}) =>
    s.get q.val.map q.val.good q.prop) ?_
  intro s t e
  exact ext fun {a} p hp ha => congrFun e ⟨⟨a, p, hp⟩, ha⟩

end UnaryData

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open _root_.CategoryTheory DG

universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

structure UnaryLift (X : SplitDiagram J Type) where
  val {x} : UnaryData X.obj x → X.obj x
  one {x} (h : arity x = 1) (s : UnaryData X.obj x) :
    val s = s.get (𝟙 _) (proj_id _) h
  cut {x y z} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) (s : UnaryData X.obj x) :
    X.split c (val s) = (val (s.restrict c.fst), val (s.restrict c.snd))

variable (X : SplitDiagram J Type)

def CanLiftUnary : Prop :=
  ∀ (I : Type) [Finite I] (P : SubsetProbe I J) (_ : 2 ≤ arity P.root)
    (v : ∀ s : Set I, s ⊂ Set.univ → X.obj (P.obj s))
    (_ : ∀ ⦃s a b : Set I⦄ (h : s ⊂ Set.univ) (p : ProperSplit s a b),
      X.split (P.cuts p.toDisjointUnion) (v s h) =
        (v a (p.left_ssub.trans h), v b (p.right_ssub.trans h))),
    ∃ u : X.obj P.root, ∀ ⦃a b : Set I⦄ (p : ProperSplit Set.univ a b),
      X.split (P.cuts p.toDisjointUnion) u = (v a p.left_ssub, v b p.right_ssub)

namespace UnaryLift

/-- Inductive stage, proper cuts. -/
structure PartialLift (n : ℕ) where
  val {x} : (arity x < n) → UnaryData X.obj x → X.obj x
  one {x} (hx : arity x < n) (h : arity x = 1) (s : UnaryData X.obj x) :
    val hx s = s.get (𝟙 _) (proj_id _) h
  cut {x y z} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (hy : 0 < arity y) (hz : 0 < arity z)
    (hx : arity x < n) (s : UnaryData X.obj x) :
    X.split c (val hx s) =
      (val (by have := c.arity; omega) (s.restrict c.fst),
       val (by have := c.arity; omega) (s.restrict c.snd))

variable {X}

namespace PartialLift
variable {n : ℕ} (b : PartialLift X n)

lemma restrict_restrict {I : Type} [Finite I] (P : SubsetProbe I J)
    {r a u : Set I} (hra : a ⊆ r) (hau : u ⊆ a)
    (s : UnaryData X.obj (P.obj r)) :
    (s.restrict (P.good hra)).restrict (P.good hau) =
      s.restrict (P.good (hau.trans hra)) := by
  rw [← UnaryData.restrict_comp]
  suffices ∀ {f g : P.obj r ⟶ P.obj u} (hf : Projects f) (hg : Projects g),
      f = g → s.restrict hf = s.restrict hg from this _ _ (P.proj_comp _ _)
  intros; subst_vars; rfl

lemma arity_pos_iff {I : Type} [Finite I] (P : SubsetProbe I J) {a : Set I} :
    0 < arity (P.obj a) ↔ a.Nonempty := by
  rw [P.arity_obj]
  exact Set.ncard_pos

def SumsTo {x : J} (hx : arity x ≤ n) (s : UnaryData X.obj x) (u : X.obj x) : Prop :=
  ∀ ⦃y z : J⦄ {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (hy : 0 < arity y) (hz : 0 < arity z),
    X.split c u = (b.val (by have := c.arity; omega) (s.restrict c.fst),
                   b.val (by have := c.arity; omega) (s.restrict c.snd))

lemma next_sumsTo (buds : CanLiftUnary X) (x : J) (hx : arity x ≤ n)
    (s : UnaryData X.obj x) (hbig : 2 ≤ arity x) :
    ∃ u, b.SumsTo hx s u := by
  induction x using SubsetProbe.induction with
  | step I P =>

    have less {a : Set I} (ha : a ⊂ Set.univ) : arity (P.obj a) < n := by
      apply lt_of_lt_of_le _ hx
      unfold SubsetProbe.root
      rw [P.arity_obj, P.arity_obj]
      exact Set.ncard_lt_ncard ha
    let v (a : Set I) (ha : a ⊂ Set.univ) :=
      b.val (less ha) (s.restrict (P.good ha.subset))
    have comp : ∀ ⦃r a c : Set I⦄ (hr : r ⊂ Set.univ) (p : ProperSplit r a c),
        X.split (P.cuts p.toDisjointUnion) (v r hr) =
          (v a (p.left_ssub.trans hr), v c (p.right_ssub.trans hr)) := by
      intro r a c hr p
      dsimp only [v]
      rw [b.cut _ ((arity_pos_iff P).mpr p.left) ((arity_pos_iff P).mpr p.right)]
      rw [restrict_restrict, restrict_restrict]
    obtain ⟨u, hu⟩ := buds I P hbig v comp
    refine ⟨u, ?_⟩
    unfold SumsTo
    intro y z p q c
    induction c using P.cutCases with
    | step d =>
      intro hy hz
      exact hu ⟨d, (arity_pos_iff P).mp hy, (arity_pos_iff P).mp hz⟩

lemma extend (buds : CanLiftUnary X) :
    ∃ c : PartialLift X (n+1), ∀ ⦃x⦄ (h : arity x < n) (s : UnaryData X.obj x),
      c.val (Nat.lt_succ_of_lt h) s = b.val h s := by
  have step (x : J) (hx : arity x < n+1) (s : UnaryData X.obj x) :
      ∃ u : X.obj x, (∀ h, u = b.val h s) ∧
        (∀ h : arity x = 1, u = s.get (𝟙 _) (proj_id _) h) ∧
        b.SumsTo (by omega) s u := by
    by_cases h : arity x < n
    · exact ⟨_, fun _ => rfl, fun _ => b.one h _ _, by
        intro y z p q c hy hz; exact b.cut c hy hz h s⟩
    by_cases hb : 2 ≤ arity x
    · obtain ⟨u, hu⟩ := b.next_sumsTo buds x (by omega) s hb
      exact ⟨u, fun _ => by omega, fun _ => by omega, hu⟩
    have all (u : X.obj x) : b.SumsTo (by omega) s u := by
      intro y z p q c hy hz
      have := c.arity
      omega
    by_cases hs : arity x = 1
    · exact ⟨s.get (𝟙 _) (proj_id _) hs, fun _ => by omega, fun _ => rfl, all _⟩
    · have hz : arity x = 0 := by omega
      exact ⟨(X.unit (arity_eq_zero.mp hz)).inv (),fun _ => by omega,
        fun _ => by omega,all _⟩

  choose v ev ov gv using step
  refine ⟨⟨fun {x} => v x, fun hx h s => ov _ hx s h, ?_⟩, fun {x} h s => ev _ _ s h⟩
  intro x y z p q c hy hz hx s
  have gy : arity y < n := by have := c.arity; omega
  have gz : arity z < n := by have := c.arity; omega
  rw [ev _ _ _ gy, ev _ _ _ gz]
  exact gv _ hx s c hy hz

end PartialLift

variable (buds : CanLiftUnary X)

def seq : ∀ n : ℕ, PartialLift X n
| 0 => { val := fun h => False.elim (by omega)
         one := by intros; omega
         cut := by intros; omega }
| n+1 => ((seq n).extend buds).choose

lemma seq_val {x} {n m} (h : arity x < n) (e : n ≤ m) (s : UnaryData X.obj x) :
    (seq buds m).val (lt_of_lt_of_le h e) s = (seq buds n).val h s := by
  induction m, e using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [seq]
    exact (((seq buds m).extend buds).choose_spec (lt_of_lt_of_le h hm) s).trans ih

def full {x} (s : UnaryData X.obj x) : X.obj x :=
  (seq buds (arity x + 1)).val (Nat.lt_succ_self _) s

lemma val_full {x} {n} (h : arity x < n) (s : UnaryData X.obj x) :
    (seq buds n).val h s = full buds s := seq_val buds (Nat.lt_succ_self _) h s

lemma left_cut {x y z} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (hy : arity y = 0) (s : UnaryData X.obj x) :
    X.split c (full buds s) =
      (full buds (s.restrict c.fst), full buds (s.restrict c.snd)) := by
  obtain ⟨rfl, rfl⟩ := UnaryData.sameTarget q c.snd (by have := c.arity; omega)
  have ey := arity_eq_zero.mp hy
  apply Prod.ext
  · apply (X.unit ey).toEquiv.injective
    rfl
  · have e : s.restrict c.snd = s := s.restrict_id
    rw [e]
    have k := ConcreteCategory.congr_hom (X.cons c rfl ey) (full buds s)
    have h := congrArg Prod.snd k
    exact h

def ofUnaryData : UnaryLift X where
  val := full buds
  one := fun h s => (seq buds _).one _ h s
  cut := by
    intro x y z p q c s
    rcases (Nat.zero_le (arity y)).eq_or_lt with e | e
    · exact left_cut buds c e.symm s
    rcases (Nat.zero_le (arity z)).eq_or_lt with e' | e'
    · have k := ConcreteCategory.congr_hom (X.flip c.flip) (full buds s)
      rw [ConcreteCategory.comp_apply, left_cut buds c.flip e'.symm] at k
      exact k
    · unfold full
      rw [(seq ..).cut c e e']
      rw [val_full, val_full]
      rfl

end UnaryLift

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
