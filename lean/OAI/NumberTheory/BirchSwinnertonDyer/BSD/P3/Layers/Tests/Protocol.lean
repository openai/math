module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Interval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Glue
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# A finite measurement protocol for interval detection

A query, given a test and some maps in from other tests, asks:
how many classes of maps into X kill all these maps by composition?

The protocol:
1. Ask the orders (one query per site).
2. Enumerate candidates. Test each as follows, using a list of queries
   indexed by subsets of the challenges to injectivity.
   Keep it if the orders match and an inclusion-exclusion score is positive.
   That score computes the number of classes of maps into X inducing
   injections on cohomology in the window.

With correct answers, the protocol accepts exactly the candidates mapping to X
by isomorphism on cohomology in the window; in particular accepts some candidate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

structure Query (J : Type u) [Category.{0} J] (R : Type) [CommRing R] where
  test : Test J R
  ι : Type u
  fin : Finite ι
  src : ι → Test J R
  arrow : ∀ t, (src t).obj ⟶ test.obj

attribute [instance] Query.fin

def answer (X : Chain J R) (q : Query J R) : ℕ :=
  Nat.card {w : H q.test.obj X // ∀ t, pre (q.arrow t) w = 0}

namespace Window

variable (W : Window)

def openQuery (R : Type) [CommRing R] (s : W.Sites J) : Query J R where
  test := Atom.test R s.1 s.2
  ι := PEmpty
  fin := inferInstance
  src t := t.elim
  arrow t := t.elim

lemma answer_open (X : Chain J R) (s : W.Sites J) :
    answer X (W.openQuery R s) = W.size X s := by
  unfold answer size
  rw [← Atom.card]
  exact Nat.card_congr ⟨Subtype.val, fun w => ⟨w, fun t => PEmpty.elim t⟩, fun _ => rfl, fun _ => rfl⟩

variable (A : Test J R)

abbrev Challenge :=
  Σ s : W.Sites J, {x : Schedule.Hc A.obj s.1 s.2 // x ≠ 0}

instance [Finite J] [∀ a b : J, Finite (a ⟶ b)] [Finite R] : Finite (W.Challenge A) := by
  have : ∀ s : W.Sites J, Finite (Schedule.Hc A.obj s.1 s.2) :=
    fun _ => A.cells.fincoh _ _
  unfold Challenge; infer_instance

/-- For each nonzero cohomology element, choose a representative.
Any choice will work. -/
structure Marking where
  map : ∀ c : W.Challenge A, (Atom.test R c.1.1 c.1.2).obj ⟶ A.obj
  represents : ∀ c, Atom.classOf (map c) = c.2

instance : Nonempty (W.Marking A) := by
  choose f hf using (fun c : W.Challenge A => Atom.represents c.2.val)
  exact ⟨⟨f,hf⟩⟩

def ask (m : W.Marking A) (S : Finset (W.Challenge A)) : Query J R where
  test := A
  ι := S
  fin := inferInstance
  src c := Atom.test R c.val.1.1 c.val.1.2
  arrow c := m.map c

section
variable {B ι : Type*}

def score [Finite ι] (data : Finset ι → ℕ) : ℤ :=
  letI := Fintype.ofFinite ι
  ∑ S ∈ Finset.univ.powerset, (-1 : ℤ)^S.card * data S

lemma in_inf [Fintype B] [DecidableEq B] (S : Finset ι) (f : ι → Finset B) (x : B) :
    x ∈ S.inf f ↔ ∀ i ∈ S, x ∈ f i := by
  simp only [← Finset.singleton_subset_iff, Finset.le_inf_iff]

lemma card_finset (S : Finset B) (p : B → Prop) (h : ∀ x, x ∈ S ↔ p x) :
    S.card = Nat.card {x // p x} :=
  (by simp [Nat.card_eq_fintype_card] : S.card = Nat.card S).trans
    (Nat.card_congr (Equiv.subtypeEquivRight h))

lemma score_eq [Finite B] [Finite ι] (p : ι → B → Prop) (data : Finset ι → ℕ)
    (h : ∀ S, data S = Nat.card {x // ∀ i : S, p i x}) :
    score data = (Nat.card {x // ∀ i, ¬p i x} : ℤ) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite B
  let f i := Finset.univ.filter (p i)
  rw [← card_finset (Finset.univ.inf fun i => (f i)ᶜ)]
  · rw [Finset.inclusion_exclusion_card_inf_compl]
    unfold score
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [h, ← card_finset (S.inf f)]
    simp [in_inf,f]
  · simp [in_inf,f]

lemma score_pos [Finite B] [Finite ι] (p : ι → B → Prop) (data : Finset ι → ℕ)
    (h : ∀ S, data S = Nat.card {x // ∀ i : S, p i x}) :
    0 < score data ↔ ∃ x, ∀ i, ¬p i x := by
  rw [score_eq p data h, Int.natCast_pos, Nat.card_pos_iff, and_iff_left (by infer_instance)]
  simp

lemma bij_card [Finite B] [Finite ι] {f : B → ι} (inj : Injective f)
    (h : Nat.card B = Nat.card ι) : Bijective f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite B
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simpa [Nat.card_eq_fintype_card] using h⟩

end

variable {X : Chain J R}

/-- The bad kernels are exactly the precomposition zero tests. -/
lemma vanishes (m : W.Marking A) (f : A.obj ⟶ X) (c : W.Challenge A) :
    pre (m.map c) (cl f) = 0 ↔ homologyMap (f.app c.1.2) c.1.1.val c.2 = 0 := by
  rw [pre_cl,Atom.zero_iff,Atom.class_comp,m.represents]

lemma away (m : W.Marking A) (f : A.obj ⟶ X) :
    (∀ c, pre (m.map c) (cl f) ≠ 0) ↔
    (∀ s : W.Sites J, Injective (homologyMap (f.app s.2) s.1.val)) := by
  simp only [Ne, W.vanishes A m, injective_iff_map_eq_zero]
  exact ⟨fun h s x hx => by_contra fun hn => h ⟨s,x,hn⟩ hx, fun h c e => c.2.2 (h _ _ e)⟩

variable [Finite J] [∀ a b : J, Finite (a ⟶ b)] [Finite R]

def Accept (n : W.Orders J) (data : Finset (W.Challenge A) → ℕ) : Prop :=
  W.size A.obj = n ∧ 0 < score data

lemma correct (fin : FinCoh X) (m : W.Marking A)
    (data : Finset (W.Challenge A) → ℕ)
    (h : ∀ S, data S = answer X (W.ask A m S)) :
    W.Accept A (W.size X) data ↔ W.Reads A.obj X := by
  have : Finite (H A.obj X) := A.cells.finite_maps fin 0
  rw [Accept, score_pos (fun c (w : H A.obj X) => pre (m.map c) w = 0) data h]
  constructor
  · rintro ⟨sizes,w,hw⟩
    obtain ⟨f,rfl⟩ := exists_cl w
    have hf := (W.away A m f).mp hw
    refine ⟨f, fun s => ?_⟩
    have := fin s.2 s.1
    have := A.cells.fincoh s.2 s.1
    exact bij_card (hf s) (congrFun sizes s)
  · rintro ⟨f,hf⟩
    exact ⟨funext fun s => Nat.card_congr (Equiv.ofBijective _ (hf s)),
      cl f,(W.away A m f).mpr fun s => (hf s).1⟩

variable (R) (n : W.Orders J)

/-- Second round. Questions indexed by candidates and subsets. -/
abbrev Questions :=
  Σ d : W.ListType R n, Finset (W.Challenge (W.candidate R n d))

abbrev Choices :=
  ∀ d, W.Marking (W.candidate R n d)

def request (m : W.Choices R n) (q : W.Questions R n) :=
  W.ask _ (m q.1) q.2

variable (data : W.Questions R n → ℕ)

/-- Return the sublist passing. -/
def passes : Set (W.ListType R n) :=
  {d | W.Accept (W.candidate R n d) n (fun S => data ⟨d,S⟩)}

lemma finite_round : Finite (W.Questions R n) := by
  have : ∀ d, Fintype (W.Challenge (W.candidate R n d)) := fun _ => Fintype.ofFinite _
  unfold Questions; infer_instance

def Detects (X : Chain J R) : Prop :=
  (W.passes R n data).Nonempty ∧
    ∀ d, d ∈ W.passes R n data ↔ W.Reads (W.candidate R n d).obj X

/-- Correctness for any transcript obtained from X. -/
theorem detects (m : W.Choices R n) (fin : FinCoh X)
    (open_ok : ∀ s, n s = answer X (W.openQuery R s))
    (data_ok : ∀ q, data q = answer X (W.request R n m q)) :
    W.Detects R n data X := by
  have h : n = W.size X := funext fun s => (open_ok s).trans (W.answer_open X s)
  subst n
  have eq d : d ∈ W.passes R _ data ↔ W.Reads (W.candidate R _ d).obj X :=
    W.correct _ fin (m d) _ (fun S => data_ok ⟨d,S⟩)
  obtain ⟨d,hd⟩ := W.exists_candidate _ _ fin rfl
  exact ⟨⟨d,(eq d).mpr hd⟩,eq⟩

end Window

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
