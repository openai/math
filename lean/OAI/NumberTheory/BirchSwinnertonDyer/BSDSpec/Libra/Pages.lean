module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Inventory

/-!
# Pages on the inventory

Identifying the arithmetic span with a pair of levels of meromorphic pages.
The data witnessing this include the expansions (in all reductions).
Read with the archive specifications: the pages themselves are intrinsic
at large width, with integral expansion and detection on the ∞ reel.
Our gauging clauses ensure the identification is unambiguous even for
the asymptotic taper tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
open CategoryTheory BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P} {M : Menu} {S : Finset Nat.Primes}
  {C : Chamber L} {D : Dock C.Z}

/-- Axis and interval in log-cutoff. -/
structure Dial where
  x : ℕ
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  short : hi ≤ lo + Real.log 2

namespace Dial
variable (d : Dial) (K : Sky L)

def test : Test where
  face := {d.x}
  root := d.x
  root_mem := by simp
  wind := fun _ => 0
  nonneg _ _ := le_rfl
  smooth _ := contDiff_const
  compact _ := HasCompactSupport.zero
  short := by simp

def axes : Finset ℝ := {K.axis d.x}

lemma live : ↑(d.axes K) ⊆ K.axes := by
  simpa [axes] using K.live d.x

abbrev look : Lookout L := K.look _ (d.live K)

lemma fits : (d.look K).fits d.test := by
  change d.test.face.map K.axis ⊆ d.axes K
  simp [test,axes]

end Dial

/-- Through depth < 2n on the arch reel. A finite index set by dock bounds. -/
abbrev Window (R : Reel C D) (n : ℕ) :=
  {i : R.ι // R.d i ∈ Set.Ico 0 (2 * n : ℤ)}

/-- Integral split injection of pages into coordinates in the
arch window (onto its image, not necessarily the whole window).
Joint tameness of the injection and retraction as n varies. -/
def Detect (R : Reel C D) {N : ℕ} (E : Set.Ici N → Grain C.R)
    (e : ∀ n p m, (E n).red p m ⟶ R.tape p m) : Prop :=
  ∃ (f : ∀ n, (i : Window R n.val) → (E n).Map (R.slot i.val))
    (g : ∀ n, (i : Window R n.val) → (R.slot i.val).Map (E n)),
    (∀ n i p m, (f n i).red p m = e n p m ≫ R.read p m i.val) ∧
    (∀ n, (∑ᶠ i, (f n i).arch ≫ (g n i).arch) = 𝟙 _) ∧
    C.R.Weigh
      (fun i : Σ n : Set.Ici N, Window R n.val => lg i.1.val)
      (fun _ => 0) (fun i => (f i.1 i.2).arch) ∧
    C.R.Weigh
      (fun i : Σ n : Set.Ici N, Window R n.val => lg i.1.val)
      (fun _ => 0) (fun i => (g i.1 i.2).arch)

open Classical in
/-- Reel floor: pole allowance n at 2, floor zero elsewhere. -/
def bottom (s : Scene M S) (v : s.W.V) (n : ℕ) : ℤ :=
  if s.range v ⟨2,Nat.prime_two⟩ then -(n:ℤ) else 0

/-- Expansions of the page family at one level. -/
structure Pages (s : Scene M S) (I : Inventory M S C D s.W.V)
    (V : M.Entries S) (a : Test) (c : ℝ)
    {N : ℕ} (E : ∀ {n : ℕ}, N ≤ n → Grain C.R) where
  exp {n : ℕ} (h : N ≤ n) (v : s.W.V) (p m) :
    (E h).red p m ⟶ (I.L V a c v).tape p m
  /-- Image: in tails and killed by π. -/
  image {n : ℕ} (h : N ≤ n) (p m) {U : P.Δ}
      (x : ∀ v, U ⟶ (I.L V a c v).tape p m) :
    (∃ f, ∀ v, f ≫ exp h v p m = x v) ↔
    (∀ v, ((I.L V a c v).depth p m (bottom s v n)).Factors (x v)) ∧
      (∑ v, x v ≫ (I.π V a c v).map p m) = 0
  detect : Detect (I.L V a c s.arch)
    (fun n : Set.Ici N => E n.property)
    (fun n => exp n.property s.arch)

/-- Validate arithmetic span: pages at both levels, intertwine
asc and inc in all reductions. Mild arrows; jointly tame inc as
target n varies (so arch tests can be restricted back to a fixed
source page without losing convergence). -/
structure Validation (d : Dial) (s : Scene M S)
    (I : Inventory M S C D s.W.V) (V : M.Entries S) (X : Span C.R) where
  lo : Pages s I V d.test d.lo X.lo
  hi : Pages s I V d.test d.hi X.hi
  asc {n : ℕ} (h : X.N ≤ n) (v p m) :
    (X.asc h).red p m ≫ hi.exp h v p m =
      lo.exp h v p m ≫ (I.lrise V d.test d.lt.le v).map p m
  inc {k n : ℕ} (h : X.N ≤ k) (g : k ≤ n) (v p m) :
    (X.inc h g).red p m ≫ hi.exp (h.trans g) v p m =
      hi.exp h v p m
  mild {n : ℕ} (h : X.N ≤ n) :
    C.R.Weigh (fun _ : Unit => 0) (fun _ => 0) (fun _ => (X.asc h).arch)
  tame {k : ℕ} (h : X.N ≤ k) :
    C.R.Weigh (fun n : Set.Ici k => lg n.val)
      (fun _ => 0) (fun n => (X.inc h n.property).arch)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
