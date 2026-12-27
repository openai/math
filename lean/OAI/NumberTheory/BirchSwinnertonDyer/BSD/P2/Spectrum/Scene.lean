module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Universal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pricing.Price
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

/-!
# Test probes and protocols

Work over one universal algebra. Use arbitrary pointed subsets
of finite products of packets; arrows are still polynomial. This
allows ordinary function semantics, while protocol witnesses are still
flattened to *finite* vanishing tests.
-/

open CategoryTheory Probe Ops
open MvPolynomial (aeval)

variable {d : Type} {P : Shifts d} (T : TestAlg.{0} P)

/-- A probe of packet variables. -/
structure Scene where
  n : ℕ
  band : Fin n → Band d
  good : Set (Fin n → T.A)
  origin : 0 ∈ good
  bound {x} : x ∈ good → ∀ i, x i ∈ T.W (band i)

namespace Scene

variable {T} {X Y Z : Scene T}

abbrev Pt (X : Scene T) := {x // x ∈ X.good}

instance : Zero X.Pt := ⟨⟨0, X.origin⟩⟩

def PolyFn (f : X.Pt → T.A) : Prop :=
  ∃ t : Term P X.n, ∀ x, T.eval x.val t = f x

theorem poly_coord (X : Scene T) (i) : PolyFn (fun x : X.Pt => x.val i) :=
  ⟨MvPolynomial.X (.inr i), fun _ => by simp⟩

@[ext (flat := false)]
structure Arrow (X Y : Scene T) where
  map : X.Pt → Y.Pt
  zero : map 0 = 0
  poly (i) : PolyFn (fun x => (map x).val i)

theorem PolyFn.comp {f : Y.Pt → T.A} (h : PolyFn f) (g : Arrow X Y) :
    PolyFn (f ∘ g.map) := by
  obtain ⟨t, ht⟩ := h
  choose s hs using g.poly
  refine ⟨aeval (Sum.elim (MvPolynomial.X ∘ Sum.inl) s) t, fun x => ?_⟩
  rw [T.eval_comp _ _ (fun _ => by simp)]
  have eq : T.eval x.val ∘ s = (g.map x).val := funext fun i => hs i x
  rw [eq]; exact ht _

instance : SmallCategory (Scene T) where
  Hom := Arrow
  id X := ⟨id, rfl, poly_coord X⟩
  comp f g := ⟨g.map ∘ f.map, by simp [f.zero,g.zero], fun i => (g.poly i).comp f⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext]
theorem hom_ext (f g : X ⟶ Y) (h : ∀ x, f.map x = g.map x) : f = g :=
  Arrow.ext (funext h)

instance : Zero (X ⟶ Y) :=
  ⟨⟨fun _ => 0, rfl, fun _ => ⟨0, fun _ => map_zero _⟩⟩⟩

/-- Full product of the given packets. -/
def full (T : TestAlg.{0} P) {n : ℕ} (b : Fin n → Band d) : Scene T where
  n := n
  band := b
  good := {x | ∀ i, x i ∈ T.W (b i)}
  origin := fun _ => Submodule.zero_mem _
  bound h := h

def single (T : TestAlg.{0} P) (b : Band d) : Scene T :=
  full T (n := 1) (fun _ => b)

def prod (X Y : Scene T) : Scene T where
  n := X.n + Y.n
  band := Fin.append X.band Y.band
  good := {z | (z ∘ Fin.castAdd Y.n) ∈ X.good ∧ (z ∘ Fin.natAdd X.n) ∈ Y.good}
  origin := ⟨X.origin, Y.origin⟩
  bound h := by
    refine Fin.addCases ?_ ?_
    · intro i; rw [Fin.append_left]; exact X.bound h.1 i
    · intro i; rw [Fin.append_right]; exact Y.bound h.2 i

def fst : prod X Y ⟶ X where
  map z := ⟨z.val ∘ Fin.castAdd Y.n, z.property.1⟩
  zero := rfl
  poly _ := poly_coord _ _

def snd : prod X Y ⟶ Y where
  map z := ⟨z.val ∘ Fin.natAdd X.n, z.property.2⟩
  zero := rfl
  poly _ := poly_coord _ _

theorem prod_ext {x y : (prod X Y).Pt}
    (h : fst.map x = fst.map y) (k : snd.map x = snd.map y) : x = y := by
  apply Subtype.ext
  exact funext (Fin.addCases
    (fun i => congrArg (fun z => z.val i) h)
    (fun i => congrArg (fun z => z.val i) k))

def pair (x : X.Pt) (y : Y.Pt) : (prod X Y).Pt :=
  ⟨Fin.append x.val y.val, by
    constructor
    · simp [Function.comp_def]
    · simp [Function.comp_def]⟩

theorem pair_fst (x : X.Pt) (y : Y.Pt) : fst.map (pair x y) = x :=
  Subtype.ext (funext fun _ => Fin.append_left ..)

theorem pair_snd (x : X.Pt) (y : Y.Pt) : snd.map (pair x y) = y :=
  Subtype.ext (funext fun _ => Fin.append_right ..)

def fork (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ prod X Y where
  map z := pair (f.map z) (g.map z)
  zero := prod_ext ((pair_fst ..).trans f.zero) ((pair_snd ..).trans g.zero)
  poly := by
    change ∀ i, PolyFn (fun z => Fin.append (f.map z).val (g.map z).val i)
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa using f.poly i
    · simpa using g.poly i

def fiber (f : X ⟶ Y) : Scene T where
  n := X.n
  band := X.band
  good := {x | ∃ h : x ∈ X.good, f.map ⟨x,h⟩ = 0}
  origin := ⟨_, f.zero⟩
  bound h := X.bound h.choose

def incl (f : X ⟶ Y) : fiber f ⟶ X where
  map x := ⟨x.val, x.property.choose⟩
  zero := rfl
  poly := poly_coord (fiber f)

def lift (f : X ⟶ Y) (g : Z ⟶ X) (h : ∀ z, f.map (g.map z) = 0) :
    Z ⟶ fiber f where
  map z := ⟨(g.map z).val, (g.map z).property, h z⟩
  zero := Subtype.ext (congrArg (fun x : X.Pt => x.val) g.zero)
  poly := g.poly

def empty (T : TestAlg.{0} P) : Scene T := full T Fin.elim0

theorem empty_ext (x y : (empty T).Pt) : x = y :=
  Subtype.ext (funext fun i => Fin.elim0 i)

def kit (T : TestAlg.{0} P) : Kit (Scene T) where
  nonempty_hom _ _ := ⟨0⟩
  term := empty T
  term_unique _ _ := hom_ext _ _ fun _ => empty_ext _ _
  prod := prod
  fst := fst
  snd := snd
  pair := fork
  pair_fst _ _ := hom_ext _ _ fun _ => pair_fst _ _
  pair_snd _ _ := hom_ext _ _ fun _ => pair_snd _ _
  prod_ext h k := hom_ext _ _ fun x => prod_ext
    (congrArg (fun f => f.map x) h) (congrArg (fun f => f.map x) k)
  silent f := ∀ x, f.map x = 0
  silent_pre f _ h x := h (f.map x)
  silent_post g h x := (congrArg g.map (h x)).trans g.zero
  silent_pair h k x := prod_ext ((pair_fst ..).trans (h x)) ((pair_snd ..).trans (k x))
  silent_term _ := empty_ext _ _
  fiber := fiber
  ι := incl
  mono_ι _ := ⟨fun _ _ h => hom_ext _ _ fun z =>
    Subtype.ext (congrArg (fun k => (k.map z).val) h)⟩
  silent_fiber _ x := x.property.choose_spec
  lift_exists f g h := ⟨lift f g h, hom_ext _ _ fun _ => rfl⟩
  quiet_unitFiber X x := Subtype.ext (congrArg (fun y : X.Pt => y.val) x.property.choose_spec)

open Pricing
variable [Fintype d]

def price (X : Scene T) : ℝ := ∑ i, (X.band i).mass

def seed (X : Scene T) (c : ℝ) : Prop :=
  (∀ x, (∀ i, x i ∈ T.W (X.band i)) → x ∈ X.good) ∧ c = price X

private theorem seed_of_input {c} (h : Input (kit T) seed X c) : seed X c := by
  induction h with
  | unit =>
    change seed (full T _) _
    refine ⟨fun _ h => h, ?_⟩
    simp [price, full]
  | basic h => exact h
  | @pair X Y c d _ _ h k =>
    change seed (prod _ _) _
    constructor
    · intro x hx
      change ∀ i, x i ∈ T.W (Fin.append X.band Y.band i) at hx
      constructor
      · apply h.1
        intro i
        simpa using hx (Fin.castAdd Y.n i)
      · apply k.1
        intro i
        simpa using hx (Fin.natAdd X.n i)
    · rw [h.2, k.2]
      change _ = ∑ i, (Fin.append X.band Y.band i).mass
      rw [Fin.sum_univ_add]
      simp [price]

/-- Flatten a successful protocol to a finite tuple of output terms.
Continuations on a fiber are expressed on exactly the original input tuple. -/
private theorem flatten {l} (h : Recovery (kit T) X l) :
    ∃ (m : ℕ) (b : Fin m → Band d) (t : Fin m → Term P X.n),
      total price l = ∑ j, (b j).mass ∧
      (∀ j, T.eval 0 (t j) = 0) ∧
      ∀ x ∈ X.good, (∀ j, T.eval x (t j) ∈ T.W (b j) → T.eval x (t j) = 0) → x = 0 := by
  induction h with
  | done h =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp, fun j => Fin.elim0 j,
      fun x hx _ => congrArg Subtype.val (h ⟨x,hx⟩)⟩
  | @step X Y l f _ ih =>
    obtain ⟨m,b,t,eq,h0,hx⟩ := ih
    change Fin m → Term P X.n at t
    choose s hs using f.poly
    refine ⟨Y.n+m, Fin.append Y.band b, Fin.append s t, ?_, ?_, ?_⟩
    · rw [total_cons, eq, Fin.sum_univ_add]
      simp [price]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · rw [Fin.append_left]
        exact (hs i 0).trans (congrArg (fun y => y.val i) f.zero)
      · rw [Fin.append_right]
        exact h0 _
    · intro x hgood test
      let y := f.map ⟨x,hgood⟩
      have hy : y = 0 := by
        apply Subtype.ext
        funext i
        have e : T.eval x (s i) = y.val i := hs i ⟨x,hgood⟩
        specialize test (Fin.castAdd m i)
        rw [Fin.append_left, Fin.append_left, e] at test
        exact test (Y.bound y.property i)
      apply hx x ⟨hgood, hy⟩
      intro j
      simpa using! test (Fin.natAdd Y.n j)

private theorem feasible (h : Universal T) : Feasible (kit T) seed price := by
  intro X c l hx r
  obtain ⟨full,rfl⟩ := seed_of_input hx
  by_contra! cheap
  obtain ⟨m,b,t,eq,h0,key⟩ := flatten r
  let p : Test P := ⟨X.n,m,X.band,b,t,eq ▸ cheap⟩
  obtain ⟨x,hx⟩ := h.solve p h0
  exact hx.ne (key x (full _ hx.mem) hx.test)

theorem dimension (h : Universal T) :
    ∃ D : (kit T).RealDim, ∀ b, D.δ (single T b) = b.mass := by
  obtain ⟨D,Dle,hD⟩ := exists_realDim (feasible h)
  refine ⟨D, fun b => ?_⟩
  have e : price (single T b) = b.mass := by
    change ∑ _ : Fin 1, b.mass = _
    simp
  rw [← e]
  exact le_antisymm (Dle _) (hD.lower ⟨fun _ h => h,rfl⟩)

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
