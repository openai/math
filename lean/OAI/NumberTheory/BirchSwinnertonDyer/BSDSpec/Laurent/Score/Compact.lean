module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Stage

/-!
# Lengths — compact integral cohomology and sections for reductions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Score

open Impact BSD.P3.Replay

open HomologicalComplex
variable {L : Lobby} {p : Nat.Primes}

section
variable {C : Type 1} [LargeCategory C] [Abelian C]
  {ι : Type} {X X' : Ch C} {Y Y' : ι → Ch C} {u : ∀ v, X ⟶ Y v} {u' : ∀ v, X' ⟶ Y' v}

/-- Map between compact fibers, from maps on localization. -/
structure OnFiber (T : Fiber u) (T' : Fiber u') (g : X ⟶ X') (l : ∀ v, Y v ⟶ Y' v) where
  map : T.obj ⟶ T'.obj
  fst : map ≫ T'.fst = T.fst ≫ g
  snd (v i j h) : map.f i ≫ T'.snd v i j h = T.snd v i j h ≫ (l v).f j

end

/-- Lattice. -/
structure Firm (L : Lobby) (p : Nat.Primes) where
  M : ModCat ℤ_[p]
  a : Tone L.Q M
  lattice : a.Lattice

structure Firm.Map (T T' : Firm L p) where
  f : T.M ⟶ T'.M
  ok : T.a.Carries T'.a (.id _) f

def Firm.atPlace (T : Firm L p) (v : L.V) : Tone (L.D v) T.M :=
  { T.a with
    ρ := T.a.ρ.comp (L.loc v).toMonoidHom
    cont :=
      letI := T.a.top
      T.a.cont.comp (((L.loc v).continuous.comp continuous_fst).prodMk continuous_snd) }


/-- Integral arithmetic complexes with coefficient maps. -/
structure Loop (L : Lobby) (p : Nat.Primes) where
  G (T : Firm L p) : Ch (ModCat ℤ_[p])
  D (T : Firm L p) (v : L.V) : Ch (ModCat ℤ_[p])
  gRead (T : Firm L p) : T.a.Notation (G T)
  dRead (T : Firm L p) (v) : (T.atPlace v).Notation (D T v)
  loc (T v) : G T ⟶ D T v
  loc_read (T v) : (gRead T).Writes (dRead T v) (L.loc v) (𝟙 _) (loc T v)
  fiber (T) : Fiber (loc T)
  fg (T i) : Module.Finite ℤ_[p] ((fiber T).obj.homology i)
  g {T T'} (f : Firm.Map T T') : G T ⟶ G T'
  d {T T'} (f : Firm.Map T T') (v) : D T v ⟶ D T' v
  global_read {T T'} (f : Firm.Map T T') :
    (gRead T).Writes (gRead T') (.id _) f.f (g f)
  place_read {T T'} (f : Firm.Map T T') (v) :
    (dRead T v).Writes (dRead T' v) (.id _) f.f (d f v)
  coeff {T T'} (f : Firm.Map T T') :
    OnFiber (fiber T) (fiber T') (g f) (d f)

abbrev Loop.H (r : Loop L p) (T : Firm L p) (i : ℤ) := (r.fiber T).obj.homology i

abbrev Loop.Hmap {T T' : Firm L p} (r : Loop L p) (f : T.Map T') (i : ℤ) : r.H T i ⟶ r.H T' i :=
  homologyMap (r.coeff f).map i

/-- Reduction of lattice coefficients at all precisions. -/
structure Scale (L : Lobby) (p : Nat.Primes) where
  red (T : Firm L p) (n : ℕ) : Coeff L.Q
  allowed (T n) : L.Allowed (red T n)
  π (T : Firm L p) (n) : (underlying _).obj T.M ⟶ (red T n).B
  surj (T n) : Function.Surjective (π T n)
  ker (T : Firm L p) (n) (x : T.M) :
    π T n x = 0 ↔ ∃ y, (p : ℤ_[p])^n • y = x
  equivariant (T : Firm L p) (n g) (x : T.M) :
    π T n (T.a.ρ g x) = (red T n).act g (π T n x)
  step (T) {m n} (h : m ≤ n) : (red T n).Map (red T m)
  step_π (T m n h x) : (step T h).f (π T n x) = π T m x
  via {T T'} (f : Firm.Map T T') (n) : (red T n).Map (red T' n)
  via_π {T T'} (f : Firm.Map T T') (n x) : (via f n).f (π T n x) = π T' n (f.f x)

variable {P : Plaza} {B : Wire P} {A : Source L} (X : Expansion B A)

/-- Compact-support coefficient maps of sections. -/
abbrev Transfers :=
  ∀ {M N : Coeff L.Q} (a : M.Map N),
    OnFiber (X.compact M) (X.compact N) (X.mer.map a)
      (fun v => (X.laur v).map (a.res (L.loc v)))


/-- Notation for an inverse system, varying with lattice.
We won't have to separately specify the functoriality equations:
the maps in each of the systems below are induced by the displayed
maps of coefficients (or by those on cohomology). -/
structure Staff (L : Lobby) (p : Nat.Primes) (C : Type*) [Category* C] where
  obj (T : Firm L p) (n : ℕ) : C
  step (T) {m n} (h : m ≤ n) : obj T n ⟶ obj T m
  via {T T'} (f : Firm.Map T T') (n) : obj T n ⟶ obj T' n

/-- Compact section cohomology of reductions. -/
abbrev listen (s : Scale L p) (i : ℤ) (T : Firm L p) (n : ℕ) :=
  (X.compact (s.red T n)).obj.homology i

variable {X}

/-- As a system. -/
def middle (f : Transfers X) (s : Scale L p) (i : ℤ) : Staff L p P.PIP where
  obj := listen X s i
  step T {_ _} h := homologyMap (f (s.step T h)).map i
  via u n := homologyMap (f (s.via u n)).map i

end BSDSpec.Laurent.Score

end OAI.NumberTheory.BirchSwinnertonDyer
