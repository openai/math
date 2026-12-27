module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Based finite free complexes

An API for investigating the deformed complexes along various paths,
keeping the very same bases at each restriction, and thus extending
metrics.

* `Music R I`: a `Trio` with bases of a specified finite shape.
* `Music.Map σ M N`: a semilinear map respecting these bases.
  This is always a base change, with appropriate universality
  (`desc`). `M.push σ`: an example base change along any σ.
* `InTune b c f`: the underlying notion of respecting bases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Module

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {υ : R →+* T}

section Terms
variable {ι X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module T Z]

/-- A semilinear map respecting bases. -/
def InTune (b : Basis ι R X) (c : Basis ι S Y)
    (f : X →ₛₗ[σ] Y) : Prop := ∀ i, f (b i) = c i

/-- Build a semilinear map by specifying values on a finite basis. -/
def byEar [Fintype ι] (σ : R →+* S) (b : Basis ι R X) (y : ι → Y) :
    X →ₛₗ[σ] Y where
  toFun x := ∑ i, σ (b.repr x i) • y i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

@[simp] lemma byEar_basis [Fintype ι] (σ : R →+* S) (b : Basis ι R X) (y : ι → Y) (i) :
    byEar σ b y (b i) = y i := by
  classical
  change ∑ j, σ (b.repr (b i) j) • y j = _
  simp only [b.repr_self_apply]
  simp

namespace InTune

variable {b : Basis ι R X} {c : Basis ι S Y} {d : Basis ι T Z}
  {f : X →ₛₗ[σ] Y}

lemma app (h : InTune b c f) (i) : f (b i) = c i := h i

lemma unique {g : X →ₛₗ[σ] Y} (hf : InTune b c f) (hg : InTune b c g) :
    f = g :=
  b.ext fun i => (hf i).trans (hg i).symm

lemma comp [RingHomCompTriple σ τ υ] {g : Y →ₛₗ[τ] Z} (hg : InTune c d g)
    (hf : InTune b c f) :
    InTune b d (g.comp f : X →ₛₗ[υ] Z) :=
  fun i => by rw [LinearMap.comp_apply, hf i, hg i]

lemma ext (hf : InTune b c f) {g g' : Y →ₛₗ[τ] Z}
    (h : ∀ x, g (f x) = g' (f x)) : g = g' :=
  c.ext fun i => by rw [← hf i]; exact h _

lemma byEar' [Fintype ι] : InTune b c (byEar σ b c) :=
  fun _ => byEar_basis ..

lemma repr_apply (hf : InTune b c f) (x i) :
    c.repr (f x) i = σ (b.repr x i) := by
  classical
  have : (c.coord i).comp f = σ.toSemilinearMap.comp (b.coord i) := by
    refine b.ext fun j => ?_
    change c.repr (f (b j)) i = σ (b.repr (b j) i)
    rw [hf j, b.repr_self_apply, c.repr_self_apply]
    split <;> simp
  exact DFunLike.congr_fun this x

variable [Fintype ι]

lemma extend (hf : InTune b c f) (τ : S →+* T) (k : X →ₛₗ[υ] Z)
    (h : ∀ r, τ (σ r) = υ r) (x) :
    byEar τ c (fun i => k (b i)) (f x) = k x := by
  have : RingHomCompTriple σ τ υ := ⟨RingHom.ext h⟩
  have : (byEar τ c (fun i => k (b i))).comp f = k :=
    b.ext fun i => by rw [LinearMap.comp_apply, hf i, byEar_basis]
  exact DFunLike.congr_fun this x

omit [Fintype ι] in
lemma injective (hf : InTune b c f) (h : Function.Injective σ) :
    Function.Injective f := by
  intro x y e
  exact b.repr.injective <| Finsupp.ext fun i => h (by
    rw [← hf.repr_apply, ← hf.repr_apply, e])

lemma surjective (hf : InTune b c f) (h : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  choose a ha using (fun i => h (c.repr y i))
  refine ⟨b.equivFun.symm a, c.repr.injective <| Finsupp.ext fun i => ?_⟩
  rw [hf.repr_apply, ← ha]
  change σ (b.equivFun _ i) = _
  rw [b.equivFun.apply_symm_apply]

end InTune
end Terms

/-- Shape of a based free complex. -/
structure Tracks where
  I0 : Type
  I1 : Type
  I2 : Type
  [fin0 : Fintype I0]
  [fin1 : Fintype I1]
  [fin2 : Fintype I2]

attribute [instance] Tracks.fin0 Tracks.fin1 Tracks.fin2

/-- Negative of Euler characteristic. -/
def Tracks.charge (I : Tracks) : ℤ :=
  (Fintype.card I.I1 : ℤ) - Fintype.card I.I0 - Fintype.card I.I2

/-- Based finite free trio of given shape. -/
structure Music (R : Type) [CommRing R] (I : Tracks) where
  C : Trio R
  b0 : Basis I.I0 R C.X0
  b1 : Basis I.I1 R C.X1
  b2 : Basis I.I2 R C.X2

namespace Music

variable {I : Tracks}

/-- A semilinear map respecting all bases; exhibits the target
complex as base-changed from the source. -/
structure Map (σ : R →+* S) (M : Music R I) (N : Music S I) where
  m : Trio.Map σ M.C N.C
  b0 : InTune M.b0 N.b0 m.f0
  b1 : InTune M.b1 N.b1 m.f1
  b2 : InTune M.b2 N.b2 m.f2

protected def id (M : Music R I) : Map (RingHom.id R) M M where
  m := M.C.id
  b0 _ := rfl
  b1 _ := rfl
  b2 _ := rfl

@[simp] lemma id_m (M : Music R I) : M.id.m = M.C.id := rfl

variable {M : Music R I} {N : Music S I} {P : Music T I} {D : Trio T}

instance : Subsingleton (Map σ M N) := by
  refine ⟨?_⟩
  rintro ⟨m, b0, b1, b2⟩ ⟨m', b0', b1', b2'⟩
  obtain rfl : m = m' := Trio.Map.ext (b0.unique b0') (b1.unique b1') (b2.unique b2')
  rfl

namespace Map

section
variable [RingHomCompTriple σ τ υ] (g : Map τ N P) (f : Map σ M N)

def comp : Map υ M P where
  m := g.m.comp f.m
  b0 := g.b0.comp f.b0
  b1 := g.b1.comp f.b1
  b2 := g.b2.comp f.b2

@[simp] lemma comp_m : (g.comp f : Map υ M P).m = g.m.comp f.m := rfl

end

variable (f : Map σ M N)

@[simp] lemma m_b0 (i) : f.m.f0 (M.b0 i) = N.b0 i := f.b0 i

@[simp] lemma m_b1 (i) : f.m.f1 (M.b1 i) = N.b1 i := f.b1 i

@[simp] lemma m_b2 (i) : f.m.f2 (M.b2 i) = N.b2 i := f.b2 i

lemma quasi (h : Function.Bijective σ) : f.m.Quasi := by
  apply Trio.Map.quasi_of_bijective
  · exact ⟨f.b0.injective h.1, f.b0.surjective h.2⟩
  · exact ⟨f.b1.injective h.1, f.b1.surjective h.2⟩
  · exact ⟨f.b2.injective h.1, f.b2.surjective h.2⟩

variable (τ : S →+* T) (k : Trio.Map υ M.C D)
  (h : ∀ r, τ (σ r) = υ r)

/-- Extend a map from `M` to `N`, given compatibility of the coefficient
homomorphisms. (Here `D` needn't have bases or be finite.) Typical
usage: `f.desc (RingHom.id _) k (fun _ => rfl)`. -/
def desc : Trio.Map τ N.C D where
  f0 := byEar τ N.b0 (fun i => k.f0 (M.b0 i))
  f1 := byEar τ N.b1 (fun i => k.f1 (M.b1 i))
  f2 := byEar τ N.b2 (fun i => k.f2 (M.b2 i))
  comm0 := DFunLike.congr_fun (show D.d0.comp (byEar τ N.b0 _) = (byEar τ N.b1 _).comp N.C.d0 from
    f.b0.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, f.b0.extend τ k.f0 h, k.comm0, f.m.comm0,
        f.b1.extend τ k.f1 h])
  comm1 := DFunLike.congr_fun (show D.d1.comp (byEar τ N.b1 _) = (byEar τ N.b2 _).comp N.C.d1 from
    f.b1.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, f.b1.extend τ k.f1 h, k.comm1, f.m.comm1,
        f.b2.extend τ k.f2 h])

@[simp] lemma desc_b0 (i) : (f.desc τ k h).f0 (N.b0 i) = k.f0 (M.b0 i) :=
  byEar_basis τ N.b0 _ _

lemma desc_f0 (x) : (f.desc τ k h).f0 (f.m.f0 x) = k.f0 x :=
  f.b0.extend τ k.f0 h x

@[simp] lemma desc_b1 (i) : (f.desc τ k h).f1 (N.b1 i) = k.f1 (M.b1 i) :=
  byEar_basis τ N.b1 _ _

lemma desc_f1 (x) : (f.desc τ k h).f1 (f.m.f1 x) = k.f1 x :=
  f.b1.extend τ k.f1 h x

@[simp] lemma desc_b2 (i) : (f.desc τ k h).f2 (N.b2 i) = k.f2 (M.b2 i) :=
  byEar_basis τ N.b2 _ _

lemma desc_f2 (x) : (f.desc τ k h).f2 (f.m.f2 x) = k.f2 x :=
  f.b2.extend τ k.f2 h x

lemma desc_comp [RingHomCompTriple σ τ υ] : (f.desc τ k h).comp f.m = k := by
  apply Trio.Map.ext
  · exact LinearMap.ext (f.desc_f0 τ k h)
  · exact LinearMap.ext (f.desc_f1 τ k h)
  · exact LinearMap.ext (f.desc_f2 τ k h)

/-- `desc` for maps respecting bases. Gives new comparisons
between specializations of a common model. -/
def compare (g : Map υ M P) (h : ∀ r, τ (σ r) = υ r) : Map τ N P where
  m := f.desc τ g.m h
  b0 i := by rw [f.desc_b0, g.m_b0]
  b1 i := by rw [f.desc_b1, g.m_b1]
  b2 i := by rw [f.desc_b2, g.m_b2]

lemma compare_m (g : Map υ M P) (h) :
    (f.compare τ g h).m = f.desc τ g.m h := rfl

end Map

section Seat

/-! ### Constructing base changes

Given new free modules with bases, extend along a coefficient map.
-/

namespace Change

variable {ι κ X X' Y Y' : Type}
  [Fintype ι] [Fintype κ]
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
  [AddCommGroup Y] [Module S Y] [AddCommGroup Y'] [Module S Y']
  (σ : R →+* S)
  (b : Basis ι R X) (c : Basis ι S Y)
  (b' : Basis κ R X') (c' : Basis κ S Y')
  (d : X →ₗ[R] X')

def diff : Y →ₗ[S] Y' :=
  byEar _ c (fun i => byEar σ b' c' (d (b i)))

lemma comm (x) :
    diff σ b c b' c' d (byEar σ b c x) = byEar σ b' c' (d x) :=
  InTune.byEar'.extend (RingHom.id S) ((byEar σ b' c').comp d) (fun _ => rfl) x

end Change

variable {X0 X1 X2 : Type}
  [AddCommGroup X0] [Module S X0]
  [AddCommGroup X1] [Module S X1]
  [AddCommGroup X2] [Module S X2]
  (M : Music R I) (σ : R →+* S)
  (c0 : Basis I.I0 S X0)
  (c1 : Basis I.I1 S X1)
  (c2 : Basis I.I2 S X2)

/-- Base change on specified modules. -/
abbrev seat : Music S I where
  C := {
    X0, X1, X2
    d0 := Change.diff σ M.b0 c0 M.b1 c1 M.C.d0
    d1 := Change.diff σ M.b1 c1 M.b2 c2 M.C.d1
    sq := by
      have e :
          (Change.diff σ M.b1 c1 M.b2 c2 M.C.d1).comp (Change.diff σ M.b0 c0 M.b1 c1 M.C.d0) = 0 :=
        (InTune.byEar' (σ := σ) (b := M.b0) (c := c0)).ext fun x => by
          rw [LinearMap.comp_apply, Change.comm, Change.comm, M.C.sq, map_zero, LinearMap.zero_apply]
      exact DFunLike.congr_fun e
  }
  b0 := c0
  b1 := c1
  b2 := c2

def seatMap : Map σ M (M.seat σ c0 c1 c2) where
  m := {
    f0 := byEar σ M.b0 c0
    f1 := byEar σ M.b1 c1
    f2 := byEar σ M.b2 c2
    comm0 := Change.comm σ M.b0 c0 M.b1 c1 M.C.d0
    comm1 := Change.comm σ M.b1 c1 M.b2 c2 M.C.d1
  }
  b0 := InTune.byEar'
  b1 := InTune.byEar'
  b2 := InTune.byEar'

end Seat

variable (M : Music R I) (σ : R →+* S)

/-- Base change in coordinates. -/
abbrev push : Music S I :=
  M.seat σ (Pi.basisFun _ _) (Pi.basisFun _ _) (Pi.basisFun _ _)

def pushMap : Map σ M (M.push σ) :=
  M.seatMap σ _ _ _

end Music
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
