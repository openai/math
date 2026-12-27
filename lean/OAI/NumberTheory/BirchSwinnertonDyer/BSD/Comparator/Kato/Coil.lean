module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Statement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool

/-!
# Functoriality of compact étale cohomology: independence of the tower

A coil presents a module as the étale cohomology with compact coefficients,
via a tower (`Spool`) of finite quotients. We prove functoriality with respect to
additive coefficient morphisms. Use the whole pro-system of finite quotients:
any continuous morphism into a discrete module factors through a
finite level of the tower.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common Cabinet _root_.CategoryTheory CategoryTheory Function
open BSDSpec.Kato (Γ Shelf)
open Nat (Primes)

variable {p : Primes} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Galois intertwiner just additive (and continuous). -/
structure Wire (M : CRep R Γ) (N : CRep S Γ) where
  add : M →+ N
  comm (g : Γ) (x : M) : add (M.ρ g x) = N.ρ g (add x)
  cont : Continuous add

variable {M : CRep R Γ} {N : CRep S Γ} {O : CRep T Γ}

namespace Wire

@[ext] theorem ext {f g : Wire M N} (h : ∀ x, f.add x = g.add x) : f = g := by
  cases f; cases g; congr; exact DFunLike.ext _ _ h

def of {M' : CRep R Γ} (f : M ⟶ M') : Wire M M' :=
  ⟨f.hom.toAddMonoidHom, f.comm, f.cont⟩

def scale (r : R) : Wire M M := of (r • 𝟙 M)

def comp (g : Wire N O) (f : Wire M N) : Wire M O :=
  ⟨g.add.comp f.add, fun _ _ => by simp [comm], g.cont.comp f.cont⟩

variable (s : Shelf p) (i : ℕ)

def et (f : Wire M N) : Et s M i →+ Et s N i :=
  s.map i f.add f.comm

theorem et_comp (g : Wire N O) (f : Wire M N) (x : Et s M i) :
    (g.comp f).et s i x = g.et s i (f.et s i x) :=
  Sheaf.H.map_comp_apply (s.hom (ρ := act M) (σ := act N) f.add f.comm)
    (s.hom (σ := act O) g.add g.comm) x

theorem et_of {M' : CRep R Γ} (f : M ⟶ M') (x : Et s M i) :
    (of f).et s i x = transfer s i f x := rfl

theorem et_scale (r : R) (x : Et s M i) :
    (scale r).et s i x = r • x := rfl

private theorem factors_aux [CompactSpace M] (sp : M.Spool)
    [DiscreteTopology N] (f : Wire M N) :
    ∃ n, ∀ x : M, sp.f n x = 0 → f.add x = 0 := by
  by_contra! h
  have := sp.disc
  let K (n) := {x | sp.f n x = 0 ∧ f.add x ≠ 0}
  have hK (n) : IsClosed (K n) :=
    (isClosed_eq (sp.f n).cont continuous_const).inter
      ((isClosed_discrete {x | x ≠ 0}).preimage f.cont)
  have hmono (n) : K (n+1) ⊆ K n :=
    fun x hx => ⟨by rw [← sp.step, hx.1, map_zero], hx.2⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hmono h ((hK 0).isCompact) hK
  replace hx := Set.mem_iInter.mp hx
  obtain rfl : x = 0 := sp.sep fun n => by rw [(hx n).1, map_zero]
  exact (hx 0).2 (map_zero _)

theorem factors [CompactSpace M] (sp : M.Spool)
    [DiscreteTopology N] (f : Wire M N) :
    ∃ n, ∃ g : Wire (sp.obj n) N, ∀ x : M, g.add (sp.f n x) = f.add x := by
  obtain ⟨n,h⟩ := factors_aux sp f
  let g := (of (sp.f n)).add.liftOfSurjective (sp.onto n)
    ⟨f.add, fun _ hx => h _ hx⟩
  have hg (x) : g (sp.f n x) = f.add x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have := sp.disc
  refine ⟨n, ⟨g, fun a x => ?_, continuous_of_discreteTopology⟩, hg⟩
  obtain ⟨y,rfl⟩ := sp.onto n x
  rw [← (sp.f n).comm, hg, f.comm, hg]

end Wire

/-- A module presented as compact étale cohomology. -/
structure Coil (s : Shelf p) (sp : M.Spool) (i : ℕ) (X : Type)
    [AddCommGroup X] [Module R X] where
  proj (n) : X →ₗ[R] Et s (sp.obj n) i
  limit : IsTowerLimit (fun n => transfer s i (sp.t n)) (fun n => proj n)

namespace Coil

section
variable (s : Shelf p) (sp : M.Spool) (i : ℕ)

def families : Submodule R (∀ n, Et s (sp.obj n) i) where
  carrier := {v | ∀ n, transfer s i (sp.t n) (v (n+1)) = v n}
  zero_mem' _ := map_zero _
  add_mem' hx hy n := by rw [Pi.add_apply, Pi.add_apply, map_add, hx, hy]
  smul_mem' _ _ hx n := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx]

def canonical : Coil s sp i (families s sp i) where
  proj n := (LinearMap.proj n).comp (families s sp i).subtype
  limit := {
    comm := fun n x => x.property n
    ext := fun h => Subtype.ext (funext h)
    exists_lift := fun x hx => ⟨⟨x,hx⟩, fun _ => rfl⟩ }

end

variable {s : Shelf p} {i : ℕ}
    {sp : M.Spool} {X : Type} [AddCommGroup X] [Module R X]
    (C : Coil s sp i X)

private theorem high {n m} (nm : n ≤ m) (g : Wire (sp.obj n) N) :
    ∃ h : Wire (sp.obj m) N,
      (∀ x, h.add (sp.f m x) = g.add (sp.f n x)) ∧
      ∀ x, h.et s i (C.proj m x) = g.et s i (C.proj n x) := by
  induction m, nm using Nat.le_induction with
  | base => exact ⟨g, fun _ => rfl, fun _ => rfl⟩
  | succ m _ ih =>
    obtain ⟨h,hh,he⟩ := ih
    refine ⟨h.comp (.of (sp.t m)), fun x => ?_, fun x => ?_⟩
    · exact (congrArg h.add (sp.step _ _)).trans (hh x)
    · rw [Wire.et_comp, Wire.et_of, C.limit.comm, he]

variable [CompactSpace M]

theorem exists_test [DiscreteTopology N] (f : Wire M N) :
    ∃ t : X →+ Et s N i, ∀ n (g : Wire (sp.obj n) N),
      (∀ x, g.add (sp.f n x) = f.add x) → ∀ x,
      t x = g.et s i (C.proj n x) := by
  obtain ⟨n,g,hg⟩ := f.factors sp
  refine ⟨(g.et s i).comp (C.proj n).toAddMonoidHom, fun m h hh x => ?_⟩
  obtain ⟨g',hg',eg⟩ := C.high (le_max_left n m) g
  obtain ⟨h',hh',eh⟩ := C.high (le_max_right n m) h
  have : g' = h' := by
    apply Wire.ext
    intro v
    obtain ⟨y,rfl⟩ := sp.onto _ v
    rw [hg', hg, hh', hh]
  subst this
  exact (eg x).symm.trans (eh x)

/-- Projection along any test. -/
def test [DiscreteTopology N] (f : Wire M N) : X →+ Et s N i :=
  (C.exists_test f).choose

theorem test_spec [DiscreteTopology N] (f : Wire M N)
    {n} (g : Wire (sp.obj n) N) (h : ∀ x, g.add (sp.f n x) = f.add x) (x) :
    C.test f x = g.et s i (C.proj n x) :=
  (C.exists_test f).choose_spec n g h x

theorem test_comp [DiscreteTopology N] [DiscreteTopology O]
    (g : Wire N O) (f : Wire M N) (x : X) :
    C.test (g.comp f) x = g.et s i (C.test f x) := by
  obtain ⟨n,h,hh⟩ := f.factors sp
  rw [C.test_spec f h hh, C.test_spec (g.comp f) (g.comp h) (fun y => congrArg g.add (hh y)),
    Wire.et_comp]

theorem test_proj (n) [DiscreteTopology (sp.obj n)] (x) :
    C.test (.of (sp.f n)) x = C.proj n x := by
  rw [C.test_spec _ (n := n) (.of (𝟙 _)) (fun _ => rfl)]
  exact etMap_id ..

variable {sq : N.Spool} {Y : Type} [AddCommGroup Y] [Module S Y]
    (D : Coil s sq i Y)

attribute [local instance] CRep.Spool.disc

theorem exists_map (f : Wire M N) :
    ∃ g : X →+ Y, ∀ n x,
      D.proj n (g x) = C.test ((Wire.of (sq.f n)).comp f) x := by
  let t (n) := C.test ((Wire.of (sq.f n)).comp f)
  have lift (x) : ∃ y, ∀ n, D.proj n y = t n x := by
    apply D.limit.exists_lift
    intro n
    change (Wire.of (sq.t n)).et s i (C.test _ x) = C.test _ x
    rw [← C.test_comp]
    exact congrArg (fun z => C.test z x) (Wire.ext fun _ => sq.step _ _)
  choose g hg using lift
  exact ⟨{
    toFun := g
    map_add' := fun _ _ => D.limit.ext fun _ => by rw [map_add, hg, hg, hg, map_add]
    map_zero' := D.limit.ext fun _ => by rw [hg, map_zero, map_zero]
  }, fun n x => hg x n⟩

/-- Induced map of limit modules. -/
def map (f : Wire M N) : X →+ Y := (C.exists_map D f).choose

theorem proj_map (f : Wire M N) (n) (x) :
    D.proj n (C.map D f x) = C.test ((Wire.of (sq.f n)).comp f) x :=
  (C.exists_map D f).choose_spec n x

variable [CompactSpace N]

theorem test_map [DiscreteTopology O] (g : Wire N O) (f : Wire M N) (x) :
    D.test g (C.map D f x) = C.test (g.comp f) x := by
  obtain ⟨n,h,hh⟩ := g.factors sq
  rw [D.test_spec g h hh, proj_map, ← C.test_comp]
  exact congrArg (fun z => C.test z x) (Wire.ext fun _ => hh _)

theorem map_comp {sr : O.Spool} {Z : Type} [AddCommGroup Z] [Module T Z]
    (E : Coil s sr i Z) (g : Wire N O) (f : Wire M N) (x) :
    D.map E g (C.map D f x) = C.map E (g.comp f) x :=
  E.limit.ext fun _ => by rw [proj_map, proj_map, test_map]; rfl

theorem map_scale (r : R) (x) : C.map C (.scale r) x = r • x := by
  apply C.limit.ext
  intro n
  rw [proj_map, C.test_spec ((Wire.of (sp.f n)).comp (.scale r)) (n := n)
    (.scale r) (fun y => (map_smul (sp.f n).hom r y).symm), Wire.et_scale, map_smul]

theorem map_smul (f : Wire M N) (r : R) (t : S)
    (h : ∀ x, f.add (r • x) = t • f.add x) (x) :
    C.map D f (r • x) = t • C.map D f x := by
  rw [← C.map_scale, ← D.map_scale, map_comp, map_comp]
  exact congrArg (fun z => C.map D z x) (Wire.ext h)

end Coil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
