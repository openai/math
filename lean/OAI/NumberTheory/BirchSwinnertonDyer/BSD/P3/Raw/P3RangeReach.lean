module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Globalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeShapiro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Devissage

/-!
# Local range, from stable global coefficients

Shared shape for both low and coprime comparisons. Use twice:
with the actual coefficient systems and the formal ones.
We abstract away the target diagrams: `Reached` stands for attaining
the indicated degree for Laurent comparison with arbitrary local
coefficients.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}

/-!
## Combining comparisons through coefficient summands
-/

section

variable {U V : Type*} [Category* U] [Preadditive U] [Category* V] [Abelian V]
    {P : U → Prop} {M : U}

/-- Identity factors through finite sum. -/
def Pieces (P : U → Prop) (M : U) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (N : I → U), (∀ i, P (N i)) ∧
    ∃ (t : ∀ i, N i ⟶ M) (s : ∀ i, M ⟶ N i), (∑ i, s i ≫ t i) = 𝟙 M

lemma Pieces.retract {N : U} (h : Retract M N) (p : P N) : Pieces P M :=
  ⟨Unit, inferInstance, fun _ => N, fun _ => p, fun _ => h.r, fun _ => h.i, by simp⟩

variable (h : Pieces P M) {X Y : U ⥤ V} (a : X ⟶ Y)
include h

lemma Pieces.mono [X.Additive] (good : ∀ N, P N → Mono (a.app N)) :
    Mono (a.app M) := by
  obtain ⟨I, _, N, p, t, s, e⟩ := h
  refine ⟨fun f g w => ?_⟩
  rw [← Category.comp_id f, ← Category.comp_id g, ← X.map_id, ← e]
  simp only [Functor.map_sum, Functor.map_comp, Preadditive.comp_sum, ← Category.assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ≫ _) ?_
  have := good _ (p i)
  rw [← cancel_mono (a.app (N i)), Category.assoc, Category.assoc,
    a.naturality, ← Category.assoc, w, Category.assoc]

lemma Pieces.epi [Y.Additive] (good : ∀ N, P N → Epi (a.app N)) :
    Epi (a.app M) := by
  obtain ⟨I, _, N, p, t, s, e⟩ := h
  refine ⟨fun f g w => ?_⟩
  rw [← Category.id_comp f, ← Category.id_comp g, ← Y.map_id, ← e]
  simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ ≫ ·) ?_
  have := good _ (p i)
  rw [← cancel_epi (a.app (N i)), ← a.naturality_assoc, ← a.naturality_assoc, w]

lemma Pieces.iso [X.Additive] [Y.Additive] (good : ∀ N, P N → IsIso (a.app N)) :
    IsIso (a.app M) := by
  have := h.mono a fun N p => by have := good _ p; infer_instance
  have := h.epi a fun N p => by have := good _ p; infer_instance
  exact isIso_of_mono_of_epi _

lemma Pieces.attains {x y : ℤ → U ⥤ V}
    [∀ i, (x i).Additive] [∀ i, (y i).Additive]
    (α : ∀ i, x i ⟶ y i) (n : ℤ)
    (good : ∀ N, P N → Attains n (fun i => (α i).app N)) :
    Attains n (fun i => (α i).app M) :=
  ⟨fun i b => h.iso (α i) (fun _ p => (good _ p).iso i b),
   fun i b => h.mono (α i) (fun _ p => (good _ p).mono i b)⟩

end

lemma primary_pieces {G : Type} [Group G] [TopologicalSpace G]
    (M : FRep G) (h : Admissible S M.obj) :
    Pieces (fun N : FRep G => ∃ p ∈ S, Admissible {p} N.obj) M := by
  obtain ⟨N, p, t, s, e⟩ := h.parts
  refine ⟨S, inferInstance, fun i => ⟨N i, (p i).1, (p i).2.1⟩,
    fun i => ⟨_, i.prop, (p i).2.2⟩, fun i => ⟨t i⟩, fun i => ⟨s i⟩,
    (FRep.incl G).map_injective ?_⟩
  rw [Functor.map_sum]
  exact e
namespace Atlas

lemma larger (live : (J : Set ℝ) ⊆ C.model.axes) (i : ℤ) :
    ∃ L, J ⊆ L ∧ Stable.Room C L i :=
  ⟨_, Finset.subset_union_right, (Stable.room_bulk C i).union live⟩

end Atlas

section

variable (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)

lemma admissible_coind (N : FRep (GalS K S)) {T} (n : Admissible T N.obj) :
    Admissible T (N.coindRam i h).obj := by
  have := (N.coindRam i h).finite
  refine KilledBy.admissible ?_ n.supported
  intro x
  exact Subtype.ext (funext fun g => KilledBy.card N.obj (x.val g))

end

/-!
## Laurent comparison
-/

structure Reach (C : P4.Context) where
  Reached {K : Type} [Field K] [NumberField K] [Places K] {S} (A : Atlas K S) (J : Finset ℝ)
    (w : Place K) (M : FRep (GalAbs w.Completion)) (a : ℤ) : Prop
  retract {K : Type} [Field K] [NumberField K] [Places K] {S} (A : Atlas K S) (J w) {M N} (a)
    (t : Retract M N) : Reached A J w N a → Reached A J w M a
  down {K : Type} [Field K] [NumberField K] [Places K] {S} (A : Atlas K S) (J w M) (a : ℤ) (L : Finset ℝ)
    (sub : J ⊆ L) (live : (L : Set ℝ) ⊆ C.model.axes) (ha : a ≤ J.card - 1) :
    Reached A L w M a → Reached A J w M a
  rat (S T J w M a) : Reached (rational T) J w M a → Reached (rational S) J w M a
  geo {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    i (h : FieldUnram ℚ K S) r {T : Finset Nat.Primes} (g : FieldUnram ℚ K T)
    (J w M a) : Reached (geographic i g r) J w M a → Reached (geographic i h r) J w M a
  transfer {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    i (h : FieldUnram ℚ K S) r
    J (w : SPlace K S) N a (room : Stable.Room C J a) :
    Reached (rational S) J (SPlace.below ℚ w).val
      ((FRep.coindRam i h N).res (GalS.loc S (Ref.canon ℚ) _)) a →
    Reached (geographic i h r) J w.val (N.res (GalS.loc S r _)) a

namespace Reach

variable (X : Reach C)

/-- Enough rational input for a fixed underlying rational place
and target degree a, allowing a restriction B(T) on coefficients. -/
def Input (v : Place ℚ) (B : Finset Nat.Primes → Finset Nat.Primes) (a : ℤ) : Prop :=
  ∀ (T : Finset Nat.Primes), ⟨2, Nat.prime_two⟩ ∈ T → v ∈ Splaces ℚ T →
    ∀ L, Stable.Room C L a → ∀ N : FRep (GalS ℚ T), Admissible (B T) N.obj →
      X.Reached (rational T) L v (N.res (GalS.loc T (Ref.canon ℚ) v)) a

section

variable {a : ℤ} {B : Finset Nat.Primes → Finset Nat.Primes}
  (two : ⟨2, Nat.prime_two⟩ ∈ S)
  (live : (J : Set ℝ) ⊆ C.model.axes) (ha : a ≤ J.card - 1)
include two live ha

private theorem extend (A : Atlas K S) (w : Place K)
    (big : ∀ (T : Finset Nat.Primes), S ⊆ T → ⟨2, Nat.prime_two⟩ ∈ T → w ∈ Splaces K T →
      ∀ L, Stable.Room C L a → ∀ N : FRep (GalS K T), Admissible (B T) N.obj →
        X.Reached A L w (N.res (GalS.loc T A.ref w)) a)
    (M : FRep (GalAbs w.Completion))
    (m : ∀ T, Admissible T M.obj → Admissible (B T) M.obj) :
    X.Reached A J w M a := by
  obtain ⟨L, sub, r⟩ := Atlas.larger live a
  obtain ⟨T, u, wT, mt, N, ⟨t⟩, n⟩ := globalize S A.ref w M
  exact X.down A J w M a L sub r.live ha
    (X.retract A L w a t (big T u (u two) wT L r N (n _ (m T mt))))

theorem at_rational (v : Place ℚ)
    (input : X.Input v B a)
    (M : FRep (GalAbs v.Completion))
    (m : ∀ T, Admissible T M.obj → Admissible (B T) M.obj) :
    X.Reached (rational S) J v M a :=
  X.extend two live ha _ _ (fun T _ twoT vT L room N n =>
    X.rat S T _ _ _ _ (input T twoT vT L room N n)) M m

theorem at_geographic
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
    (w : Place K) (input : X.Input (w.below ℚ) B a)
    (M : FRep (GalAbs w.Completion))
    (m : ∀ T, Admissible T M.obj → Admissible (B T) M.obj) :
    X.Reached (geographic i h r) J w M a := by
  refine X.extend two live ha _ _ ?_ M m
  intro T u twoT wT L room N n
  let w' : SPlace K T := ⟨w, wT⟩
  exact X.geo i h r (h.mono u) _ _ _ _ (X.transfer i _ r L w' N a room
    (input T twoT (SPlace.below ℚ w').prop L room _ (admissible_coind i _ N n)))

end

end Reach

lemma restrict_away (p : Nat.Primes) {M : Type} (m : Nat.Coprime (Nat.card M) p)
    (T : Finset Nat.Primes) (mt : Admissible T M) :
    Admissible (T.erase p) M :=
  fun q hq => Finset.mem_erase.mpr ⟨by
    rintro rfl
    exact q.prop.coprime_iff_not_dvd.mp m.symm hq, mt q hq⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
