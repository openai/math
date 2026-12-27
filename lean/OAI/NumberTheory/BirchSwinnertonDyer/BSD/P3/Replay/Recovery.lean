module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Precision
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Integral lengths and full recovery

`Recovery` packages the three headline conclusions:

1. Natural pro-isomorphism from reductions of integral compact cohomology
   to section compact cohomology of reduction coefficients.
2. Integral recovery via lengths of the latter in degrees one and two.
3. Derived recovery, finite and integral.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common Filter

universe v u v' u'

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {J : Type u} [Category.{v} J]
  {D : Type u'} [Category.{v'} D] [Abelian D]


open Opposite
open BirchSwinnertonDyer.BSD.P3.Raw (FRep)
open Precision

variable {p : Nat.Primes} {r : Ref K} {W : Modules ℤ ⥤ D}

namespace Precision

variable (S p r) (i : ℤ) (W)

/-- Reductions of integral compact cohomology. -/
def left : Systems (Lattices K S p) D :=
  (whole S p r ⋙ homologyFunctor _ _ i ⋙ modPowTower p) ⋙ post ℕᵒᵖ (through ℤ_[p] W)

/-- Torsion of next degree. -/
def right : Systems (Lattices K S p) D :=
  (whole S p r ⋙ homologyFunctor _ _ (i+1) ⋙ torsTower p) ⋙ post ℕᵒᵖ (through ℤ_[p] W)


variable {S r W i} {H : FRep (GalS K S) ⥤ D} (α : source S r i W ⟶ H)

/-- The comparison arrow on towers: UCT inclusion followed by finite α. -/
def arrow : left S p r W i ⟶ observe S p H :=
  Functor.whiskerRight ((base S p r).incl i) (post ℕᵒᵖ (through ℤ_[p] W)) ≫ bridge p α

/-- Level exactness and pro-isomorphism. -/
def Success : Prop :=
  ∃ g : observe S p H ⟶ right S p r W i, GoodSequence (arrow p α) g

lemma Success.proIso (h : Success p α) :
    IsIso (Functor.whiskerRight (arrow p α) (proObjects D)) :=
  h.choose_spec.pro_iso

variable {p}

lemma success [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (hp : p ∈ S) (h : ∀ N, Admissible S N.obj → IsIso (α.app N)) :
    Success p α := by
  have : PreservesFiniteLimits (through ℤ_[p] W) := through_lim
  have : PreservesFiniteColimits (through ℤ_[p] W) := through_colim
  let e := @asIso _ _ _ _ _ (bridge_iso p hp α h)
  exact ⟨_, ((good S p r hp i).send (through ℤ_[p] W)).switch e⟩

end Precision


/-- Compatibility with normalized length. -/
structure Measures (W : Modules ℤ ⥤ D) (len : D → ℝ) (fin : D → Prop) : Prop where
  reads (M : Modules ℤ) (h : Finite M) (Z : D) (e : W.obj M ≅ Z) :
    fin Z ∧ len Z = Real.log (Nat.card M)

/-- Read a length at p. -/
def digit (p : Nat.Primes) (l : ℝ) : ℕ :=
  ⌊l / Real.log p.val⌋₊

lemma digit_card (M : Modules ℤ_[p]) [Finite M] :
    digit p (Real.log (Nat.card M)) = alog p M := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  rw [digit, FGP.card_eq p M, Nat.cast_pow, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos hp).ne', Nat.floor_natCast]

variable {len : D → ℝ} {fin : D → Prop}

omit [Abelian D] in
lemma Measures.counts (m : Measures W len fin) : Counts W := by
  intro M N f g e
  have h := (m.reads M f _ e).2.symm.trans (m.reads N g _ (.refl _)).2
  have h' := congrArg Real.exp h
  rw [Real.exp_log, Real.exp_log] at h'
  · exact_mod_cast h'
  · exact_mod_cast Nat.card_pos
  · exact_mod_cast Nat.card_pos

omit [Abelian D] in
lemma Measures.read_digit (m : Measures W len fin) (M : Modules ℤ_[p]) [Finite M] (Z : D)
    (e : (through ℤ_[p] W).obj M ≅ Z) :
    fin Z ∧ digit p (len Z) = alog p M := by
  obtain ⟨h,hl⟩ := m.reads ((forgetAb ℤ_[p]).obj M) ‹Finite M› Z e
  exact ⟨h, (congrArg (digit p) hl).trans (digit_card M)⟩


abbrev Observables (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes)
    (D : Type*) [Category* D] :=
  ℤ → FRep (GalS K S) ⥤ D

def sample (H : Observables K S D) (M : Lattices K S p) (i : ℤ) (n : ℕ) : D :=
  ((observe S p (H i)).obj M).obj (op n)

def lengths (len : D → ℝ) (H : Observables K S D) (M : Lattices K S p) : CompactLengths :=
  ⟨fun n ↦ digit p (len (sample H M 1 n)), fun n ↦ digit p (len (sample H M 2 n))⟩

/-- The recovery conclusions. -/
structure Recovery (two : Two S) (r : Ref K) (W : Modules ℤ ⥤ D) [W.Additive]
    (axes : ℕ) (P : Ports S r D) (H : Observables K S D)
    (α : ∀ i, source S r i W ⟶ H i)
    (len : D → ℝ) (fin : D → Prop) : Prop where
  measure : Measures W len fin
  pro {p : Nat.Primes} (hp : p ∈ S) (i : ℤ) (hi : i < axes) :
    Success p (α i)
  finite {p : Nat.Primes} (hp : p ∈ S) (M : Lattices K S p)
    (i : ℤ) (hi : i < axes) (n : ℕ) : fin (sample H M i n)
  length (h : 3 ≤ axes) {p : Nat.Primes} (hp : p ∈ S) (M : Lattices K S p) :
    (lengths len H M).Reads (M.obj.compact r)
  derived (h : 2 ≤ axes) : DerivedRecovery.{v,u} two P W


section
variable {H : Observables K S D} (m : Measures W len fin)

include m

omit [Abelian D] in
lemma read_sample (hp : p ∈ S) (M : Lattices K S p) (i : ℤ)
    (α : source S r i W ⟶ H i) (a : ∀ N, Admissible S N.obj → IsIso (α.app N))
    (n : ℕ) :
    fin (sample H M i n) ∧
    digit p (len (sample H M i n)) = alog p ((M.obj.modPow n).Hc r i) := by
  let e := @asIso _ _ _ _ _ (a _ (adm hp M (op n)))
  have : Finite ((M.obj.modPow n).Hc r i) := (M.obj.isCompactTower r hp).finiteLevel n i
  exact m.read_digit _ _ (W.mapIso ((M.obj.modPow n).HcAb r i).symm ≪≫ e)


variable [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

theorem recovery (two : Two S) {axes : ℕ} {P : Ports S r D}
    (c : 2 ≤ axes → Conductor P W)
    (α : ∀ i, source S r i W ⟶ H i)
    (a : ∀ i : ℤ, i < axes → ∀ N, Admissible S N.obj → IsIso ((α i).app N)) :
    Recovery.{v,u} two r W axes P H α len fin where
  measure := m
  pro hp i hi := Precision.success (α i) hp (a i hi)
  finite hp M i hi n := (read_sample m hp M i _ (a i hi) n).1
  length h {_} hp M := (M.obj.isCompactTower r hp).reads _
    (fun n ↦ (read_sample m hp M 1 _ (a 1 (by omega)) n).2)
    (fun n ↦ (read_sample m hp M 2 _ (a 2 (by omega)) n).2)
  derived h := derive two (c h) m.counts

end

/-! ### The pro-isomorphism in the finite category -/

namespace Tail
variable {E : Type*} [Category* E]

abbrev In (P : ObjectProperty E) (X : Systems J E) : Prop :=
  ∀ j n, P ((X.obj j).obj n)

variable (P : ObjectProperty E)
    {X Y : Systems J E}

def map (x : In P X) (y : In P Y) (f : X ⟶ Y) :
    restrict P X x ⟶ restrict P Y y where
  app j := {
    app n := ⟨(f.app j).app n⟩
    naturality _ _ a := P.hom_ext ((f.app j).naturality a)
  }
  naturality _ _ a := NatTrans.ext <| funext fun n ↦
    P.hom_ext (NatTrans.congr_app (f.naturality a) n)

def add (k : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone (fun n : ℕ ↦ n + k) from fun _ _ h ↦ Nat.add_le_add_right h k).functor.op

attribute [local instance] Pro.hasCofilteredLimits₀

/-- Pro-object on a tail of the system. -/
def pro (E : Type*) [Category* E] (k : ℕ) : (ℕᵒᵖ ⥤ E) ⥤ Pro E :=
  (Functor.whiskeringLeft _ _ _).obj (add k) ⋙ post ℕᵒᵖ Pro.const ⋙ lim

lemma pro_iso {A B : ℕᵒᵖ ⥤ E} {f : A ⟶ B} (h : f.IsProIso) (k : ℕ) :
    IsIso ((pro E k).map f) :=
  (h.whiskerLeft (add k) (by
    intro i j _
    exact ⟨op (i.unop + j.unop), (homOfLE (by omega)).op,
      (homOfLE (show _ ≤ _ + _ + k by omega)).op, rfl⟩)).isIso_pro


lemma iso (x : In P X) (y : In P Y) (f : X ⟶ Y)
    (h : ∀ j, (f.app j).IsProIso) (k : ℕ) :
    IsIso (Functor.whiskerRight (map P x y f) (pro _ k)) := by
  have (j : J) : IsIso ((Functor.whiskerRight (map P x y f) (pro _ k)).app j) :=
    pro_iso (NatTrans.IsProIso.of_whiskerRight (f := (map P x y f).app j) P.ι (h j)) k
  exact NatIso.isIso_of_isIso_app _

end Tail


omit [Abelian D] in
lemma Measures.small {A : Modules ℤ_[p]} (m : Measures W len fin)
    (h : Finite A) :
    fin ((through ℤ_[p] W).obj A) :=
  (m.reads ((forgetAb ℤ_[p]).obj A) h _ (.refl _)).1


namespace Recovery

variable [W.Additive] {H : Observables K S D} {axes : ℕ} {P : Ports S r D}
    {α : ∀ i, source S r i W ⟶ H i} {t : Two S}
    (g : Recovery.{v,u} t r W axes P H α len fin)

include g

lemma finite_left (hp : p ∈ S) (i : ℤ) :
    Tail.In fin (left S p r W i) := by
  intro M n
  have := M.obj.fg_Hc r hp i
  apply g.measure.small
  change Finite (ModPow p n.unop (M.obj.Hc r i))
  infer_instance

lemma finite_right (hp : p ∈ S) (i : ℤ) :
    Tail.In fin (right S p r W i) := by
  intro M n
  have := M.obj.fg_Hc r hp (i+1)
  apply g.measure.small
  change Finite (FGP.tors p n.unop (M.obj.Hc r (i+1)))
  infer_instance


lemma finite_middle (hp : p ∈ S) (i : ℤ) (hi : i < axes) :
    Tail.In fin (observe S p (H i)) :=
  fun M n ↦ g.finite hp M i hi n.unop

/-- Thus a natural iso in Pro of the finite category.
Use e.g. k = 1 if skipping precision 0. -/
lemma small_pro (hp : p ∈ S) (i : ℤ) (hi : i < axes) (k : ℕ) :
    IsIso (Functor.whiskerRight
      (Tail.map fin (g.finite_left hp i) (g.finite_middle hp i hi) (arrow p (α i)))
      (Tail.pro _ k)) :=
  Tail.iso _ _ _ _ (g.pro hp i hi).choose_spec.pro _

end Recovery

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
