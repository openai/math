module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalGroup
public import OAI.NumberTheory.Transcendence.Groups.Representation.Weight
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Split
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.HodgeWeights

/-!
# Swatches: complex representations of SDel

Simultaneous weight/color decomposition tools. Convention: inverse
Hodge weights on SDel, as in Pink. Use
`OAI.NumberTheory.Transcendence.Groups.Representation.Weight` and
`OAI.NumberTheory.Transcendence.Groups.Hodge.Internal` heavily; the indexing and
exhaustion proofs use `OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Weight`.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Representation of the Deligne torus on a complex vector space. -/
structure DeligneAction (V : Type) [AddCommGroup V] [Module ℂ V] where
  act : Representation ℂ SDel V
  regular : CoeffRegular act

namespace DeligneAction

abbrev HodgeIndex := ℤ × ℤ

/-- Copied from `DatumChecks.dc`. -/
def color (i : HodgeIndex) : SDel →* ℂˣ :=
  ((zpowGroupHom (-i.1)).comp (MonoidHom.fst _ _)) *
  ((zpowGroupHom (-i.2)).comp (MonoidHom.snd _ _))

lemma color_val (i : HodgeIndex) (s : SDel) :
    (color i s : ℂ) = char i.1 i.2 s := OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.deligneCharacter_apply _ _

lemma color_injective : Function.Injective color :=
  OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.deligneCharacter_injective

lemma char_add (i j : HodgeIndex) (s : SDel) :
    char (i+j).1 (i+j).2 s = char i.1 i.2 s * char j.1 j.2 s := by
  simp only [char, Prod.fst_add, Prod.snd_add, neg_add, zpow_add₀ (Units.ne_zero _)]
  ring

variable {V : Type} [AddCommGroup V] [Module ℂ V] (s : DeligneAction V)
variable {V' : Type} [AddCommGroup V'] [Module ℂ V']

def piece (i : HodgeIndex) : Submodule ℂ V := charWeight s.act (color i)
abbrev W (n : ℤ) := part s.piece (fun i => i.1 + i.2 ≤ n)
abbrev F (p : ℤ) := part s.piece (fun i => p ≤ i.1)

lemma mem_piece {i x} :
    x ∈ s.piece i ↔ ∀ t, s.act t x = char i.1 i.2 t • x := by
  simp only [piece, mem_charWeight, color_val]

lemma map_piece (s' : DeligneAction V') (f : V →ₗ[ℂ] V')
    (hf : ∀ t x, f (s.act t x) = s'.act t (f x)) (i : HodgeIndex) :
    (s.piece i).map f ≤ s'.piece i :=
  Submodule.map_le_iff_le_comap.mpr (fun _ hx => maps_weight f hf hx)

lemma map_piece_self (t : SDel) (i : HodgeIndex) :
    (s.piece i).map (s.act t) ≤ s.piece i :=
  s.map_piece s _ (by
    intro t' x; simp only [← Module.End.mul_apply, ← map_mul, mul_comm t t']) i

variable [FiniteDimensional ℂ V]

lemma exhaust : ⨆ i, s.piece i = ⊤ :=
  OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.iSup_deligneWeight_eq_top s.regular

lemma internal : IsInternal s.piece :=
  isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((independent_charWeight _).comp color_injective) s.exhaust

lemma finite : {i | s.piece i ≠ ⊥}.Finite :=
  (finite_charWeight _).preimage color_injective.injOn

lemma splits : BiSplits s.W s.F s.piece :=
  ⟨s.internal, s.finite, fun _ => rfl, fun _ => rfl⟩

abbrev proj := s.internal.proj

lemma proj_act (t : SDel) (i : HodgeIndex) (x : V) :
    s.proj i (s.act t x) = char i.1 i.2 t • s.proj i x :=
  (s.internal.proj_natural s.internal (s.map_piece_self t) i x).trans
    (s.mem_piece.mp (s.internal.proj_mem i x) t)

lemma proj_eq_weight (i : HodgeIndex) :
    s.proj i = weightProj s.act (color i) := by
  refine s.internal.ext_linear fun j x hx => ?_
  by_cases h : i = j
  · subst j; exact (s.internal.proj_same hx).trans (weightProj_eq_self hx).symm
  · exact (s.internal.proj_ne h hx).trans (weightProj_eq_zero (color_injective.ne h) hx).symm

lemma graded (M : Submodule ℂ V) (h : ∀ t x, x ∈ M → s.act t x ∈ M) :
    GradedSub s.piece M := by
  have hm : RepStable s.act M := h
  refine s.internal.gradedSub_iff.mpr (fun i x hx => ?_)
  change s.proj i x ∈ M
  rw [s.proj_eq_weight i]
  exact hm.weightProj_mem _ hx

lemma mem_part_iff {i : HodgeIndex} {x} (hx : x ∈ s.piece i) (hne : x ≠ 0) (p : HodgeIndex → Prop) :
    x ∈ part s.piece p ↔ p i := by
  refine ⟨fun h => ?_, fun hi => le_part _ _ hi hx⟩
  by_contra hi
  exact hne ((s.internal.proj_same hx).symm.trans (s.internal.mem_part.mp h i hi))

lemma part_eq (p : HodgeIndex → Prop) (M : Submodule ℂ V) (hm : GradedSub s.piece M)
    (ht : ∀ i x, x ∈ s.piece i → x ≠ 0 → (x ∈ M ↔ p i)) :
    part s.piece p = M := by
  apply le_antisymm
  · refine part_le fun i hi x hx => ?_
    by_cases e : x = 0
    · exact e ▸ zero_mem M
    · exact (ht i x hx e).mpr hi
  · intro x hx
    rw [s.internal.mem_part]
    intro i hi
    by_contra e
    exact hi ((ht i _ (s.internal.proj_mem _ _) e).mp
      (s.internal.proj_mem_of_graded hm i hx))

lemma restrict_eq {T : Type*} (slices : T → SDel) (f : T → ℂ) (x : V) (p : HodgeIndex → Prop)
    (hp : ∀ i, s.piece i ≠ ⊥ → ((∀ a, char i.1 i.2 (slices a) = f a) ↔ p i)) :
    (∀ a, s.act (slices a) x = f a • x) ↔ x ∈ part s.piece p := by
  constructor
  · intro h
    rw [s.internal.mem_part]
    intro i hi
    by_contra e
    refine hi ((hp i ((Submodule.ne_bot_iff _).mpr ⟨_,s.internal.proj_mem i x,e⟩)).mp ?_)
    intro a
    change s.proj i x ≠ 0 at e
    apply smul_left_injective ℂ e
    dsimp only
    rw [← s.proj_act, h, map_smul]
  · intro hx a
    apply s.internal.ext_proj
    intro i
    change s.proj i (s.act _ x) = s.proj i (f a • x)
    rw [s.proj_act, map_smul]
    by_cases e : s.proj i x = 0
    · simp [e]
    have hi : p i := by
      by_contra hn
      exact e (s.internal.mem_part.mp hx _ hn)
    rw [(hp i ((Submodule.ne_bot_iff _).mpr ⟨_,s.internal.proj_mem i x,e⟩)).mpr hi a]
