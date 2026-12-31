module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Trace
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Action on the space of components -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K : Type} [Field K]
variable {X Y : Over (spec K)} {i n : ℕ}

namespace Components

variable (C : Components X)

abbrev leg (a : C.ι) := (C.inc a).left
abbrev region (a : C.ι) := Set.range (ptMap (C.leg a))

lemma unique {a b} {x} (ha : x ∈ C.region a) (hb : x ∈ C.region b) : a = b :=
  of_not_not fun h => Set.disjoint_left.mp (C.pieces.disjoint h) ha hb

lemma clopen (a) : IsClopen (C.region a) := by
  have ho (b) : IsOpen (C.region b) := (C.pieces.openImm b).isOpen
  refine ⟨?_, ho a⟩
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨b, hb⟩ := C.pieces.cover x
  refine ⟨_, ?_, ho b, hb⟩
  intro y hy ha
  obtain rfl := C.unique ha hy
  exact hx hb

lemma factors {W : Space ℤ} [ConnectedSpace W.Pt] (f : W ⟶ X.left) :
    ∃ a, ∃ g, g ≫ C.leg a = f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty W.Pt)
  obtain ⟨a, ha⟩ := C.pieces.cover (ptMap f x)
  refine ⟨a, (C.pieces.openImm a).exists_lift f ?_⟩
  have he := ((C.clopen a).preimage (continuous_ptMap f)).eq_univ ⟨x, ha⟩
  rintro _ ⟨y, rfl⟩
  exact (Set.ext_iff.mp he y).mpr trivial

lemma factors_unique {W : Space ℤ} [Nonempty W.Pt] {a b : C.ι}
    {f : W ⟶ (C.Y a).left} {g : W ⟶ (C.Y b).left}
    (e : f ≫ C.leg a = g ≫ C.leg b) : a = b := by
  obtain ⟨x⟩ := (inferInstance : Nonempty W.Pt)
  apply C.unique (x := ptMap (f ≫ C.leg a) x)
  · exact ⟨_, (ptMap_comp ..).symm⟩
  · rw [e]
    exact ⟨_, (ptMap_comp ..).symm⟩

lemma points : Points C := by
  have : ConnectedSpace (basePt K).left.Pt :=
    (ptSpec _).connectedSpace_iff.mpr (inferInstanceAs (ConnectedSpace (PrimeSpectrum K)))
  constructor
  · intro x
    obtain ⟨a, y, he⟩ := C.factors x.left
    refine ⟨a, Over.homMk y ?_, Over.OverMorphism.ext he⟩
    rw [← Over.w (C.inc a), ← Category.assoc, he, Over.w]
  · intro a b x y e
    exact C.factors_unique (f := x.left) (g := y.left) (congrArg (·.left) e)
  · intro a x y e
    have := (C.pieces.openImm a).mono
    exact Over.OverMorphism.ext ((cancel_mono (C.inc a).left).mp (congrArg (·.left) e))

variable (h : X.left ⟶ X.left)

lemma factors_leg (a : C.ι) : ∃ b, ∃ k, k ≫ C.leg b = C.leg a ≫ h :=
  have := (C.csp a).conn
  C.factors _

def idx (a : C.ι) : C.ι := (C.factors_leg h a).choose

lemma exists_branch {a b} (e : C.idx h a = b) :
    ∃ k, k ≫ C.leg b = C.leg a ≫ h := by
  subst b
  exact (C.factors_leg h a).choose_spec

def branch {a b} (e : C.idx h a = b) : (C.Y a).left ⟶ (C.Y b).left :=
  (C.exists_branch h e).choose

lemma branch_comp {a b} (e : C.idx h a = b) :
    C.branch h e ≫ C.leg b = C.leg a ≫ h := (C.exists_branch h e).choose_spec

section
variable (k : X.left ⟶ X.left)

lemma idx_inverse (e : h ≫ k = 𝟙 _) (a) : C.idx k (C.idx h a) = a := by
  have := (C.csp a).conn
  apply C.factors_unique (f := C.branch h (a := a) rfl ≫ C.branch k rfl) (g := 𝟙 _)
  rw [Category.assoc, branch_comp, ← Category.assoc, branch_comp,
    Category.assoc, e, Category.comp_id, Category.id_comp]

lemma branch_inverse (e : h ≫ k = 𝟙 _) {a b} (e₁ : C.idx h a = b) (e₂ : C.idx k b = a) :
    C.branch h e₁ ≫ C.branch k e₂ = 𝟙 _ := by
  have := (C.pieces.openImm a).mono
  rw [← cancel_mono (C.leg a), Category.assoc, branch_comp, ← Category.assoc, branch_comp,
    Category.assoc, e, Category.comp_id, Category.id_comp]

variable [IsIso h]

lemma idx_bijective : Function.Bijective (C.idx h) :=
  ⟨Function.LeftInverse.injective (C.idx_inverse h _ (IsIso.hom_inv_id h)),
    Function.RightInverse.surjective (C.idx_inverse _ h (IsIso.inv_hom_id h))⟩

lemma branch_iso {a b} (e : C.idx h a = b) : IsIso (C.branch h e) := by
  have e' : C.idx (inv h) b = a := by
    rw [← e, C.idx_inverse h _ (IsIso.hom_inv_id h)]
  exact ⟨C.branch (inv h) e', C.branch_inverse _ _ (IsIso.hom_inv_id h) _ _,
    C.branch_inverse _ _ (IsIso.inv_hom_id h) _ _⟩

end

variable {p : ℕ} [Fact p.Prime] (hp : InChar p X.left)
variable {g : X ⟶ X} (hg : g.left = hp.power n ≫ h)

include hg

lemma power_branch {a b} (e : C.idx h a = b) :
    ((hp.pull (C.leg a)).power n ≫ C.branch h e) ≫ C.leg b = C.leg a ≫ g.left := by
  rw [Category.assoc, branch_comp, ← Category.assoc, InChar.natural _ hp,
    Category.assoc, hg]

def action : PieceAction C g where
  idx := C.idx h
  run {a b} e := Over.homMk ((hp.pull (C.leg a)).power n ≫ C.branch h e) (by
    rw [← Over.w (C.inc b), ← Category.assoc, C.power_branch h hp hg,
      Category.assoc, Over.w, Over.w])
  comm e := Over.OverMorphism.ext (C.power_branch h hp hg e).symm

lemma action_idx_bijective [IsIso h] :
    Function.Bijective (C.action h hp hg).idx := C.idx_bijective h

lemma action_run {a b} (e : (C.action h hp hg).idx a = b) :
    ((C.action h hp hg).run e).left =
      (hp.pull (C.leg a)).power n ≫ C.branch h e := rfl

end Components

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
