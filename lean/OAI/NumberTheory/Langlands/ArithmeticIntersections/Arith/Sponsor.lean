module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.Law.Reading
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Ingredients for external comparison in limits

A fixed unit fresh specialization in each component; one controlled presentation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Law

variable {R : Arith}

/-- Coherent degree and image-degree. -/
def degReading (R : Arith) : Reading R.C where
  mass := R.deg
  rk f := R.deg f.range.obj
  iso := R.deg_iso
  sq {_ _ _ _ f g} i j h := by
    refine R.deg_iso ((f.range.incl_monic.seq j.hom_monic).iso g.range.incl_monic ?_)
    rw [Mor.range_seq, f.range.range_incl, ← Mor.range_seq, h, i.hom_epic.range_seq,
      g.range.range_incl]

theorem degReading_pre {C : Ac} [Abel C] [Measured C]
    (F : AF C R.C) (he : F.Exact) (hd : ∀ X, R.deg (F X) = len C X) :
    R.degReading.pre F = reading C := by
  refine Reading.ext hd fun {X Y} f => ?_
  change R.deg (F.map f).range.obj = len C f.range.obj
  rw [← hd]
  exact R.deg_iso ((F.map f).range.incl_monic.iso (he.map_monic f.range.incl_monic)
    ((F.map f).range.range_incl.trans (he.sub_range f).symm))

/-- Ability to amplify arbitrary generics into neutrals. -/
def AmpNeutral (R : Arith) : Prop :=
  ∀ X : R.G, ∃ a b : R.N, len R.N a = 1 ∧
    Nonempty (IsoA (R.nGen a ⊗ₒ X) (R.nGen b))

/-- A unit fresh torsion with controlled presentation. -/
structure Sponsor (R : Arith) where
  spec : (Map.id R).Spec
  z : (Map.id R).Disj
  one : len _ z = 1
  V : R.N
  W : R.Bundle
  presentation : ∃ (i : Mor (R.nObj V) W.obj)
    (p : Mor W.obj ((Map.id R).disjIncl z)), ShortExactA i p
  len_V : len _ V = 1
  rank_W : W.rank = 1
  deg_W : W.deg = 1
  tilt_W : W.tiltSup [] 1 ≤ 0

namespace Sponsor

open CategoryTheory.Langlands

variable (s : Sponsor R)

/-- Specialize all generic objects. -/
def δ : AF R.G R.C :=
  (s.spec.act.left s.z).seq (Map.id R).disjIncl

instance (X : R.G) : IsTorsion (s.δ X) := by unfold δ; exact inferInstanceAs
  (IsTorsion ((Map.id R).disjIncl _))

theorem preserves : R.degReading.pre s.δ = reading R.G := by
  have h := s.spec.measured.left_scales s.z
  refine degReading_pre _ (h.exact.seq (Map.id R).freshSub.incl_exact) fun X => ?_
  exact (h.len_mul X).trans (by rw [s.one,one_mul])

/-- Pv over all coherent coefficients is preserved. -/
theorem port_δ {ι : Type} [Fintype ι] (p : Fmt R.G ι) :
    R.degReading.port (p.map s.δ) (AF.id R.C) = (reading R.G).port p R.η := by
  let B := s.spec.act
  let L := B.left s.z
  let T := (Map.id R).disjIncl
  let C := B.toBiAF.pre L R.η
  let D := (tensorBi R.G).pre (AF.id _) R.η
  let e : BiAI (C.post T) ((tensorBi R.C).pre s.δ (AF.id R.C)) :=
    ⟨fun X Y => s.spec.tensor (L X) Y,
     fun f g => s.spec.tensor_nat (L.map f) g⟩
  let d : BiAI (C.post T) (D.post s.δ) :=
    ⟨fun X Y => T.iso (B.assoc s.z X (R.η Y)), fun f g =>
      congrArg T.map (B.assoc_nat (aid s.z) f (R.η.map g))⟩
  rw [← s.preserves]
  exact R.degReading.vals_map (e.symm.trans d) p

theorem presentation_δ {X : R.G} {a : R.N} (e : IsoA X (R.nGen a)) :
    ∃ (i : Mor (R.nObj s.V ⊗ₒ R.nObj a) (s.W.obj ⊗ₒ R.nObj a))
      (p : Mor (s.W.obj ⊗ₒ R.nObj a) (s.δ X)), ShortExactA i p := by
  obtain ⟨i,p,h⟩ := s.presentation
  let d := (s.δ.iso (e.trans (R.nGenericIso.app a).symm)).trans (s.spec.tensor s.z (R.nObj a))
  let F := tRight (R.nObj a)
  exact ⟨F.map i, F.map p ≫ₐ d.inv,
    (R.exact_right (R.nObj a) h).of_iso (.refl _) (.refl _) d.symm
      (by simp [F]) (Mor.aid_seq _).symm⟩

end Sponsor

theorem AmpNeutral.two [NeutralTensor R] (h : AmpNeutral R) (X Y : R.G) :
    ∃ (P : R.G) (a b : R.N), R.rank P = 1 ∧
      Nonempty (IsoA (P ⊗ₒ X) (R.nGen a)) ∧ Nonempty (IsoA (P ⊗ₒ Y) (R.nGen b)) := by
  obtain ⟨c,a,hc,⟨e⟩⟩ := h X
  obtain ⟨d,b,hd,⟨e'⟩⟩ := h (R.nGen c ⊗ₒ Y)
  have hP : R.rank (R.nGen d ⊗ₒ R.nGen c) = 1 := by
    rw [R.rank_tensor]
    change len _ d * len _ c = 1
    rw [hd, hc, one_mul]
  exact ⟨_, d ⊗ₒ a, b, hP,
    ⟨(tAssoc ..).trans (((tLeft (R.nGen d)).iso e).trans (R.nGenT.mul d a))⟩,
    ⟨(tAssoc ..).trans e'⟩⟩

/-- Torsion admitting a neutral-based presentation. -/
def PresentedAtN (X : R.C) : Prop :=
  IsTorsion X ∧ ∃ (a : R.N) (B : R.Bundle)
    (i : Mor (R.nObj a) B.obj) (p : Mor B.obj X), ShortExactA i p

/-- Neutral admissibility holds on all ports supported on these torsions. -/
def Receptive (R : Arith) [NeutralTensor R] : Prop :=
  ∀ {n} (p : Fmt R.C (Fin n)), PresentedAtN p.src → PresentedAtN p.tgt →
    (R.degReading.port p R.nObj).Admissible

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
