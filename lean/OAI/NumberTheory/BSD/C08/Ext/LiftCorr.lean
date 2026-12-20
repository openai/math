module

public import OAI.NumberTheory.BSD.C08.Ext.Lift
public import OAI.NumberTheory.BSD.Cat.Cyl.ProdMap
public import OAI.NumberTheory.BSD.C08.Pose.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.Cyl.CorrDistributor

/-!
# Lifted relations; tensoring on the right

Correspondence calculus for lifts, reducing to positive-primitive operations.
On tensoring with a clear horizontal spectator the lift is preserved;
accordingly we can use relations either vertical or horizontal in mixed recipes.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

private theorem range_eq_graph {c : Stage} {a b : c.Obj} (g : a ⟶ₒ b) :
    (a.id.prod g).range = g.graph := by
  ext ⟨x, y⟩
  simp [Hom.mem_range, Hom.mem_graph]
  constructor
  · rintro ⟨z, e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · rintro rfl
    exact ⟨x, rfl⟩

namespace OAI.NumberTheory.BSD.MObj
open AC Bundle.Pose

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {Φ : PhaseGroup} {R : Rot V Φ}
variable (x : MObj R) (B : Box) (K : SlotKey Φ) (w : ℝ)
variable {C₁ C₂ C₃ C₄ C₁' C₂' C₃' C₄' X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : A.Bundle}
variable (ℓ₁ : x.bag B K w ⊗ᵦ C₁ ≅ᵦ C₁') (P₁ : C₁.Pose X₁) (Q₁ : C₁'.Pose Y₁)
variable (ℓ₂ : x.bag B K w ⊗ᵦ C₂ ≅ᵦ C₂') (P₂ : C₂.Pose X₂) (Q₂ : C₂'.Pose Y₂)
variable {ℓ₃ : x.bag B K w ⊗ᵦ C₃ ≅ᵦ C₃'} {P₃ : C₃.Pose X₃} {Q₃ : C₃'.Pose Y₃}
variable {ℓ₄ : x.bag B K w ⊗ᵦ C₄ ≅ᵦ C₄'} {P₄ : C₄.Pose X₄} {Q₄ : C₄'.Pose Y₄}

/-- A pair of correspondences paired by the lift, over product poses. -/
abbrev LiftCorr (F : X₁.fiber.Corr X₂.fiber) (G : Y₁.fiber.Corr Y₂.fiber) : Prop :=
  x.LiftCut B K w (ℓ₁.tensPair ℓ₂) (P₁.prod P₂) (Q₁.prod Q₂) F.cut G.cut

variable {x B K w ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂}
variable {F : X₁.fiber.Corr X₂.fiber} {G : Y₁.fiber.Corr Y₂.fiber}

local notation "LP" => x.LiftPos B K w
local notation "LC" => x.LiftCut B K w
local notation "LR" => x.LiftCorr B K w

theorem LiftCorr.cut (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G) :
    LC (ℓ₁.tensPair ℓ₂) (P₁.prod P₂) (Q₁.prod Q₂) F.cut G.cut := h

variable [A.Ambient] [R.Rich] [CoreAPI] [InduceAPI]

theorem LiftPos.corr (h : LP ℓ₁ P₁ Q₁) (k : LP ℓ₂ P₂ Q₂)
    {f g} (d : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f g) :
    LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f.fiber.corr g.fiber.corr :=
  (h.top.map (h.prod k) ((PairDesc.id ℓ₁ P₁ Q₁).prod d)).congr
    (range_eq_graph f.fiber) (range_eq_graph g.fiber)

theorem LiftPos.diag (h : LP ℓ₁ P₁ Q₁) :
    LR ℓ₁ P₁ Q₁ ℓ₁ P₁ Q₁ (Corr.diag _) (Corr.diag _) :=
  without_expected_type h.corr h (PairDesc.id ..)

theorem LiftPos.corr_zero (h : LP ℓ₁ P₁ Q₁) (k : LP ℓ₂ P₂ Q₂) :
    LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ 0 0 :=
  without_expected_type h.corr k (PairDesc.zero ..)

namespace LiftCorr

theorem rev (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) :
    LR ℓ₂ P₂ Q₂ ℓ₁ P₁ Q₁ F.rev G.rev :=
  without_expected_type h.cut.comap (v.prod u)
    ((PairDesc.snd ℓ₂ P₂ Q₂ ℓ₁ P₁ Q₁).prod (PairDesc.fst ..))

theorem map (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    {U U'} (c : LC ℓ₁ P₁ Q₁ U U')
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) :
    LC ℓ₂ P₂ Q₂ (F.map U) (G.map U') := by
  have t := c.comap (u.prod v) (PairDesc.fst ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂)
  exact without_expected_type (h.cut.inf t).map v (PairDesc.snd ..)

theorem comap (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    {V V'} (c : LC ℓ₂ P₂ Q₂ V V')
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) :
    LC ℓ₁ P₁ Q₁ (F.comap V) (G.comap V') :=
  (h.rev u v).map c v u

theorem ker (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) :
    LC ℓ₁ P₁ Q₁ F.ker G.ker :=
  h.comap v.bot u v

theorem prodMap {F' G'} (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    (k : LR ℓ₃ P₃ Q₃ ℓ₄ P₄ Q₄ F' G')
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂)
    (u' : LP ℓ₃ P₃ Q₃) (v' : LP ℓ₄ P₄ Q₄) :
    LR (ℓ₁.tensPair ℓ₃) (P₁.prod P₃) (Q₁.prod Q₃)
      (ℓ₂.tensPair ℓ₄) (P₂.prod P₄) (Q₂.prod Q₄)
      (F.prodMap F') (G.prodMap G') := by
  have p := (u.prod u').prod (v.prod v')
  have a := h.cut.comap p ((PairDesc.fst ℓ₁ P₁ Q₁ ℓ₃ P₃ Q₃).prodMap
    (PairDesc.fst ℓ₂ P₂ Q₂ ℓ₄ P₄ Q₄))
  have b := k.cut.comap p ((PairDesc.snd ℓ₁ P₁ Q₁ ℓ₃ P₃ Q₃).prodMap
    (PairDesc.snd ℓ₂ P₂ Q₂ ℓ₄ P₄ Q₄))
  exact (a.inf b).congr (F.prodMap_cut F').symm (G.prodMap_cut G').symm

open scoped Corr

theorem trans {F' G'} (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    (k : LR ℓ₂ P₂ Q₂ ℓ₃ P₃ Q₃ F' G')
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) (t : LP ℓ₃ P₃ Q₃) :
    LR ℓ₁ P₁ Q₁ ℓ₃ P₃ Q₃ (F ;;ₒ F') (G ;;ₒ G') :=
  ((u.diag.prodMap k u u v t).map h.cut (u.prod v) (u.prod t)).congr
    (F.trans_cut F').symm (G.trans_cut G').symm

theorem add {F' G'} (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    (k : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F' G')
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) :
    LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ (F + F') (G + G') := by
  rw [Corr.add_def, Corr.add_def]
  have l := u.corr (u.prod u) ((PairDesc.id ℓ₁ P₁ Q₁).prod (PairDesc.id ..))
  have r := (v.prod v).corr v ((PairDesc.fst ℓ₂ P₂ Q₂ ..).add (PairDesc.snd ..))
  have m := h.prodMap k u v u v
  exact without_expected_type l.trans (m.trans r (u.prod u) (v.prod v) v) u (u.prod u) v

theorem neg (h : LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ F G)
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) :
    LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ (-F) (-G) := by
  rw [Corr.neg_def, Corr.neg_def]
  exact without_expected_type h.trans (v.corr v ((PairDesc.id ..).neg)) u v v

theorem sum {ι : Type*} {s : Finset ι}
    {F : ι → X₁.fiber.Corr X₂.fiber} {G : ι → Y₁.fiber.Corr Y₂.fiber}
    (h : ∀ i ∈ s, LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ (F i) (G i))
    (u : LP ℓ₁ P₁ Q₁) (v : LP ℓ₂ P₂ Q₂) :
    LR ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using u.corr_zero v
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.1.add (ih h.2) u v

end LiftCorr
end OAI.NumberTheory.BSD.MObj

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose.PairDesc

variable {A : AC} [A.Tensor] {S C₁ C₂ C₁' C₂' X₁ X₂ Y₁ Y₂ : A.Bundle}
variable (ℓ₁ : S ⊗ᵦ C₁ ≅ᵦ C₁') (P₁ : C₁.Pose X₁) (Q₁ : C₁'.Pose Y₁)
variable (ℓ₂ : S ⊗ᵦ C₂ ≅ᵦ C₂') (P₂ : C₂.Pose X₂) (Q₂ : C₂'.Pose Y₂)

theorem prodTens (H : A.Bundle) :
    PairDesc ((ℓ₁.tensPair ℓ₂).tensExtend H)
      ((P₁.prod P₂).tens (full H)) ((Q₁.prod Q₂).tens (full H))
      ((ℓ₁.tensExtend H).tensPair (ℓ₂.tensExtend H))
      ((P₁.tens (full H)).prod (P₂.tens (full H)))
      ((Q₁.tens (full H)).prod (Q₂.tens (full H)))
      (X₁.prodTens X₂ H).hom (Y₁.prodTens Y₂ H).hom := by
  refine ⟨_, _, (DescIso.prodTens P₁ P₂ (full H)).hom, (DescIso.prodTens ..).hom, ?_⟩
  have e := ℓ₁.asTensLink.tensExtend_prodTens ℓ₂.asTensLink H.fiber
  exact e

theorem tensProd (H K : A.Bundle) :
    PairDesc (ℓ₁.tensExtend (H ×ᵦ K))
      (P₁.tens (full (H ×ᵦ K))) (Q₁.tens (full (H ×ᵦ K)))
      ((ℓ₁.tensExtend H).tensPair (ℓ₁.tensExtend K))
      ((P₁.tens (full H)).prod (P₁.tens (full K)))
      ((Q₁.tens (full H)).prod (Q₁.tens (full K)))
      (X₁.tensProd H K).hom (Y₁.tensProd H K).hom := by
  have p := (DescIso.tensProd P₁ (full H) (full K)).hom
  have q := (DescIso.tensProd Q₁ (full H) (full K)).hom
  have e := ℓ₁.asTensLink.tensExtend_tensProd H.fiber K.fiber
  exact ⟨_, _, p, q, e⟩

end OAI.NumberTheory.BSD.AC.Bundle.Pose.PairDesc

/-! ## Tensoring on the right -/

namespace OAI.NumberTheory.BSD.MObj
open AC Bundle.Pose

variable {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
variable {x : MObj R} {B : Box} {K : SlotKey G} {w : ℝ}
variable [InduceAPI] [CoreAPI]
local notation "LB" => x.LiftBase B K w
local notation "LC" => x.LiftCut B K w
local notation "LP" => x.LiftPos B K w
local notation "LR" => x.LiftCorr B K w
local notation "S" => x.bag B K w

variable {C C' X X' H : A.Bundle}
variable {ℓ : x.bag B K w ⊗ᵦ C ≅ᵦ C'} {P : C.Pose X} {Q : C'.Pose X'}

theorem LiftBase.spectator {U U'}
    (h : LB ℓ U U') (k : H.Neutral) :
    LB (ℓ.tensExtend H) (U ⊗ₛ ⊤) (U' ⊗ₛ ⊤) := by
  refine ⟨h.bagGood, h.code.tens (R.code_clear k.clear_top), ?_⟩
  change (ℓ.fiber.hom ⊗ₕ H.fiber.id ∘ₒ
    ((S).fiber.assoc C.fiber H.fiber).symm.hom).map _ = _
  rw [Hom.comp_map, h.law.spectator h.code k w, Iso.symm_hom_map,
    Hom.map_tens, h.eq, Hom.id_map]

theorem LiftBase.tens {U U' T}
    (h : LB ℓ U U') (k : H.Clear T) :
    LB (ℓ.tensExtend H) (U ⊗ₛ T) (U' ⊗ₛ T) := by
  let f := H.incl T k.good
  have g := (h.spectator k.sub).map (m := ℓ.tensExtend H) (h.spectator k.neutral).neutral
    (C.id.tens f) (C'.id.tens f) (ℓ.asTensLink.rel_id.tensExtend f.fiber)
  simpa [f] using g

open Bundle.Pose renaming full → total

theorem LiftPos.tens (h : LP ℓ P Q) (k : H.Neutral) :
    LP (ℓ.tensExtend H) (P.tens (total H)) (Q.tens (total H)) := by
  have l : LB (ℓ.tensExtend H) (P.tens (total H)).lo (Q.tens (total H)).lo := by
    simpa only [Bundle.Pose.tens_lo, full_lo, Cut.cross, Cut.tens_bot, sup_bot_eq]
      using h.lo.tens k.clear_top
  refine ⟨l, ?_⟩
  rw [Bundle.Pose.tens_hi, Bundle.Pose.tens_hi, full_hi]
  exact l.sup (h.hi.tens k.clear_top)

theorem LiftCut.tens {U U' T} (h : LC ℓ P Q U U')
    (p : LP ℓ P Q) (k : H.Clear T) :
    LC (ℓ.tensExtend H) (P.tens (total H)) (Q.tens (total H))
      (U ⊗ₛ T) (U' ⊗ₛ T) := by
  unfold LiftCut
  rw [Bundle.Pose.pre_tens, Bundle.Pose.pre_tens, full_pre]
  exact (p.tens k.neutral).lo.sup (h.liftBase.tens k)

theorem LiftPos.tensLeft (p : LP ℓ P Q) {H' : A.Bundle}
    {F : H.fiber.Corr H'.fiber}
    (c : (H ×ᵦ H').Clear F.cut) (n : H.Neutral) (n' : H'.Neutral) :
    LR (ℓ.tensExtend H) (P.tens (total H)) (Q.tens (total H))
      (ℓ.tensExtend H') (P.tens (total H')) (Q.tens (total H'))
      (F.tensLeft X.fiber) (F.tensLeft X'.fiber) := by
  have t := (p.top.tens p c).map ((p.tens n).prod (p.tens n'))
    (PairDesc.tensProd ℓ P Q H H')
  exact t.congr (F.cut_tensLeft _).symm (F.cut_tensLeft _).symm

variable {D D' Y Y' : A.Bundle}
variable {m : x.bag B K w ⊗ᵦ D ≅ᵦ D'} {P₂ : D.Pose Y} {Q₂ : D'.Pose Y'}

theorem LiftCorr.tensRight {F F'} (h : LR ℓ P Q m P₂ Q₂ F F')
    (p : LP ℓ P Q) (q : LP m P₂ Q₂) (n : H.Neutral) :
    LR (ℓ.tensExtend H) (P.tens (total H)) (Q.tens (total H))
      (m.tensExtend H) (P₂.tens (total H)) (Q₂.tens (total H))
      (F.tensRight H.fiber) (F'.tensRight H.fiber) := by
  have t := (h.cut.tens (p.prod q) n.clear_top).map ((p.tens n).prod (q.tens n))
    (PairDesc.prodTens ℓ P Q m P₂ Q₂ H)
  exact t.congr (F.cut_tensRight _).symm (F'.cut_tensRight _).symm

end OAI.NumberTheory.BSD.MObj
