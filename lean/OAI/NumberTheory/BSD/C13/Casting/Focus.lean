module
public import OAI.NumberTheory.BSD.C13.Casting.Radial
public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Eval
public import OAI.NumberTheory.BSD.C13.Change.Side
public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C06.LexCut.XP.Box
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Tensor assembly for reading a negative in stages
-/

-- See BSD.AG.Marks.Hom.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open AC ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor]
  {T V H X Y K : A.Bundle}
  (p : T ≅ᵦ V ⊗ᵦ H) (v : V ≅ᵦ X) (h : H ≅ᵦ Y ⊗ᵦ K)

/-- Focus via decodings of vertical and horizontal factors,
peeling off a horizontal spectator. -/
def focus : T ≅ᵦ (X ⊗ᵦ Y) ⊗ᵦ K :=
  p.trans ((v.tens h).trans (X.assoc Y K).symm)

theorem carries_focus {d : ℕ} {B : Box}
    {slot : Box → X.DCut} {vp : Fin d → Dyad → ℝ → X.DCut}
    {hp : Fin d → Dyad → ℝ → Y.DCut}
    {slot' : Box → V.DCut} {vp' : Fin d → Dyad → ℝ → V.DCut}
    {hp' : Fin d → Dyad → ℝ → H.DCut}
    {P : Pattern d T.DCut}
    (hc : (Pattern.pair slot' vp' hp').Carries P B p.fiber.hom.dmap)
    (hs : ∀ b ≤ B, v.fiber.hom.dmap (slot b) = slot' b)
    (hv : ∀ i g r, v.fiber.hom.dmap (vp i g r) = vp' i g r)
    (hh : ∀ i g r, project h.fiber (hp i g r) = hp' i g r) :
    (Pattern.pair slot vp hp).Carries P B (project (focus p v h).fiber) :=
  (Pattern.carries_project_pair v.fiber h.fiber hs hv hh).trans hc

variable {p v h} {T' V' H' X' Y' : A.Bundle}
  {p' : T' ≅ᵦ V' ⊗ᵦ H'} {v' : V' ≅ᵦ X'} {h' : H' ≅ᵦ Y' ⊗ᵦ K}

theorem focus_nat
    {t : T.fiber ⟶ₒ T'.fiber} {s : V.fiber ⟶ₒ V'.fiber} {r : H.fiber ⟶ₒ H'.fiber}
    {x : X.fiber ⟶ₒ X'.fiber} {y : Y.fiber ⟶ₒ Y'.fiber}
    (hp : Sq p.fiber.hom p'.fiber.hom t (s ⊗ₕ r))
    (hv : Sq v.fiber.hom v'.fiber.hom s x)
    (hh : Sq h.fiber.hom h'.fiber.hom r (y ⊗ₕ K.fiber.id)) :
    Sq (focus p v h).fiber.hom (focus p' v' h').fiber.hom t
      ((x ⊗ₕ y) ⊗ₕ K.fiber.id) :=
  hp.vert ((hv.tens hh).vert (assoc_sq x y K.fiber.id).vinv)

theorem focus_end
    {t : T.fiber ⟶ₒ T.fiber} {s : V.fiber ⟶ₒ V.fiber} {x : X.fiber ⟶ₒ X.fiber}
    (hp : Sq p.fiber.hom p.fiber.hom t (s ⊗ₕ H.fiber.id))
    (hv : Sq v.fiber.hom v.fiber.hom s x) :
    Sq (focus p v h).fiber.hom (focus p v h).fiber.hom t
      ((x ⊗ₕ Y.fiber.id) ⊗ₕ K.fiber.id) := by
  refine focus_nat hp hv ?_
  rw [id_tens_id]
  exact .hid _

/-- Also package together the two targets. -/
def focusVia (p : T ≅ᵦ V ⊗ᵦ H) (v : V ≅ᵦ X) (h : H ≅ᵦ Y ⊗ᵦ K)
    {Z : A.Bundle} (m : Z ≅ᵦ X ⊗ᵦ Y) :
    T ≅ᵦ Z ⊗ᵦ K :=
  (focus p v h).trans (m.symm.tens (.refl _))

variable {Z Z' : A.Bundle}
  {m : Z ≅ᵦ X ⊗ᵦ Y} {m' : Z' ≅ᵦ X' ⊗ᵦ Y'}

theorem focusVia_nat
    {t : T.fiber ⟶ₒ T'.fiber} {s : V.fiber ⟶ₒ V'.fiber} {r : H.fiber ⟶ₒ H'.fiber}
    {x : X.fiber ⟶ₒ X'.fiber} {y : Y.fiber ⟶ₒ Y'.fiber}
    {z : Z.fiber ⟶ₒ Z'.fiber}
    (hp : Sq p.fiber.hom p'.fiber.hom t (s ⊗ₕ r))
    (hv : Sq v.fiber.hom v'.fiber.hom s x)
    (hh : Sq h.fiber.hom h'.fiber.hom r (y ⊗ₕ K.fiber.id))
    (hm : Sq m.fiber.hom m'.fiber.hom z (x ⊗ₕ y)) :
    Sq (focusVia p v h m).fiber.hom (focusVia p' v' h' m').fiber.hom t
      (z ⊗ₕ K.fiber.id) :=
  (focus_nat hp hv hh).vert (hm.vinv.tens (.hid _))

/-- Transition from one decoding to a further pair of isomorphisms on both
sides (with formulas expressing how both sides decode in two steps, and
how an intermediate apposition splits). -/
theorem focus_eq_via {v' : V ≅ᵦ X'} {h' : H ≅ᵦ Y' ⊗ᵦ K}
    {s : Z ⟶ᵦ X' ⊗ᵦ Y'}
    (x : X ⟶ᵦ X') (y : Y ⟶ᵦ Y')
    (hv : v'.hom = x ∘ᵦ v.hom)
    (hh : h'.hom = y ⊗ₕᵦ K.id ∘ᵦ h.hom)
    (hs : s = x ⊗ₕᵦ y ∘ᵦ m.hom) :
    (focus p v' h').hom = s ⊗ₕᵦ K.id ∘ᵦ (focusVia p v h m).hom := by
  rw [hs]
  refine Bundle.Hom.ext_fiber ?_
  change _ = ((x.fiber ⊗ₕ y.fiber ∘ₒ m.fiber.hom) ⊗ₕ K.fiber.id)
    ∘ₒ (m.fiber.symm.hom ⊗ₕ K.fiber.id) ∘ₒ (focus p v h).fiber.hom
  rw [← Hom.assoc, Hom.tens_comp_tens, Hom.assoc, Iso.hom_symm_comp, Hom.comp_id,
    Hom.comp_id]
  have hp : Sq p.fiber.hom p.fiber.hom T.fiber.id (V.fiber.id ⊗ₕ H.fiber.id) := by
    rw [id_tens_id]
    exact .hid _
  have hv' : Sq v.fiber.hom v'.fiber.hom V.fiber.id x.fiber :=
    ⟨congrArg Bundle.Hom.fiber hv⟩
  have hh' : Sq h.fiber.hom h'.fiber.hom H.fiber.id (y.fiber ⊗ₕ K.fiber.id) :=
    ⟨congrArg Bundle.Hom.fiber hh⟩
  exact (focus_nat hp hv' hh').w

end OAI.NumberTheory.BSD.C13.Casting

namespace OAI.NumberTheory.BSD.C13.Casting.Pattern
open AG OrderDual AC ShaFiniteness Stage Obj
open RankCircuits.EC (Geo)

variable {E : Geo} {s t u : Scope} {A : AC} [A.Tensor]
  {V : BLex (widthChart E s) A}
  {H : BLex (widthChart E t) A}
  {T : BLex (widthChart E u) A}
  {d : ℕ} (x : BLex.IsBox₂ V H T)
  (slot : Box → V.gen.Cut)
  (vp : Fin d → Dyad → ℝ → V.gen.Cut)
  (hp : Fin d → Dyad → ℝ → H.gen.Cut)

/-- Pattern at the Lex cut level, using cylinders. -/
def press : Pattern d T.gen.Cutᵒᵈ where
  slot b := toDual (x.gen.cyl (slot b))
  v i g r := toDual (x.gen.cyl (vp i g r))
  h i g r := toDual (x.gen.cyl' (hp i g r))

variable [stage.GradeAPI] [LexCutXP] [LexMod.XPStageAPI]
  (parts : FParts₂ s t u)
  {a c w : Width}
  (ha : GoodWidthIn s a) (hc : GoodWidthIn t c) (hw : w = a + c)

private theorem carries_press (B : Box) :
    (pair
      (fun b => toDual ((slot b).eval a))
      (fun i g r => toDual ((vp i g r).eval a))
      (fun i g r => toDual ((hp i g r).eval c))).Carries
      ((press x slot vp hp).eval w) B
      (x.splitTo parts a c w ha hc hw).fiber.hom.dmap := by
  let e := x.gen.splitTo parts a c w ha hc hw
  have l (X : V.gen.Cut) :
      e.hom.dmap (toDual (X.eval a) ⊗ᵈ ⊤) = toDual ((x.gen.cyl X).eval w) := by
    have m : e.hom.dcomap (toDual ((x.gen.cyl X).eval w)) =
        DCut.cross (toDual (X.eval a)) ⊥ :=
      congrArg toDual (x.gen.cyl_splitTo parts ha hc hw X)
    rw [← DCut.cross_bot, ← m, Iso.dmap_dcomap]
  have r (Y : H.gen.Cut) :
      e.hom.dmap (⊤ ⊗ᵈ toDual (Y.eval c)) = toDual ((x.gen.cyl' Y).eval w) := by
    have m : e.hom.dcomap (toDual ((x.gen.cyl' Y).eval w)) =
        DCut.cross ⊥ (toDual (Y.eval c)) :=
      congrArg toDual (x.gen.cyl'_splitTo parts ha hc hw Y)
    rw [← DCut.bot_cross, ← m, Iso.dmap_dcomap]
  exact ⟨fun b _ => l (slot b), fun i g t => l (vp i g t), fun i g t => r (hp i g t)⟩

theorem press_focus {B : Box} {X Y K : A.Bundle}
    {s' : Box → X.DCut}
    {v' : Fin d → Dyad → ℝ → X.DCut}
    {h' : Fin d → Dyad → ℝ → Y.DCut}
    (v : V.eval a ≅ᵦ X) (h : H.eval c ≅ᵦ Y ⊗ᵦ K)
    (hs : ∀ b ≤ B, v.fiber.hom.dmap (s' b) = toDual ((slot b).eval a))
    (hv : ∀ i g r, v.fiber.hom.dmap (v' i g r) = toDual ((vp i g r).eval a))
    (hh : ∀ i g r, project h.fiber (h' i g r) = toDual ((hp i g r).eval c)) :
    (pair s' v' h').Carries ((press x slot vp hp).eval w) B
      (project (focus (x.splitTo parts a c w ha hc hw) v h).fiber) :=
  carries_focus (x.splitTo parts a c w ha hc hw) v h
    (carries_press x slot vp hp parts ha hc hw B) hs hv hh

end OAI.NumberTheory.BSD.C13.Casting.Pattern

/-! ## Pure horizontal reading -/

namespace OAI.NumberTheory.BSD.C13.Casting
open AG AC BSD.Mixed

variable [PureAPI] {X : Case} {d : ℕ} {S : ArithSys}
  (F : Bank X S) (L : Layout X d)

def peel (c : Fin d → ℚ) :
    (F.side L).eval (L.hWidth c 0) ≅ᵦ
      Horiz.obj S.coord X.E L.zScope (diagW (c ∘ L.zEquiv)) ⊗ᵦ
        (F.aux L.refs).eval 0 :=
  F.pureIso (L.sideShape_pureW c)

theorem peel_eq (s : Sheet F L) (c : Fin d → ℚ) :
    (s.reads c).hom =
      (Horiz.diag S.coord X.E L.z L.zScope c (diagW (c ∘ L.zEquiv))) ⊗ₕᵦ
        ((F.aux L.refs).eval 0).id ∘ᵦ (peel F L c).hom :=
  s.reads_hom c

theorem peel_nat [MarkAPI] [EncodeAPI]
    {c c' : Fin d → ℚ} {t : MarkVal}
    (ht : t ∈ marks X.E (diagW (c' ∘ L.zEquiv) - diagW (c ∘ L.zEquiv))) :
    (peel F L c').hom ∘ᵦ (F.side L).act (L.hWidth c 0) (L.hWidth c' 0) t =
      (Horiz.plain S.coord X.E L.zScope).act
          (diagW (c ∘ L.zEquiv)) (diagW (c' ∘ L.zEquiv)) t ⊗ₕᵦ
        ((F.aux L.refs).eval 0).id ∘ᵦ (peel F L c).hom := by
  have one : 1 ∈ marks X.E (0 - 0) := by
    rw [sub_self]
    exact one_mem_sections ..
  have h := F.pureLaw.act (L.sideShape_pureW c) (L.sideShape_pureW c') ht one
  rw [mul_one, F.act_mk] at h
  have e : (F.aux L.refs).act 0 0 1 = ((F.aux L.refs).eval 0).id :=
    Bundle.Hom.ext ((F.aux L.refs).over.act_one 0)
  rw [e] at h
  exact h

end OAI.NumberTheory.BSD.C13.Casting
