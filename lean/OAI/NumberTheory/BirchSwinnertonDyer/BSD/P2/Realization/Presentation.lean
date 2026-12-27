module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Matrix presentations of integral rectangles

The binary property gives the path calculus directly. In particular
inclusions and projections give integral tame arrows commuting with
coefficient change, hence so does evaluation along paths. The ring
therefore contains all loops; we form box matrix presentations.
-/

namespace BSD.P2.Realization
open Box Log P3 P3.Vol

variable (R : Realization)

lemma rectSplit : R.RectSplit := by
  exact R.prove_rectSplit

instance : Binary R.VDiagram := R.rectSplit.binaryV

instance (M : ModuleCat ℤ) : Binary (R.labelDiagram M) := R.rectSplit.binaryLabel M

variable {D E F : R.Rect} {i : ℝ}

lemma disc_inc (h : D ≤ E) :
    Lat.HasDisc _ _ (inc R.VDiagram h).arch (inc (R.labelDiagram EW.Z) h) := by
  rw [inc, inc, ← R.VDiagram_disc]
  exact Lat.Hom.hasDisc _

lemma disc_proj (h : Split i D E F) :
    Lat.HasDisc _ _ (h.proj R.VDiagram).arch (h.proj (R.labelDiagram EW.Z)) :=
  R.rectSplit.proj_disc h

lemma proj_cost (h : Split i D E F) (t : ℝ) :
    ocost (h.proj R.VDiagram).arch t ≤
      ENNReal.ofReal (E.volume * Real.log (1 + Real.exp (-t))) :=
  R.rectSplit.proj_cost h t

variable {u : Route ℝ Pole}

lemma disc_eval (h : u.Valid D E) :
    Lat.HasDisc _ _ (h.eval R.VDiagram).arch (h.eval (R.labelDiagram EW.Z)) := by
  induction u using route_induction generalizing D with
  | empty => rw [Valid.eval_base, Valid.eval_base]; exact R.disc_inc _
  | cons i s u ih =>
      rw [Valid.eval_cons, Valid.eval_cons]
      exact (R.disc_inc _).comp ((R.disc_proj _).comp (ih (valid_cons.mp h).2))

lemma integral_eval (h : u.Valid D E) : (h.eval R.VDiagram).Integral := ⟨_, R.disc_eval h⟩

lemma tame_eval (h : u.Valid D E) : (h.eval R.VDiagram).IsTame := by
  induction u using route_induction generalizing D with
  | empty => rw [Valid.eval_base]; exact R.VDiagram_tame _
  | cons i s u ih =>
      rw [Valid.eval_cons]
      exact (R.VDiagram_tame _).comp ((R.rectSplit.proj_tame _).comp (ih (valid_cons.mp h).2))

@[instance_reducible]
def rep : Rep R.VDiagram R.A where
  emb := R.W.actA
  inj := R.W.actA_injective
  mem h := ⟨R.W.mkA _ (R.tame_eval h) (R.integral_eval h), rfl⟩

abbrev loop (h : IsLoop R.ref u) : R.A := R.rep.loop h

lemma actA_loop (h : IsLoop R.ref u) :
    (R.W.actA (R.loop h)).coeHom = h.eval R.VDiagram :=
  R.rep.emb_loop h

lemma actDisc_loop (h : IsLoop R.ref u) :
    (R.W.actDisc (R.loop h)).coeHom = h.eval (R.labelDiagram EW.Z) := by
  apply Lat.Hom.disc_eq (R.W.integral_actA _)
  rw [R.actA_loop]
  exact R.disc_eval h

/-- Integral rectangles, presented as matrix idempotents over `R.A`. -/
abbrev rectW : R.Rect ⥤ Raw R.A := R.rep.rect

lemma single_mono (i : ℝ) : Monotone (single (r := R.ref) i) :=
  fun _ _ h => update_le_update_iff.mpr h

@[instance_reducible]
def unary (i : ℝ) : Pole ⥤ Raw R.A where
  obj p := R.rectW.obj (single i p)
  map f := inc R.rectW (R.single_mono i f.le)
  map_id _ := inc_id _ _
  map_comp f g := (inc_trans _ (R.single_mono i f.le) (R.single_mono i g.le)).symm

lemma unary_axis (i : ℝ) : R.unary i = axis R.rectW base i := rfl

lemma binary_unary (i : ℝ) : P2.Rect.Binary (0 : ℝ) (R.unary i) := by
  rw [R.unary_axis]; exact binary_axis ..

lemma rectW_isZero (h : (D i).width ≤ 0) : IsZero (R.rectW.obj D) := Binary.vanishes _ i h

lemma unary_obj (i : ℝ) (p : Pole) : (R.unary i).obj p = R.rectW.obj (single i p) := rfl

variable {M N : ModuleCat ℤ}

def labelNat (f : M ⟶ N) : R.labelDiagram M ⟶ R.labelDiagram N where
  app D := (R.label D).map f
  naturality _ _ g := (R.label_exchange f g).symm

@[reassoc]
lemma label_eval_natural (h : u.Valid D E) (f : M ⟶ N) :
    (R.label D).map f ≫ h.eval (R.labelDiagram N) =
      h.eval (R.labelDiagram M) ≫ (R.label E).map f :=
  (h.natural (R.labelNat f)).symm

def labelEval (h : u.Valid D E) : R.label D ⟶ R.label E where
  app M := h.eval (R.labelDiagram M)
  naturality _ _ f := R.label_eval_natural _ f

lemma actCoeff_loop (h : IsLoop R.ref u) :
    (R.actCoeff (R.loop h)).coeHom = R.labelEval h :=
  EW.nt_ext _ _ _ _ (by
    rw [R.actCoeff_app,R.act_Z]; exact R.actDisc_loop h)

lemma act_loop (M : ModuleCat ℤ) (h : IsLoop R.ref u) :
    (R.act M (R.loop h)).coeHom = h.eval (R.labelDiagram M) :=
  NatTrans.congr_app (R.actCoeff_loop h) M

lemma reduce_loop (m : ℕ) (h : IsLoop R.ref u) :
    (R.reduce m (R.loop h)).coeHom = h.eval (R.labelDiagram (CoeffMod.cyc m)) :=
  R.act_loop _ h

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
