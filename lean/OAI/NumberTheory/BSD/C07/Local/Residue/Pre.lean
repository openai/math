module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Pred
public import OAI.NumberTheory.BSD.Cat.Cyl.API
import OAI.NumberTheory.BSD.C07.Local.Residue.Doctrine
import OAI.NumberTheory.BSD.C07.Local.Residue.Rectangle
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Cylinder reconstruction of tensor in residue
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place.Germ

open ShaFiniteness Stage Obj Function Filter BarePlace
open scoped Topology

variable {A : AC} [A.Tensor] {v : A.BarePlace}

variable {ω : v.Eval} {X Y : A.C.Obj}

namespace Test

private theorem push_sq (U : Test ω X) (V : Test ω Y)
    (g : X ⟶ₒ Y) (h : U.target ⟶ₒ V.target)
    (hs : h ∘ₒ U.f = V.f ∘ₒ g) :
    push g U ≤ V := by
  apply mk_le
  intro n
  rw [cut_push, Hom.gc, cut, cut, ← Hom.ker_comp, ← AddFun.map_comp, ← hs,
    AddFun.map_comp, Hom.ker_comp, ← Hom.comap_bot]
  exact Hom.comap_mono _ bot_le

private theorem push_iso (U : Test ω X) (V : Test ω Y)
    (g : X ≅ₒ Y) (h : U.target ≅ₒ V.target)
    (hs : h.hom ∘ₒ U.f = V.f ∘ₒ g.hom) (n : ℕ) :
    (push g.hom U).cut n = V.cut n := by
  have hk : ((R v n).map h.hom).ker = ⊥ :=
    Hom.ker_eq_bot.mpr ((R v n).mapIso h).bijective.1
  have e : ((R v n).map g.hom).comap (V.cut n) = U.cut n := by
    rw [cut, ← Hom.ker_comp, ← AddFun.map_comp, ← hs, AddFun.map_comp, Hom.ker_comp,
      hk, Hom.comap_bot, cut]
  rw [cut_push, ← e]
  exact Hom.map_comap_of_surjective ((R v n).mapIso g).bijective.2 _

private theorem right_inf (U V : Test ω X) (Y : A.C.Obj) (n : ℕ) :
    ((U ⊓ V).right Y).cut n = (U.right Y ⊓ V.right Y).cut n := by
  rw [cut_inf]
  exact meet_kernel ((R v n).comp Y.tensRight) U.f V.f

private theorem pull_right {X' : A.C.Obj} (f : X ⟶ₒ X') (U : Test ω X')
    (Y : A.C.Obj) (n : ℕ) :
    ((pull f U).right Y).cut n = (pull (f ⊗ₕ Y.id) (U.right Y)).cut n := by
  change ((R v n).map ((U.f ∘ₒ f) ⊗ₕ Y.id)).ker =
    ((R v n).map (U.f ⊗ₕ Y.id ∘ₒ f ⊗ₕ Y.id)).ker
  rw [Hom.tens_comp_tens, Hom.id_comp]

private theorem natural {Y' : A.C.Obj} (g : Y ⟶ₒ Y') (U : Test ω X) :
    push (X.id ⊗ₕ g) (U.right Y) ≤ U.right Y' := by
  apply push_sq _ _ _ (U.target.id ⊗ₕ g)
  change U.target.id ⊗ₕ g ∘ₒ U.f ⊗ₕ Y.id = U.f ⊗ₕ Y'.id ∘ₒ X.id ⊗ₕ g
  rw [Hom.tens_comp_tens, Hom.tens_comp_tens]
  rfl

private theorem associator (U : Test ω X) (Y Z : A.C.Obj) (n : ℕ) :
    (push (X.assoc Y Z).hom ((U.right Y).right Z)).cut n =
      (U.right (Y ⊗ₒ Z)).cut n := by
  refine push_iso _ _ _ (U.target.assoc Y Z) ?_ _
  have e := assoc_nat U.f Y.id Z.id
  rw [id_tens_id] at e
  exact e

private theorem unitor (U : Test ω X) (n : ℕ) :
    (push X.unitRight.hom (U.right A.C.unit)).cut n = U.cut n :=
  push_iso _ _ _ U.target.unitRight (unitRight_nat U.f) _

variable [EvalGap] [v.IsMonoidal]

private theorem wt_same {U V : Test ω X} (h : ∀ n, U.cut n = V.cut n) :
    U.wt = V.wt :=
  U.has_wt.eq V.has_wt fun n => congrArg ω.slice.len (h n)

private theorem right_mono (Y : A.C.Obj) : Monotone (right (ω := ω) (X := X) Y) := by
  intro U V h
  rw [le_iff_wt, ← wt_same (right_inf U V Y), wt_right, wt_right, le_iff_wt.mp h]

private theorem rectangle (U : Test ω X) (V : Test ω Y) :
    (U.right Y ⊓ push (Y.braid X).hom (V.right X)).wt = U.wt * V.wt := by
  rw [← wt_rectangle]
  apply wt_same
  intro n
  rw [cut_inf, cut_inf]
  congr 1
  exact push_iso _ _ _ (V.target.braid X) (braid_nat V.f X.id) n

private theorem right_bot (Y : A.C.Obj) :
    (⊥ : Test ω X).right Y ≤ ⊥ :=
  strict bot_le (by rw [wt_bot, wt_right, wt_bot, zero_mul])

private theorem right_top (Y : A.C.Obj) :
    ⊤ ≤ (⊤ : Test ω X).right Y :=
  strict le_top (by rw [wt_right, wt_top, wt_top, dens_tens])

private theorem wt_unit :
    (⊤ : Test ω A.C.unit).wt = 1 := by
  rw [wt_top]
  exact (dens_bundle ω A.unit).trans (by simp)

private def cylinder (ω : v.Eval) : (doctrine ω).Cyl where
  right Y {_} U := right Y U
  mono Y {_} := right_mono Y
  bot Y _ := right_bot Y
  top Y _ := right_top Y
  inf Y {_} U V := same (right_inf U V Y)
  pre Y {_ _} f U := same (pull_right f U Y)
  natural {_ _} g {_} U := natural g U
  assoc Y Z {_} U := same (associator U Y Z)
  right_unit U := same (unitor U)
  vol_unit := wt_unit
  rectangle U V := rectangle U V

end Test

/-- Pre-residue tensor category (not necessarily complete). -/
public theorem exists_pre [EvalGap] [v.IsMonoidal] [Cylinders] (ω : v.Eval) :
    ∃ (D : Stage) (_ : D.Tensor) (F : AddFun A.C D) (_ : F.Monoidal),
      D.Bounded ∧ D.Strict ∧ D.TensorFlat ∧ D.TensorVol ∧
      F.RExact ∧ ∀ X, (F.obj X).vol = dens ω X := by
  obtain ⟨D,hb,hs,⟨M⟩⟩ := exists_model ω
  obtain ⟨t,m,hf,hv,_⟩ := (Test.cylinder ω).reconstruct M
  exact ⟨D,t,M.toModel.toStage,inferInstance,hb,hs,hf,hv,model_rexact M,model_dens M⟩

end OAI.NumberTheory.BSD.AC.Place.Germ
