module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.FrameCoords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict

/-!
# Betti comparison is invertible in G

Thus epic and monic also in L.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth

namespace Tide.Port
variable {T : Tide V C} (P : T.Port v) (q : ℝ)

lemma strict : (P.beta q).StrictIso := ⟨P.fits q, P.regular q⟩

instance iso_beta : IsIso (P.beta q) := (P.strict q).isIso

lemma fits_inv_beta : Band.Hom.Fits (inv <| P.beta q) 1 := (P.strict q).inv_fits

lemma app_inv_beta (k l : ℝ) :
    Band.Hom.app (inv <| P.beta q)
      ((P.fits_inv_beta q).refl k) ((P.fits_inv_beta q).refl l) =
    inv (P.betaBand q k l) := by
  symm
  apply IsIso.inv_eq_of_hom_inv_id
  exact Band.Hom.app_inv_cancel ..

end Tide.Port

namespace XTide

section
variable [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C]
variable (X : XTide v C) (q : ℝ)

abbrev betaLA : ((X.X q).band v).LA ⟶ X.port.B.LA :=
  (X.port.beta q).laurent ((X.frame q).band v).coords X.basis.coords

abbrev invBetaLA : X.port.B.LA ⟶ ((X.X q).band v).LA :=
  Band.Hom.laurent (inv (X.port.beta q)) X.basis.coords ((X.frame q).band v).coords

@[reassoc (attr := simp)]
lemma betaLA_inv : X.betaLA q ≫ X.invBetaLA q = 𝟙 _ := by
  simp [betaLA, invBetaLA]

@[reassoc (attr := simp)]
lemma inv_betaLA : X.invBetaLA q ≫ X.betaLA q = 𝟙 _ := by
  simp [betaLA, invBetaLA]

lemma betaLA_drop : (X.betaLA q).Drop 0 := (X.port.fits q).laurent_drop ..

lemma invBetaLA_drop : (X.invBetaLA q).Drop 0 := (X.port.fits_inv_beta q).laurent_drop ..

end

variable {T : TameSys C} [T.Law] {h : V → ℝ}
  {I : Type} {u : I → ℝ} {X : I → XTide v C} {q : I → ℝ}

section
variable [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C]

lemma Tame.betaLA (t : Tame T h u X) (mq : Poly u q) :
    DSeq.Tame T u (fun i => (X i).betaLA (q i)) :=
  (t.beta mq).laurent ((t.frame mq).band (.const _ (h v))).coords t.basis.coords
    (.one ..) (fun i => (X i).port.fits (q i))

lemma Tame.invBetaLA_entry (t : Tame T h u X) (mq : Poly u q)
    {x y : I → ℤ} (mx : Moderate u fun i => x i) (my : Moderate u fun i => y i)
    (len : Poly u fun i => max (↑(y i + 1) - (x i : ℝ)) 0 / Real.exp (q i)) :
    T.GoodMap u (fun i => (X i).invBetaLA (q i) (y i) (x i)) := by
  have mz := my.int_add (.const u (1:ℤ))
  refine ((t.basis.coords.proj mx mz).get (fun _ => ()) x (.const _ (0:ℤ)) mx |>.comp
    ((t.here.inv mq mx mz len).comp
      ((((t.frame mq).band (.const _ (h v))).coords.incl mx mz).get y (fun _ => ()) my
        (.const _ (0:ℤ))))).congr fun i => ?_
  rw [← Tide.Port.app_inv_beta, ← Band.Hom.laurent_apply _ _ _ _ _ le_rfl (lt_add_one _)]

end

variable [RankCat C]

lemma Tame.betaLA_rwt (t : Tame T h u X) (mq : Poly u q) :
    RWt T .L u (fun _ => Label.basic) (fun i => ((X i).betaLA (q i)).mat) :=
  (t.betaLA mq).rwt_drop (.const _ 0) (fun i => (X i).betaLA_drop (q i))

lemma Tame.invBetaLA_rwt (t : Tame T h u X) (mq : Poly u q)
    (mn : Poly u fun i => Real.exp (-(q i))) :
    RWt T .G u (fun _ => Label.basic) (fun i => ((X i).invBetaLA (q i)).mat) where
  source := (t.betaLA mq).target
  target := (t.betaLA mq).source
  charge := by
    refine Charged.of_literal (.const _ 0) ?_
    intro e he
    simpa [Label.phi] using (X e.i).invBetaLA_drop _ he
  entries := by
    let J := MEntry (fun i => (X i).port.B.LA) (fun i => ((X i).X (q i)).band v |>.LA)
    let w : J → ℝ := Entry.rparam u .G
    have p : Poly w (Entry.param u) := Entry.poly_rparam_param ..
    have pu := p.trans (Entry.poly u)
    apply ((t.reindex Entry.i).mono pu).invBetaLA_entry (pu.trans (mq.comp _))
      ((Entry.moderate_x u).mono p) ((Entry.moderate_y u).mono p)
    have len : Poly w fun e => max (↑((e.y : ℤ)+1) - ((e.x : ℤ):ℝ)) 0 := by
      refine ((Poly.refl w).add (.const _ 1)).of_le' fun e => ?_
      change |max (↑(e.dy+1) - (e.dx : ℝ)) 0| ≤ _
      rw [abs_of_nonneg (le_max_right ..)]
      apply max_le
      · push_cast
        simp only [w, Regime.param]
        linarith only [Entry.param_nonneg u e, le_max_left (-(e.dx:ℝ)) 0, le_max_left (e.dy:ℝ) 0]
      · exact add_nonneg (Entry.rparam_nonneg ..) (by norm_num)
    simp only [div_eq_mul_inv, ←Real.exp_neg]
    exact len.mul (pu.trans (mn.comp _))

variable {Z : XTide v C} {r : Regime}

abbrev Single (T : TameSys C) (h : V → ℝ) (X : XTide v C) : Prop :=
  Tame T h 0 (fun _ : Unit => X)

lemma Single.betaR (t : Single T h Z) (q : ℝ) :
    IsRMap T r (Z.betaLA q).mat :=
  ((t.betaLA_rwt (.const 0 q)).relax r.L_le).isRMap

lemma Single.invBetaR (t : Single T h Z) (q : ℝ) :
    IsRMap T .G (Z.invBetaLA q).mat :=
  (t.invBetaLA_rwt (.const 0 q) (.const ..)).isRMap

variable [T.RankComplete]

lemma Single.betaR_iso (t : Single T h Z) (q : ℝ) :
    IsIso (t.betaR (r := .G) q).toHom :=
  ⟨(t.invBetaR q).toHom,
   MatSystem.hom_ext (congrArg DSeq.Hom.mat (Z.betaLA_inv q)),
   MatSystem.hom_ext (congrArg DSeq.Hom.mat (Z.inv_betaLA q))⟩

lemma Single.betaR_mono (t : Single T h Z) (q : ℝ) :
    Mono (t.betaR (r := r) q).toHom := by
  apply (RCat.up T r.le_G).mono_of_mono_map
  change Mono (t.betaR (r := .G) q).toHom
  have := t.betaR_iso q
  infer_instance

lemma Single.betaR_epi (t : Single T h Z) (q : ℝ) :
    Epi (t.betaR (r := r) q).toHom := by
  apply (RCat.up T r.le_G).epi_of_epi_map
  change Epi (t.betaR (r := .G) q).toHom
  have := t.betaR_iso q
  infer_instance

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
