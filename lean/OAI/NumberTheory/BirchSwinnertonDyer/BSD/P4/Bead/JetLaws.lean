module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Result.HeaderRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet.GJetT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.BetaCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Common.Hodge Log

variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes)

@[reassoc] lemma jetF_incF (x : V.fil p) :
    (B.jetF V p).col x ≫ (B.incF V).finite p = (B.jetD V p).col x := by
  exact Result.jetF_incF B V p x

@[reassoc] lemma jetD_projJ (x : V.dR p) :
    (B.jetD V p).col x ≫ (B.projJ V).finite p = (B.jetJ V p).col (V.tan p x) := by
  exact Result.jetD_projJ B V p x

@[reassoc] lemma jetD_shortD (x : V.dR p) :
    (B.jetD V p 2).col x ≫ (B.shortD V).finite p =
    B.shortS.finite p ≫ (B.jetD V p).col x := by
  exact Result.jetD_shortD B V p x

@[reassoc] lemma jet_shortS (x : GJet p 2) :
    (B.jet p 2 x).coeHom ≫ B.shortS.finite p =
    B.shortS.finite p ≫
      (B.jet p 1 (GJet.trunc (by decide : 1 ≤ 2) x)).coeHom := by
  exact Result.jet_shortS B p x

@[reassoc] lemma beta_shortL (i : V.obj.ι) :
    B.beta V p i 2 ≫ (B.shortL V).finite p =
    B.shortS.finite p ≫ B.beta V p i := by
  exact Result.beta_shortL B V p i

@[reassoc] lemma beta_jet (i : V.obj.ι) (τ : ℕ)
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    B.beta V p i τ ≫ (B.asc V τ).finite p ≫ (B.jetD V p τ).row l =
      (B.jet p τ (V.betaCoeff p τ l i)).coeHom := by
  exact Result.beta_jet B V p i τ l

lemma jetD_dmap (W : Primary) (p : Nat.Primes)
    (f : Coeff.GeoMap V.obj W.obj) (x : V.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → W.dR p) (h : f.DRFormula x a y) (τ : ℕ := 1) :
    (B.jetD V p τ).col x ≫ (B.dmap V W f τ).finite p =
      ∑ i, (B.jet p τ (GJet.embed p τ (a i))).coeHom ≫ (B.jetD W p τ).col (y i) := by
  exact Result.jetD_dmap B V W p f x a y h τ

@[reassoc] lemma jetD_dmap_eq {V W : Primary} (f : V ⟶ W)
    (x : V.dR p) (τ : ℕ := 1) :
    (B.jetD V p τ).col x ≫ (B.dmap V W f.hom.geo τ).finite p =
    (B.jetD W p τ).col (Primary.dRMap p f x) := by
  refine (B.jetD_dmap V W p _ x _ _ (Coeff.GeoMap.DRFormula_geo f.hom x) τ).trans ?_
  simp only [map_one, Fintype.sum_unique]
  exact Category.id_comp _

open Filter Topology in
lemma jet_small (τ : ℕ) :
    ∀ᶠ z in 𝓝 (0 : GJet p τ), (B.jet p τ z).coeHom.over (C.R.fi p) := by
  exact Result.jet_small B p τ

lemma exists_layer :
    ∃ e : (B.S).finite p ≅ B.H.finite p,
      (B.jet p 2 (GJet.t p 2)).coeHom =
      B.shortS.finite p ≫ e.hom ≫ B.incH.finite p := by
  exact Result.exists_layer B p

/-- Identify the final layer of a doubled bead via multiplication by t. -/
def layerT : (B.S).finite p ≅ B.H.finite p :=
  (B.exists_layer p).choose

@[reassoc] lemma jet_t :
    (B.jet p 2 (GJet.t p 2)).coeHom =
    B.shortS.finite p ≫ (B.layerT p).hom ≫ B.incH.finite p :=
  (B.exists_layer p).choose_spec

namespace Spec

variable (s : Spec) (C : Context) (V : Primary) (p : Nat.Primes)

lemma shows_jetD (τ : ℕ := 1) :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetD V p τ) := by
  exact Result.shows_jetD s C V p τ

lemma shows_jetF :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetF V p) := by
  exact Result.shows_jetF s C V p

lemma shows_jetJ :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetJ V p) := by
  exact Result.shows_jetJ s C V p

lemma shows_jetN (τ : ℕ := 1) :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetN V p τ) := by
  exact Result.shows_jetN s C V p τ

lemma shows_jet (τ : ℕ) (z : GJet p τ) :
    (C.R.plotF p).Shows (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => ((s.on C x).jet p τ z).coeHom) := by
  exact Result.shows_jet s C p τ z

lemma shows_beta (i : V.obj.ι) (τ : ℕ := 1) :
    (C.R.plotF p).Shows (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).beta V p i τ) := by
  exact Result.shows_beta s C V p i τ

end Spec

lemma jetD_over (τ : ℕ := 1) :
    (B.jetD V p τ).Over ((C.R.paletteFPlus p).live B.support) :=
  (B.toSpec.shows_jetD C V p τ).over B.x

lemma jetF_over :
    (B.jetF V p).Over ((C.R.paletteFPlus p).live B.support) :=
  (B.toSpec.shows_jetF C V p).over B.x

lemma jetJ_over :
    (B.jetJ V p).Over ((C.R.paletteFPlus p).live B.support) :=
  (B.toSpec.shows_jetJ C V p).over B.x

lemma jetN_over (τ : ℕ := 1) :
    (B.jetN V p τ).Over ((C.R.paletteFPlus p).live B.support) :=
  (B.toSpec.shows_jetN C V p τ).over B.x

lemma jet_over (τ : ℕ) (z : GJet p τ) :
    (B.jet p τ z).coeHom.over ((C.R.paletteFPlus p).live B.support) :=
  (B.toSpec.shows_jet C p τ z).over B.x

lemma beta_over (i : V.obj.ι) (τ : ℕ := 1) :
    (B.beta V p i τ).over ((C.R.paletteFPlus p).live B.support) :=
  (B.toSpec.shows_beta C V p i τ).over B.x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
