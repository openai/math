module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header.HeaderLaws

/-!
# Raw comparison laws

Pass through the nominal VP formulas by evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Result

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log Common.Hodge WX

variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes)

section
local notation "H" => B.header
local notation "point" => B.indexEval p

lemma jetF_incF (x : V.fil p) :
    (B.jetF V p).col x ≫ (B.incF V).finite p = (B.jetD V p).col x := by
  rw [B.jetF_eq, B.jetD_eq]
  exact congrArg (point).map ((H).fVP_incF V p x)

lemma jetD_projJ (x : V.dR p) :
    (B.jetD V p).col x ≫ (B.projJ V).finite p = (B.jetJ V p).col (V.tan p x) := by
  rw [B.jetD_eq, B.jetJ_eq]
  exact congrArg (point).map ((H).dVP_projJ V p x)

lemma jetD_shortD (x : V.dR p) :
    (B.jetD V p 2).col x ≫ (B.shortD V).finite p =
    B.shortS.finite p ≫ (B.jetD V p).col x := by
  rw [B.jetD_eq, B.jetD_eq]
  exact congrArg (point).map ((H).dVP_short V p x)

lemma jet_shortS (x : GJet p 2) :
    (B.jet p 2 x).coeHom ≫ B.shortS.finite p =
    B.shortS.finite p ≫
      (B.jet p 1 (GJet.trunc (by decide : 1 ≤ 2) x)).coeHom := by
  rw [B.jet_eq, B.jet_eq]
  exact congrArg (point).map ((H).jetVP_short p x)

lemma beta_shortL (i : V.obj.ι) :
    B.beta V p i 2 ≫ (B.shortL V).finite p =
    B.shortS.finite p ≫ B.beta V p i := by
  rw [B.beta_eq, B.beta_eq]
  exact congrArg (point).map ((H).betaVP_short V p i)

lemma beta_jet (i : V.obj.ι) (τ : ℕ)
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    B.beta V p i τ ≫ (B.asc V τ).finite p ≫ (B.jetD V p τ).row l =
      (B.jet p τ (V.betaCoeff p τ l i)).coeHom := by
  rw [B.beta_eq, B.jetD_eq, B.jet_eq]
  exact congrArg (point).map ((H).betaVP_jet V p τ i l)

lemma jetD_dmap (W : Primary) (p : Nat.Primes)
    (f : Coeff.GeoMap V.obj W.obj) (x : V.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → W.dR p) (h : f.DRFormula x a y) (τ : ℕ := 1) :
    (B.jetD V p τ).col x ≫ (B.dmap V W f τ).finite p =
      ∑ i, (B.jet p τ (GJet.embed p τ (a i))).coeHom ≫ (B.jetD W p τ).col (y i) := by
  rw [B.jetD_eq, B.jetD_eq, B.jet_eq]
  have t := congrArg (B.indexEval p).map ((H).dVP_geo V p W τ f x a y h)
  rw [Functor.map_sum] at t
  exact t

open Filter Topology in
lemma jet_small (τ : ℕ) :
    ∀ᶠ z in 𝓝 (0 : GJet p τ), (B.jet p τ z).coeHom.over (C.R.fi p) := by
  rw [B.jet_eq]
  exact ((H).chamber τ).small p |>.mono fun z h =>
    (H).record_integral p ((H).S τ) ((H).S τ) h B.x

lemma exists_layer :
    ∃ e : (B.S).finite p ≅ B.H.finite p,
      (B.jet p 2 (GJet.t p 2)).coeHom =
      B.shortS.finite p ≫ e.hom ≫ B.incH.finite p := by
  obtain ⟨i,he⟩ := (H).layer_iso p
  rw [B.jet_eq]
  exact ⟨(point).mapIso i, congrArg (point).map he⟩

end

variable (s : Spec) (C : Context) (V : Primary) (p : Nat.Primes)
local notation "H" => Header.main C s

private lemma showsCoordinates {E : Type*} [AddCommGroup E] [Module ℚ_[p] E]
    {U V : (hub C).vpG (.towerPlus _ p)} (c : Columns ℚ_[p] E U V)
    (hu : U.IsConcrete) (hv : V.IsConcrete) :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => c.push (VP.eval x)) :=
  ⟨fun v => (c.col v).shows hu hv, fun l => (c.row l).shows hv hu⟩

lemma shows_jetD (τ : ℕ := 1) :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetD V p τ) := by
  simp only [jetD_eq]
  exact showsCoordinates C p ((H).dVP V p τ) ((H).concrete _ _) ((H).concrete _ _)

lemma shows_jetF :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetF V p) := by
  simp only [jetF_eq]
  exact showsCoordinates C p ((H).fVP V p) ((H).concrete _ _) ((H).concrete_F V p)

lemma shows_jetJ :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetJ V p) := by
  simp only [jetJ_eq]
  exact showsCoordinates C p ((H).jVP V p) ((H).concrete _ _) ((H).concrete_J V p)

lemma shows_jetN (τ : ℕ := 1) :
    (C.R.plotF p).ShowsColumns (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).jetN V p τ) := by
  simp only [jetN_eq]
  exact showsCoordinates C p ((H).nVP V p τ) ((H).concrete _ _) ((H).concrete _ _)

lemma shows_jet (τ : ℕ) (z : GJet p τ) :
    (C.R.plotF p).Shows (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => ((s.on C x).jet p τ z).coeHom) := by
  simp only [jet_eq]
  exact (((H).jetVP p τ z).coeHom).shows ((H).concrete _ _) ((H).concrete _ _)

lemma shows_beta (i : V.obj.ι) (τ : ℕ := 1) :
    (C.R.plotF p).Shows (.basic 0)
      (fun x : C.model.axes => (C.R.paletteFPlus p).live (C.model.pool x))
      (fun x => (s.on C x).beta V p i τ) := by
  simp only [beta_eq]
  exact ((H).betaVP V p τ i).shows ((H).concrete _ _) ((H).concrete _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Result
