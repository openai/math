module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Zing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-!
# Raw bead results: filtered step projectors and splittings
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log Wide Common Hodge WX Zest

variable {C : Context} (B : Bead C) (U V Y : Primary)

public def nmap (f : Coeff.GeoMap U.obj V.obj) : B.N V ⟶ B.N U :=
  (VP.eval B.x).map (glare C B.toSpec U V f B.hi)

public lemma nmap_id : B.nmap U U (.id _) = 𝟙 _ :=
  congrArg (VP.eval B.x).map (glare_id ..)

public lemma nmap_comp (f : Coeff.GeoMap U.obj V.obj) (g : Coeff.GeoMap V.obj Y.obj) :
    B.nmap U Y (g.comp f) = B.nmap V Y g ≫ B.nmap U V f :=
  congrArg (VP.eval B.x).map (glare_comp _ _ _ _ _ _ f g)

public lemma nmap_add (f g : Coeff.GeoMap U.obj V.obj) :
    B.nmap U V (f+g) = B.nmap U V f + B.nmap U V g :=
  congrArg (VP.eval B.x).map (glare_add ..)

public lemma jetN_nmap
    (p : Nat.Primes) (f : Coeff.GeoMap U.obj V.obj) (x : U.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → V.dR p) (h : f.DRFormula x a y) :
    (B.nmap U V f).finite p ≫ (B.jetN U p).row (Module.Dual.eval ℚ_[p] _ x) =
      ∑ i, (B.jetN V p).row (Module.Dual.eval ℚ_[p] _ (y i)) ≫
        (B.jet p 1 (GJet.embed p 1 (a i))).coeHom := by
  rw [B.jetN_eq, B.jetN_eq, B.jet_eq]
  have t := congrArg Quiver.Hom.unop (glare_col C B.toSpec U V p f x a y h)
  erw [unop_sum] at t
  have z := congrArg (B.indexEval p).map t
  erw [Functor.map_sum] at z
  exact z

variable {U V}

@[expose] public section

abbrev FollowsD (f : B.D U ⟶ B.D V) : Prop :=
  ∀ p j, (B.jetD U p).Carries (B.jetD V p) (U.flag p j) (V.flag p j) (f.finite p)

abbrev FollowsN (f : B.N U ⟶ B.N V) : Prop :=
  ∀ p j, (B.jetN U p).Carries (B.jetN V p)
    (U.flag p j).dualAnnihilator (V.flag p j).dualAnnihilator (f.finite p)

end

lemma filteredD
    (f : sugar C B.toSpec U ⟶ sugar C B.toSpec V)
    (h : ∀ p j, (amber C B.toSpec p).Filtered j f) :
    B.FollowsD ((VP.eval B.x).map f) := by
  intro p j
  rw [jetD_eq, jetD_eq]
  have k : (B.header.dVP U p 1).Carries (B.header.dVP V p 1)
      (U.flag p j) (V.flag p j) ((pen C B.toSpec p).map f) := h p j
  exact k.push (B.indexEval p)

lemma filteredN
    (f : (lime C B.toSpec).obj V ⟶ (lime C B.toSpec).obj U)
    (h : ∀ p j, (leaf C B.toSpec p).Filtered j f) :
    B.FollowsN ((VP.eval B.x).map f.unop) := by
  intro p j
  rw [jetN_eq, jetN_eq]
  have k : (B.header.nVP V p 1).op.Carries (B.header.nVP U p 1).op
      (V.flag p j) (U.flag p j)
      (((pen C B.toSpec p).map f.unop).op) := h p j
  exact k.unop.push (B.indexEval p)

variable (U V)

public lemma follows_dmap (f : Coeff.GeoMap U.obj V.obj) :
    B.FollowsD (B.dmap U V f) :=
  B.filteredD _ (fun p => filtered_amber C _ U V p f)

public lemma follows_nmap (f : Coeff.GeoMap U.obj V.obj) :
    B.FollowsN (B.nmap U V f) :=
  B.filteredN (U := V) (V := U) (glare C B.toSpec U V f B.hi).op (fun p => filtered_leaf C _ U V p f)

namespace Spec

variable (s : Spec) (C : Context) (U V : Primary)

local notation "B" => s.on C

lemma showsD (f : sugar C s U ⟶ sugar C s V) :
    Shows C (fun x => (VP.eval x).map f) :=
  VP.Hom.shows f ((Header.main C s).concrete ..) ((Header.main C s).concrete ..)

lemma showsN (f : jar C s U ⟶ jar C s V) :
    Shows C (fun x => (VP.eval x).map f) :=
  VP.Hom.shows f ((Header.main C s).concrete ..) ((Header.main C s).concrete ..)

public lemma shows_nmap (f : Coeff.GeoMap U.obj V.obj) :
    Shows C (fun x => (B x).nmap U V f) :=
  s.showsN C V U (glare C s U V f s.hi)

public theorem stepD (j : ℕ) :
    ∃ e : ∀ x, (B x).D U ⟶ (B x).D U,
      Shows C e ∧
      ∀ x p, ((B x).jetD U p).Crop (U.flag p j) ((e x).finite p) := by
  obtain ⟨f,h⟩ := (warm C s).step U j
  refine ⟨_, s.showsD C U U f, fun x p => ?_⟩
  rw [jetD_eq]
  have k : ((B x).header.dVP U p 1).Crop (U.flag p j) ((pen C s p).map f) := h p
  exact k.push ((B x).indexEval p)

public theorem stepN (j : ℕ) :
    ∃ e : ∀ x, (B x).N U ⟶ (B x).N U,
      Shows C e ∧
      ∀ x p, ((B x).jetN U p).Crop (U.flag p j).dualAnnihilator ((e x).finite p) := by
  obtain ⟨f,h⟩ := (cool C s).step U j
  let g : jar C s U ⟶ jar C s U := 𝟙 _ - f.unop
  refine ⟨_, s.showsN C U U g, fun x p => ?_⟩
  rw [jetN_eq]
  have k : ((B x).header.nVP U p 1).Crop (U.flag p j).dualAnnihilator ((pen C s p).map g) := by
    unfold g
    erw [Functor.map_sub,(pen C s p).map_id]
    have y : ((B x).header.nVP U p 1).op.Crop (U.flag p j) ((pen C s p).map f.unop).op := h p
    exact y.unop
  exact k.push ((B x).indexEval p)

def rev {P : Type*} [Category* P] [Preadditive P] {A B' E : Pᵒᵖ}
    {i : A ⟶ B'} {q : B' ⟶ E} (d : Splitting i q) :
    Splitting q.unop i.unop :=
  ⟨d.s.unop, d.r.unop, congrArg Quiver.Hom.unop d.zero,
    congrArg Quiver.Hom.unop d.s_p, congrArg Quiver.Hom.unop d.i_r,
    (add_comm ..).trans (congrArg Quiver.Hom.unop d.total)⟩

variable {U V} {W : Primary} (i : U ⟶ V) (q : V ⟶ W)

public theorem splittingD (seq : Coeff.Designated i.hom q.hom) :
    ∃ d : ∀ x, Splitting ((B x).dmap U V i.hom.geo) ((B x).dmap V W q.hom.geo),
      Shows C (fun x => (d x).r) ∧ Shows C (fun x => (d x).s) ∧
      (∀ x, (B x).FollowsD (d x).r) ∧ (∀ x, (B x).FollowsD (d x).s) := by
  obtain ⟨d,h⟩ := (warm C s).splitting (i := i) (q := q) seq
  exact ⟨fun x => d.map (VP.eval x),
    s.showsD C V U d.r, s.showsD C W V d.s,
    fun x => (B x).filteredD (U := V) (V := U) d.r fun p j => (h p j).1,
    fun x => (B x).filteredD (U := W) (V := V) d.s fun p j => (h p j).2⟩

public theorem splittingN (seq : Coeff.Designated i.hom q.hom) :
    ∃ d : ∀ x, Splitting ((B x).nmap V W q.hom.geo) ((B x).nmap U V i.hom.geo),
      Shows C (fun x => (d x).r) ∧ Shows C (fun x => (d x).s) ∧
      (∀ x, (B x).FollowsN (d x).r) ∧ (∀ x, (B x).FollowsN (d x).s) := by
  obtain ⟨d,h⟩ := (cool C s).splitting (i := i) (q := q) seq
  exact ⟨fun x => (rev d).map (VP.eval x),
    s.showsN C V W d.s.unop, s.showsN C U V d.r.unop,
    fun x => (B x).filteredN (U := V) (V := W) d.s fun p j => (h p j).2,
    fun x => (B x).filteredN (U := U) (V := V) d.r fun p j => (h p j).1⟩

end Spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
