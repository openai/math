module

public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension
public import OAI.NumberTheory.Langlands.Junction
public import OAI.NumberTheory.Langlands.SupportDistance

/-!
# Brewed port is a wire ultralimit; cloud echoes yield valid junctions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open Wires Filter

variable [ExtensionKit.{0,0}] {A B : Cloud} {d : ℝ} (hd : 0 < d)

@[instance_reducible]
def Cloud.Emb.subPort (e : A.Emb B) : (A.R.port hd).Emb ((B.R.port hd).pull e.F) where
  app p := e.sub p
  app_top := e.sub_top _ _
  app_bot := e.sub_bot _ _
  app_inf := e.sub_inf
  app_sup := e.sub_sup
  app_map f p := by
    simpa only [e.arr_eval] using! e.sub_push ((A.W.eval d).map f) p
  app_pre f p := by
    simpa only [e.arr_eval] using! e.sub_pull ((A.W.eval d).map f) p
  app_cyl Z _ p := e.sub_cyl Z p
  rk_app p := congrArg (· / d) (e.sb_sub p)

variable [Serre.Available.{0}] [Brew] {I : Type} (U : UFrame I) (P : I → Cloud)

namespace UFrame


variable {K : Ac.{0}} [Tensor K] (F : TFun K (U.brew P).N)

@[instance_reducible]
def passTFun (i : I) : TFun K (P i).N where
  toAF := F.toAF.seq (U.pass P i)
  mul X Y := (U.pass P i).iso (F.mul X Y)
  unit := (U.pass P i).iso F.unit
  mul_nat f g := congrArg (U.pass P i).map (F.mul_nat f g)
  assoc X Y Z := congrArg (U.pass P i).map (F.assoc X Y Z)
  braid X Y := congrArg (U.pass P i).map (F.braid X Y)
  lunit X := congrArg (U.pass P i).map (F.lunit X)
  runit X := congrArg (U.pass P i).map (F.runit X)

def brewVaryUL : WireSys.UL U
    (fun i => (((P i).R.port hd).pull (U.passTFun P F i)).sys)
    ((((U.brew P).R.port hd).pull F).sys) where
  cls := U.bsub P d _
  surj := U.bsub_surjective P d _
  tendsto_len p := (U.bsub_len P d _ p).div_const d
  cls_top := U.bsub_top ..
  cls_bot := U.bsub_bot ..
  cls_sup := U.bsub_sup P d _
  cls_inf := U.bsub_inf P d _
  cls_map f p := by
    simpa only [U.bedge_map] using! U.bsub_push P d d _ _
      (fun i => ((P i).W.eval d).map ((U.pass P i).map (F.map f))) p
  cls_pre f p := by
    simpa only [U.bedge_map] using! U.bsub_pull P d d _ _
      (fun i => ((P i).W.eval d).map ((U.pass P i).map (F.map f))) p
  cls_cyl Y X p := by
    let g := (F.mul X Y).hom
    change U.bsub P d _ (fun i =>
      (((P i).W.eval d).map ((U.pass P i).map g)).push
        ((P i).R.cyl (U.pass P i (F Y)) (p i))) = _
    rw [U.bsub_push P d d (F X ⊗ₒ F Y), U.bedge_map,
      U.bsub_cyl P d (F X) p (F Y)]
    rfl

end UFrame

variable {U P}

namespace Cloud.Emb

variable (e : A.Emb (U.brew P)) {X : A.N}

@[instance_reducible]
def junction :=
  WireSys.Junction.into (U.brewVaryUL hd P e.F) (e.subPort hd)

theorem valid_junction : (e.junction hd).Valid U :=
  WireSys.Junction.valid_into _ _

abbrev Echoes (p : Sb (A.W.eval d X)) (q : U.RawCut P d (e.F X)) :=
  U.bsub P d (e.F X) q = e.sub p

theorem junction_rel (p : Sb (A.W.eval d X)) (q : U.RawCut P d (e.F X)) :
    (e.junction hd).rel p q ↔ e.Echoes p q := .rfl

theorem Echoes.down {c} (hcd : c ≤ d) {p : Sb (A.W.eval d X)}
    {q : U.RawCut P d (e.F X)} (h : e.Echoes p q) :
    e.Echoes ((A.W.down hcd X).push p)
      (fun i => ((P i).W.down hcd _).push (q i)) := by
  unfold Echoes at *
  rw [e.sub_push,e.arr_down,U.bsub_push,U.bedge_down,h]

end Cloud.Emb

open scoped Topology

omit [Serre.Available] [Brew] [ExtensionKit] in
/-- If all pairs of moves agreeing on a region asymptotically agree on cuts
then the cuts can be chosen to be supported there. -/
theorem UFrame.near_support {K C : I → Ac.{0}} [∀ i, Tensor (K i)]
    [∀ i, Abel (C i)] [∀ i, Measured (C i)] {F : ∀ i, AF (K i) (C i)}
    {S : I → Store.{0}} (p : ∀ i, Porthole (F i))
    (c : ∀ i, (p i).ten.Controller (S i)) {r : ∀ i, (S i).Region}
    (hc : ∀ᶠ i in U.f, (p i).sys.Complete)
    (ht : ∀ᶠ i in U.f, (S i).Tiny (r i)) (X : ∀ i, K i)
    (x : ∀ i, Sb (F i (X i)))
    (h : ∀ m n : (∀ i, (S i).Move), (∀ᶠ i in U.f, (S i).Agree (r i) (m i) (n i)) →
      Tendsto (fun i => dist ((p i).tag (((c i).run (m i)).wireSb (x i)))
        ((p i).tag (((c i).run (n i)).wireSb (x i)))) U.f (𝓝 0)) :
    ∃ y : (∀ i, Sb (F i (X i))), (∀ᶠ i in U.f, (c i).Supports (r i) (y i)) ∧
      Tendsto (fun i => dist ((p i).tag (x i)) ((p i).tag (y i))) U.f (𝓝 0) := by
  classical
  have pick (i) : ∃ (m n : (S i).Move) (y : Sb (F i (X i))),
      (p i).sys.Complete → (S i).Tiny (r i) →
      (S i).Agree (r i) m n ∧ (c i).Supports (r i) y ∧
      dist ((p i).tag (x i)) ((p i).tag y) ≤
        dist ((p i).tag (((c i).run m).wireSb (x i)))
          ((p i).tag (((c i).run n).wireSb (x i))) := by
    by_cases g : (p i).sys.Complete ∧ (S i).Tiny (r i)
    · obtain ⟨m,n,hk,hf⟩ := g.2.exists_twins_fix
      let := g.1
      obtain ⟨y,hy⟩ := (p i).near_support (c i) hk hf (x i)
      exact ⟨m,n,y,fun _ _ => ⟨hk.agree,hy⟩⟩
    · exact ⟨1,1,x i,fun h₁ h₂ => (g ⟨h₁,h₂⟩).elim⟩
  choose m n y hy using pick
  have hh := (hc.and ht).mono fun i gi => hy i gi.1 gi.2
  exact ⟨y,hh.mono (fun i gi => gi.2.1), tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (h m n (hh.mono fun i gi => gi.1))
    (.of_forall fun _ => dist_nonneg) (hh.mono fun i gi => gi.2.2)⟩

include hd in
theorem UFrame.bsub_eq_iff_dist_tendsto {X : (U.brew P).N} {x y : U.RawCut P d X} :
    U.bsub P d X x = U.bsub P d X y ↔
    Tendsto (fun i => dist (((P i).R.port hd).tag (x i)) (((P i).R.port hd).tag (y i)))
      U.f (𝓝 0) :=
  (U.brewVaryUL hd P (TFun.id _)).eq_iff (X := X) (p := x) (q := y)

include hd in
theorem UFrame.exists_bsub_support
    (hc : ∀ᶠ i in U.f, ((P i).R.port hd).sys.Complete)
    {X : (U.brew P).N} {x : Sb ((U.brew P).W.eval d X)}
    {r : ∀ i, (P i).S.Region} (ht : ∀ᶠ i in U.f, (P i).S.Tiny (r i))
    (hs : (U.brew P).R.SupportsSb (U.cls r) x) :
    ∃ y, U.bsub P d X y = x ∧ ∀ᶠ i in U.f, (P i).R.SupportsSb (r i) (y i) := by
  obtain ⟨x,rfl⟩ := U.bsub_surjective P d X x
  obtain ⟨y,ys,h⟩ := U.near_support (fun i => (P i).R.port hd)
    (fun i => (P i).R.controller d) hc ht _ x fun m n hm =>
      (bsub_eq_iff_dist_tendsto hd).mp (by
        refine (U.bsub_move P d X x m).trans (Eq.trans ?_ (U.bsub_move P d X x n).symm)
        exact hs ((U.store_agree _ r m n).mpr hm))
  exact ⟨y, ((bsub_eq_iff_dist_tendsto hd).mpr h).symm, ys⟩

end OAI.NumberTheory.Langlands
