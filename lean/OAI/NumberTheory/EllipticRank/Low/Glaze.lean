module
public import OAI.NumberTheory.EllipticRank.Low.Wash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

def red (p : b.P) (u : b.C.Zone a) : b.H.Zone a :=
  b.q.showFilm b.t (b.dye p (Screens.exists_rep u).choose)

theorem red_screen (p) {U : Film b.cold a} {u : b.C.Zone a} (e : Screens U u) :
    Screens (b.dye p U) (b.red p u) :=
  let k := (Screens.exists_rep u).choose_spec.same e
  (b.q.screen b.t _).change ⟨b.dye_incl p k.1,b.dye_incl p k.2⟩

@[legal] theorem legal_red : Legal (@red b) := by
  legal_intro I a ha p hp u hu
  obtain ⟨_,_,e⟩ := Screens.plot.mp hu
  exact Screens.plot.mpr ⟨_, by legal, fun i => b.red_screen _ (e i)⟩

theorem rich_red {I : NSA.Obj.{3}} {P : Probe} (g : I → P)
    (A : P → b.W) (p : P → b.P)
    {u : ∀ i, b.C.Zone (A (g i))}
    (hg : IsInternal g) (hA : Legal A) (hp : Legal p)
    (hu : b.C.rplot u) :
    b.H.rplot (fun i => b.red (p (g i)) (u i)) :=
  let ⟨_,hU,e⟩ := Screens.rplot.mp hu
  Screens.rplot.mpr ⟨_,b.stock_dye g A p hg hA hp hU,fun i => b.red_screen _ (e i)⟩

theorem d_nonneg : 0 ≤ b.d := b.t.fix0.le b.money b.Q.depth_nonneg

theorem free_red {p} (hp : p ∈ b.labels) (u : b.C.Zone a) :
    (b.red p u).obj.Free b.d u.dim := by
  refine ⟨b.d_nonneg,fun x => ?_⟩
  have lhs : ((⊤ : (b.red p u).obj.Sub).roll x).dim = ((b.red p u).roll x).dim := by
    simp [Sub.dim,Sub.zone_roll,Zone.obj]
  rw [lhs]
  obtain ⟨U,e⟩ := Screens.exists_rep u
  obtain ⟨X,w⟩ := b.t.lift_fix x
  have h := (b.money.sub (w.max b.t.fix0)).max b.t.fix0
  apply ((b.red_screen p e).roll w).dim.eq (h.times e.dim)
  erw [Film.montage_roll (b.dye p U)]
  exact (b.dye_free hp U).dim_roll X

abbrev bar : QBar b.L b.P b.labels b.d b.reel.sig where
  C := b.C
  H := b.H
  red p {_} u := b.red p u
  legal_red := by legal
  depth_nonneg := b.d_nonneg
  free_red h := b.free_red h
  red_off {p} h {_} u := by
    obtain ⟨_,e⟩ := Screens.exists_rep u
    have w := b.red_screen p e
    rw [b.dye_off h] at w
    exact w.unique Screens.bot
  red_carries p {_ _} u f v h :=
    let ⟨_,e⟩ := Screens.exists_rep u
    let ⟨_,k⟩ := Screens.exists_rep v
    (((b.red_screen p e).image f).le_iff (b.red_screen p k)).mpr
      (b.dye_arrow p _ f _ (((e.image f).le_iff k).mp h))

end Booth
