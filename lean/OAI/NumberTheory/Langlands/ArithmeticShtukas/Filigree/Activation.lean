module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Showroom.Wares
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Encore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Fit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.HasDonors
import OAI.NumberTheory.Langlands.MGL.Integral

/-!
Pass to actual donors of a Pallas world.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree

open LatticeModifications LatticeModifications.Filigree Supply KH Orchard _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {t : Tree g K B W}

open MGL

omit [VelocityKit] [Serre.Available] in
lemma hits [Tori.Fit] (s : Showroom t) (h : s.roster.Finite) :
    ∃ k, s.Hits k := by
  let ps := h.toFinset.image fun i => (t.o i).p
  obtain ⟨T,dis,ok⟩ := auto_integral_outside (F := F) ps
  choose k lab int using fun n => ok (s.map.base n)
  refine ⟨k, lab, fun n i => int n _ ?_⟩
  exact Finset.disjoint_left.mp dis (Finset.mem_image.mpr
    ⟨i.val,h.mem_toFinset.mpr i.property,rfl⟩)

open ArithmeticIntersections Arith FundamentalCurve

variable [HaveSun] [Wires.ExtensionKit.{0,0}]
  (w : Pallas g) [w.EncoreLaw]

omit [Serre.Available] in
lemma canopyAir : CanopyAir w.tree := by
  have : w.T.unary.Attained :=
    (w.T.axis ()).attained (fun _ p _ => w.T.axis_surjective () p)
  have : w.T.unary.Independent := (w.T.axis ()).independent
  obtain ⟨D,go⟩ := w.briefYear g.S₀ (by rfl)
  intro f b step
  obtain ⟨s,play⟩ := go f b step (w.T.levelLock g.S₀).unarySub.incl.spec
  refine ⟨_, s.toBroadcast, ?_⟩
  intro i y u c rd
  let m := w.mic i.val i.property g.S₀ i.property
  refine ⟨D, (play m (w.has _ _ _ _)
    (Mission.stationary (w.tree.turn i) u) (fun _ => c)
      ⟨Mission.valid_stationary .., fun _ => rfl, fun r => .of_forall fun _ => rd r⟩).screen⟩


theorem seller [Tori.Fit] [DonorLaws w.T.K] [g.ValidBig]
    {D : Daylight g.setup} {H : ∀ {p} (l : g.setup.Scope p), Legend.Patch l}
    (env : Envoy D H w.toAtrium.good) (tt : w.TreesTrue) :
    Seller w.tree D (fun i => H (w.tree.scope i)) := by
  have : w.T.unary.Attained :=
    (w.T.axis ()).attained (fun _ p _ => w.T.axis_surjective () p)
  have : w.T.unary.Independent := (w.T.axis ()).independent
  let := g.hasDonors w.T.K
  intro s rd X
  obtain ⟨_,hit⟩ := hits s rd.finite
  exact Showroom.sale tt.located tt.fertile (canopyAir w) rd hit
    (fun i => w.really (.mk i.val i.property)) env X

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree
