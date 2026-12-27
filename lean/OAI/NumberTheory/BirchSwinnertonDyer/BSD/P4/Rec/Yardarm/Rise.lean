module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Oar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Deck.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Yardarm

/-! # Transport of the high readings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive
open scoped BSD.P4.Rect.TopWeight


namespace BSD.P4.Rec.Yardarm
open Rect Shore P3.Paired SharedCat

variable {C : Type*} [Category.{1} C] [Abelian C] (a : Yardarm C)

attribute [local instance_reducible] IP.const PIP.const Pro.const Lens.nominal P2.Box.base


lemma lane_exact (i) : (a.E.cup i).Exact (a.F.cup i) (a.world.pair.f i) :=
  (a.E.boil_ok i).exact (a.F.boil_ok i) (a.B.legal_hubCoeff D₀ a.f i)
    ((a.B.enterCoeff a.p.guard a.y.good a.z.good a.f).f i).mem 0

def lane (i) : (a.E.cup i).A ⟶ (a.F.cup i).A :=
  (a.E.cup i).matrix (a.F.cup i) (a.world.pair.f i) 0

@[reassoc] lemma lane_p (i) :
    (a.E.cup i).p ≫ a.lane i = a.world.pair.f i ≫ (a.F.cup i).p := by
  have id : (a.F.cup i).tail 0 = 𝟙 _ := (a.F.boil i).panel.trim_self 0
  rw [lane,(a.lane_exact i 0).matrix,id,comp_id]

lemma lane_tail (i t) :
    (a.E.cup i).tail t ≫ a.lane i = a.lane i ≫ (a.F.cup i).tail t :=
  (a.lane_exact i 0).flight.tight t

lemma dia_sq {D : Type*} [Category* D] [Preadditive D] (X Y Z W : Slots D)
    {f : ∀ i, X.lane i ⟶ Y.lane i} {g : ∀ i, Y.lane i ⟶ W.lane i}
    {u : ∀ i, X.lane i ⟶ Z.lane i} {v : ∀ i, Z.lane i ⟶ W.lane i}
    (sq : ∀ i, f i ≫ g i = u i ≫ v i) (i) :
    X.dia Y f i ≫ Y.dia W g i = X.dia Z u i ≫ Z.dia W v i := by
  simp only [Slots.dia_dia,sq]

@[instance_reducible] def transport : a.E.D.Transport a.F.D where
  x := a.world.cx
  rise := a.E.scope.gear.slot.dia a.F.scope.gear.slot a.lane
  p := by
    have h := dia_sq (slots a.E.blue.x) a.E.scope.gear.slot
      (slots a.F.blue.x) a.F.scope.gear.slot a.lane_p
    exact h
  tail i t := by
    have h := dia_sq a.E.scope.gear.slot a.E.scope.gear.slot
      a.F.scope.gear.slot a.F.scope.gear.slot (fun j => a.lane_tail j t) i
    exact h

-- On probe stars the coefficient transport is simply the already
-- available map between rectangular tails.

abbrev rimX := a.B.rimXMap a.J a.y a.z a.f
abbrev raw := a.B.rawMap a.J a.y a.z a.f
abbrev between := a.E.raw.hom a.F.raw a.raw

attribute [local instance_reducible] Tunnel.id

open P3.Stars in
private lemma tail_sq {p : Cfg} {L : Scene → Prop} {X Y : Raw p C} {x : Valid X} {y : Valid Y}
    {k : Headland L p.Ok} {M N : Subtype L ⥤ IP C}
    (b : LiveBeamer x k M) (c : LiveBeamer y k N) (u : X ⟶ Y) (f : M ⟶ N)
    (hf : ∀ s I, b.see s I ≫ IP.const.map (u.app (markStep (k.incl s) I)) = f.app s ≫ c.see s I)
    (s t) :
    b.tail s t ≫ (x.hom y u).eMap (k.incl s) t = f.app s ≫ c.tail s t := by
  apply (y.E _).ext
  intro i h
  erw [assoc,(x.hom y u).eMap_get,Valid.hom_hereIP]
  erw [assoc,c.tail_get s h,b.tail_get_assoc s h]
  exact hf _ _

lemma hose (s t) :
    (a.E.horn s).hose t ≫ a.between.eMap (a.E.peak s) t =
      a.rimX.app s ≫ (a.F.horn s).hose t :=
  tail_sq a.E.ghost a.F.ghost a.raw a.rimX ((a.B.optic a.J a.p).coeff _ _ _) s t

def swell (n j t) :
    (a.E.porthole n j).panel.V t ⟶ (a.F.porthole n j).panel.V t :=
  Pro.const.map (a.between.eMap (a.E.port n j) t)

@[reassoc] lemma swell_jump (n j t u) :
    (a.E.porthole n j).panel.vJump t u ≫ a.swell n j u =
      a.swell n j t ≫ (a.F.porthole n j).panel.vJump t u := by
  rw [Panel.vJump,swell,swell,Panel.vJump, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg Pro.const.map (a.between.eMap_jump ..)

@[reassoc] lemma swell_tail (n j t) :
    (a.E.scope.scan 1 n j).tail t ≫ a.swell n j 0 =
      a.swell n j 0 ≫ (a.F.scope.scan 1 n j).tail t := by
  change ((a.E.porthole n j).panel.trim 0).tail t ≫ _ =
    _ ≫ ((a.F.porthole n j).panel.trim 0).tail t
  rw [Panel.trim_tail,Panel.trim_tail,assoc,swell_jump,swell_jump_assoc]

@[reassoc] lemma swell_p (n j) :
    (a.E.scope.scan 1 n j).p ≫ a.swell n j 0 =
      a.world.cell 1 n j ≫ (a.F.scope.scan 1 n j).p :=
  (Pro.const.map_comp _ _).symm.trans
    ((congrArg Pro.const.map (a.hose (a.B.dock 1 n j) 0)).trans (Pro.const.map_comp _ _))

@[reassoc] lemma sonar (n j) :
    a.E.sonar n j ≫ a.swell n j r₀.z =
      a.bundle.R.f n ≫ a.F.sonar n j := by
  have h := a.between.RMap_probe (a.B.curb n) (a.E.port n j) le_rfl _ (a.B.dock_clear n j)
  rw [between,Valid.hom_EvMap] at h
  erw [Venue.sonar,Venue.sonar, a.B.reel_bowView_assoc (a.E.raw.Rhom a.F.raw a.raw), assoc]
  exact _ ≫= h.symm

@[reassoc] lemma oar (n j) :
    a.E.oar.z n j ≫ a.swell n j 0 = a.bundle.R.f n ≫ a.F.oar.z n j := by
  change (a.E.sonar n j ≫ _) ≫ _ = _
  rw [assoc,swell_jump,sonar_assoc]
  rfl

@[reassoc] lemma run (n j) :
    a.E.scope.run n j ≫ a.transport.rise n =
      a.swell n j 0 ≫ a.F.scope.run n j := by
  rw [← cancel_epi (a.E.scope.scan 1 n j).p,
    Scope.on_mer_assoc,a.transport.tail,a.transport.p_assoc,
    swell_p_assoc,Scope.on_mer]
  exact a.world.read_assoc _ _ _

lemma ray (t n) :
    a.E.optic.ray t n ≫ a.transport.rise n = a.bundle.R.f n ≫ a.F.optic.ray t n := by
  rw [Venue.optic,Venue.optic,Scope.Probe.ray,Scope.Probe.ray,sum_comp,comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [assoc,assoc,run,swell_tail_assoc,oar_assoc]

end BSD.P4.Rec.Yardarm

end OAI.NumberTheory.BirchSwinnertonDyer
