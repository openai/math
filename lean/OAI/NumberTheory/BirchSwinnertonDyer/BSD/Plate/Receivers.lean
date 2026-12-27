module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Lyric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHS.Polydisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Chime

/-!
# Logarithmic beam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

/-- The logarithmic enlargement data on the analytic compactification. -/
@[instance_reducible]
def broadcast : Sheaf.Beam (K.Lyric r) (K.J r) where
  emit := K.sound r
  bar := K.jBar r
  invol := Stage.jBar_involutive _ _
  scale := K.lyrW r

instance : (K.broadcast r).Chromatic where
  emit_linear' := K.sound_linear r
  bar_semilinear' := Stage.jBar_semilinear _ _
  scale_linear i := inferInstanceAs ((K.lyrW r i).Linear ℂ)

theorem tau_lyrW (i) : (K.Lyric r).tau i ≤ K.lyrW r i := by
  intro x a h
  refine DG.Sub.mem_of_parts _ fun j => ?_
  rcases le_or_gt j i with le|gt
  · exact K.D.W_mono (.hol r) le x (K.D.part_mem_W (.hol r) a j)
  · rw [(DG.mem_tau.mp h _ gt).1]; exact DG.Sub.zero_mem _

theorem broadcast_regular : (K.broadcast r).Regular where
  ge_A := K.D.forms_ge (.hol r)
  ge_B := Stage.jSh_ge _ _
  le_A := K.D.forms_exists_le (.hol r)
  le_B := Stage.jSh_bdd ..
  injective := K.sound_injective r
  tau_le := K.tau_lyrW r
  mono := K.D.W_mono _
  neg := K.D.W_neg _

variable {K} in
theorem broadcast_morphism (u : K ⟶ L) :
    (L.broadcast r).Morphism (K.broadcast r) (u.lyrPull r) (u.jPull r) where
  emit y a := DFunLike.congr_fun (DFunLike.congr_fun (sound_natural r u).symm y) a
  bar := (u.square r).bar
  scale := (K.D.actsPull _ _ _ u.mapsTo).maps_W

end SNC

end BSD.Plate

/-!
# Consequences of the Poincaré lemma
-/

namespace BSD.Plate

namespace Stage

variable {X : Type} [TopologicalSpace X] (M : Stage X)

theorem tone_germ_deg (x) : (M.deRham.stalk x).Deg 0 (M.germ x 1) :=
  M.pre.deg_germ M.total.deg_one _

theorem tone_germ_cycle (x) : (M.deRham.stalk x).Cycle (M.germ x 1) := by
  rw [DG.cycle_iff,M.d_germ M.good_one,M.d_one]
  exact M.pre.germ_zero _

/-- Unit class in the local de Rham cohomology. -/
def tone (x) : (M.deRham.stalk x).H := (M.deRham.stalk x).cl _ (M.tone_germ_cycle x)

theorem tone_deg (x) : (M.deRham.stalk x).H.Deg 0 (M.tone x) :=
  (M.tone_germ_deg x).cl _

theorem tone_bar (x) : (M.deRhamBar x).H (M.tone x) = M.tone x := by
  rw [tone,DG.Hom.H_cl]
  apply DG.cl_congr
  rw [M.deRhamBar_germ M.good_one,map_one]

def OneTone : Prop := ∀ x a, ∃ c : ℂ, c • M.tone x = a

theorem oneTone_of_unit (h : ∀ x, (M.deRhamUnit x).QI) : M.OneTone := by
  intro x a
  obtain ⟨z,rfl⟩ := (h x).surjective a
  obtain ⟨c,hc,rfl⟩ := DG.exists_cl _ z
  refine ⟨c,?_⟩
  rw [tone,DG.Hom.H_cl,← DG.cl_smul]
  exact DG.cl_congr (M.deRhamUnit_smul x c).symm

variable {M} in
theorem OneTone.spot (h : M.OneTone) : M.deRham.Spotlight 0 := by
  intro x a
  obtain ⟨_,rfl⟩ := h x a
  exact (M.tone_deg x).smul _

end Stage

end BSD.Plate

/-!
# Local logarithmic seeds
-/

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open MHS
variable [LinearOrder K.D.I] (p : K.D.Plaque)

def carillon (hp : p.Based ⟨r,x⟩) :
    ((K.Lyric r).stalk x).Seeds (fun s : Petals p.active => (s.val.card : ℤ)) where
  elem s := K.lyrGerm r x (p.log s.val)
  deg s := K.D.deg_germ _ _ (p.deg_log s.val)
  cycle s :=
    (p.valid_log (v:=.hol r) (x:=x) hp.mem s.val).cycle_germ.mpr
      (p.d_log (v:=.hol r) (x:=x) hp.mem _)

variable (hp : p.Based ⟨r,x⟩)

private theorem carillon_eq :
    ((K.carillon r p hp).map ((K.broadcast r).emit x)).rep = K.chime r p hp :=
  funext fun s => by
    apply DG.cl_congr
    exact K.sound_germ r (p.valid_log (v:=.hol r) (x:=x) hp.mem s.val)

theorem carillon_lit : (K.broadcast r).Lit (K.carillon r p hp) where
  frames := by rw [K.carillon_eq]; exact K.frames_chime r p hp
  sign s := by
    rw [K.carillon_eq]
    change (K.jBar r x).H _ = _
    rw [K.bar_chime,Stage.logsSign,← zpow_natCast,neg_one_zpow_eq_ite,tw]
    split
    · exact one_smul _ _
    · rw [neg_smul,one_smul]

variable (m : ℤ)

abbrev Keys := {s : Petals p.active // (s.val.card : ℤ) = m}

abbrev lyrGr := (K.broadcast r).grA m

def register (h : p.Based ⟨r,x⟩) (s : K.Keys p m) :
    (K.lyrGr r m).stalk x :=
  (K.lyrW r m).π (K.lyrW r (m-1)) x ⟨K.lyrGerm r x (p.log s.val.val),
    ((p.weighs_log (v:=.hol r) (x:=x) h.mem s.val.val).mono s.prop.le).mem_W⟩

theorem register_cycle (s) : ((K.lyrGr r m).stalk x).Cycle (K.register r p m hp s) := by
  unfold register
  apply DG.Hom.cycle
  exact DG.Sub.dg_cycle.mpr ((K.carillon r p hp).cycle s.val)

abbrev flame (h : p.Based ⟨r,x⟩) (s : K.Keys p m) :
    ((K.lyrGr r m).stalk x).H :=
  (K.broadcast r).flame (K.broadcast_regular r) (K.carillon r p h) m s

theorem flame_eq (s) :
    K.flame r p m hp s = ((K.lyrGr r m).stalk x).cl _ (K.register_cycle r p hp m s) := by
  unfold flame Sheaf.Beam.flame DG.Seeds.layerRep DG.Seeds.subRep
  rw [DG.Hom.H_cl]
  rfl

/-- All logarithmic plaque keys span graded cohomology. -/
def Tuned : Prop :=
  ∀ (x : K.X.space.pt r) (p : K.D.Plaque) (h : p.Based ⟨r,x⟩) (m : ℤ),
    Spans ℂ (K.flame r p m h)

theorem broadcast_clear (s : (K.broadcast r).Separate) (t : K.Tuned r) :
    (K.broadcast r).Clear where
  toRegular := K.broadcast_regular r
  separate := s
  canon x m := by
    obtain ⟨p,h⟩ := K.D.exists_plaque ⟨r,x⟩
    have u : (K.broadcast r).Tuned (K.broadcast_regular r) (K.carillon r p h) := t x p h
    exact u.canon m
  qi_emit x := by
    obtain ⟨p,h⟩ := K.D.exists_plaque ⟨r,x⟩
    exact (K.carillon_lit r p h).qi (reg := K.broadcast_regular r) (t x p h)

end SNC

end BSD.Plate

/-!
# Receivers on the boundary strata
-/

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open MHS Sheaf

/-- Index set of strata contributing to log weight m. -/
abbrev Station (m : ℤ) := {s : Finset K.D.I // (s.card : ℤ) = m}

variable {m : ℤ}

abbrev station (i : K.Station m) := K.D.stratum i.val
abbrev stationι (i : K.Station m) := K.D.stratumι i.val

theorem station_proj (i : K.Station m) : (K.station i).Proj :=
  (K.D.sub i.val).proj K.proj

abbrev ground (i : K.Station m) := (K.station i).space.pt r
abbrev siteScene (i : K.Station m) := (K.station i).space.scene r

abbrev signal (i : K.Station m) : CMap (K.ground r i) (K.X.space.pt r) :=
  ⟨_,(K.stationι i).hom.continuous_app r⟩

theorem signal_closed (i : K.Station m) : IsClosedEmbedding (K.signal r i) :=
  (K.stationι i).hom.isClosedEmbedding_app r

theorem signal_active (i : K.Station m) (y : K.ground r i) (p : K.D.Plaque)
    (h : p.Based ⟨r,K.signal r i y⟩) :
    i.val ⊆ p.active :=
  fun j hj => (h.active_iff j).mpr ((K.D.sub i.val).cutBy.zero y ⟨j,hj⟩)

theorem active_reach (w : InReach (K.signal (m := m) r) x)
    (p : K.D.Plaque) (h : p.Based ⟨r,x⟩) : w.i.val ⊆ p.active :=
  K.signal_active r w.i w.y p (by rwa [w.eq])

abbrev siteDR (i : K.Station m) := (K.siteScene r i).deRham

abbrev Broadcasts (m) :=
  ∀ i : K.Station m, (K.lyrGr r m).Map (K.signal r i) (K.siteDR r i) (-m)

variable [LinearOrder K.D.I]

structure Received (u : K.Broadcasts r m) : Prop where
  display : DisplayQI u
  linear (i : K.Station m) : (u i).Linear ℂ
  tone (i : K.Station m) : (K.siteScene r i).OneTone
  reads (i : K.Station m) (y : K.ground r i) (p : K.D.Plaque)
      (h : p.Based ⟨r,K.signal r i y⟩) (s : K.Keys p m) :
    u i y (K.register r p m h s) =
      if s.val.val = i.val then (K.siteScene r i).germ y 1 else 0

namespace Received

variable {K r} {u : K.Broadcasts r m} (g : K.Received r u)
include g

theorem read_tone (i y p h s) :
    (u i y).H (K.flame r p m h s) =
      if s.val.val = i.val then (K.siteScene r i).tone y else 0 := by
  have e := g.reads i y p h s
  rw [K.flame_eq,DG.Hom.H_cl]
  split at e
  · rename_i eq
    rw [_root_.ite_eq_left eq,Stage.tone]
    exact DG.cl_congr e
  · rename_i ne
    rw [_root_.ite_eq_right ne,← DG.cl_zero]
    exact DG.cl_congr e

theorem see_tone (p : K.D.Plaque) (h : p.Based ⟨r,x⟩)
    (w : InReach (K.signal (m := m) r) x) (s) :
    (see u w).H (K.flame r p m h s) =
      if s.val.val = w.i.val then (K.siteScene r w.i).tone w.y else 0 := by
  rcases w with ⟨i,y,e⟩
  subst x
  rw [see_rfl]
  exact g.read_tone _ _ _ _ _

theorem spans (p : K.D.Plaque) (h : p.Based ⟨r,x⟩) :
    Spans ℂ (K.flame r p m h) := by
  unfold flame
  refine Beam.flame_spans (fun i => (K.signal_closed r i).injective) u g.display g.linear ?_
  intro w a
  obtain ⟨c,e⟩ := g.tone w.i w.y a
  let s : K.Keys p m := ⟨⟨w.i.val,K.active_reach r w p h⟩,w.i.prop⟩
  refine ⟨s,c,?_,fun w' ne => ?_⟩
  · change c • (see u w).H (K.flame r p m h s) = _
    rw [g.see_tone,_root_.ite_eq_left rfl]
    exact e
  · change (see u w').H (K.flame r p m h s) = _
    rw [g.see_tone,_root_.ite_eq_right (show s.val.val ≠ w'.i.val from fun eq => ne (Subtype.ext eq.symm))]

theorem real (i y p h s) :
    ((K.siteScene r i).deRhamBar y).H ((u i y).H (K.flame r p m h s)) =
    (u i y).H (K.flame r p m h s) := by
  rw [g.read_tone]
  split
  · exact Stage.tone_bar ..
  · exact map_zero _

theorem agrees (c : (K.broadcast r).Clear) (t : K.Tuned r)
    (i) (y : K.ground r i) (S : Band (K.siteDR r i))
    (e : S.bar = (K.siteScene r i).deRhamBar) :
    (K.broadcast r).Agrees (K.signal r i y) S y (u i y) := by
  obtain ⟨p,h⟩ := K.D.exists_plaque ⟨r,K.signal r i y⟩
  refine (K.carillon_lit r p h).agrees (reg := K.broadcast_regular r) c (t _ p h)
    (by rw [e]; exact Stage.deRhamBar_semilinear _) (g.linear i y) ?_
  intro s
  rw [e]
  exact g.real i y p h s

theorem prism (c : (K.broadcast r).Clear) (t : K.Tuned r)
    (T : ∀ i, Band (K.siteDR (m := m) r i))
    (e : ∀ i, (T i).bar = (K.siteScene r i).deRhamBar)
    (s : (K.broadcast r).Spectrum T u) :
    (K.broadcast r).Prism T u :=
  ⟨s,fun i y => g.agrees c t i y _ (e i)⟩

end Received

theorem tuned_of_received (h : ∀ m, ∃ u : K.Broadcasts r m, K.Received r u) :
    K.Tuned r :=
  fun _ p hp m => (h m).choose_spec.spans p hp

end SNC

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
