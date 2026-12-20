module

public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Strong
public import OAI.NumberTheory.BSD.C07.Persistence.Plus
public import OAI.NumberTheory.BSD.C04.Wall.Proj
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Transfer
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C03.Strong.Sat

/-!
# Extension of packet systems

* Through a strong extension: `extend`, `extendMark`.
* Right tensor with a neutral spectator (also changes the volume multiplier):
  `amp`, `ampMark`.
* Combined (`ArithSys.Plus`): `map`, `mapMark`.

As a corollary of the same criterion, we also give reflection lemmas
through ordinary extension (assuming rationality of source packets).
-/

@[expose] public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD

/-! ## Properties of the map -/

namespace ArithSys

variable {S T : ArithSys}

theorem Ext.rfProps (e : S.Ext T) (E : Geo) :
    e.F.RFProps (S.goodEnv E) (T.goodEnv E) 1 :=
  e.F.rfProps (fun p => (e.place p.val).bare)

theorem Plus.rfProps (f : S.Plus T) (E : Geo) :
    f.F.RFProps (S.goodEnv E) (T.goodEnv E) f.factor := by
  rcases f with ⟨e,_|N⟩
  · exact e.rfProps E
  · have := ((T.A.nb N).tensRight_rfProps _ (T.A.nb_neutral N)).comp (e.rfProps E)
    rw [mul_one, AC.rank_nb] at this
    exact this

theorem Plus.packetCompat [Horiz.PktAPI] (f : S.Plus T) (E : Geo) :
    (f.map E).PacketCompat f.factor where
  scales := f.scales
  degree := f.degree
  linear := f.linearG
  spot v := (f.spot v).bare
  horiz _ hC := ⟨_, f.pairing, (f.base.coord _).fiber,
    fun g d => f.base.relCut_pkt hC (g.horiz_algebraic E) d⟩

/-- Plain right tensor. (Not composed with an identity extension.) -/
@[implicit_reducible]
def pktAmp (S : ArithSys) (E : Geo) (N : S.A.N.Obj) :
    (S.goodEnv E).Map (S.goodEnv E) where
  F := (S.A.nb N).tensRight
  place _ := AC.Place.placeLink_tensRight _ _

theorem pktAmp_compat (S : ArithSys) (E : Geo) (N : S.A.N.Obj) :
    (S.pktAmp E N).PacketCompat N.vol where
  scales := (S.A.nb N).tensRight_scales
  degree := ((S.A.nb N).tensRight_rfProps (S.goodEnv E) (S.A.nb_neutral N)).degree
  linear := S.k.G.tensRight_linear _
  spot v := ((S.spot v).placeLink_tensRight _).bare
  horiz _ _ := ⟨_, AddFun.Pairing.tensRight _, .id _, fun _ _ => AddFun.Link.id_cut _⟩

variable [RFClosed]

@[implicit_reducible]
def Plus.action (f : S.Plus T) (E : Geo) :
    f.F.RFAction (S.goodEnv E) (T.goodEnv E) :=
  match f with
  | ⟨e, none⟩ => (e.rfProps E).action
  | ⟨e, some N⟩ =>
    ((T.A.nb N).rfRten _ (T.A.nb_neutral N)).comp (e.rfProps E).action

theorem Plus.action_linear (f : S.Plus T) (E : Geo) :
    (f.action E).rf.Linear (S.kRF E) (T.kRF E) :=
  (f.action E).linear f.linearC

theorem Plus.action_scales (f : S.Plus T) (E : Geo) :
    (f.action E).rf.Scales f.factor :=
  (f.action E).scales f.scales

@[implicit_reducible]
def pktAmpAction (S : ArithSys) (E : Geo) (N : S.A.N.Obj) :
    (S.pktAmp E N).F.RFAction (S.goodEnv E) (S.goodEnv E) :=
  (S.A.nb N).rfRten _ (S.A.nb_neutral N)

end ArithSys

variable [RFClosed] {S T : ArithSys} {E : Geo}
  {ι κ : Type} [Finite ι] [Finite κ]
  {L : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}
  {m : PktMode} {c K : ℝ}

namespace PacketSys

/-! ## Constructor -/

section
variable (X : PacketSys S E ι)
  (M : (S.goodEnv E).Map (T.goodEnv E))
  (r : M.F.RFAction (S.goodEnv E) (T.goodEnv E))
  (μ : MarkerAct L inc X.W)

@[implicit_reducible]
def push : PacketSys T E ι where
  W A := r.rf.obj (X.W A)
  D := X.D.proj r.rf
  Y A B w v g d := ((r.droot (X.W A)).slot B w).fiber.dcut (X.Y A B w v g d)

@[implicit_reducible]
def pushMark : MarkerAct L inc (X.push M r).W :=
  μ.proj r.rf

@[implicit_reducible]
def pushDLink : M.DPLink X (X.push M r) where
  d A := r.droot (X.W A)
  wall _ _ _ := r.rel_map _
  pkt _ _ _ _ _ _ := rfl

theorem pushDLink_mark : (X.pushDLink M r).Mark μ (X.pushMark M r μ) :=
  fun _ _ _ => r.rel_map _

end

/-! ## Combined extension + optional spectator -/

section
variable (X : PacketSys S E ι) (f : S.Plus T) (μ : MarkerAct L inc X.W)

@[implicit_reducible]
def map : PacketSys T E ι :=
  X.push (f.map E) (f.action E)

@[implicit_reducible]
def mapMark : MarkerAct L inc (X.map f).W :=
  X.pushMark (f.map E) (f.action E) μ

theorem map_W (A) : (X.map f).W A = (f.action E).rf.obj (X.W A) := rfl

theorem map_wall (p A C) :
    ((X.map f).D p).run A C = (f.action E).rf.map ((X.D p).run A C) := rfl

theorem map_mark (a A C) :
    (X.mapMark f μ a).run A C = (f.action E).rf.map ((μ a).run A C) := rfl

@[implicit_reducible]
def mapDLink : (f.map E).DPLink X (X.map f) :=
  X.pushDLink (f.map E) (f.action E)

theorem mapDLink_mark : (X.mapDLink f).Mark μ (X.mapMark f μ) :=
  X.pushDLink_mark (f.map E) (f.action E) μ

variable [SlotAPI]

@[implicit_reducible]
def mapLink : (f.map E).PLink X (X.map f) :=
  (X.mapDLink f).toPLink

theorem mapLink_mark : (X.mapLink f).Mark μ (X.mapMark f μ) :=
  (X.mapDLink_mark f μ).toPLink

variable {X μ} [Horiz.PktAPI]

theorem Base.map (h : X.Base m c) : (X.map f).Base m (f.factor * c) :=
  (X.mapDLink f).base (f.packetCompat E) h

theorem Valid.map (h : X.Valid m c K) : (X.map f).Valid m (f.factor * c) K :=
  (X.mapDLink f).valid (f.packetCompat E) h

theorem MarkValid.map (h : X.MarkValid μ) :
    (X.map f).MarkValid (X.mapMark f μ) :=
  (X.mapDLink f).markValid (f.packetCompat E) (X.mapDLink_mark f μ) h

end

/-! ## Ordinary extension -/

section
variable (X : PacketSys S E ι) (e : S.Ext T) (μ : MarkerAct L inc X.W)

abbrev extend := X.map e.plus

abbrev extendMark : MarkerAct L inc (X.extend e).W :=
  X.mapMark e.plus μ

theorem extend_R (A) :
    (X.extend e).R A = e.F.diag (X.R A) := rfl

theorem extend_wall (p A C) :
    (((X.extend e).D p).run A C).rf =
      (e.F.droot (X.R A)).map (e.F.droot (X.R C)) ((X.D p).run A C).rf :=
  (e.rfProps E).rf_map_rf _

theorem extend_mark (a A C) :
    ((X.extendMark e μ a).run A C).rf =
      (e.F.droot (X.R A)).map (e.F.droot (X.R C)) ((μ a).run A C).rf :=
  (e.rfProps E).rf_map_rf _

theorem extend_y (A B w v g d) :
    ofDual ((X.extend e).Y A B w v g d) = e.F.G.cut (ofDual (X.Y A B w v g d)) :=
  e.F.G.root_cut _

variable {X μ} [SlotAPI] [Horiz.PktAPI]

theorem Base.extend (h : X.Base m c) : (X.extend e).Base m c := by
  simpa using h.map e.plus

theorem Valid.extend (h : X.Valid m c K) : (X.extend e).Valid m c K := by
  simpa using h.map e.plus

theorem MarkValid.extend (h : X.MarkValid μ) :
    (X.extend e).MarkValid (X.extendMark e μ) :=
  h.map e.plus

end

/-! ## Plain spectator -/

section
variable (X : PacketSys S E ι) (N : S.A.N.Obj) (μ : MarkerAct L inc X.W)

@[implicit_reducible]
def amp : PacketSys S E ι :=
  X.push (S.pktAmp E N) (S.pktAmpAction E N)

@[implicit_reducible]
def ampMark : MarkerAct L inc (X.amp N).W :=
  X.pushMark (S.pktAmp E N) (S.pktAmpAction E N) μ

theorem amp_R (A) : (X.amp N).R A = (X.R A).rten (S.A.nb N) := rfl

theorem amp_wall (p A C) :
    (((X.amp N).D p).run A C).rf = ((X.D p).run A C).rf.rten (S.A.nb N).id :=
  (S.A.nb N).rfRten_map_rf _ (S.A.nb_neutral N) _

theorem amp_mark (a A C) :
    ((X.ampMark N μ a).run A C).rf = ((μ a).run A C).rf.rten (S.A.nb N).id :=
  (S.A.nb N).rfRten_map_rf _ (S.A.nb_neutral N) _

theorem amp_y_cut (A B w v g d) :
    ofDual ((X.amp N).Y A B w v g d) =
      (S.A.nb N).fiber.tensRight.cut (ofDual (X.Y A B w v g d)) :=
  (S.A.nb N).fiber.tensRight.root_cut _

theorem amp_y_ofDual (A B w v g d) :
    ofDual ((X.amp N).Y A B w v g d) =
      ofDual (X.Y A B w v g d) ⊗ₛ (⊤ : (S.A.nb N).fiber.Cut) :=
  (X.amp_y_cut ..).trans (Obj.tensRight_cut ..)

theorem amp_y (A B w v g d) :
    (X.amp N).Y A B w v g d =
      X.Y A B w v g d ⊗ᵈ (⊤ : (S.A.nb N).fiber.DCut) :=
  (X.amp_y_ofDual ..).trans (Cut.cross_bot ..).symm

@[implicit_reducible]
def ampDLink : (S.pktAmp E N).DPLink X (X.amp N) :=
  X.pushDLink (S.pktAmp E N) (S.pktAmpAction E N)

theorem ampDLink_mark : (X.ampDLink N).Mark μ (X.ampMark N μ) :=
  X.pushDLink_mark (S.pktAmp E N) (S.pktAmpAction E N) μ

variable {X μ} [SlotAPI]

theorem Base.amp (h : X.Base m c) : (X.amp N).Base m (N.vol * c) :=
  (X.ampDLink N).base (S.pktAmp_compat E N) h

theorem Valid.amp (h : X.Valid m c K) : (X.amp N).Valid m (N.vol * c) K :=
  (X.ampDLink N).valid (S.pktAmp_compat E N) h

theorem MarkValid.amp (h : X.MarkValid μ) :
    (X.amp N).MarkValid (X.ampMark N μ) :=
  (X.ampDLink N).markValid (S.pktAmp_compat E N) (X.ampDLink_mark N μ) h

end
end PacketSys

namespace PlaceEnv.Map.DPLink

/-! ## Reflection along an ordinary extension -/

variable [SlotAPI] [Horiz.PktAPI]
  {X : PacketSys S E ι} {x : PacketSys T E ι} {e : S.Ext T}
  (l : (e.plus.map E).DPLink X x)

include l

theorem reflect_base (h : x.Base m c)
    (good : ∀ A B w v g d, (X.slot A B w).DGood (X.Y A B w v g d)) :
    X.Base m c :=
  l.reflect_base_of_compat (e.plus.packetCompat E) h good

theorem reflect_valid (h : x.Valid m c K)
    (good : ∀ A B w v g d, (X.slot A B w).DGood (X.Y A B w v g d)) :
    X.Valid m c K :=
  l.reflect_valid_of_compat (e.plus.packetCompat E) h good

theorem reflect_markValid {μ : MarkerAct L inc X.W} {μ' : MarkerAct L inc x.W}
    (hm : l.Mark μ μ') (h : x.MarkValid μ') :
    X.MarkValid μ :=
  l.reflect_markValid_of_compat (e.plus.packetCompat E) hm h

end PlaceEnv.Map.DPLink
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD

/-! ## Amplification just for packet laws -/

variable {S : ArithSys} {E : Geo} [SlotAPI]
    {ι : Type*} {R : RDiag S.A (goodPrimes E)}
    {a : ι → ℝ} {y : PacketData ι R} {N : S.A.Bundle}

theorem PacketLaw.rten (h : PacketLaw (S.goodEnv E) (S.relabel E) ι R a y)
    (hx : R.Pre (S.goodEnv E)) (hN : N.Neutral) :
    PacketLaw (S.goodEnv E) (S.relabel E) ι (R.rten N) a
      (fun B w i g d => y B w i g d ⊗ᵈ (⊤ : N.fiber.DCut)) := by
  have c := S.pktAmp_compat E (N.nobj hN)
  have cyl (Z : S.A.Bundle) (U : Z.DCut) : (N.tensRightLink Z).fiber.relCut (ofDual U)
      (ofDual (U ⊗ᵈ (⊤ : N.fiber.DCut))) :=
    (N.fiber.tensRight.root_cut _).trans ((Obj.tensRight_cut ..).trans (Cut.cross_bot ..).symm)
  refine h.transfer c.scales c.compat
    ((S.pktAmp E _).rlink (N.tensRightDLink R) hx (hx.rten hN))
    (fun _ _ _ _ _ => cyl ..) ?_
  intro B w i g d
  change (_ ⊗ᵦ N).Good (ofDual (_ ⊗ᵈ _))
  rw [← (cyl ..).eq]
  exact (N.tensRightLink _).good (h.good ..)

theorem PacketLawOne.rten {a : ℝ} {y}
    (h : PacketLawOne (S.goodEnv E) (S.relabel E) R a y)
    (hx : R.Pre (S.goodEnv E)) (hN : N.Neutral) :
    PacketLawOne (S.goodEnv E) (S.relabel E) (R.rten N) a
      (fun B w g d => y B w g d ⊗ᵈ (⊤ : N.fiber.DCut)) :=
  (h.single.rten hx hN).one ()

end OAI.NumberTheory.BSD
