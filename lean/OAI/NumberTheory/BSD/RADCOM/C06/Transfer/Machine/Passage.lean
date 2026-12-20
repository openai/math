module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Passage
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DiagHere
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.DiagPlace
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Coh Filter Topology

variable {W V : Coh} [W.Coords] [V.Coords] {P : GoodSet} [W.RRegular P] [V.RRegular P]
variable {ι : Type} [UPTheory] {U : Ultrafilter ι} (L : Limit U (fun _ => W) V) [L.RFRegular P]
variable {E : Curve} {C : Controls E} {s : Finset ℕ} {q : ι → PacketRF W P E}
  {a : ι → ℝ} {c : ℝ} {A : HMat ℕ} {v : QRow ℕ} {m : Wall ℤ}

lemma r_arr {x y : ι → (W.R P).Ob} (hx : UP.Fits U x) (hy : UP.Fits U y)
    {f : ι → (W.R P).Arr} (hf : ∀ᶠ i in U, f i :ₒ x i ⟶ y i) :
    ((L.rf P).upLink hx).Arr ((L.rf P).upLink hy) f ((L.rf P).arr (UP.arr U f)) := by
  have hon := (L.rf P).arr_on (UP.arr_on hf)
  exact Map.UPLink.arr_of_square hf hon.src (by
    rw [Map.UPLink.iso_upLink, Map.UPLink.iso_upLink, ← hon.src, ← hon.tgt]
    simp)

omit [W.Coords] [V.Coords] in
lemma g_lat (l : L.g.UPLink) : LatPass U l.Cut where
  le h := h.mono
  inf h := h.inf
  sup h := h.sup

namespace Controlled

omit [UPTheory] in
lemma ulaws (h : Controlled C U s q a c) :
    WallRep.ULaws U (fun i => (q i).toWallRep) (.rat s) where
  toELaws := .of_eventually (h.basic.mono fun _ h => h.wall.laws)
  closed := WallDom.rat_closed _
  fits := h.fits

lemma wall (h : Controlled C U s q a c) :
    (WallRep.ultra U (fun i => (q i).toWallRep)).IsRat s c where
  laws := h.ulaws.laws
  cover := h.ulaws.cover (.of_eventually (h.basic.mono fun _ h => h.wall.cover))
  rk hA := WallRep.ultra_rk ((h.lim.mul_const _).congr'
    (h.basic.mono fun _ h => (h.wall.rk hA).symm))

end Controlled

/-- Data for an output packet. Objects and wall arrows are exact ultralimits.
Cut transport is required only within the window. -/
structure Passage (h : Controlled C U s q a c) where
  cut : HMat ℕ → Box → ℝ → QRow ℕ → E.dyadic → ℝ → V.G.Cut
  linked {A : _} {v : _} (hA : (WallDom.rat s).Valid A) : PacketRow s v → ∀ B w g b,
    (((L.rf P).upLink (h.fits hA)).vertex (.slot B w)).g.Cut
      (fun i => (q i).cut A B w v g b) (cut A B w v g b)

namespace Passage
variable {L} {h : Controlled C U s q a c} (p : Passage L h)

def out : PacketRF V P E where
  toWallRep := (WallRep.ultra U (fun i => (q i).toWallRep)).map (L.rf P)
  cut := p.cut

/-! Canonical links at each width -/

include p

abbrev link (_ : Passage L h) (hA : (WallDom.rat s).Valid A) := (L.rf P).upLink (h.fits hA)

abbrev slot (hA : (WallDom.rat s).Valid A) (B w) := (p.link hA).vertex (.slot B w)

lemma d (hA : (WallDom.rat s).Valid A) (hm : (WallDom.rat s).Step m) :
    (p.link hA).Arr (p.link (hA.step hm)) (fun i => (q i).d m A) (p.out.d m A) :=
  r_arr L _ _ (h.ulaws.on hA hm)

lemma into (hA : (WallDom.rat s).Valid A) (hm : (WallDom.rat s).Step m) :
    (p.link (hA.back hm)).Arr (p.link hA) (fun i => (q i).into m A) (p.out.into m A) :=
  r_arr L _ _ (h.basic.mono fun _ hi => hi.wall.laws.into (WallDom.rat_closed _) hA hm)

omit p [UPTheory] in
private lemma step {t : ℝ} (hv : PacketRow s v) (ht : RatReal t) (hn : 0 ≤ t) :
    (WallDom.rat s).Step (⟨v,0,t⟩ : Wall ℤ) := by
  refine ⟨?_,ht,hn⟩
  change (WallDom.rat s).Ray v
  cases hv with
  | axis hi => exact WallDom.ray_unitRow _ hi
  | pair hi hj hij hz =>
    rcases hz with rfl | rfl
    · simpa using WallDom.ray_unitRow_add false hi hj
    · simpa [sub_eq_add_neg] using WallDom.ray_unitRow_sub false hi hj hij

variable [L.Here] {r : Nat.Primes} {d : ℝ}

omit p [W.Coords] [V.Coords] [L.Here] in
private lemma t_lat (x : L.TLink) : LatPass U x.Cut where
  le h := h.mono
  inf h := h.inf
  sup h := h.sup

lemma spec (r : Nat.Primes) (hd : 0 ≤ d) (hA : (WallDom.rat s).Valid A) (hv : PacketRow s v)
    (B w g b) :
    ((L.place r).red hd (p.slot hA B w)).Cut
      (fun i => (q i).spec r d A B w v g b) (p.out.spec r d A B w v g b) :=
  (L.place r).spec hd _ (p.linked hA hv B w g b)

variable (D : L.Const) [D.Coords]
include D

omit p in
lemma project (hd : 0 ≤ d) (S : Zone r) (a : L.BLink) :
    ((L.place r).red hd a).Arr ((L.place r).red hd a)
      (fun i => W.project S ((W.place r).red d (a.src i)))
      (V.project S ((V.place r).red d a.tgt)) := by
  have hx := D.const_isT_red (L.place r).toLines hd W.bundle_one
  rw [D.blink_one] at hx
  have he := hx.arr hx (W.project_on S ((W.place r).red d 1))
  rw [D.project S ((W.place r).local_red hd 1), ← hx.tgt] at he
  have hh : ((L.place r).red hd 1).Arr _
      (fun _ => W.project S ((W.place r).red d 1))
      (V.project S ((V.place r).red d 1)) := he
  have hh' := hh.mulRight (Ultra.BLink.Arr.id a)
  simp_rw [← (L.place r).toLines.red_mul, one_mul,
    ← W.project_left S ((W.place r).local_red hd 1),
    ← V.project_left S ((V.place r).local_red hd 1),
    ← Place.red_mul, one_mul] at hh'
  exact hh'

variable [FreeUl U] [RFUITheory.{0}]

private lemma packet (hA : (WallDom.rat s).Valid A) (hp : A.PosDefOn s) (hv : PacketRow s v) :
    (p.out.rf A).IsRFPacket P (A.span s v) (p.out.packet A v) := by
  have ha := h.basic.mono fun _ hi => hi.packet hA hp hv
  refine ⟨fun B w => ?_, fun {r} hr {_} hd B w => ?_,
    fun B r u v g b => ?_, fun B C w g b => ?_, ?_⟩
  · exact (g_lat L (p.slot hA B w).g).fan (.bot _) (.full _) (p.linked hA hv B w)
      (ha.mono fun _ hi => hi.fan B w)
  · exact (t_lat ((L.place r).red hd (p.slot hA B w))).fan
      (.bot _) (.full _) (p.spec r hd hA hv B w) (ha.mono fun _ hi => hi.spec_fan hr hd B w)
  · exact (((p.link hA).vertex_edge (.slot B ⟨r,u,v⟩)).eta.map (p.linked hA hv B u g b)).mono
      (p.linked hA hv B v g b) (ha.mono fun _ hi => hi.map_rad B r u v g b)
  · exact (((p.link hA).vertex_edge (.res B C w)).eta.map (p.linked hA hv B w g b)).mono
      (p.linked hA hv C w g b) (ha.mono fun _ hi => hi.map_res B C w g b)
  · intro r d B C n hr hd hal hn S g g' hm w b
    have hc := RFUITheory.cross (L := L) (p.link hA).coverRF
      (V.isRF _).toWeakRF hr hd hal.cross (L.place r).toLines
      (.of_forall fun i => (W.isRF _).isCross hr hd hal.cross) w
    exact ((hc.comp (project D hd S (p.slot hA B w))).map (p.spec r hd hA hv B w g b)).mono
      (p.spec r hd hA hv C w g' b) (ha.mono fun _ hi => hi.map_cross hr hd hal hn hm w b)

lemma laws : p.out.Laws s c where
  wall := h.wall.map _
  le hA hv B w g b := (p.linked hA hv B w g b).le_full
  packet := p.packet D
  map_wall hA hm hv B w g b :=
    ((((p.d hA hm).vertex (.slot B w)).eta).map (p.linked hA hv B w g b)).mono
      (p.linked (hA.step hm) hv B w g b)
      (h.basic.mono fun _ hi => hi.map_wall hA hm hv B w g b)
  inf {A v t} hA hp hv ht hn hle B w g := by
    have he := ((p.into hA (step hv ht hn)).vertex (.slot B w)).eta
    have hm := (p.linked hA hv B w g (A.span s v - t)).inf he.im
    exact (g_lat L _).eq hm (.bot _) (h.basic.mono fun _ hi => hi.inf hA hp hv ht hn hle B w g)
  inf_spec {A v t} hA hp hv ht hn hle {r _} hr hd B w g := by
    have he := ((p.into hA (step hv ht hn)).vertex (.slot B w)).red (L.place r).toLines hd
    have hm := (p.spec r hd hA hv B w g (A.span s v - t)).inf he.im
    exact (t_lat _).eq hm (.bot _)
      (h.basic.mono fun _ hi => hi.inf_spec hA hp hv ht hn hle hr hd B w g)
  fam hA hp hd B w :=
    (g_lat L (p.slot hA B w).g).fanFam (.bot _) (.full _)
      (fun _ hi => p.linked hA (.axis hi) B w)
      (h.basic.mono fun _ hi => hi.fam hA hp hd B w)
  pair {A _ _ z} hA hp hd hi hj hij hz B w g g' {b b'} hb hb' :=
    (p.linked hA (.pair hi hj hij hz) B w (g + z • g') (b+b')).mono
      ((p.linked hA (.axis hi) B w g b).sup (p.linked hA (.axis hj) B w g' b'))
      (h.basic.mono fun _ h => h.pair hA hp hd hi hj hij hz B w g g' hb hb')

end Passage

/-- Controls detect qualitative basicness. -/
def Detects (C : Controls E) : Prop :=
  ∀ {Z : Coh} [Z.Coords] {P : GoodSet} [Z.RRegular P] {k : PacketRF Z P E} {s c},
    k.Laws s c →
    (∀ r : GridTest E, .grid r ∈ C.tests s →
      Z.Reg (k.S r.A r.B r.B.mass) (k.gridCut s r)) →
    k.Basic s c

omit [UPTheory] in
lemma exists_detects [PacketRF.Pricing] (E : Curve) : ∃ C : Controls E, Detects C := by
  choose R hcnt hv hk using PacketRF.Pricing.controls E
  let C : Controls E := {
    tests := fun s => PRTest.grid '' R s
    countable := fun s => (hcnt s).image _
    valid := by rintro s _ ⟨r,hr,rfl⟩; exact hv s r hr
  }
  exact ⟨C, fun hl hr => hk _ hl (fun r h => hr r ⟨r,h,rfl⟩)⟩

namespace Passage
variable {L} {h : Controlled C U s q a c} (p : Passage L h)

lemma grid {r : GridTest E} (hr : r.Valid s) :
    (p.slot hr.valid r.B r.B.mass).g.Cut (fun i => (q i).gridCut s r) (p.out.gridCut s r) := by
  let lat := g_lat L (p.slot hr.valid r.B r.B.mass).g
  unfold PacketRF.gridCut PacketGrid.ker kerSet
  refine lat.rel_fmeet (.full _) (fun g _ => ?_)
  unfold PacketGrid.cell cellKer
  refine lat.rel_fjoin (.bot _) (fun j _ => p.linked hr.valid (hr.row _ j.property) _ _ _ _)

lemma grid_price [PacketRF.Pricing] {r : GridTest E} (hr : r.Valid s) {t}
    (ht : ∀ᶠ i in U, (q i).gridPrice s r ≤ t) :
    V.Reg (p.out.S r.A r.B r.B.mass) (p.out.gridCut s r) ∧ p.out.gridPrice s r ≤ t := by
  let x := p.slot hr.valid r.B r.B.mass
  have hboth := x.lower_bound (p.grid hr) (h.basic.mono fun _ hi => hi.reg_gridCut hr)
    (x.d.sub_const t) (ht.mono fun _ hi => sub_le_comm.mp hi)
  exact ⟨hboth.1, sub_le_comm.mp hboth.2⟩

variable (D : L.Const) [D.Coords]
include D

lemma basic [FreeUl U] [L.Here] [PacketRF.Pricing] [RFUITheory.{0}]
    (hd : Detects C) : p.out.Basic s c := by
  apply hd (p.laws D)
  intro r hr
  obtain ⟨_,ht⟩ := h.bdd _ hr
  exact (p.grid_price (C.valid hr) ht).1

lemma db_tendsto [JetLaw] {r : DBTest E} (hr : r.Valid s) :
    Tendsto (fun i => (q i).dbPrice r) U (𝓝 (p.out.dbPrice r)) := by
  let x := (p.slot hr.valid r.B r.w).g
  let y := D.link (W.η.ob (W.unary 0 r.c))
  have yt : y.tgt = V.η.ob (V.unary 0 r.c) := by
    change D.g.ob _ = _
    rw [← D.eta_ob, D.unary]
  have fullY : y.Cut (fun _ => (W.η.ob (W.unary 0 r.c)).full)
      (V.η.ob (V.unary 0 r.c)).full := by rw [← yt]; exact .full y
  have jetY (g z) : y.Cut (fun _ => W.jet E 0 r.c g z) (V.jet E 0 r.c g z) := by
    rw [← D.map_jet]
    exact D.link_cut (W.reg_jet _ _ _ _ _).le
  have ker (B) : x.Cut (fun i => (W.η.arr (((q i).rf r.A).res r.B B r.w)).ker)
      (V.η.arr ((p.out.rf r.A).res r.B B r.w)).ker :=
    ((p.link hr.valid).vertex_edge (.res r.B B r.w)).eta.ker
  have hc : (x * y).Cut (fun i => (q i).dbCut r) (p.out.dbCut r) := by
    unfold PacketRF.dbCut
    refine (g_lat L _).rel_fmeet ((ker _).mul fullY) (fun t _ => ?_)
    exact (((ker _).sup (p.linked hr.valid hr.row r.B r.w t.g t.y)).mul fullY).sup
      ((Map.UPLink.Cut.full x).mul (jetY _ _))
  have rk := (x * y).rk
  rw [Map.UPLink.tgt_mul, yt] at rk
  exact rk.sub hc.len

lemma price [JetLaw] [PacketRF.Pricing] {r : PRTest E} (hr : r.Valid s) {t}
    (ht : ∀ᶠ i in U, (q i).price s r ≤ t) : p.out.price s r ≤ t := by
  cases r with
  | grid => exact (p.grid_price hr ht).2
  | db => exact le_of_tendsto (p.db_tendsto D hr) ht

end Passage

open scoped Classical

def viaCut (j : SlotV) (x : ι → (W.R P).Ob) (t : ι → W.G.Cut) : V.G.Cut :=
  if hx : UP.Fits U x then (((L.rf P).upLink hx).vertex j).g.cut t else ⊥

variable {L} {j : SlotV} {x : ι → (W.R P).Ob} {t : ι → W.G.Cut}

lemma viaCut_spec (hx : UP.Fits U x)
    (ht : ∀ᶠ i in U, t i ≤ ((W.gv P j).ob (x i)).full) :
    (((L.rf P).upLink hx).vertex j).g.Cut t (viaCut L j x t) := by
  rw [viaCut, dite_eq_left hx]
  exact ⟨ht,rfl⟩

structure CanSend (L : Limit U (fun _ => W) V) [L.RFRegular P]
    (j : SlotV) (x : ι → (W.R P).Ob) (t : ι → W.G.Cut) : Prop where
  fits : UP.Fits U x
  host : ∀ᶠ i in U, t i ≤ ((W.gv P j).ob (x i)).full
  visible : V.Visible ((V.vertex P j).ob ((L.rf P).ob (UP.ob U x))) (viaCut L j x t)

lemma CanSend.cut (ht : CanSend L j x t) :
    (((L.rf P).upLink ht.fits).vertex j).g.Cut t (viaCut L j x t) :=
  viaCut_spec ht.fits ht.host

lemma Controlled.canSend [FreeUl U] [L.Here] [PacketRF.Pricing] [RFUITheory.{0}]
    (h : Controlled C U s q a c) (hd : Detects C) (D : L.Const) [D.Coords]
    (hA : (WallDom.rat s).Valid A) (hv : PacketRow s v) (B w g b) :
    CanSend L (.slot B w) (fun i => (q i).X A) (fun i => (q i).cut A B w v g b) := by
  let p : Passage L h := {
    cut A B w v g b := viaCut L (.slot B w) (fun i => (q i).X A) (fun i => (q i).cut A B w v g b)
    linked hA hv B w g b := viaCut_spec (h.fits hA)
      (h.basic.mono fun _ hi => hi.le hA hv B w g b)
  }
  exact ⟨h.fits hA, (p.linked hA hv _ _ _ _).host, (p.basic D hd).visible hA hv B w g b⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
