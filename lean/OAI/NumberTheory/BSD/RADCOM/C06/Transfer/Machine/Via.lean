module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Return
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Scaled
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Trim
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.StrongLinear
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.StrongAction
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Transfer
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine.Passage
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.N
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitAction
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.CoverDiag
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SquareCompare
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Coh Filter Topology

variable {W V : Coh} [W.Coords] [V.Coords] {P : GoodSet} [W.RRegular P] [V.RRegular P]
variable {ι : Type} [UPTheory] {U : Ultrafilter ι} {L : Limit U (fun _ => W) V} [L.RFRegular P]
variable {j : SlotV} {x y : ι → (W.R P).Ob} {s t : ι → W.G.Cut}

lemma CanSend.map (hs : CanSend L j x s) (ht : CanSend L j y t)
    {f} (hf : f :ₒ UP.ob U x ⟶ UP.ob U y)
    (hle : ((ugv W P U j).arr f).map (UP.cut U s) ≤ UP.cut U t) :
    ((V.gv P j).arr ((L.rf P).arr f)).map (viaCut L j x s) ≤ viaCut L j y t := by
  let M := UP.Square.model_map U (fun _ => W.gv P j)
  let a := (((L.rf P).upLink hs.fits).vertex j).g.toLink
  let b := (((L.rf P).upLink ht.fits).vertex j).g.toLink
  have hon : (ugv W P U j).arr f :ₒ a.src ⟶ b.src := by
    have h := (ugv W P U j).arr_on hf
    rw [M.ob hs.fits, M.ob ht.fits] at h
    exact h
  have he := (L.rfSquare P j).natural_canonical M hs.fits ht.fits hf

  have he' := a.arr_eq b hon.src ((V.gv P j).arr_on ((L.rf P).arr_on hf)).src he
  rw [← he', ← hs.cut.transport, ← ht.cut.transport, ← a.cut_map b _ hon]
  exact b.cut_mono hle

variable (D : L.Const) {N N' : W.N.Ob}

abbrev neutralBind (N : W.N.Ob) :
    L.BBind (fun _ => N.widen) (D.n.ob N).widen :=
  D.bind N.widen_property.bundle

abbrev combined (hx : UP.Fits U x) (N : W.N.Ob) : (L.rf P).UPLink :=
  ((L.rf P).upLink hx).rightBind (fun _ => N) (D.n.ob N) (neutralBind D N)

/-- Action iso for V. -/
def viaAct (hx : UP.Fits U x) (N : W.N.Ob) := (combined D hx N).iso

lemma viaAct_iso (hx : UP.Fits U x) (N : W.N.Ob) : (viaAct D hx N).Iso :=
  (combined D hx N).isIso

lemma viaAct_on (hx : UP.Fits U x) (N : W.N.Ob) :
    viaAct D hx N :ₒ
      (L.rf P).ob (UP.ob U (fun i => x i ⋆[W.ract P] N)) ⟶
      (L.rf P).ob (UP.ob U x) ⋆[V.ract P] D.n.ob N :=
  (combined D hx N).iso_on

lemma viaAct_nat (hx : UP.Fits U x) (hy : UP.Fits U y)
    {f : ι → (W.R P).Arr} (hf : ∀ᶠ i in U, f i :ₒ x i ⟶ y i)
    {g} (hg : g :ₒ N ⟶ N') :
    ((L.rf P).arr (UP.arr U f) ⋆[V.ract P] D.n.arr g) ⊚ viaAct D hx N =
      viaAct D hy N' ⊚ (L.rf P).arr (UP.arr U (fun i => f i ⋆[W.ract P] g)) := by
  have hg' : (neutralBind D N).link.Arr (neutralBind D N').link
      (fun _ => g.widen) (D.n.arr g).widen := by
    change (D.bind N.widen_property.bundle).link.Arr (D.bind N'.widen_property.bundle).link _ _
    rw [D.link_bind, D.link_bind]
    exact D.blink_arr _ _ (Arr.widen_on.mpr hg)
  exact ((r_arr L hx hy hf).rightBind
    (X := fun _ => N) (X' := fun _ => N') (Y := D.n.ob N) (Y' := D.n.ob N')
    (a := neutralBind D N) (b := neutralBind D N')
    (u := fun _ => g) (v := D.n.arr g) hg').square

lemma viaAct_cut (hs : CanSend L j x s) (ht : CanSend L j y t)
    (h : ∀ᶠ i in U, y i = x i ⋆[W.ract P] N ∧ t i = s i * (W.νη.ob N).full) :
    ((V.gv P j).arr (viaAct D hs.fits N)).map (viaCut L j y t) =
      viaCut L j x s * (V.νη.ob (D.n.ob N)).full := by
  have hu := UP.ob_congr (h.mono fun _ hi => hi.1)
  have he : ((L.rf P).upLink ht.fits).Arr (combined D hs.fits N) (fun i => (y i).id)
      (viaAct D hs.fits N) := by
    apply Map.UPLink.arr_of_square
    · exact h.mono fun _ hi => ⟨rfl,hi.1⟩
    · rw [(viaAct_on D hs.fits N).src, Map.UPLink.tgt_upLink, hu]
    · rw [Map.UPLink.iso_upLink, UP.arr_id ht.fits, Map.arr_idT]
      rfl
  have hh := ((he.vertex j).eta.map ht.cut)
  have hh' : ((combined D hs.fits N).vertex j).g.Cut
      (fun i => s i * (W.νη.ob N).full)
      (viaCut L j x s * (V.νη.ob (D.n.ob N)).full) := by
    unfold combined
    rw [Map.UPLink.vertex_rightBind, Ultra.BLink.g_mul]
    exact hs.cut.mul (.full _)
  refine hh.unique (hh'.congr ?_)
  filter_upwards [h, ht.host] with i hi hi'
  change _ = ((W.gv P j).arr (y i).id).map (t i)
  rw [← hi.2, Map.arr_idT, Ob.map_id, inf_eq_left.mpr hi']

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Coh Filter Topology

variable {W V : Coh} [W.Coords] [V.Coords] {P : GoodSet} [W.RRegular P] [V.RRegular P]
variable {ι : Type} [UPTheory] {U : Ultrafilter ι} {L : Limit U (fun _ => W) V} [L.RFRegular P]
variable {j : SlotV} {x y : ι → (W.R P).Ob} {s t : ι → W.G.Cut}

variable {J : Coh} [J.Coords] [J.RRegular P] [J.Dense] [J.Trimmed] [RFTransport]
  {D : L.Const} {r : Return D.toStrong J} [r.via.Coords]

/-- A strict lift through the return. -/
structure Leg (P : GoodSet) [W.RRegular P] [V.RRegular P] [J.RRegular P] [L.RFRegular P]
    (r : Return D.toStrong J) [r.via.Coords] where
  lift : (ultrapower U (W.R P)).Map (J.R P)
  [total : lift.Total]
  [pp : lift.PP]
  [linear : lift.Linear KB]
  via_ob (x : _) : (r.via.rf P).ob (lift.ob x) = (L.rf P).ob x
  via_arr (f) : (r.via.rf P).arr (lift.arr f) = (L.rf P).arr f

attribute [instance] Leg.total Leg.pp Leg.linear

variable (P r) in
lemma exists_leg [L.g.Linear KB] : Nonempty (Leg P r) := by
  choose z hz using fun x => r.via.trim_rf_surjective P ((L.rf P).ob x)
  let s : (L.rf P).LiftData (r.via.rf P) := {
    l x := {
      src := z x
      tgt := (r.via.rf P).ob (z x)
      iso := ((r.via.rf P).ob (z x)).id
      dom := by wt
      iso_on := by wt
      isIso := by wt
    }
    tgt := fun _ => hz _
  }
  have h : s.compare.IsId := by
    intro x d
    rw [s.compare_app (by wt)]
    rfl
  exact ⟨⟨s.lift, fun x => h.ob (by wt), fun f => h.arr (by wt) (by wt)⟩⟩

section
variable (e : W.Strong V)

omit [RFTransport] [UPTheory] in
lemma neutral_ob (N : W.N.Ob) :
    e.g.ob (W.νη.ob N) = V.νη.ob (e.n.ob N) :=
  (e.eta_ob N.widen).symm

omit [UPTheory] in
lemma act_n [e.Here] :
    (W.ract P).To (V.ract P) (e.rf P) e.n :=
  e.to_rf_of_widen P _ (fun _ => rfl)

end

namespace Leg
variable (k : Leg P r)

instance : k.lift.LengthPreserving := .of_rk fun x _ => by
  rw [← (r.via.rf P).rk_ob (by wt), k.via_ob, (L.rf P).rk_ob (by wt)]

def send (j : SlotV) (x : ι → (W.R P).Ob) (s : ι → W.G.Cut) : J.G.Cut :=
  Classical.epsilon fun Y =>
    Y ≤ ((J.gv P j).ob (k.lift.ob (UP.ob U x))).full ∧ r.via.g.cut Y = viaCut L j x s

lemma sent (hs : CanSend L j x s) :
    k.send j x s ≤ ((J.gv P j).ob (k.lift.ob (UP.ob U x))).full ∧
    r.via.g.cut (k.send j x s) = viaCut L j x s :=
  Classical.epsilon_spec (Strong.Trim.liftCut (F := r.via) (J.bundle_vertex _ _) (by
    rw [← r.via.ob_vertex_rf, k.via_ob]
    exact hs.visible))

lemma send_map (hs : CanSend L j x s) (ht : CanSend L j y t)
    {f} (hf : f :ₒ UP.ob U x ⟶ UP.ob U y)
    (hle : ((ugv W P U j).arr f).map (UP.cut U s) ≤ UP.cut U t) :
    ((J.gv P j).arr (k.lift.arr f)).map (k.send j x s) ≤ k.send j y t := by
  obtain ⟨ls,es⟩ := k.sent hs
  obtain ⟨lt,et⟩ := k.sent ht
  rwₒ [← r.via.g.cut_le_cutT _ lt, r.via.g.cut_mapT, es, et, ← r.via.arr_gv_rf, k.via_arr]
  exact hs.map ht hf hle

omit [r.via.Coords] [RFTransport] in
private lemma out_ob (N : W.N.Ob) : r.via.n.ob (r.up.n.ob N) = D.n.ob N :=
  Ob.widen_injective (r.out.c_ob _)

omit [r.via.Coords] [RFTransport] in
private lemma out_arr (g : W.N.Arr) : r.via.n.arr (r.up.n.arr g) = D.n.arr g :=
  Arr.widen_injective (r.out.c_arr _)

def act (hx : UP.Fits U x) (N : W.N.Ob) :=
  (r.via.rf P).liftArr
    (k.lift.ob (UP.ob U (fun i => x i ⋆[W.ract P] N)))
    (k.lift.ob (UP.ob U x) ⋆[J.ract P] r.up.n.ob N) (viaAct D hx N)

lemma via_act (hx : UP.Fits U x) (N) :
    (r.via.rf P).arr (k.act hx N) = viaAct D hx N := by
  apply Sheet.Map.arr_liftArrT
  rw [(act_n r.via).ob, out_ob, k.via_ob, k.via_ob]
  exact viaAct_on ..

lemma act_on (hx : UP.Fits U x) (N) :
    k.act hx N :ₒ k.lift.ob (UP.ob U (fun i => x i ⋆[W.ract P] N)) ⟶
      k.lift.ob (UP.ob U x) ⋆[J.ract P] r.up.n.ob N := by
  unfold act
  wt

lemma act_iso (hx : UP.Fits U x) (N) : (k.act hx N).Iso := by
  rw [← (r.via.rf P).iso_arr_iffT, k.via_act]
  exact viaAct_iso ..

variable {N N' : W.N.Ob}

lemma act_nat (hx : UP.Fits U x) (hy : UP.Fits U y)
    {f : ι → (W.R P).Arr} (hf : ∀ᶠ i in U, f i :ₒ x i ⟶ y i)
    {g} (hg : g :ₒ N ⟶ N') :
    (k.lift.arr (UP.arr U f) ⋆[J.ract P] r.up.n.arr g) ⊚ k.act hx N =
      k.act hy N' ⊚ k.lift.arr (UP.arr U (fun i => f i ⋆[W.ract P] g)) := by
  have hs := k.act_on hx N
  have hs' := k.act_on hy N'
  have hf' := UP.arr_on hf
  have hf'' : UP.arr U (fun i => f i ⋆[W.ract P] g) :ₒ
      UP.ob U (fun i => x i ⋆[W.ract P] N) ⟶ UP.ob U (fun i => y i ⋆[W.ract P] N') :=
    UP.arr_on (hf.mono fun i hi => by wt)
  rwₒ [← (r.via.rf P).arr_injT, Sheet.Map.arr_compT, Sheet.Map.arr_compT,
    (act_n _).arr, out_arr, k.via_act, k.via_act, k.via_arr, k.via_arr]
  exact viaAct_nat D hx hy hf hg

lemma act_cut (hs : CanSend L j x s) (ht : CanSend L j y t)
    (h : ∀ᶠ i in U, y i = x i ⋆[W.ract P] N ∧ t i = s i * (W.νη.ob N).full) :
    ((J.gv P j).arr (k.act hs.fits N)).map (k.send j y t) =
      k.send j x s * (J.νη.ob (r.up.n.ob N)).full := by
  obtain ⟨ls,es⟩ := k.sent hs
  obtain ⟨lt,et⟩ := k.sent ht
  have hon := (J.gv P j).arr_on (k.act_on hs.fits N)
  rw [← UP.ob_congr (h.mono fun _ hi => hi.1), J.ob_gv_star] at hon
  change (_ :ₒ _ ⟶ _ * J.νη.ob (r.up.n.ob N)) at hon
  rwₒ [← r.via.g.cut_injT _ (Cut.mul_le_full ls le_rfl), r.via.g.cut_mapT, et,
    ← r.via.arr_gv_rf, k.via_act, r.via.g.cut_mul, es, r.via.g.cut_full,
    neutral_ob, out_ob]
  exact viaAct_cut D hs ht h

variable [r.back.Coords]

open scoped Classical in
def machine : Machine W P U where
  F := (r.back.rf P).comp k.lift
  act x N := if hx : UP.Fits U x then
    (r.back.rf P).arr (k.act hx N) else (0 : (W.R P).Ob).id
  Good := CanSend L
  send j x s := r.back.g.cut (k.send j x s)

lemma machine_act (hx : UP.Fits U x) (N) :
    k.machine.act x N = (r.back.rf P).arr (k.act hx N) := dite_eq_left hx

lemma machine_send : k.machine.SendLaw := by
  intro j x y s t hs ht f hf hle
  change ((W.gv P j).arr ((r.back.rf P).arr (k.lift.arr f))).map
    (r.back.g.cut (k.send j x s)) ≤ r.back.g.cut (k.send j y t)
  have ls := (k.sent hs).1
  rwₒ [r.back.arr_gv_rf, ← r.back.g.cut_mapT]
  exact r.back.g.cut_mono (k.send_map hs ht hf hle)

lemma machine_actLaws (pins : Set W.N.Arr)
    (hp : ∀ g ∈ pins, r.back.n.arr (r.up.n.arr g) = g) : k.machine.ActLaws pins := by
  have ho : ∀ {N : W.N.Ob}, N.id ∈ pins → r.back.n.ob (r.up.n.ob N) = N := by
    intro N hn
    simpa using congrArg Arr.src (hp _ hn)
  constructor
  · intro N x hn hx
    rw [k.machine_act hx]
    have ht := (r.back.rf P).arr_on (k.act_on hx N)
    rw [(act_n _).ob, ho hn] at ht
    exact ht
  · intro N x _ hx
    rw [k.machine_act hx]
    exact (r.back.rf P).iso_arrT (k.act_iso ..)
  · intro N N' g x y f _ _ hpg hg hx hy hf
    rw [k.machine_act hx, k.machine_act hy]
    have he := congrArg (r.back.rf P).arr (k.act_nat hx hy hf hg)
    have hs := k.act_on hx N
    have hs' := k.act_on hy N'
    have hf' := UP.arr_on hf
    have hf'' : UP.arr U (fun i => f i ⋆[W.ract P] g) :ₒ
        UP.ob U (fun i => x i ⋆[W.ract P] N) ⟶ UP.ob U (fun i => y i ⋆[W.ract P] N') :=
      UP.arr_on (hf.mono fun i hi => by wt)
    rwₒ [Sheet.Map.arr_compT, Sheet.Map.arr_compT, (act_n _).arr, hp _ hpg] at he
    exact he
  · intro N j x y s t hn hs ht h
    change CanSend L _ _ _ at hs ht
    rw [k.machine_act hs.fits]
    have he := congrArg r.back.g.cut (k.act_cut hs ht h)
    have ls := (k.sent hs).1
    have lt := (k.sent ht).1
    have hon := k.act_on hs.fits N
    rw [← UP.ob_congr (h.mono fun _ hi => hi.1)] at hon
    rwₒ [Sheet.Map.cut_mapT, ← r.back.arr_gv_rf, r.back.g.cut_mul, r.back.g.cut_full,
      neutral_ob, ho hn] at he
    exact he

variable {E : Curve} {C : Controls E} {axes : Finset ℕ} {q : ι → PacketRF W P E}
  {a : ι → ℝ} {c : ℝ}

def raw (q : ι → PacketRF W P E) : PacketRF J P E where
  toWallRep := (WallRep.ultra U (fun i => (q i).toWallRep)).map k.lift
  cut A B w v g b :=
    k.send (.slot B w) (fun i => (q i).X A) (fun i => (q i).cut A B w v g b)

lemma run (q : ι → PacketRF W P E) : k.machine.run q = (k.raw q).map r.back := rfl

variable [FreeUl U] [L.Here] [D.Coords] [RFUITheory.{0}] [PacketRF.Pricing]

omit [r.back.Coords] in
private lemma via_raw (hd : Detects C) (h : Controlled C U axes q a c) :
    ∃ p : Passage L h, (k.raw q).map r.via = p.out := by
  let p : Passage L h := {
    cut := ((k.raw q).map r.via).cut
    linked hA hv B w g b := by
      have hs := h.canSend hd D hA hv B w g b
      change Map.UPLink.Cut _ _ (r.via.g.cut (k.send _ _ _))
      rw [(k.sent hs).2]
      exact hs.cut
  }
  refine ⟨p, ?_⟩
  apply PacketRF.ext
  · exact funext fun _ => k.via_ob _
  · exact funext fun _ => funext fun _ => k.via_arr _
  · rfl

variable [PacketRF.Transport] [JetLaw]

lemma result (hd : Detects C) (h : Controlled C U axes q a c) : k.machine.Result q axes c := by
  have ht : (k.raw q).Typed axes := {
    wall := (h.wall.map k.lift).laws.typed
    le := fun hA hv B w g b => (k.sent (h.canSend hd D hA hv B w g b)).1
  }
  obtain ⟨p,he⟩ := k.via_raw hd h
  have hb := (PacketRF.Transport.basic_map_iff r.via ht).mp (he.symm ▸ p.basic D hd)
  refine ⟨fun _ _ hA hv B w g b => h.canSend hd D hA hv B w g b, ?_, ?_, ?_⟩
  · rw [k.run]
    exact (PacketRF.Transport.basic_map_iff r.back ht).mpr hb
  · intro htri
    have t : (WallRep.ultra U (fun i => (q i).toWallRep)).Triangle axes := by
      intro i j hi hj hij
      apply WallRep.triangleAt_intro false hi hj
      intro n u hu hu₀ hu₁ _ _ _ h₁ h₂ h₃
      exact h.ulaws.im_le_sup (WallRep.valid_triWidth false hi hj) h₁ h₂ h₃
        (htri.mono fun _ ht => ht hi hj hij n hu hu₀ hu₁)
    exact t.map k.machine.F
  · intro b _ hvalid hle
    rw [k.run, PacketRF.Transport.price_map r.back hb hvalid,
      ← PacketRF.Transport.price_map r.via hb hvalid, he]
    exact p.price D hvalid hle

lemma laws (hd : Detects C) (pins : Set W.N.Arr)
    (hp : ∀ g ∈ pins, r.roundtrip.c.arr g.widen = g.widen) :
    k.machine.Laws C pins where
  send := k.machine_send
  act := k.machine_actLaws pins fun _ hg =>
    Arr.widen_injective ((r.roundtrip_eq.c_arr _).trans (hp _ hg))
  result h := k.result hd h

end Leg
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Coh Filter

public theorem machineTheory
    [UPTheory] [Limit.Theory.{0}] [Limit.DiagTheory.{0}] [ReturnTheory.{0}] [CoordTheory]
    [RLimitTheory.{0}] [JetLaw] [PacketRF.Transport] [PacketRF.Pricing] :
    MachineTheory where
  facility W _ _ _ _ _ _ P _ E _ := by
    obtain ⟨C,hd⟩ := exists_detects E
    refine ⟨C, ?_⟩
    intro ι U _ pins _
    obtain ⟨V,_,⟨L⟩⟩ := Limit.Theory.exists_limit U (fun _ => W)
    let D := L.const
    obtain ⟨vh,hl⟩ := L.exists_here
    let := vh.here
    have : L.Here := hl
    obtain ⟨vc,hvc⟩ := CoordTheory.push_more D.toStrong
    let := vc.coords
    have : D.Coords := hvc
    have : L.g.Linear KB := D.linear_iff.mp (show D.Coords from hvc).toLinear
    have : V.Scaled := D.scaled
    have : V.TorComplete := L.torComplete
    have : L.RFRegular P := RLimitTheory.regular_limit L
      (fun p => (L.place p).toLines) D.toStrong P
    have hpin : ∀ᶠ f in W.near, ∀ g : pins, f.c.arr g.val.widen = g.val.widen :=
      W.near_forall fun _ => W.near_c_arr _
    obtain ⟨J, _, _, _, r, hr, hp⟩ := ReturnTheory.returns L D ((near_coords W).and hpin)
    have : J.TorComplete := r.via.trim_torComplete_iff.mp inferInstance
    obtain ⟨jc,hu,hv,hb⟩ := r.exists_coords
    let := jc.coords
    have : r.up.Coords := hu
    have : r.via.Coords := hv
    have : r.back.Coords := hb
    have : J.Scaled := r.up.scaled
    obtain ⟨k⟩ := exists_leg P r
    exact ⟨k.machine, k.laws hd pins (fun g hg => hp ⟨g,hg⟩)⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
