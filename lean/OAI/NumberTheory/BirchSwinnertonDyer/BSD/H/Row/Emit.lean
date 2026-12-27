module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pulse.Ports
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Eliminate

/-!
# Realize rank morphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat hiding pull pull_one
open Flat _root_.Filter Filter Topology Band Plane
open scoped Classical

variable {J K : Type} [Field K] {m : Hub J K}
  {A B C D : Shape J}

namespace Pulse

variable {r : Pulse m} {g : Lot J}

/-- Frayed source data. -/
structure Send (r : Pulse m) (g : Lot J) where
  {row : Shape J}
  {key : Shape J}
  F : Col m key
  mat : Mat row key K
  good : Frayed r.axis g (span F mat)

/-- Aligned target data, plus the partner as explicit matrix. -/
structure Get (r : Pulse m) (g : Lot J) where
  {row : Shape J}
  {key : Shape J}
  F : Col m key
  mat : Mat row key K
  actual : Plane m row
  opp : Opp r.axis g actual (span F mat)

section

variable (X : r.Send g) (Y : r.Get g)

def Send.band (X : r.Send g) := sheet (span X.F X.mat)
def Get.band (Y : r.Get g) := sheet Y.actual

theorem Send.ready : Ready r.axis g X.band := X.good.ready
theorem Get.ready : Ready r.axis g Y.band := Y.opp.aligned.frayed.ready

/-- Normalization by lot size. -/
def credit (r : Pulse m) (g : Lot J) := m.pay (-tariff g.val r.d)

def Send.signal := r.credit g • X.mat
def contract (L : Mat Y.row X.row K) := Y.mat.tr ◆ L ◆ X.signal


variable {L : Mat Y.row X.row K}

theorem bid_contract :
    r.bid Y.F X.F (contract X Y L) =
      rate r.axis g.val r.d (act L (span X.F X.mat)) (span Y.F Y.mat) := by
  rw [bid, contract, Send.signal,credit,mm_smul,mm_smul,
    ← neg_add_cancel (tariff g.val r.d),(m.pays_pay _).w_smul,
    ← rate_rev r.pos,act_span,rate_span r.pos]
  rfl

theorem finite_contract (h : m.Limited L) :
    r.FiniteBid Y.F X.F (contract X Y L) := by
  constructor
  rw [bid_contract]
  exact (X.good.full.good.act Y.opp.fits h).finite Y.opp.right r.pos

theorem val_contract (h : m.Limited L) :
    r.val Y.F X.F (contract X Y L) = earnings r.axis g r.d X.band L Y.band := by
  rw [Send.band,Get.band,Y.opp.earnings_eq X.good h r.pos,val,bid_contract,Q]

theorem contract_smul (t : J → K) :
    contract X Y (t • L) = t • contract X Y L := by simp [contract]

def Send.add (Z : r.Send g) : r.Send g :=
  ⟨X.F.sum Z.F,bidi X.mat Z.mat,by rw [← sum_span]; exact X.good.sum Z.good⟩

def Get.add (W : r.Get g) : r.Get g :=
  ⟨Y.F.sum W.F,bidi Y.mat W.mat,Y.actual.sum W.actual,
    by rw [← sum_span]; exact Y.opp.sum W.opp⟩


variable (Z : r.Send g) (W : r.Get g)

theorem Send.band_add : (X.add Z).band = blockSum X.band Z.band := by
  simp [band,add,← sum_span,sheet_sum]

theorem Get.band_add : (Y.add W).band = blockSum Y.band W.band := sheet_sum ..

theorem contract_block (c : Mat Y.row Z.row K) (b : Mat W.row X.row K) :
    contract (X.add Z) (Y.add W) (block L c b 0) =
      block (contract X Y L) (contract Z Y c) (contract X W b) 0 := by
  unfold contract Send.signal
  change (bidi Y.mat W.mat).tr ◆ block L c b 0 ◆ (r.credit g • bidi X.mat Z.mat) =
    (block _ _ _ _ : Mat (_+_) (_+_) K)
  apply ext_rows <;> apply ext_cols <;> simp


theorem contract_residual {b : Mat W.row X.row K} {c : Mat Y.row Z.row K}
    (h : m.Limited L) (hb : m.Limited b) (hc : m.Limited c) :
    r.oldResidual Y.F X.F W.F Z.F (contract X Y L) (contract X W b) (contract Z Y c) =
      earnings r.axis g r.d (blockSum X.band Z.band) (block L c b 0) (blockSum Y.band W.band) -
        earnings r.axis g r.d X.band b W.band -
        earnings r.axis g r.d Z.band c Y.band := by
  unfold oldResidual
  refine congrArg₂ _ (congrArg₂ _ ?_ (val_contract _ _ hb)) (val_contract _ _ hc)
  rw [← contract_block, ← Send.band_add, ← Get.band_add]
  exact val_contract (X.add Z) (Y.add W) (h.block hc hb (m.limited_zero ..))

end

/-- Source equations. -/
structure Draw (r : Pulse m) (g : Lot J) (u : Band m A) where
  x : r.Send g
  w : r.Get g
  i : Mat x.row A K
  p : Mat A x.row K
  b : Mat w.row x.row K
  aux : Mat x.row w.row K
  parts : m.Parts i b p aux
  eq : pull i x.band = u


/-- Target discards, then restriction to output. -/
structure Pay (r : Pulse m) (g : Lot J) (v : Band m B) where
  {temp : Shape J}
  {extra : Shape J}
  y : r.Get g
  z : r.Send g
  q : Mat temp y.row K
  j : Mat y.row temp K
  c : Mat y.row z.row K
  aux : Mat z.row y.row K
  parts : m.Parts c q aux j
  into : Mat temp B K
  rem : Mat extra temp K
  split : m.Split into rem
  eq : pull into (push q y.band) = v

variable {u : Band m A} {v : Band m B} (x : r.Draw g u) (y : r.Pay g v)

theorem drawable (h : Ready r.axis g u) : Nonempty (r.Draw g u) := by
  obtain ⟨T,p,hp,e⟩ := h.out
  induction p with
  | _ F M =>
    let X : r.Send g := ⟨F,M,hp⟩
    let W : r.Get g := ⟨m.here T,1,base m T,Opp.origin hp.fits.right⟩
    exact ⟨X,W,_,_,_,_,m.parts_left A T,e⟩


theorem payable (h : Ready r.axis g v) : Nonempty (r.Pay g v) := by
  obtain ⟨T,p,hp,e⟩ := h.out
  obtain ⟨D,q,⟨q',hq⟩,rfl⟩ := hp.out
  rw [← (m.split_right ..).pushes] at e
  induction q' with
  | _ F M =>
    let Y : r.Get g := ⟨F,M,q,hq⟩
    let Z : r.Send g :=
      ⟨m.here D,1,(Aligned.origin hq.fits.right).frayed⟩
    exact ⟨Y,Z,_,_,_,_,(m.parts_left _ D).swap,_,_,m.split_left B T,e⟩

include x in
theorem Draw.ready : Ready r.axis g u := by
  rw [← x.eq]
  exact x.x.ready.restrict x.parts.split

theorem Pay.ready_temp : Ready r.axis g (push y.q y.y.band) :=
  y.y.ready.proj y.parts.split

theorem Pay.ready_output : Ready r.axis g (pull y.into (push y.q y.y.band)) :=
  y.ready_temp.restrict y.split

def Draw.port : Port m A :=
  ⟨x.x.F,x.w.F,x.p ◆ x.x.signal,contract x.x x.w x.b⟩

def Pay.port : Port m B :=
  ⟨y.y.F,y.z.F,(y.y.mat.tr ◆ y.j ◆ y.into).tr,(contract y.z y.y y.c).tr⟩


def circuit : r.Circuit A B :=
  ⟨x.port,y.port,
    finite_contract _ _ x.parts.hp.limited, finite_contract _ _ y.parts.hi.limited⟩

variable {L : Mat B A K}

theorem lift_eq :
    (circuit x y).lift L = contract x.x y.y (y.j ◆ (y.into ◆ L) ◆ x.p) := by
  simp [Circuit.lift,circuit,Draw.port,Pay.port,contract]

theorem rank (h : m.Limited L) :
    (circuit x y).Rank L (earnings r.axis g r.d u L v) := by
  have i := y.split.hi.limited
  have l := i.mm h
  have l' := y.parts.hj.limited.mm (l.mm x.parts.hr.limited)
  constructor
  · rw [lift_eq]; exact finite_contract _ _ l'
  have t := earnings.primary x.parts y.parts x.x.ready y.y.ready y.z.ready x.w.ready l r.pos
  rw [x.eq,← earnings.into x.ready y.ready_temp y.ready_output i h,y.eq] at t
  refine t.congr' (.of_forall fun τ => ?_)
  rw [Circuit.debt,lift_eq,← contract_residual x.x y.y y.z x.w
    l' (x.parts.hp.limited.cash τ) (y.parts.hi.limited.cash τ),
    contract_smul x.x x.w,contract_smul y.z y.y]
  rfl


end Pulse

@[simp] theorem Lot.mul_one (g : Lot J) : g*1=g := Subtype.ext (_root_.mul_one _)

/-- Finite repetition of a band. -/
def batch (u : Band m A) (α : Type) [Fintype α] :=
  bind u (blank m (gray α))

theorem Ready.batch {e : Axis} {g : Lot J} {u : Band m A}
    (h : Ready e g u) (α : Type) [Fintype α] :
    Ready e g (batch u α) := by
  simpa [Row.batch] using h.bound (.origin (Lot.fits_gray α))

namespace Pulse

variable {r : Pulse m} {g : Lot J}
  (X : r.Send g) (Y : r.Get g)
  {u : Band m A} {v : Band m B} (x : r.Draw g u) (y : r.Pay g v)
  (α : Type) [Fintype α]

def tile (x : Mat A B K) (α : Type) [Fintype α] :=
  x ⍟ (1 : Mat (gray α) (gray α) K)

abbrev Send.chord : r.Send g :=
  ⟨X.F.prod (m.here (gray α)),tile X.mat α, by
    simpa [base,tile] using X.good.ten (Aligned.origin (Lot.fits_gray α)).frayed⟩

abbrev Get.chord : r.Get g :=
  ⟨Y.F.prod (m.here (gray α)),tile Y.mat α,
    Y.actual.ten (base m (gray α)),by
      simpa [base,tile] using Y.opp.ten (Opp.origin (Lot.fits_gray α))⟩


theorem Send.signal_chord : (X.chord α).signal = tile X.signal α :=
  (smul_kron ..).symm

def Draw.chord : r.Draw g (batch u α) :=
  ⟨x.x.chord α,x.w.chord α,_,_,_,_,x.parts.kronR (gray α),by
    rw [batch]
    conv_rhs => rw [← x.eq]
    unfold Send.band blank
    rw [← pull_one (sheet (base _ _)), bind_presentation x.parts.split
      (m.frame_one _).splitIncl,base,ten_span]
    rfl⟩

def Pay.chord : r.Pay g (batch v α) :=
  ⟨y.y.chord α,y.z.chord α,_,_,_,_,y.parts.kronR (gray α),_,_,y.split.kronR (gray α),
    by
      rw [batch]
      conv_rhs => rw [← y.eq]
      unfold Get.band blank
      rw [(y.parts.split.kronR (gray α)).pushes,y.parts.split.pushes,
        ← pull_one (sheet (base _ _)),bind_presentation y.split
        (m.frame_one _).splitIncl]
      simp⟩

theorem contract_chord (a : Mat Y.row X.row K) :
    contract (X.chord α) (Y.chord α) (tile a α) = tile (contract X Y a) α := by
  rw [contract,Send.signal_chord]
  simp [contract,tile,Get.chord,kron_mm]


theorem Draw.check : (x.chord α).port.check = tile x.port.check α :=
  contract_chord ..

theorem Draw.head : (x.chord α).port.head = tile x.port.head α := by
  change tile x.p α ◆ (x.x.chord α).signal = tile (x.p ◆ x.x.signal) α
  simp [Send.signal_chord,tile,kron_mm]

theorem Pay.check : (y.chord α).port.check = tile y.port.check α := by
  change (contract (y.z.chord α) (y.y.chord α) (tile y.c α)).tr =
    tile (contract y.z y.y y.c).tr α
  rw [contract_chord]; simp [tile]

theorem Pay.head : (y.chord α).port.head = tile y.port.head α := by
  change ((tile y.y.mat α).tr ◆ tile y.j α ◆ tile y.into α).tr =
    tile (y.y.mat.tr ◆ y.j ◆ y.into).tr α
  unfold tile
  rw [kron_mm,tr_kron,tr_one,kron_mm,tr_kron]; simp

variable {α}

def Draw.plug (i : α) : Plug x.port (x.chord α).port :=
  ⟨slot A i,_,_, x.port.F.free_slot i,x.port.G.free_slot i,by
      rw [x.head]; exact slot_kron ..,
    by rw [x.check]; exact slot_kron ..⟩


def Pay.plug (i : α) : Plug y.port (y.chord α).port :=
  ⟨slot B i,_,_, y.port.F.free_slot i,y.port.G.free_slot i,by
      rw [y.head]; exact slot_kron ..,
    by rw [y.check]; exact slot_kron ..⟩

variable {β I : Type} [Fintype β] [Fintype I]

/-- Contraction inequality. -/
theorem contraction (t : r.Tune I) (T : r.Mono I)
    (hu : Ready r.axis g u) (hv : Ready r.axis g v)
    {W} (h : m.Limited W) {d : I → Mat B A K} (hd : ∀ i, m.Limited (d i))
    {L} (k : m.Limited L)
    {s : I → Mat (gray β : Shape J) (gray α) K} (hs : ∀ i, m.OK (s i))
    (eq : ∀ i,
      catchMat (slot A) (slot B) L (s i) = d i + T.ink i • W) :
    earnings r.axis g r.d u W v * t.price (root m) (root m) T.scalar ≤
      earnings r.axis g r.d (batch u α) L (batch v β) *
        t.price (m.here (gray β)) (m.here (gray α)) s +
      ∑ i, earnings r.axis g r.d u (d i) v * t.note i := by
  obtain ⟨x⟩ := drawable (r:=r) hu
  obtain ⟨y⟩ := payable (r:=r) hv
  exact Circuit.yield_bound (z:=circuit x y) (z':=circuit (x.chord α) (y.chord β))
    (d:=d) (v:=fun i => earnings r.axis g r.d u (d i) v) t T x.plug y.plug (rank x y h)
    (rank (x.chord α) (y.chord β) k) (fun i => rank x y (hd i)) hs eq

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
