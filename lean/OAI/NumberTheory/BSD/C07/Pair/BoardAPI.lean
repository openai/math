module
public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C07.Pair.Length
public import OAI.NumberTheory.BSD.C07.Pair.One.Rich
public import OAI.NumberTheory.BSD.C07.Pair.Multi.Results
public import OAI.NumberTheory.BSD.C04.Packet.Point
import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.BSD.C07.Pair.Global

@[expose] public noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07

namespace Board

variable [RFClosed]
variable {S : ArithSys} {E : Geo} {κ η ι : Type} [Finite κ] [Finite η]
variable {T : Board S E κ η} {m : PktMode} {P : S.A.Point}

structure Laws (T : Board S E κ η) (m : PktMode) : Prop where
  vLocal {u : Col κ} (hu : m.Column u) :
    LocalPanel (S.goodEnv E) T.obj (T.span u) (T.v u)
  hLocal (i) :
    LocalPanel (S.goodEnv E) T.obj (T.c i) (T.h i)
  vv {ι : Type} {u : ι → Col κ} (hu : m.Frame T.a u) {i j : ι} (hne : i ≠ j) :
    (vLocal (hu.column i)).panel.Comm (vLocal (hu.column j)).panel
  vh {u : Col κ} (hu : m.Column u) (i) :
    (vLocal hu).panel.Comm (hLocal i).panel
  hh {i j : η} (hne : i ≠ j) :
    (hLocal i).panel.Comm (hLocal j).panel
  slot_v {u : Col κ} (hu : m.Column u) {b} (hb : b ≤ T.B) :
    (vLocal hu).panel.Stable (T.slot b)
  slot_h (i) {b} (hb : b ≤ T.B) :
    (hLocal i).panel.Stable (T.slot b)
  slot_good (b) : T.obj.DGood (T.slot b)
  box {P : S.A.Point} (hP : P.Good (S.goodEnv E).place) : BoxLaw T.B (T.slotAt P)

structure ResLaw (T : Board S E κ η) (m : PktMode) (P : S.A.Point)
    {b : Box} (hb : b ≤ T.B) : Prop where
  surj : Function.Surjective (P.map (T.res hb))
  slot {c} (hc : c ≤ b) :
    (P.map (T.res hb)).dmap ((T.sub b).slotAt P c) = T.slotAt P c
  v {u : Col κ} (hu : m.Column u) (g d) :
    (P.map (T.res hb)).dmap ((T.sub b).vAt P u g d) = T.vAt P u g d ⊓ T.slotAt P b
  h (i g d) :
    (P.map (T.res hb)).dmap ((T.sub b).hAt P i g d) = T.hAt P i g d ⊓ T.slotAt P b

def Laws.pair (d : T.Laws m) (hP : P.Good (S.goodEnv E).place)
    {u : Col κ} (hu : m.Column u) (j : η) (τ : Dyad) : Coupling (P.obj T.obj).DCut Dyad where
  v := (d.vLocal hu).point hP
  h := ((d.hLocal j).point hP).relabel (Equiv.addRight τ).toEmbedding

structure Input (T : Board S E κ η) (m : PktMode) : Prop where
  laws : T.Laws m
  rich {P : S.A.Point} (hP : P.Good (S.goodEnv E).place)
    {u : Col κ} (hu : m.Column u) (j τ) :
    PairRich T.B (T.slotAt P) (laws.pair hP hu j τ)
  res {P : S.A.Point} (hP : P.Good (S.goodEnv E).place) {b} (hb : b ≤ T.B) :
    T.ResLaw m P hb

end Board

class BoardAPI [RFClosed] : Prop where
  one : PairOneGood
  multi : MultiLaw
  input {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
    {T : Board S E κ η} {m : PktMode} (ht : T.Valid m) : T.Input m
  rank_horizObj (S : ArithSys) {η : Type} [Fintype η] {c : η → ℚ}
    (hc : ∀ i, 0 < c i) : (horizObj S.coord c).rank = ∏ i, (c i : ℝ)

export BoardAPI (rank_horizObj)

private theorem relabel_stable {G L : Type*} [Infinite G] [RankLat L]
    {p : Panel L G} {x : L} (h : p.Stable x) (f : G ↪ G) :
    (p.relabel f).Stable x :=
  Panel.stable_of_le fun g d => (h.len_inf_pkt (f g) d).ge

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.BoardAPI]
namespace Board
variable {S : ArithSys} {E : Geo} {κ η ι : Type} [Finite κ] [Finite η]
variable {T : Board S E κ η} {m : PktMode} {P : S.A.Point} {b : Box}

theorem rank (T : Board S E κ η) [Fintype η]
    {d} (hx : T.X.Base m d) (hc : ∀ i, 0 < T.c i) :
    T.obj.rank = d * (m.delta T.a : ℝ) * T.B.m * ∏ i, (T.c i : ℝ) := by
  rw [obj, vert, horiz, AC.Bundle.rank_tens, hx.rank, rank_horizObj S hc]

namespace Valid
variable (ht : T.Valid m)

include ht

theorem laws : T.Laws m := (BoardAPI.input ht).laws

theorem vLocal {u : Col κ} (hu : m.Column u) :
    LocalPanel (S.goodEnv E) T.obj (T.span u) (T.v u) :=
  ht.laws.vLocal hu

theorem hLocal (i) :
    LocalPanel (S.goodEnv E) T.obj (T.c i) (T.h i) :=
  ht.laws.hLocal i

theorem slot_good (b : Box) : T.obj.DGood (T.slot b) :=
  ht.laws.slot_good b

variable (hP : P.Good (S.goodEnv E).place)
include hP

theorem res (hb : b ≤ T.B) : T.ResLaw m P hb :=
  (BoardAPI.input ht).res hP hb

theorem box : BoxLaw T.B (T.slotAt P) := ht.laws.box hP

def vPanel {u : Col κ} (hu : m.Column u) : Panel (P.obj T.obj).DCut Dyad :=
  (ht.vLocal hu).point hP

def hPanel (i : η) : Panel (P.obj T.obj).DCut Dyad :=
  (ht.hLocal i).point hP

section panel
variable {u : Col κ}

@[simp] theorem vPanel_pkt (hu : m.Column u) : (ht.vPanel hP hu).pkt = T.vAt P u := rfl
@[simp] theorem vPanel_width (hu : m.Column u) : (ht.vPanel hP hu).width = T.span u := rfl
@[simp] theorem hPanel_pkt (i) : (ht.hPanel hP i).pkt = T.hAt P i := rfl
@[simp] theorem hPanel_width (i) : (ht.hPanel hP i).width = T.c i := rfl

theorem vv {v : ι → Col κ} (hv : m.Frame T.a v) {i j : ι} (hne : i ≠ j) :
    (ht.vPanel hP (hv.column i)).Comm (ht.vPanel hP (hv.column j)) :=
  ((ht.vLocal (hv.column i)).point_spread hP).comm
    ((ht.vLocal (hv.column j)).point_spread hP) (ht.laws.vv hv hne)

theorem vh (hu : m.Column u) (i) :
    (ht.vPanel hP hu).Comm (ht.hPanel hP i) :=
  ((ht.vLocal hu).point_spread hP).comm ((ht.hLocal i).point_spread hP) (ht.laws.vh hu i)

theorem hh {i j} (hne : i ≠ j) :
    (ht.hPanel hP i).Comm (ht.hPanel hP j) :=
  ((ht.hLocal i).point_spread hP).comm ((ht.hLocal j).point_spread hP) (ht.laws.hh hne)

theorem slot_v (hu : m.Column u) (hb : b ≤ T.B) :
    (ht.vPanel hP hu).Stable (T.slotAt P b) :=
  (ht.vLocal hu).point_stable hP (ht.laws.slot_v hu hb)

theorem slot_h (i) (hb : b ≤ T.B) :
    (ht.hPanel hP i).Stable (T.slotAt P b) :=
  (ht.hLocal i).point_stable hP (ht.laws.slot_h i hb)

theorem band_v (hu : m.Column u) (g d) :
    BandStable T.B (T.slotAt P) (T.vAt P u g d) :=
  Acts.bandStable (p := ht.vPanel hP hu) (fun {_} hb => ht.slot_v hP hu hb) (ht.box hP) g d

theorem band_h (i g d) :
    BandStable T.B (T.slotAt P) (T.hAt P i g d) :=
  Acts.bandStable (p := ht.hPanel hP i) (fun {_} hb => ht.slot_h hP i hb) (ht.box hP) g d

end panel

attribute [local instance] BoardAPI.one BoardAPI.multi

section one
variable {u : Col κ} (hu : m.Column u) (j : η) (τ : Dyad)
variable {l e : ℝ} (hl : T.B.band.upper ≤ l)
include hu j τ

private theorem pair_rich : PairRich T.B (T.slotAt P) (ht.laws.pair hP hu j τ) :=
  (BoardAPI.input ht).rich hP hu j τ

private theorem pair_stable {W} (hv : (ht.vPanel hP hu).Stable W)
    (hh : (ht.hPanel hP j).Stable W) :
    (ht.laws.pair hP hu j τ).Stable W :=
  ⟨hv, relabel_stable hh (Equiv.addRight τ).toEmbedding⟩

include hl

theorem diag_len (he : e ≤ T.crit u j) :
    ConeLen T.B (T.slotAt P) (T.diagAt P u j τ l e)
      (diagFrac (T.span u) (T.c j) l e)
      (fun W => (ht.vPanel hP hu).Stable W ∧ (ht.hPanel hP j).Stable W) :=
  ((ht.pair_rich hP hu j τ).length hl he).mono
    ⟨(ht.vPanel hP hu).stable_top, (ht.hPanel hP j).stable_top⟩
    (fun _ _ hw => ht.pair_stable hP hu j τ hw.1 hw.2)

theorem diag_gen (he : e ≤ T.crit u j)
    {W} (hW : BandStable T.B (T.slotAt P) W)
    (hw : (ht.vPanel hP hu).Stable W ∧ (ht.hPanel hP j).Stable W) :
    T.diagAt P u j τ l e ⊓ W =
      ⨆ g, ⨆ k : TriIdx T.B l e, T.slotAt P k.b ⊓ T.rectAt P u j τ g k.d k.k ⊓ W :=
  (ht.pair_rich hP hu j τ).gen hl he hW (ht.pair_stable hP hu j τ hw.1 hw.2)

theorem diag_rules (he : e ≤ T.crit u j / 4) :
    DiagRules T.B (T.slotAt P) (T.vAt P u) (fun g => T.hAt P j (g + τ))
      (T.span u) (T.c j) l e (T.diagAt P u j τ l e) :=
  (ht.pair_rich hP hu j τ).rules hl he

theorem diag_inf_slot (he : e ≤ T.crit u j) (hb : b ≤ T.B) :
    T.diagAt P u j τ l e ⊓ T.slotAt P b =
      diagCut b (T.slotAt P) (T.rectAt P u j τ) l e :=
  diagCut_inf_slot (ht.box hP) hb (T.B.band.upper_pos.le.trans hl)
    (ht.diag_gen hP hu j τ hl he ((ht.box hP).bandStable_slot hb)
      ⟨ht.slot_v hP hu hb, ht.slot_h hP j hb⟩)

end one

section many
variable {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : ι → η} (hj : Function.Injective j) (τ : ι → Dyad)
include hu hj τ

private theorem pairs :
    Pairs T.B (T.slotAt P) (fun i => ht.laws.pair hP (hu.column i) (j i) (τ i)) where
  box := ht.box hP
  rich i := ht.pair_rich hP (hu.column i) (j i) (τ i)
  comm := fun {i k} hne =>
    ⟨ht.vv hP hu hne,
      fun g d => ht.vh hP (hu.column i) (j k) (g + τ k) d,
      fun g d => relabel_stable ((ht.vh hP (hu.column k) (j i)).symm g d)
        (Equiv.addRight (τ i)).toEmbedding,
      fun g d => relabel_stable (ht.hh hP (hj.ne hne) (g + τ k) d)
        (Equiv.addRight (τ i)).toEmbedding⟩

section cone
variable [Fintype ι] {l e : ℝ} (hl : T.B.band.upper ≤ l)
include hl

theorem cone_len (he : ∀ i, e ≤ T.crit (u i) (j i)) :
    ConeLen T.B (T.slotAt P) (T.coneAt P u j τ l e)
      (coneFrac (fun i => T.span (u i)) (fun i => T.c (j i)) l e)
      (fun W => ∀ i, (ht.vPanel hP (hu.column i)).Stable W ∧
        (ht.hPanel hP (j i)).Stable W) :=
  ((ht.pairs hP hu hj τ).length hl he).mono
    (fun i => ⟨(ht.vPanel hP (hu.column i)).stable_top, (ht.hPanel hP (j i)).stable_top⟩)
    (fun _ _ hw i => ht.pair_stable hP _ _ _ (hw i).1 (hw i).2)

theorem cone_gen (he : ∀ i, e ≤ T.crit (u i) (j i))
    {W} (hW : BandStable T.B (T.slotAt P) W)
    (hw : ∀ i, (ht.vPanel hP (hu.column i)).Stable W ∧ (ht.hPanel hP (j i)).Stable W) :
    T.coneAt P u j τ l e ⊓ W =
      ⨆ k : ConeIdx ι Dyad T.B l e, T.slotAt P k.b ⊓
        (⨅ i, T.rectAt P (u i) (j i) (τ i) (k.g i) (k.d i) (k.k i)) ⊓ W :=
  (ht.pairs hP hu hj τ).gen hl he hW
    (fun i => ht.pair_stable hP _ _ _ (hw i).1 (hw i).2)

theorem cone_rules (he : ∀ i, e ≤ T.crit (u i) (j i) / 4) :
    ConeRules T.B (T.slotAt P) (fun i => T.vAt P (u i))
      (fun i g => T.hAt P (j i) (g + τ i))
      (fun i => T.span (u i)) (fun i => T.c (j i)) l e (T.coneAt P u j τ l e) :=
  (ht.pairs hP hu hj τ).rules hl he

theorem cone_inf_slot (he : ∀ i, e ≤ T.crit (u i) (j i)) (hb : b ≤ T.B) :
    T.coneAt P u j τ l e ⊓ T.slotAt P b =
      coneCut b (T.slotAt P) (fun i => T.rectAt P (u i) (j i) (τ i)) l e :=
  (ht.pairs hP hu hj τ).inf_slot hl he hb

end cone
section diags
variable {l e : ι → ℝ} (hl : ∀ i, T.B.band.upper ≤ l i)
include hl

theorem diags_len [Fintype ι] (he : ∀ i, e i ≤ T.crit (u i) (j i)) :
    ConeLen T.B (T.slotAt P) (T.diagsAt P u j τ l e)
      (fun z => ∏ i, diagFrac (T.span (u i)) (T.c (j i)) (l i) (e i) z)
      (fun W => ∀ i, (ht.vPanel hP (hu.column i)).Stable W ∧
        (ht.hPanel hP (j i)).Stable W) :=
  ((ht.pairs hP hu hj τ).length_diags hl he).mono
    (fun i => ⟨(ht.vPanel hP (hu.column i)).stable_top, (ht.hPanel hP (j i)).stable_top⟩)
    (fun _ _ hw i => ht.pair_stable hP _ _ _ (hw i).1 (hw i).2)

theorem diags_gen [Finite ι] (he : ∀ i, e i ≤ T.crit (u i) (j i))
    {W} (hW : BandStable T.B (T.slotAt P) W)
    (hw : ∀ i, (ht.vPanel hP (hu.column i)).Stable W ∧ (ht.hPanel hP (j i)).Stable W) :
    T.diagsAt P u j τ l e ⊓ W =
      ⨆ k : DiagsIdx ι Dyad T.B l e, T.slotAt P k.b ⊓
        (⨅ i, T.rectAt P (u i) (j i) (τ i) (k.g i) (k.d i) (k.k i)) ⊓ W :=
  (ht.pairs hP hu hj τ).gen_diags hl he hW
    (fun i => ht.pair_stable hP _ _ _ (hw i).1 (hw i).2)

end diags
end many

/-! ## Packet rectangles -/

variable {α : Type}

theorem len_packets [Fintype ι] [Fintype α]
    {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : α → η} (hj : Function.Injective j)
    {W} (hv : ∀ i, (ht.vPanel hP (hu.column i)).Stable W)
    (hh : ∀ i, (ht.hPanel hP (j i)).Stable W)
    (g : ι → Dyad) (d : ι → ℝ) (g' : α → Dyad) (k : α → ℝ) :
    len (W ⊓ (⨅ i, T.vAt P (u i) (g i) (d i)) ⊓ (⨅ i, T.hAt P (j i) (g' i) (k i))) =
      len W * (∏ i, min 1 (max (d i) 0 / T.span (u i))) *
        ∏ i, min 1 (max (k i) 0 / T.c (j i)) := by
  change len (W ⊓ Panel.rect (fun i => ht.vPanel hP (hu.column i)) g d ⊓
    Panel.rect (fun i => ht.hPanel hP (j i)) g' k) = _
  rw [Panel.len_inf_rect (fun {_ _} h => ht.hh hP (hj.ne h))
    (fun i => (hh i).inf (Panel.stable_rect
      (fun n => (ht.vh hP (hu.column n) (j i)).symm) g d)),
    Panel.len_inf_rect (fun {_ _} h => ht.vv hP hu h) hv]
  rfl

theorem dspec_packets [Finite ι] [Finite α]
    {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : α → η} (hj : Function.Injective j)
    {W} (hv : ∀ i, (ht.vLocal (hu.column i)).panel.Stable W)
    (hh : ∀ i, (ht.hLocal (j i)).panel.Stable W)
    (g : ι → Dyad) (d : ι → ℝ) (g' : α → Dyad) (k : α → ℝ) :
    P.dspec T.obj (W ⊓ (⨅ i, T.v (u i) (g i) (d i)) ⊓ (⨅ i, T.h (j i) (g' i) (k i))) =
      P.dspec T.obj W ⊓ (⨅ i, T.vAt P (u i) (g i) (d i)) ⊓
        (⨅ i, T.hAt P (j i) (g' i) (k i)) := by
  have mono : Monotone (P.dspec T.obj) := fun _ _ h => P.spec_mono _ h
  apply eq_of_len_eq
  · exact le_inf
      (le_inf (mono (inf_le_left.trans inf_le_left))
        (le_iInf fun i => mono (inf_le_left.trans (inf_le_right.trans (iInf_le _ i)))))
      (le_iInf fun i => mono (inf_le_right.trans (iInf_le _ i)))
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite α
  rw [P.len_dspec, ht.len_packets hP hu hj
    (fun i => (ht.vLocal (hu.column i)).point_stable hP (hv i))
    (fun i => (ht.hLocal (j i)).point_stable hP (hh i)), P.len_dspec]
  exact ht.len_packets (S.A.genPoint_good _) hu hj hv hh g d g' k

theorem len_slot (hb : b ≤ T.B) :
    len (T.slotAt P b) = T.obj.rank * (b.m / T.B.m) := by
  rw [(ht.box hP).law hb, DCut.total_dcut, P.vol_obj]

theorem len_slot_rects [Fintype ι]
    {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : ι → η} (hj : Function.Injective j)
    (hb : b ≤ T.B)
    (τ g : ι → Dyad) (d k : ι → ℝ) :
    len (T.slotAt P b ⊓ (⨅ i, T.rectAt P (u i) (j i) (τ i) (g i) (d i) (k i))) =
      T.obj.rank * (b.m / T.B.m) * (∏ i, min 1 (max (d i) 0 / T.span (u i))) *
        ∏ i, min 1 (max (k i) 0 / T.c (j i)) := by
  simp only [rectAt, iInf_inf_eq]
  rw [← inf_assoc, ht.len_packets hP hu hj
    (fun i => ht.slot_v hP (hu.column i) hb)
    (fun i => ht.slot_h hP (j i) hb) g d (fun i => g i + τ i) k, ht.len_slot hP hb]

theorem dspec_slot_rects [Finite ι]
    {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : ι → η} (hj : Function.Injective j)
    (hb : b ≤ T.B)
    (τ g : ι → Dyad) (d k : ι → ℝ) :
    P.dspec T.obj (T.slot b ⊓ (⨅ i, T.rect (u i) (j i) (τ i) (g i) (d i) (k i))) =
      T.slotAt P b ⊓ (⨅ i, T.rectAt P (u i) (j i) (τ i) (g i) (d i) (k i)) := by
  simp only [rect_def, rectAt, iInf_inf_eq, ← inf_assoc]
  exact ht.dspec_packets hP hu hj
    (fun i => ht.laws.slot_v (hu.column i) hb)
    (fun i => ht.laws.slot_h (j i) hb) g d (fun i => g i + τ i) k

theorem dspec_slot_rect {u} (hu : m.Column u) (j) (hb : b ≤ T.B) (τ g d k) :
    P.dspec T.obj (T.slot b ⊓ T.rect u j τ g d k) =
      T.slotAt P b ⊓ T.rectAt P u j τ g d k := by
  simpa only [iInf_unique] using
    ht.dspec_slot_rects hP (.single ht.pd hu)
      (Function.injective_of_subsingleton (f := fun _ : Unit => j)) hb
      (fun _ => τ) (fun _ => g) (fun _ => d) (fun _ => k)

theorem dspec_rect {u} (hu : m.Column u) (j τ g d k) :
    P.dspec T.obj (T.rect u j τ g d k) = T.rectAt P u j τ g d k := by
  have H := (ht.box (S.A.genPoint_good _)).self
  change T.slot T.B = ⊤ at H
  simpa only [H, (ht.box hP).self, top_inf_eq] using ht.dspec_slot_rect hP hu j le_rfl τ g d k

/-! ## Cone specialization -/

section

omit ht hP [BoardAPI]

variable {x : (S.A.genPoint.obj T.obj).DCut} {y : (P.obj T.obj).DCut}
  {Q : (S.A.genPoint.obj T.obj).DCut → Prop} {R : (P.obj T.obj).DCut → Prop}
  {f : ℝ × ℝ → ℝ}

private theorem len_spec
    (hx : ConeLen T.B (T.slotAt S.A.genPoint) x f Q)
    (hy : ConeLen T.B (T.slotAt P) y f R) :
    len y = len (P.dspec T.obj x) := by
  rw [P.len_dspec]
  refine hy.len.trans (Eq.trans ?_ hx.len.symm)
  rw [DCut.total_dcut, DCut.total_dcut, P.vol_obj, S.A.genPoint.vol_obj]

private theorem spec_slot
    (hx : ConeLen T.B (T.slotAt S.A.genPoint) x f Q)
    (hy : ConeLen T.B (T.slotAt P) y f R) (h : P.dspec T.obj x = y) (hb : b ≤ T.B) :
    P.dspec T.obj (x ⊓ T.slotAt S.A.genPoint b) = y ⊓ T.slotAt P b := by
  have mono : Monotone (P.dspec T.obj) := fun _ _ e => P.spec_mono _ e
  refine eq_of_len_eq (le_inf ((mono inf_le_left).trans h.le) (mono inf_le_right)) ?_
  rw [P.len_dspec]
  refine (hx.len_slot hb).trans (Eq.trans ?_ (hy.len_slot hb).symm)
  rw [DCut.total_dcut, DCut.total_dcut, P.vol_obj, S.A.genPoint.vol_obj]

end

section diag
variable {u : Col κ} (hu : m.Column u) (j : η) (τ : Dyad)
  {l e : ℝ} (hl : T.B.band.upper ≤ l) (he : e ≤ T.crit u j)
include hu hl he

theorem dspec_diag :
    P.dspec T.obj (T.diag u j τ l e) = T.diagAt P u j τ l e := by
  refine (eq_of_len_eq ?_ (len_spec (ht.diag_len (S.A.genPoint_good _) hu j τ hl he)
    (ht.diag_len hP hu j τ hl he))).symm
  refine diagCut_le fun g k => ?_
  rw [← ht.dspec_slot_rect hP hu j k.sub]
  have mono : Monotone (P.dspec T.obj) := fun _ _ h => P.spec_mono _ h
  exact mono (le_diagCut k.sub k.hd k.hk k.bound)

theorem dspec_diag_inf_slot (hb : b ≤ T.B) :
    P.dspec T.obj (T.diag u j τ l e ⊓ T.slot b) =
      T.diagAt P u j τ l e ⊓ T.slotAt P b :=
  spec_slot (ht.diag_len (S.A.genPoint_good _) hu j τ hl he)
    (ht.diag_len hP hu j τ hl he) (ht.dspec_diag hP hu j τ hl he) hb

end diag

variable {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : ι → η} (hj : Function.Injective j) (τ : ι → Dyad)
include hu hj

section cone
variable [Fintype ι] {l e : ℝ} (hl : T.B.band.upper ≤ l)
    (he : ∀ i, e ≤ T.crit (u i) (j i))
include hl he

theorem dspec_cone :
    P.dspec T.obj (T.cone u j τ l e) = T.coneAt P u j τ l e := by
  refine (eq_of_len_eq ?_ (len_spec (ht.cone_len (S.A.genPoint_good _) hu hj τ hl he)
    (ht.cone_len hP hu hj τ hl he))).symm
  refine coneCut_le fun k => ?_
  rw [← ht.dspec_slot_rects hP hu hj k.sub]
  have mono : Monotone (P.dspec T.obj) := fun _ _ h => P.spec_mono _ h
  exact mono (le_coneCut k.sub k.hd k.hk k.bound)

theorem dspec_cone_inf_slot (hb : b ≤ T.B) :
    P.dspec T.obj (T.cone u j τ l e ⊓ T.slot b) =
      T.coneAt P u j τ l e ⊓ T.slotAt P b :=
  spec_slot (ht.cone_len (S.A.genPoint_good _) hu hj τ hl he)
    (ht.cone_len hP hu hj τ hl he) (ht.dspec_cone hP hu hj τ hl he) hb

end cone
section diags
variable [Finite ι] {l e : ι → ℝ} (hl : ∀ i, T.B.band.upper ≤ l i)
    (he : ∀ i, e i ≤ T.crit (u i) (j i))
include hl he

theorem dspec_diags :
    P.dspec T.obj (T.diags u j τ l e) = T.diagsAt P u j τ l e := by
  let := Fintype.ofFinite ι
  refine eq_of_len_eq ?_ (len_spec (ht.diags_len (S.A.genPoint_good _) hu hj τ hl he)
    (ht.diags_len hP hu hj τ hl he)).symm
  refine le_iInf fun i => ?_
  rw [← ht.dspec_diag hP (hu.column i) (j i) (τ i) (hl i) (he i)]
  have mono : Monotone (P.dspec T.obj) := fun _ _ h => P.spec_mono _ h
  exact mono (iInf_le _ i)

theorem dspec_diags_inf_slot (hb : b ≤ T.B) :
    P.dspec T.obj (T.diags u j τ l e ⊓ T.slot b) =
      T.diagsAt P u j τ l e ⊓ T.slotAt P b := by
  let := Fintype.ofFinite ι
  exact spec_slot (ht.diags_len (S.A.genPoint_good _) hu hj τ hl he)
    (ht.diags_len hP hu hj τ hl he) (ht.dspec_diags hP hu hj τ hl he) hb

end diags
end Valid

/-! ## Restriction to subboxes -/

namespace Valid

variable (ht : T.Valid m) (hP : P.Good (S.goodEnv E).place) (hb : b ≤ T.B)
include ht hP

theorem res_drange :
    (P.map (T.res hb)).drange = T.slotAt P b := by
  have h := (ht.res hP hb).slot le_rfl
  rwa [show (T.sub b).slotAt P b = ⊤ from ((ht.sub b).box hP).self] at h

theorem res_eq_iff {X Y} :
    (P.map (T.res hb)).dmap X = Y ⊓ T.slotAt P b ↔
      (P.map (T.res hb)).dcomap Y = X := by
  let f := P.map (T.res hb)
  have hf : Function.Injective f.dapply :=
    Hom.injective_dapply.mpr (ht.res hP hb).surj
  rw [← ht.res_drange hP hb, inf_comm, ← Hom.dmap_dcomap]
  constructor
  · intro h
    rw [← Hom.dcomap_dmap_of_injective hf X, h]
    exact (Hom.dcomap_dmap_of_injective hf _).symm
  · intro h
    rw [h]

theorem res_dcomap_v {u} (hu : m.Column u) (g d) :
    (P.map (T.res hb)).dcomap (T.vAt P u g d) = (T.sub b).vAt P u g d :=
  (ht.res_eq_iff hP hb).mp ((ht.res hP hb).v hu g d)

theorem res_dcomap_h (j g d) :
    (P.map (T.res hb)).dcomap (T.hAt P j g d) = (T.sub b).hAt P j g d :=
  (ht.res_eq_iff hP hb).mp ((ht.res hP hb).h j g d)

theorem res_dcomap_rect {u} (hu : m.Column u) (j τ g d k) :
    (P.map (T.res hb)).dcomap (T.rectAt P u j τ g d k) = (T.sub b).rectAt P u j τ g d k := by
  rw [rectAt, rectAt, Hom.dcomap_inf, ht.res_dcomap_v hP hb hu, ht.res_dcomap_h hP hb]

section diag
variable {u : Col κ} (hu : m.Column u) (j : η) (τ : Dyad)
  {l e : ℝ} (hl : T.B.band.upper ≤ l) (he : e ≤ T.crit u j)
include hu hl he

theorem res_diag :
    (P.map (T.res hb)).dmap ((T.sub b).diagAt P u j τ l e) =
      T.diagAt P u j τ l e ⊓ T.slotAt P b := by
  rw [ht.diag_inf_slot hP hu j τ hl he hb]
  change (P.map (T.res hb)).dmap
    (diagCut b ((T.sub b).slotAt P) ((T.sub b).rectAt P u j τ) l e) = _
  rw [diagCut, diagCut, (P.map _).dgc.l_iSup]
  refine iSup_congr fun g => ?_
  rw [triCut, triCut, (P.map _).dgc.l_iSup]
  refine iSup_congr fun k => ?_
  rw [← ht.res_dcomap_rect hP hb hu, Hom.dmap_inf_dcomap, (ht.res hP hb).slot k.sub]

theorem res_dcomap_diag :
    (P.map (T.res hb)).dcomap (T.diagAt P u j τ l e) = (T.sub b).diagAt P u j τ l e :=
  (ht.res_eq_iff hP hb).mp (ht.res_diag hP hb hu j τ hl he)

end diag

section cone
variable [Fintype ι] {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : ι → η} (hj : Function.Injective j) (τ : ι → Dyad)
    {l e : ℝ} (hl : T.B.band.upper ≤ l)
    (he : ∀ i, e ≤ T.crit (u i) (j i))
include hu hj hl he

theorem res_cone :
    (P.map (T.res hb)).dmap ((T.sub b).coneAt P u j τ l e) =
      T.coneAt P u j τ l e ⊓ T.slotAt P b := by
  rw [ht.cone_inf_slot hP hu hj τ hl he hb]
  change (P.map (T.res hb)).dmap
    (coneCut b ((T.sub b).slotAt P) (fun i => (T.sub b).rectAt P (u i) (j i) (τ i)) l e) = _
  rw [coneCut, coneCut, (P.map _).dgc.l_iSup]
  refine iSup_congr fun k => ?_
  have hk : (P.map (T.res hb)).dcomap
      (⨅ i, T.rectAt P (u i) (j i) (τ i) (k.g i) (k.d i) (k.k i)) =
      ⨅ i, (T.sub b).rectAt P (u i) (j i) (τ i) (k.g i) (k.d i) (k.k i) := by
    rw [(P.map _).dgc.u_iInf]
    exact iInf_congr fun i => ht.res_dcomap_rect hP hb (hu.column i) ..
  rw [← hk, Hom.dmap_inf_dcomap, (ht.res hP hb).slot k.sub]

theorem res_dcomap_cone :
    (P.map (T.res hb)).dcomap (T.coneAt P u j τ l e) = (T.sub b).coneAt P u j τ l e :=
  (ht.res_eq_iff hP hb).mp (ht.res_cone hP hb hu hj τ hl he)

end cone
section diags
variable {u : ι → Col κ} (hu : ∀ i, m.Column (u i))
    (j : ι → η) (τ : ι → Dyad)
    {l e : ι → ℝ} (hl : ∀ i, T.B.band.upper ≤ l i)
    (he : ∀ i, e i ≤ T.crit (u i) (j i))
include hu hl he

theorem res_dcomap_diags :
    (P.map (T.res hb)).dcomap (T.diagsAt P u j τ l e) = (T.sub b).diagsAt P u j τ l e := by
  rw [diagsAt, diagsAt, (P.map _).dgc.u_iInf]
  exact iInf_congr fun i => ht.res_dcomap_diag hP hb (hu i) _ _ (hl i) (he i)

theorem res_diags :
    (P.map (T.res hb)).dmap ((T.sub b).diagsAt P u j τ l e) =
      T.diagsAt P u j τ l e ⊓ T.slotAt P b :=
  (ht.res_eq_iff hP hb).mpr (ht.res_dcomap_diags hP hb hu j τ hl he)

end diags
end Valid

namespace Valid

/-! Convenience wrappers at the generic point. -/

variable (ht : T.Valid m)
include ht

theorem box_generic : BoxLaw T.B T.slot :=
  ht.box (S.A.genPoint_good _)

theorem diag_len_generic {u} (hu : m.Column u) (j : η) (τ : Dyad)
    {l e : ℝ} (hl : T.B.band.upper ≤ l) (he : e ≤ T.crit u j) :
    ConeLen T.B T.slot (T.diag u j τ l e)
      (diagFrac (T.span u) (T.c j) l e)
      (fun W => (ht.vLocal hu).panel.Stable W ∧ (ht.hLocal j).panel.Stable W) :=
  ht.diag_len (S.A.genPoint_good _) hu j τ hl he

variable [Fintype ι]
    {u : ι → Col κ} (hu : m.Frame T.a u)
    {j : ι → η} (hj : Function.Injective j) (τ : ι → Dyad)
include hu hj

theorem cone_len_generic {l e : ℝ} (hl : T.B.band.upper ≤ l)
    (he : ∀ i, e ≤ T.crit (u i) (j i)) :
    ConeLen T.B T.slot (T.cone u j τ l e)
      (coneFrac (fun i => T.span (u i)) (fun i => T.c (j i)) l e)
      (fun W => ∀ i, (ht.vLocal (hu.column i)).panel.Stable W ∧
        (ht.hLocal (j i)).panel.Stable W) :=
  ht.cone_len (S.A.genPoint_good _) hu hj τ hl he

theorem diags_len_generic {l e : ι → ℝ} (hl : ∀ i, T.B.band.upper ≤ l i)
    (he : ∀ i, e i ≤ T.crit (u i) (j i)) :
    ConeLen T.B T.slot (T.diags u j τ l e)
      (fun z => ∏ i, diagFrac (T.span (u i)) (T.c (j i)) (l i) (e i) z)
      (fun W => ∀ i, (ht.vLocal (hu.column i)).panel.Stable W ∧
        (ht.hLocal (j i)).panel.Stable W) :=
  ht.diags_len (S.A.genPoint_good _) hu hj τ hl he

end Valid
end Board
end OAI.NumberTheory.BSD.C07
