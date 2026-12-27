module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OboeScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermTint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 Log BSD.Bound SharedCat

variable {R : Realization} [R.World]
    {α β I : Type} {b : Budget α} {B : α → AxBlock ℝ I}

namespace Rig

variable {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    {X Y : Seen R b B} {Z : Seen R (b.comp (Sigma.fst (β := δ))) (fun i => B i.1)}
    {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}

/-- Marker test for trimness. -/
lemma Hatch.slim {p} {i : Z ⟶ (Seen.reindex Sigma.fst).obj X}
    (h : Hatch δ u v p i) (m : ExpLin b.u (fun j => (Fintype.card (δ j) : ℝ))) (s : v.Slim) :
    u.Slim := by
  obtain ⟨w,c,k⟩ := h.witnesses
  obtain ⟨g,l,e⟩ := k.exists_ret
  have r : (v.reindex Sigma.fst).LSE w g := ⟨l,_,k.lift,e⟩
  exact (c.pre r).slim h.rep m (s.pull Sigma.fst .rfl)

end Rig

variable [Finite I] [LinearOrder I] {w : α → Wrd I}

namespace Urn

open Filter Short

variable (u : Urn R b B w)

/-- Beacon quotient splits at high twists. -/
lemma openBeacon (x : I) (s : Span b.u) :
    ∀ᶠ D in (Dial.ord b I).rays.high, u.Open (Panel.safe_beacon x s) D := by
  filter_upwards [((Dial.ord b I).rays.high_shift (-(iarch x s).val)).eventually u.conc_high]
    with D hw
  have h : u.Warm .nil (D - (iarch x s).val) := by
    rw [sub_eq_add_neg]; exact hw
  exact (h.stripe Panel.safe_nil Panel.safe_nil (Panel.safe_beacon x s)
    (Stripe.flag .nil D x s)).2

lemma wire_slim (h : ∀ᶠ D in (Dial.ord b I).rays.high, (u.wire D).Slim)
    (D) (hd : Concentrated u.X D) :
    (u.wire D).Slim := by
  let c : Chart I := ⟨fun _ => .both⟩
  obtain ⟨t,h0,ht⟩ := ((eventually_ge_atTop 0).and
    (((Dial.ord b I).rays.eventually_high).mp h D c)).exists
  exact (u.wire_lsm hd (le_add_of_nonneg_right (map_nonneg _ h0))).slim
    (u.wire_repr hd) ht

end Urn

namespace Model

variable (M : Model R)

private abbrev U (hw : M.Valid b B w) := M.catalog.urn hw

private lemma sturdy (hw : M.Valid b B w) :
    (M.U hw).Sturdy hw.margin :=
  ⟨M.frame hw, fun r => ⟨_, M.catalog.urn_pulls hw r .rfl, M.frame (hw.comp r)⟩⟩

private def P (hw : M.Valid b B w) : Prop :=
  ∀ D, Concentrated (M.X b B w) D → ((M.U hw).wire D).Slim

open Filter Short

private lemma base (hw : M.Valid b B w) (hz : ∀ i, (w i).length = 0) : M.P hw := by
  have hw' : M.Valid b.ice B w :=
    ⟨hw.allows, by rw [b.ice_u]; exact hw.ctrl, hw.accepts, .inr hz⟩
  refine Urn.wire_slim (M.U hw) ?_
  filter_upwards [Broad.wide_high hw.margin] with D hD
  have l : Lin b.ice.u (b.u ∘ id) := by rw [b.ice_u]; exact .refl _
  let E := D.reindex id l
  have hE : E.WideWith hw'.margin := hD.reindex id l
  have k := (M.catalog.urn_pulls hw' id b.ice_le).lIso E
  have s := House.trim_ice ((M.U hw').wire_repr ((M.sturdy hw').frame.conc hE))
  exact k.symm.lsm.slim ((M.U hw).wire_repr ((M.sturdy hw).frame.conc hD))
    (s.pull id b.ice_le)

private lemma bleach {x : I} {c : α → ℝ}
    (hw : M.Valid b B w) (hc : Lin b.u c)
    {s : Span b.u} (hs : Slate c s.val)
    (D : OTb b I) :
    ∃ f, ((M.U hw).rig (Panel.safe_beacon x s) D).LSM
      ((M.U (hw.bleach x c)).rig (Panel.safe_beacon x s) D) f := by
  let k := Panel.safe_beacon x s
  have g : (Panel.beacon x s).Guard (archMark x s) :=
    Panel.guard_mem (by simp [Panel.beacon,iarch_eq])
  exact ⟨_, ((M.bleachHas b B).lIso_bleach hc g hs
    (k.slot M.catalog hw) (k.slot M.catalog (hw.bleach x c)) D).lsm⟩

open Lantern in
private lemma step (hw : M.Valid b B w) (x : I) (c : α → ℝ)
    (hc : Lin b.u c) (ceil : ∀ i, (w i).Ceiling x (c i))
    (ih : M.P (hw.bleach x c)) : M.P hw := by
  let s := torch hc (hw.margin x)
  have hs : Slate c s.val := slate_torch hc _ (hw.ctrl.tab_scale _ ceil)
  let v := M.U (hw.bleach x c)
  refine Urn.wire_slim (M.U hw) ?_
  filter_upwards [torch_high hc x hw.margin, v.conc_high, v.openBeacon x s] with D geo hD o
  obtain ⟨f,A,N,F,a,d⟩ := geo
  have hatch := (M.sturdy hw).wire F hc a (s := s) d
  obtain ⟨_,l⟩ := M.bleach (x := x) hw hc hs D
  obtain ⟨_,k⟩ := Rig.LSE.backward o
  exact hatch.slim (by simpa [Fringe.fiber] using f.pins.exp_n)
    ((l.comp k).slim hatch.marked (ih D hD))

private lemma partition (hw : M.Valid b B w) {κ : Type} [Finite κ] (k : α → κ)
    (ih : ∀ j, M.P (hw.comp (Subtype.val : {i // k i = j} → α))) : M.P hw := by
  intro D hD
  have hr := (M.U hw).wire_repr hD
  apply House.Trim.partition k hr
  intro j
  let r := (Subtype.val : {i // k i = j} → α)
  have p := M.catalog.urn_pulls hw r .rfl
  exact (p.sameWire D).lsm.slim (hr.pull r .rfl) (ih j _ (p.conc hD))

omit [Finite I] [LinearOrder I] in
private lemma pick (w : Wrd I) :
    ∃ k : Option I,
      (k = none → w.length = 0) ∧
      ∀ x, k = some x → ∃ c a, w.Pivot x c a := by
  by_cases h : w.axes = ∅
  · exact ⟨none, fun _ => (w.axes_empty_iff_short).mp h, fun _ e => by cases e⟩
  · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h
    refine ⟨x, (fun e => by cases e), ?_⟩
    rintro y e
    cases e
    exact exists_comm.mp (WW.exists_pivot hx)

private lemma sized (n : ℕ) (hw : M.Valid b B w) (hn : ∀ i, (w i).length ≤ n) : M.P hw := by
  induction n generalizing α with
  | zero => exact M.base hw fun i => Nat.eq_zero_of_le_zero (hn i)
  | succ n ih =>
    choose k z p using fun i => pick (w i)
    apply M.partition hw k
    rintro (_|x)
    · exact M.base _ fun i => z i i.property
    · let r := (Subtype.val : {i // k i = some x} → α)
      choose c hc using fun i => p (r i) x i.property
      apply M.step _ x c ((hw.comp r).ctrl.lin_pivot hc) (fun i => (hc i).choose_spec.ceiling)
      exact ih _ fun i => Nat.le_of_lt_succ ((hc i).choose_spec.hit.length_lt.trans_le (hn _))

theorem trim_of_concentrated (hw : M.Valid b B w) {D : OTb b I}
    (hd : Concentrated (M.X b B w) D) :
    House.Trim ((Γ (M.X b B w)).obj D) :=
  let ⟨n,h⟩ := hw.ctrl.length_le
  M.sized n hw h D hd

/-- Wide sections have exp(O(u))-size tame presentations. -/
theorem trim (hw : M.Valid b B w) {D : OTb b I} (hd : D.WideWith hw.margin) :
    House.Trim ((Γ (M.X b B w)).obj D) :=
  M.trim_of_concentrated hw ((M.sturdy hw).frame.conc hd)

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
