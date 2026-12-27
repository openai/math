module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Ctrl.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buys
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

/-!
# Geometry and fees on edges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


abbrev Live.src (h : Live s e) : ↥s := ⟨_,h.tail⟩
abbrev Live.dst (h : Live s e) : ↥s := ⟨_,h.head⟩

lemma Live.lt' (h : Live s e) : h.src < h.dst := h.lt

lemma Live.active (h : Live (o.axes T) e) : Live T.all e :=
  h.mono (o.sub T)

/-- Archimedean cap. -/
def volume : Ctrl v ℝ →+o Caps v where
  toFun := (Places.const v arch).single
  map_zero' := by simp
  map_add' _ _ := by simp
  monotone' := fun _ _ h => (Places.single_le_single ..).mpr h

lemma volume_apply (f : Ctrl v ℝ) (i) :
    volume f i = Finsupp.single arch (f i) := rfl

open scoped Perf in
lemma sc_volume (S : Scale v u) (f : Ctrl v ℝ) :
    S.sc (volume f) = volume (S.sc f) :=
  P2.Ctrl.ext (funext fun _ => Finsupp.smul_single ..)

namespace Song

variable (Y : Song C T v)

/-- Fee for phase. -/
def fare (e : Edge ℝ) : Caps v := volume (Y.fee e)

/-- Transport charge. -/
def ticket (e : Edge ℝ) : Caps v := Ctrl.const v ((T.clock e).charge Y.coeff)

/-- Fee for phase as a nominal twist. -/
def fuel (h : Live s e) := stake h.dst (Y.fare e)

/-- Transport charge as a nominal twist. -/
def price (h : Live s e) := stake h.dst (Y.ticket e)

/-- Edge cap change. -/
def step (h : Live s e) := Y.extra h.dst - Y.extra h.src

lemma bias_sub {σ τ : State T s} (r : Run e σ τ) :
    Y.bias τ - Y.bias σ = Y.step r.live :=
  Y.bias_run r

lemma fare_nonneg (e) : 0 ≤ Y.fare e :=
  map_nonneg _ (Y.fee_nonneg e)

lemma ticket_nonneg (e) : 0 ≤ Y.ticket e :=
  fun _ => (T.clock_valid e).charge_nonneg _

end Song

namespace Perf

variable (X : Perf C T v u)

/-- Magnified cuts. -/
def cut (s) (e : Edge ℝ) := X.magnify s (T.scene.cut e)

/-- List of cuts. -/
def cuts (s) (F : List (Edge ℝ)) := F.map (X.cut s)

lemma cuts_eq (s F) : X.cuts s F = (T.scene.cuts F).map (X.magnify s) := by
  rw [Scene.cuts,List.map_map]; rfl

/-- Seam. -/
abbrev seam (e) := (X.spoke_ctrl e).seamCut

/-- Gate for a live edge. -/
@[instance_reducible]
def gate (h : Live s e) : Gate (Budget.basic u) ↥s :=
  .edge h.src h.dst (X.seam e)

lemma wf_gate (h : Live s e) : (X.gate h).WF :=
  ⟨h.lt'.ne, (X.spoke_ctrl e).short⟩

lemma seam_eq (e) :
    (X.seam e).val = X.S.sc (.const v (T.clock e).seam) :=
  Ctrl.ext (funext fun k => (X.zoom e k).seam)

lemma cut_live (h : Live (o.axes T) e) :
    X.cut (o.axes T) e = LegTwist.edgeCut h.src h.dst (X.seam e) := by
  apply Subtype.ext
  rw [cut,magnify_val, Theme.cut_live h.active, X.amp_pair h.tail h.head, ← X.seam_eq]
  rfl

lemma gate_cuts (h : Live (o.axes T) e) :
    (X.gate h).cuts (.leg (Budget.basic u) _) = X.cuts (o.axes T) [e] := by
  rw [cuts,List.map_singleton, X.cut_live h]
  rfl

lemma cut_dead (h : ¬ Live s e) :
    X.cut s e = 0 := by
  by_cases g : Live T.all e
  · apply Subtype.ext
    apply X.amp_dead
    apply crop_cut_zero
    exact not_and_or.mp fun hs => h ⟨hs.1,hs.2,g.lt⟩
  rw [cut, Theme.cut_dead g,map_zero]

/-- Arch phase fee. -/
def fare (e : Edge ℝ) : Caps (Budget.basic u).u := volume (X.fee e)

/-- Arch bonus. -/
def tip (x : ℝ) : Caps (Budget.basic u).u := volume (X.bonus x)

/-- Switch charge. -/
def ticket (e : Edge ℝ) : Caps (Budget.basic u).u :=
  (X.spoke_ctrl e).ticket (X.tone_ctrl e.1)

lemma sc_fare (e) : X.S.sc (X.song.fare e) = X.fare e :=
  sc_volume ..

lemma ticket_apply (e k) :
    X.ticket e k = (X.spoke e k).charge X.coeff :=
  X.charge_tone ..

lemma sc_ticket (e) : X.S.sc (X.song.ticket e) = X.ticket e :=
  Ctrl.ext (funext fun k => ((X.ticket_apply e k).trans ((X.zoom e k).charge _)).symm)

lemma fare_nonneg (e) : 0 ≤ X.fare e := map_nonneg _ (X.fee_nonneg e)

lemma tip_nonneg (x) : 0 ≤ X.tip x := map_nonneg _ (X.bonus_nonneg x)

lemma ticket_nonneg (e) : 0 ≤ X.ticket e := (X.spoke_ctrl e).ticket_nonneg _

lemma extra_pole (o : Voice) (a : ↥(o.axes T)) :
    X.extra a = (X.W o).pole a (X.cap a) :=
  X.extra_eq a

section
variable (o : Voice)

/-- Edge cap change with arbitrary caps. -/
def stride (h : Live (o.axes T) e) (a b : (X.W o).Cap) :=
  (X.W o).pole h.dst b - (X.W o).pole h.src a

/-- Default edge cap change. -/
def step (h : Live (o.axes T) e) :=
  X.stride o h (X.cap e.1) (X.cap e.2)

/-- Arch phase fee as a twist. -/
def fuel (h : Live (o.axes T) e) :=
  (X.W o).pole h.dst (X.fare e)

/-- Switch charge as a twist. -/
def price (h : Live (o.axes T) e) :=
  (X.W o).pole h.dst (X.ticket e)

/-- Tip as a twist. -/
def gratuity (h : Live (o.axes T) e) :=
  (X.W o).pole h.dst (X.tip e.2)

variable (h : Live (o.axes T) e)

lemma fuel_nonneg : 0 ≤ X.fuel o h := map_nonneg _ (X.fare_nonneg _)

lemma price_nonneg : 0 ≤ X.price o h := map_nonneg _ (X.ticket_nonneg _)

lemma gratuity_nonneg : 0 ≤ X.gratuity o h := map_nonneg _ (X.tip_nonneg _)

lemma step_eq : X.step o h = X.extra h.dst - X.extra h.src := by
  rw [extra_pole,extra_pole]; rfl

lemma bias_sub {σ τ : State T (o.axes T)} (r : Run e σ τ) :
    X.bias τ - X.bias σ = X.step o r.live :=
  (X.bias_run r).trans (X.step_eq ..).symm

lemma pitch_step {σ τ : State T (o.axes T)} (r : Run e σ τ) (f) :
    X.pitch σ f + X.step o r.live = X.pitch τ f := by
  rw [← X.bias_sub o r, ← X.pitch_sub σ τ f, add_sub_cancel]

lemma scale_step : (X.scale _).lin (X.song.step h) = X.step o h := by
  rw [Song.step,map_sub, X.step_eq]; rfl

lemma scale_fuel : (X.scale _).lin (X.song.fuel h) = X.fuel o h := by
  rw [Song.fuel,X.scale_stake,X.sc_fare]; rfl

lemma scale_price : (X.scale _).lin (X.song.price h) = X.price o h := by
  rw [Song.price,X.scale_stake,X.sc_ticket]; rfl

end

/-- Specific payment criterion for switching from cap a to b. -/
def Pays (e : Edge ℝ) (a b : Caps (Budget.basic u).u) : Prop :=
  ∀ k l, (X.spoke e k).Buys l (a k l) ((b - X.ticket e) k l)

variable {X} {a b a' b' : Caps (Budget.basic u).u}

lemma Pays.mono (h : X.Pays e a b) (ha : a' ≤ a) (hb : b ≤ b') :
    X.Pays e a' b' :=
  fun k l => (h k l).mono (ha k l) (sub_le_sub_right hb _ k l)

lemma Pays.of_switchFee
    (h : ∀ k, ((X.spoke e k).switchFee X.coeff).pay (a k) ≤ b k) :
    X.Pays e a b := fun k l => .shift (by
  have hk := h k
  rw [Spoke.switchFee_pay] at hk
  rw [Ctrl.sub_apply, X.ticket_apply]
  exact le_sub_iff_add_le.mpr (hk l))

lemma Pays.of_nominal {a b : Caps v}
    (h : ∀ i, ((T.clock e).switchFee X.coeff).pay (a i) ≤ b i) :
    X.Pays e (X.S.sc a) (X.S.sc b) :=
  .of_switchFee fun k => by
    rw [Scale.sc_apply,Scale.sc_apply,(X.zoom e k).switchFee_pay]
    exact smul_le_smul_of_nonneg_left (h _) (X.place k).len_pos.le

private lemma buys_trivial (v : BSD.Place ℚ) (x y) : (0 : Spoke).Buys v x y := by
  constructor
  all_goals
    simp
    exact (Guards.zero_left _).mono
      (smul_nonneg le_sup_right (Pole.atBase_nonneg _)) ((Pole.isPin_atBase v).smul _)

lemma Pays.trivial (he : T.clock e = 0) : X.Pays e a b := by
  intro k l
  rw [show X.spoke e k = 0 by funext; simp [Perf.spoke,he]]
  exact buys_trivial ..

variable (X)

lemma pays_bonus (he : Live T.all e) :
    X.Pays e (X.cap e.1) (X.cap e.2 - X.tip e.2 - X.fare e) := by
  by_cases h : T.clock e = 0
  · exact .trivial h
  exact .of_switchFee fun k => by
    have hk := X.pay he h k
    rw [X.switchFee_tone,Finsupp.single_add,← add_assoc] at hk
    exact le_sub_iff_add_le.mpr (le_sub_iff_add_le.mpr hk)

lemma pays (he : Live T.all e) :
    X.Pays e (X.cap e.1) (X.cap e.2 - X.fare e) :=
  (X.pays_bonus he).mono le_rfl (sub_le_sub_right (sub_le_self _ (X.tip_nonneg _)) _)

lemma pays_raw (he : Live T.all e) : X.Pays e (X.cap e.1) (X.cap e.2) :=
  (X.pays he).mono le_rfl (sub_le_self _ (X.fare_nonneg _))

end Perf

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
