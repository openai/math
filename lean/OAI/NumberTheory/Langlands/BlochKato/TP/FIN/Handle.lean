module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.TuneClean
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Beam
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Route

/-!
# Working over a forest node

If the cuts are a tree and contain the axis, the pinned slot cap
is concentrated. Cold or hot enough widths guarantee concentration
of slots as well. No eligibility or coefficient data needed.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP
open Function

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {p : ℕ}

open scoped DC in
lemma cycles_inj {X Y : DC R} {f : X ⟶d Y} (h : Injective f.f) (i) :
    Injective (f.cycles i) :=
  fun _ _ e => Subtype.ext (h (congrArg Subtype.val e))

open scoped DC in
lemma cycles_bij {X Y : DC R} {f : X ⟶d Y} (h : Bijective f.f) (i) :
    Bijective (f.cycles i) := by
  refine ⟨cycles_inj h.1 _, ?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := h.2 y
  rw [DC.mem_cycles] at hy
  have a : X.p i x = x := h.1 (by rw [←f.p_f]; exact hy.1)
  have b : X.d x = 0 := h.1 (by rw [←f.d_f,map_zero]; exact hy.2)
  exact ⟨⟨x,a,b⟩,rfl⟩

/-- Uniform Canopy (without choosing a Bed). -/
structure Green (W : Warp R (Paint K)) (p : ℕ) (T : Finset ℕ) : Prop where
  flat : W.Flat p
  can (m) : ∃ t, Canopy (W.F m) t T

lemma Green.mono {W : Warp R (Paint K)} {T T'} (h : Green W p T) (i : T ⊆ T') :
    Green W p T' := ⟨h.flat,fun m => (h.can m).imp (fun _ g => g.mono i)⟩

namespace Node

structure Handle (N : Node K R) (p : ℕ) (T : Finset ℕ) : Prop where
  green : Green N.W p T
  tree : LoomTree (shortRoad K) T N.cuts
  axis : N.x ∈ T

def Focus (N : Node K R) (d : Holes) (i : ℤ) : Prop :=
  ∀ m, ((N.slot d).X m).Pure i

lemma twist_eq (N : Node K R) (d e : Holes) :
    N.twist d = N.twist e - drip K N.x (d-e) := by
  unfold twist
  rw [map_sub, sub_sub_eq_add_sub, neg_add_cancel,zero_sub]

namespace Handle
variable {N : Node K R} {T} (h : N.Handle p T)
  {x y : ℕ} {d e : Holes}
include h

lemma finite : N.cuts.Finite := h.tree.forest.finite

lemma peg (d) : Pegs K T (N.twist d) := (Pegs.drip h.axis d).neg


lemma reg (m) : (N.W.F m).Reg N.cuts :=
  (h.green.can m).choose_spec.loom.reg h.tree.forest

lemma covered (m) : (N.W.F m).Covered :=
  (h.green.can m).choose_spec.loom.covered

lemma flat_any (a) : (N.W.slot N.cuts a).Flat p :=
  h.green.flat.slot h.finite h.reg _

lemma flat (d) : (N.slot d).Flat p := h.flat_any _

lemma nonneg (d m) : ((N.slot d).X m).Nonneg :=
  (h.green.can m).choose_spec.loom.pos.slot _ _

lemma Γzero (cold : N.Focus d 1) (m) (x : (N.Γ d).X m) : x=0 :=
  (h.nonneg d m).cycle_zero (cold m 0 (by decide)) x

lemma ΓLzero (cold : N.Focus d 1) (x : (N.Γ d).L p) : x=0 := by
  obtain ⟨k,y,rfl⟩ := (N.Γ d).lim.exists_frac x
  have : y=0 := Tower.ext _ (fun m => h.Γzero cold m _)
  rw [this,map_zero]

lemma Γflat (hot : N.Focus d 0) : (N.Γ d).Flat p :=
  (h.flat d).cycles_flat 0 (hot 1 _ (by decide))

lemma lower (d m) : ((N.slot d).X m).AtLeast 0 :=
  (h.green.can m).choose_spec.lower h.tree (h.peg d)

lemma upper (d m) : ((N.slot d).X m).AtMost 1 :=
  (h.green.can m).choose_spec.upper h.tree (h.peg d)

lemma monic (m x) {q} (hq : 0 ≤ q) : (N.W.F m).Monic N.cuts (tack K x q) :=
  (h.green.can m).choose_spec.monic h.tree x hq

lemma rad (m u x) : (N.W.F m).RadReg (Tuner.trig K u x) N.cuts :=
  (h.green.can m).choose_spec.rad h.tree u x

section
variable [Fabric.ForestTheorem]

theorem threshold (hx : x ∈ T) {a} (ha : Pegs K T a) :
    ∃ C, ∀ d, ∀ m,
      (C ≤ charge d → ((N.W.slot N.cuts (a-drip K x d)).X m).Pure 1) ∧
      (charge d ≤ -C → ((N.W.slot N.cuts (a-drip K x d)).X m).Pure 0) := by
  obtain ⟨C,c⟩ := (h.green.can 1).choose_spec.threshold h.tree hx ha
  exact ⟨C, fun d m =>
    ⟨fun hd i hi => (h.flat_any _).van_of_one i ((c d).1 hd i hi) m,
     fun hd i hi => (h.flat_any _).van_of_one i ((c d).2 hd i hi) m⟩⟩


theorem extremes :
    ∃ C, (∀ d, C ≤ charge d → N.Focus d 1) ∧ (∀ d, charge d ≤ -C → N.Focus d 0) := by
  obtain ⟨C,c⟩ := h.threshold h.axis Pegs.zero
  simp only [zero_sub] at c
  exact ⟨C, fun d hd m => (c d m).1 hd, fun d hd m => (c d m).2 hd⟩

end

lemma clean (m d u) (hx : x ∈ T) :
    (N.W.F m).CapClean (Tuner.trig K u x) N.cuts (N.twist d) :=
  (h.green.can m).choose_spec.clean h.tree (h.peg d) u hx

lemma window_pure (d u) (hx : x ∈ T) {t} (ht : 0 ≤ t) (m) :
    ((N.W.slot (N.panes u x t) (N.twist d)).X m).Pure 0 :=
  (h.clean m d u hx).slot ht

lemma window_forest (u x) {t} (ht : 0 ≤ t) :
    Forest (shortRoad K) (N.panes u x t) := by
  have pos : 0 ≤ u.arrow t := map_nonneg u.arrow ht
  exact h.tree.forest_insert_mark x ((Pole.pin_nonneg ..).mpr pos)

lemma window_flat (d u x) {t} (ht : 0 ≤ t) :
    (N.W.slot (N.panes u x t) (N.twist d)).Flat p :=
  h.green.flat.slot (h.window_forest u x ht).finite
    (fun m => (h.green.can m).choose_spec.loom.reg (h.window_forest u x ht)) _

lemma cap_flat (d u x) : (N.cap d u x).Flat p :=
  N.W.flat_cap (fun _ ht => h.window_flat d u x ht)

lemma cap_pure (d u) (hx : x ∈ T) (m) : ((N.cap d u x).X m).Pure 0 :=
  (h.clean m d u hx).pure


lemma tail_flat (d u) (hx : x ∈ T) : (N.Tail d u x).Flat p :=
  (h.cap_flat d u x).cycles_flat 0 (h.cap_pure d u hx 1 _ (by decide))

lemma window_cycles_flat (d u) (hx : x ∈ T) {t} (ht : 0 ≤ t) :
    ((N.W.slot (N.panes u x t) (N.twist d)).cycles 0).Flat p :=
  (h.window_flat d u x ht).cycles_flat 0 (h.window_pure d u hx ht 1 _ (by decide))

lemma up_inj (i : e ≤ d) (m) : Injective ((N.up i).slot.f m).f := by
  have mm : (N.W.F m).Monic N.cuts (drip K N.x (d-e)) :=
    h.monic m N.x (jet_nonneg (sub_nonneg.mpr i))
  exact mm.inj_of (N.anti i) (le_of_eq (by rw [N.twist_eq d e,sub_add_cancel]))

lemma cap_inj (i : e ≤ d) (u m) :
    Injective (((N.up i).cap u N.x).f m).f :=
  tuned_inj (h.covered m) u (h.rad m u N.x) (N.anti i)
    (sub_nonneg.mpr i) (N.twist_eq d e)

lemma cap_off (i : e ≤ d) (u : Tuner) (eq : d u.v = e u.v) (m) :
    Bijective (((N.up i).cap u N.x).f m).f :=
  off_place (h.covered m) u (N.anti i) (sub_nonneg.mpr i)
    (by simp [eq]) (N.twist_eq d e)


lemma tail_inj (i : e ≤ d) (u m) :
    Injective (((N.up i).tail u N.x).f m) :=
  cycles_inj (h.cap_inj i u m) 0

lemma tail_off (i : e ≤ d) (u : Tuner) (eq : d u.v = e u.v) (m) :
    Bijective (((N.up i).tail u N.x).f m) :=
  cycles_bij (h.cap_off i u eq m) 0

lemma cap_short (i : e ≤ d) (u : Tuner) (m)
    {t} (ht : 0 ≤ t) (tim : d u.v - e u.v = t*u.gain) :
    DC.Short (((N.up i).cap u N.x).f m) ((N.window e u N.x t ht).f m) :=
  .ofSES (tuned_ses (h.covered m) u (h.rad m u N.x) (N.anti i)
    (sub_nonneg.mpr i) (N.twist_eq d e) ht tim)


open Filter
open scoped NNReal

section Temp
variable [Fabric.ForestTheorem]

lemma freeze {S : Finset VPlace} (hS : 1 < S.card)
    (J : Finset ℕ) (b : Board) :
    ∀ᶠ (D : ℝ≥0) in atTop,
      N.Focus (Route.mk J S b D).cold 1 ∧ N.Focus (Route.mk J S b D).day 1 := by
  obtain ⟨C,c,_⟩ := h.extremes
  filter_upwards [eventually_ge_atTop C.toNNReal] with D hD
  have H : C ≤ D := Real.toNNReal_le_iff_le_coe.mp hD
  have a : 2 ≤ (S.card:ℝ) := by exact_mod_cast hS
  have := mul_le_mul_of_nonneg_right a (NNReal.coe_nonneg D)
  constructor <;> apply c <;> simp [Route.day,Route.cold,charge_blanket] <;> linarith [NNReal.coe_nonneg D]

lemma heat (R : Route) (w) :
    ∀ᶠ h in atTop,
      N.Focus (R.hot h) 0 ∧ N.Focus (R.stake w h) 0 ∧
      N.Focus (R.sunStake w h) 0 ∧ N.Focus (R.wide w h) 0 := by
  obtain ⟨C,_,c⟩ := h.extremes
  filter_upwards [eventually_ge_atTop (charge R.cold + C).toNNReal] with t ht
  replace ht := Real.toNNReal_le_iff_le_coe.mp ht
  refine ⟨c _ ?_,c _ ?_,c _ ?_,c _ ?_⟩
  all_goals
    simp [Route.day,Route.wide,Route.sunStake,Route.hot,Route.stake]
    linarith [NNReal.coe_nonneg R.D,NNReal.coe_nonneg t]

lemma hot_window (hx : x ∈ T) (R : Route) (u : Tuner) (t) (ht : 0 ≤ t) :
    ∀ᶠ w in atTop, ∀ m z, ∃ y : (N.Γ (R.hot w)).X m,
      ((N.window (R.hot w) u x t ht).cycles 0).f m
        (((N.load (R.hot w) u x).f m y) - z) = 0 := by
  have hp : Pegs K T (-(u.trig K x t)) := (Pegs.tack hx _).neg
  obtain ⟨C,c⟩ := h.threshold h.axis hp
  filter_upwards [eventually_ge_atTop (charge R.day + C).toNNReal] with w hw
  replace hw := Real.toNNReal_le_iff_le_coe.mp hw
  intro m z
  have low : ((N.W.F m).slot N.cuts (N.twist (R.hot w)-u.trig K x t)).Van 1 := by
    unfold Node.twist
    rw [neg_sub_comm]
    exact (c (R.hot w) m).2 (by simp only [Route.hot,map_sub, charge_single]; linarith)
      1 (by decide)
  have i : (N.W.F m).Monic N.cuts (u.trig K x t) :=
    h.monic m x (map_nonneg u.arrow ht)
  obtain ⟨y,hy⟩ := ((i.short (N.twist (R.hot w))).ses_cycles 0 low).surj
    (((N.window (R.hot w) u x t ht).cycles 0).f m z)
  refine ⟨y,?_⟩
  rw [map_sub,sub_eq_zero]
  refine Eq.trans ?_ hy
  exact Subtype.ext ((N.W.F m).capEval_slot [u.trig K x] _ _ t ht y.1)

end Temp

end Handle

end Node


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
