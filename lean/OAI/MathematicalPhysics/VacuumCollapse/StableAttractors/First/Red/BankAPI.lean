module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Glow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.Anchorage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Banked
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic

/-!
# Reduction estimates in the D regime

`Banked` assumes the quantitative
hypotheses, at any standard level with constant `bank`.

Results are typically bounds `P` with a subpower (`N.Bd 0`) cost,
stating `P` with arbitrary parameters before specializing to the Run.
Indeed we prove them outside Run first, with the hypotheses at a
suitable level and fixed constant; any infinite cost works.
`Vault.draw` then transfers: cost on a Run can be a function of `bank`
and is thus subpower.

For the symbol estimates `symbol_order` and `symbol_re`, we need
`N`-calibration to arbitrary standard orders. The cost can depend
on the derivative (`draw_sym`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

open scoped Price

attribute [local instance] Run.curr

/-- Pay for estimates on banked runs: test off-run with any fixed input cost `K`
and any huge output cost `B`, to obtain a subpower output cost. -/
public theorem Vault.draw [Run] {α : Type*} {x : ℋ α}
    (Q : α → ℝ → Prop) (hx : Ev (Q x bank)) (P : α → ℝ → Prop)
    (h : ∀ (y : ℋ α) (K : ℝ), Ev (Q y K) → ∀ B : ℋ ℝ, (∀ C : ℝ, Ev (C ≤ B)) → Ev (P y B)) :
    ∃ B : ℋ ℝ, N.Bd 0 B ∧ Ev (P x B) := /-impl-/ by
  choose U hU using fun K => Tide.budget (fun y B => Q y K → P y B)
    (fun y B hb => Ev.imp_iff.mpr (fun hy => h y K hy B hb))
  exact ⟨_, N_bank_fun U, hx.mono (hU _ _)⟩

-- begin internal

open Bridge Tide
open Torus (br)

namespace Vault

set_option synthInstance.maxSize 512
open scoped Accelerate FastGear
open Filter Topology
variable {n : ℕ}

theorem huge_dom {B : ℋ ℝ} (h : Huge B) {F : Type*} [Norm F] {x : ℋ F} {r : ℋ ℝ}
    (hx : ordinary.Dom x r) : Ev (‖x‖ ≤ B * |r|) := by
  obtain ⟨C, hx⟩ := hx
  evt [hx, h C] with hx hc
  exact hx.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

section

variable [Run] {α : Type*} {x : ℋ α}

theorem draw_sym (Q : ℕ → α → ℝ → Prop) (hx : ∀ n, Ev (Q n x bank))
    {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → E → F) (z : α → E) (c : α → ι → ℝ) (r : α → ℝ)
    (h : ∀ (n : ℕ) (y : ℋ α) (K : ℝ), Ev (Q n y K) →
      ordinary.Sym n (f y) (z y) (c y) (r y)) :
    N.g.Sym ⊤ (f x) (z x) (c x) (r x) where
  uc n _ := by
    obtain ⟨_, -, hr⟩ := draw _ (hx n) (fun y _ => CAt n (f y) (z y))
      (fun y K hy _ _ => (h n y K hy).uc n le_rfl)
    exact hr
  bound w _ _ := by
    obtain ⟨_, hb, he⟩ := draw _ (hx w.length)
      (fun y B => ‖pds w (f y) (z y)‖ ≤ B * |r y * (w.map (c y)).prod|)
      (fun y K hy _ hb => huge_dom hb ((h _ y K hy).bound w le_rfl))
    intro ε heps
    evt [he, hb ε heps] with he hb
    exact he.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (abs_nonneg _))

end

section

variable [Run] {a : ℋ Anchor} {c : ℋ Cell}

theorem draw_dock (h : Banked a c) (n : ℕ) (P : ℕ → Anchor → ℝ → Prop)
    (hp : ∀ {k : ℋ ℕ} {a : ℋ Anchor}, Moored n k a →
      ∀ B : ℋ ℝ, Huge B → Ev (P k a B)) :
    ∃ B : ℋ ℝ, N.Bd 0 B ∧ Ev (P per a B) :=
  draw (x := (per, a)) (fun x => Dock n x.1 x.2) (h.dock n)
    (fun x => P x.1 x.2) (fun _ K hk => hp ⟨K, hk⟩)

end

section
open Gear hiding norm C
open Route

variable {k : ℋ ℕ} {c : ℋ Cell}

abbrev Fat (n k : ℕ) (c : Cell) (K : ℝ) :=
  Room n k c.g K ∧ Level false k n c.β K ∧ Level false k (n+1) (bright c) K

theorem plump (hn : 20 ≤ n) {K : ℝ} (h : Ev (Fat n k c K)) : Plump n k c :=
  ⟨⟨⟨hn, K, h.mono fun x => x.1⟩, max K 1, by positivity,
    h.mono fun x => x.2.1.mono (by rw [mul_one]; exact le_max_left ..)⟩,
    max K 1, by positivity, h.mono fun x => x.2.2.mono (by rw [mul_one]; exact le_max_left ..)⟩

variable [Run] {a : ℋ Anchor}

theorem spend (h : Banked a c) (hn : 20 ≤ n) (P : ℕ → Cell → ℝ → Prop)
    (f : ∀ {k : ℋ ℕ} {c : ℋ Cell}, Plump n k c → ∀ {K : ℋ ℝ}, Huge K → Ev (P k c K)) :
    ∃ K : ℋ ℝ, N.Bd 0 K ∧ Ev (P per c K) := by
  have g := h.gas (n+1)
  push_cast at g
  exact draw (x := (per, c)) (fun y => Fat n y.1 y.2)
    ((h.room n).and ((h.launch n).and g)) (fun y => P y.1 y.2)
    (fun _ _ x K => f (plump hn x) (K := K))

end

open DSS

theorem flavor (a : Anchor) (i j l : IX) : realSym (a.symbol i j l) := by
  rw [symbol_op_raw]
  exact fun x _ ξ => mark_conj _ _ _

section

variable {a : Anchor} {k : ℕ} {K : ℝ}

theorem symbol_echo (h : Dock n k a K) (i j l : IX) : echoSym k (a.symbol i j l) := by
  rw [symbol_op_raw]
  intro ξ x
  simp only [mark, (canvas h east_ok).echo i j l x]

theorem inner (h : Dock n k a K) (i j l : IX) {x} (hx : x ≠ 0) (hc : x ∈ cone a.d) :
    ∀ᶠ y in 𝓝 x, ∀ v, chart a east i j l y 0 (-v) = -chart a east i j l y 0 v := by
  have hi : ((a.e+a.d)/2) * len x < x 0 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by price [(layout h).gap]) (len_pos.mpr hx)) hc
  have hce : Continuous (fun y : Pt => ((a.e+a.d)/2) * len y) := by fun_prop
  filter_upwards [hce.continuousAt.eventually_lt (continuous_apply 0).continuousAt hi] with y hy
  intro v
  have he := amp_odd ((exposed h).lower (by decide)) (y := y) hy.le east (unit l) v
  simp only [chart, he, Pi.neg_apply]

end

theorem cap_cost (g : Gauge) (z : Pt × Pt) :
    (standard g).cap z = cost z.1 (br z.2)⁻¹ := by
  simp [Regime.cap, standard, cost, Real.rpow_neg_one]

end Vault

open Vault

-- end internal

public section

theorem continuous_symbol {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {k : ℕ} {e d K : ℝ} {g : Y → Met}
    (ha : ∀ y, Dock 1 k ⟨e, d, g y⟩ K)
    (hg : ∀ x, Continuous (fun y => g y x))
    (i j l : Fin 4) (z : X 4 × X 4) :
    Continuous (fun y => Anchor.symbol ⟨e, d, g y⟩ i j l z) := /-impl-/ by
  simp only [symbol_op_raw]
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_of_follows
  intro y hy
  have h := (family_freeze ha hg (y := y) (z := v) hy).cv_mark z east i j l
  exact h

namespace Banked

variable [Run] {a : ℋ Anchor} {c : ℋ Cell}

/-- Subpower bound on B in its natural order. -/
theorem B_bound (h : Banked a c) (s : ℝ) :
    let P (k : ℕ) (a : Anchor) (K : ℝ) :=
      0 ≤ K ∧ ∀ f, Gear.Has k 6 f → Gear.Has k s f →
        Gear.Bd k (s+1) (a.B f) (K * Gear.norm k s f)
    ∃ K : ℋ ℝ, N.Bd 0 K ∧ Ev (P per a K) := /-impl-/ by
  intro P
  obtain ⟨n, hn⟩ := exists_nat_gt |s|
  refine draw_dock h n P ?_
  intro k a ha B hB
  unfold P
  obtain ⟨C, hC⟩ := (B_hoist ha (s := s) (by price)).flat
  evt [hC, hB C, hB 0] with hc he hb
  exact ⟨hb, fun _ hf hf' => (hc.mono he).total hf ⟨hf', le_rfl⟩⟩

/-- Pointwise bound interpolating between sup and a negative norm. -/
theorem B_sup (h : Banked a c) :
    let P (k : ℕ) (a : Anchor) (K : ℝ) :=
      0 ≤ K ∧ ∀ f, Gear.Has k 6 f → ∀ M : ℝ, (∀ x, ‖f x‖ ≤ M) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∀ x, ‖a.B f x‖ ≤ K * (ε * M + ε⁻¹^20 * Gear.norm k (-1) f)
    ∃ K : ℋ ℝ, N.Bd 0 K ∧ Ev (P per a K) := /-impl-/ by
  intro P
  refine draw_dock h 0 P ?_
  intro k a ha B hB
  unfold P
  refine Ev.and (hB 0) (Ev.forall_imp.mpr fun f hf => Ev.forall_imp.mpr fun M hm =>
    Ev.forall_imp.mpr fun ε he => Ev.imp_iff.mpr fun he' => Ev.forall_iff.mpr fun x => ?_)
  have hu : Ev (DSS.Ub (-1) f (Gear.norm k (-1) f)) := by
    evt [hf, ha.based.pos] with hf hk
    exact (bridge_ub.mp ((hf.lower (by norm_num)).bd.ub hk)).2
  have heq := huge_dom hB ((B_weft ha).suppoint (by norm_num [slots, load])
    (hf.mono (fun h => bridge_has h)) hu hm (he.and he') x)
  evt [heq, hm, he]
  have hn := Gear.norm_nonneg k (-1) f
  have hM := (norm_nonneg _).trans (hm 0)
  rwa [abs_of_nonneg (by positivity)] at heq

/-- Sufficient low-order test for reduction safety in vacuum correction. -/
theorem safe (h : Banked a c) :
    let P (k : ℕ) (a : Anchor) (K : ℝ) :=
      0 < K ∧ ∀ g, (∃ C, Base k 20 g C) →
        (∀ f : Met, Gear.Has k 9 f →
          K * Gear.norm k (-0.495) (subD g a.g f) ≤ Gear.norm k 0.505 f) →
        Safe k a.ref g K
    ∃ K : ℋ ℝ, N.Bd 0 K ∧ Ev (P per a K) := /-impl-/ by
  intro P
  refine draw_dock h 0 P ?_
  intro k a ha K hK
  unfold P
  refine hK.pos.and (Ev.forall_imp.mpr fun g hg => Ev.imp_iff.mpr fun ht => ?_)
  have hv : Ev (Haven k g) :=
    hg.mono fun ⟨_, b⟩ => ⟨le_rfl, _, Ev.all (b.lower (by norm_num))⟩
  obtain ⟨C, w⟩ := small_secure ha hK hv ht
  exact (w.and (hK C)).mono fun u => u.1.weaken u.2

section
open Route -- internal

/-- Linearized gas contribution (stress moment): fractional gain. -/
theorem dG_bound (h : Banked a c) (s : ℝ) (hs : 0 ≤ s) :
    let P (k : ℕ) (c : Cell) (K : ℝ) :=
      0 ≤ K ∧ ∀ u : Cell, (u.β = 0 ∨ ∃ j : ℕ, s = j) →
        Gear.Has k (max 20 (⌈s⌉₊ : ℝ) + 1) u.g →
        Gear.Has k (max 20 (⌈s⌉₊ : ℝ)) u.β →
        Gear.Bd k (s+0.01) (dG c u)
          (K * (Gear.norm k (s+1) u.g + Gear.norm k s u.β))
    ∃ K : ℋ ℝ, N.Bd 0 K ∧ Ev (P per c K) := /-impl-/ by
  intro P
  let m := max 20 ⌈s⌉₊
  have l : s ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  refine spend h (n := m) (le_max_left ..) P ?_
  intro k c p K a
  unfold P
  rw [show max 20 (⌈s⌉₊ : ℝ) = m from by simp [m]]
  refine (a 0).and (Ev.forall_imp.mpr fun u hm =>
    Ev.imp_iff.mpr fun x => Ev.imp_iff.mpr fun y => ?_)
  have q : Ready m k u := (x.and y).mono fun b => ⟨b.1, b.2⟩
  have i := Gear.big_norm (low x (add_le_add_left l 1))
  have j := Gear.big_norm (low y l)
  refine Gear.Pace.huge (T := true) (p.gain q hs l ?_
    ⟨i.mono (j.nn.mono le_add_of_nonneg_right), j.mono (i.nn.mono le_add_of_nonneg_left)⟩) a
  by_cases h : ∃ j : ℕ, s = j
  · exact .inr h
  exact .inl (hm.mono fun b => b.resolve_right h)

/-- Sup stability for approximate solutions and linearization to quadratic
accuracy. Here b can be built from radiation fields. -/
theorem gas_taylor (h : Banked a c) :
    let P (k : ℕ) (c : Cell) (K : ℝ) :=
      0 < K ∧ ∀ (u : Cell) (d δ : ℝ), K * d ≤ 1 →
        u.g.Symm → Gear.Bd k 30 u.g d → Gear.Bd k 30 u.β d →
        ∀ b : Br, Gas 4 b → initial b = (c+u : Cell).β * (c+u : Cell).β →
        (∀ x p, len p = 1 → |tr (c.g + u.g) b x p| ≤ δ) →
        (∀ x p, len p = 1 → |b x p - bright c x p - dbright c u x p| ≤ K * (δ + d^2)) ∧
        (∀ x, ‖mom (c.g + u.g) b x - (G c x + dG c u x)‖ ≤ K * (δ + d^2))
    ∃ K : ℋ ℝ, N.Bd 0 K ∧ Ev (P per c K) := /-impl-/ by
  intro P
  refine spend h (n := 29) (by decide) P ?_
  intro k c p K l
  unfold P
  refine l.pos.and (Ev.forall_iff.mpr fun u => Ev.forall_iff.mpr fun d =>
    Ev.forall_imp.mpr fun δ v =>
    Ev.imp_iff.mpr fun s => Ev.imp_iff.mpr fun m => Ev.imp_iff.mpr fun t => ?_)
  have w : Cost true k (29 : ℕ) u d :=
    ⟨Gear.pace_big (m.mono fun a => a.lower (by norm_num)),
      Gear.pace_big (t.mono fun a => a.lower (by norm_num))⟩
  have cv : Cv d 0 := by
    refine tendsto_order.mpr ⟨fun _ a => w.met.nn.mono (a.trans_le), fun b hb => ?_⟩
    change Ev (d < b)
    evt [l (2/b), v] with i v
    price
  refine (p.approx w cv s l).mono ?_
  intro _ h b m e r
  have y := h b δ ⟨m, e, r⟩
  exact ⟨y.1, fun x => by rw [← sub_sub]; exact y.2 x⟩

end

open DSS

/-- Symbol estimates. -/
theorem symbol_order (h : Banked a c) (i j l : Fin 4) :
    (standard N.g).S (-1) 1 (a.symbol i j l) ∧
    Ev (realSym (a.symbol i j l)) ∧ Ev (echoSym per (a.symbol i j l)) := /-impl-/ by
  refine ⟨?_, Ev.all (flavor _ _ _ _), (h.dock 0).mono (fun ha => symbol_echo ha _ _ _)⟩
  intro z hz
  simp only [cap_cost, one_mul, Real.rpow_neg_one, symbol_op_raw]
  refine draw_sym (x := (per, a, z)) (fun n y K => Dock n y.1 y.2.1 K ∧ y.2.2.1 ≠ 0)
    (fun n => (h.dock n).and hz) (fun y => mark (chart y.2.1 east i j l))
    (fun y => y.2.2) (fun y => cost y.2.2.1 (br y.2.2.2)⁻¹) (fun y => (br y.2.2.2)⁻¹) ?_
  intro n y K hy
  obtain ⟨ha, hx⟩ := Ev.and_iff.mp hy
  have hr := ((B_weft (n := n) ⟨K, ha⟩).joint i j l).ripple.marked (j := n) (ξ := y.2.2.2) hx
    (by unfold load; omega)
  simpa using hr

/-- Inside the smaller cap the symbol is imaginary at principal order. -/
theorem symbol_re (h : Banked a c) (i j l : Fin 4)
    {z : ℋ (X 4 × X 4)}
    (hx : Ev (z.1 ≠ 0 ∧ z.1 ∈ cone a.d)) :
    N.g.Sym ⊤ (fun q => (a.symbol i j l q).re) z ((standard N.g).cap z)
      (Torus.br z.2 ^ (-2 : ℝ)) := /-impl-/ by
  have sq (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    simpa only [Nat.cast_ofNat, zpow_neg, zpow_ofNat] using Real.rpow_neg_natCast x 2
  simp only [cap_cost, sq, symbol_op_raw]
  refine draw_sym (x := (per, a, z))
    (fun n y K => Dock n y.1 y.2.1 K ∧ y.2.2.1 ≠ 0 ∧ y.2.2.1 ∈ cone y.2.1.d)
    (fun n => (h.dock n).and hx)
    (fun y q => (mark (chart y.2.1 east i j l) q).re)
    (fun y => y.2.2) (fun y => cost y.2.2.1 (br y.2.2.2)⁻¹) (fun y => (br y.2.2.2 ^ 2)⁻¹) ?_
  intro n y K hy
  obtain ⟨ha, hc⟩ := Ev.and_iff.mp hy
  have hr := ((B_weft (n := n) ⟨K, ha⟩).joint i j l).marked_re (j := n) (ξ := y.2.2.2)
    (Ev.and_iff.mp hc).1 (hy.mono (fun h => inner h.1 i j l h.2.1 h.2.2))
    (by unfold load; omega)
  simpa using hr

/-- Op remainder is smoothing. -/
theorem symbol_op (h : Banked a c) (i j : Fin 4) {s : ℝ} (hs : 0 ≤ s) :
    let P (k : ℕ) (a : Anchor) (K : ℝ) :=
      0 ≤ K ∧ ∀ f : Vec, Gear.Has k 10 f →
        Gear.Bd k s
          (fun x => a.B f x i j - ∑ l, op (a.symbol i j l) (fun y => f y l) x)
          (K * Gear.norm k (-s) f)
    ∃ K : ℋ ℝ, N.Bd 0 K ∧ Ev (P per a K) := /-impl-/ by
  intro P
  obtain ⟨r, hr⟩ := exists_nat_gt (2*s)
  refine draw_dock h (slots s r) P ?_
  intro k a ha B hB
  unfold P
  have hw := B_weft ha
  obtain ⟨C, hC⟩ := (hw.fringe_hoist (r := r) (s := -s) (t := s)
    (by price) (by unfold load; omega) i j).flat
  evt [hw.shape, hC, hB C, hB 0] with hw' hc hl hb
  refine ⟨hb, fun f hf => ?_⟩
  have hg : ∀ x, x ≠ 0 → CAt 5 f x :=
    (bridge_has hf).cOn (n := 5) (by norm_num)
  simp only [symbol_op_raw, hw'.op_diff hg]
  exact (hc.mono hl).total (hf.lower (by norm_num)) (hf.lower (by price)).bd

end Banked

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
