module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Amplify
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereEigen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev

/-!
# High-mode gain

Convert direct gas launches to actual tangents (`Amp.support`). Two ingredients:

* Gain-of-derivative and orthogonality give little-o for direct stress in
  the bulk, by compactness. Concretely: at order 0 we have a bounded
  linear map (of tones in √power norm) into stress of order +0.01. So each
  Fourier coefficient is o(1) at high modes, by Bessel. Thus L² is o(1)
  (compact embedding); we also interpolate to get little-o at orders
  1 and 2 after dividing by powers of mode frequency.
* Thus the frame correction is small, as is its normalized Einstein
  variation (a second application of transport estimates to bound its
  induced stress). See `Sound` for the resulting horizon estimates.
-/
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp

set_option autoImplicit false

open Drive Cyl Red Solve Filter Topology
open scoped Accelerate FastAdditive FastGear

@[expose] public section

def Handles (a : Model) (f : Met) (g : Frame) (B : ℝ) : Prop :=
  Admissible a.q g ∧
  a.u.derr g = (f, 0) ∧
  ∀ j : ℕ, j ≤ a.q →
    Gear.Bd 1 j g (B * Gear.norm 1 j f) ∧ Gear.Bd 1 (j+1) g.g (B * Gear.norm 1 j f)

/-- Input on correcting a conserved Einstein forcing (`Solve.corrector`). -/
def Corrector (a : Model) : Prop :=
  ∃ (R : Met →ₗ[ℝ] Frame) (B : ℝ), ∀ f : Met,
    f.Symm → D a.u.g f = 0 → Gear.Has 1 a.q f → Gear.CSS f →
    Handles a f (R f) B

end

lemma Handles.packet {a f g B} (h : Handles a f g B) : a.Packet g f :=
  ⟨h.1, h.2.1⟩

namespace Bridge

/-! ## Orthogonality -/

open MeasureTheory

def product (f g : X 3 → X 4) := ∫ n, f n ⬝ᵥ g n ∂area 3

variable {f g h : X 3 → X 4} {k m : ℕ}

lemma prod_comm (f g) : product f g = product g f := by
  unfold product
  simp_rw [dotProduct_comm (f _)]

abbrev readable (f : X 3 → X 4) := ContinuousOn f (StableAttractors.shell 3)

lemma is_int (u : readable f) (v : readable g) :
    Integrable (fun n => f n ⬝ᵥ g n) (area 3) :=
  integrable_area (by unfold readable at *; unfold dotProduct; fun_prop)

lemma prod_add (u : readable f) (v : readable g) (w : readable h) :
    product (f+g) h = product f h + product g h := by
  simp_rw [product, Pi.add_apply, add_dotProduct]
  exact integral_add (is_int u w) (is_int v w)

lemma prod_smul (b : ℝ) (f g) : product (b • f) g = b * product f g := by
  simp [product, smul_dotProduct, integral_const_mul]

lemma mode_readable (u : Spin.Mode m f) : readable f :=
  u.smoothOn.continuousOn

lemma energy (u : Spin.Mode k f) (v : Spin.Mode m g) :
    -angEig 3 k * product f g =
      ∑ i, - product (Spin.derive i f) (Spin.derive i g) := by
  rw [← prod_smul]
  simp_rw [product, Pi.smul_apply, ← u.casimir, sum_dotProduct]
  rw [integral_finsetSum _ (fun i _ => is_int (mode_readable ((u.derive i).derive i)) (mode_readable v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Spin.integral_derive_dot i ((u.derive i).smoothOn.lower le_top) (v.smoothOn.lower le_top)

lemma ortho (u : Spin.Mode k f) (v : Spin.Mode m g) (lt : k < m) :
    product f g = 0 := by
  suffices -angEig 3 k * product f g = -angEig 3 m * product f g from
    (mul_eq_mul_right_iff.mp this).resolve_left
      (neg_injective.ne (angEig_strictMono (by decide) lt).ne)
  rw [energy u v, prod_comm f, energy v u]
  simp_rw [prod_comm (Spin.derive _ f)]

def tones : Submodule ℝ Response where
  carrier := {w | Tone w}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' u v s := Submodule.add_mem _ (u s) (v s)
  smul_mem' b _ u s := Submodule.smul_mem _ b (u s)

def pair (x y : Response) :=
  product (x .inner) (y .inner) + product (x .outer) (y .outer)

lemma power_eq (x : Response) : power x = pair x x := by
  simp [power, pair, total, len_sq_dot, product]

variable {x y z : Response}

lemma pair_add (u : Tone x) (v : Tone y) (w : Tone z) :
    pair (x+y) z = pair x z + pair y z := by
  simp only [pair, Pi.add_apply, prod_add (u.cont _) (v.cont _) (w.cont _)]
  exact add_add_add_comm ..

lemma pair_comm (x y) : pair x y = pair y x := by
  simp [pair, prod_comm (x _)]

lemma pair_smul (b : ℝ) (x y) : pair (b • x) y = b * pair x y := by
  simp [pair, prod_smul, mul_add]

lemma power_smul (b : ℝ) (x) : power (b • x) = b^2 * power x := by
  rw [power_eq, pair_smul, pair_comm, pair_smul, power_eq]
  ring

lemma power_add (u : Tone x) (v : Tone y) (w : pair x y = 0) :
    power (x+y) = power x + power y := by
  rw [power_eq, pair_add u v (tones.add_mem u v), pair_comm x, pair_add u v u,
    pair_comm y (x+y), pair_add u v v, pair_comm y x, power_eq, power_eq, w]
  ring

/-! ## Bessel and compact embedding -/

/-- Bessel argument for an additive scalar probe: if not fading,
sum n² orthogonal unit responses and divide by n. This has unit power,
but probe value at least nε. -/
lemma faint_pos {k : ℋ ℕ} {w : ℋ Response} (high : High k w)
    (p : Response → ℝ)
    (add : ∀ x y, Tone x → Tone y → p (x+y) = p x + p y)
    (bd : ∃ C : ℝ, ∀ x, Tone x → power x ≤ 1 → p x ≤ C) {ε : ℝ} (he : 0 < ε) :
    Ev (p w < ε) := by
  have ze : Tone 0 := tones.zero_mem
  have pz : p 0 = 0 := by simpa using add 0 0 ze ze
  by_contra no
  have bad : Ev (ε ≤ p w) := (Ev.not_iff.mpr no).mono fun h => not_lt.mp h
  have build (n : ℕ) : ∃ x, Tone x ∧ power x = n ∧ n*ε ≤ p x ∧ Ev (pair x w = 0) := by
    induction n with
    | zero => exact ⟨0, ze, by simp [power_eq, pair, product], by simp [pz],
        Ev.all (by simp [pair, product])⟩
    | succ n ih =>
      obtain ⟨x, u, s, l, o⟩ := ih
      have get : ∃ y m, Pure m y ∧ power y = 1 ∧ ε ≤ p y ∧ pair x y = 0 := by
        refine Ev.const_iff.mp ?_
        evt [high.pure, high.unit, bad, o] with a b c d
        exact ⟨w, k, a, b, c, d⟩
      obtain ⟨y, m, v, t, e, q⟩ := get
      push_cast
      refine ⟨x+y, tones.add_mem u v.tone, by rw [power_add u v.tone q, s, t],
        by rw [add _ _ u v.tone]; linarith only [l, e], ?_⟩
      evt [o, high.pure, high.high (m+1)] with h b c
      rw [pair_add u v.tone b.tone, h, zero_add, pair,
        ortho (v _) (b _) c, ortho (v _) (b _) c, zero_add]
  obtain ⟨C, c⟩ := bd
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C/ε))
  obtain ⟨pos, lt⟩ := max_lt_iff.mp hn
  obtain ⟨x, u, s, l, _⟩ := build (n^2)
  push_cast at s l
  let y := (n:ℝ)⁻¹ • x
  have v : Tone y := tones.smul_mem _ u
  have t : power y = 1 := by rw [power_smul, s]; field_simp
  have mul (j : ℕ) : p ((j:ℝ) • y) = j * p y := by
    induction j with
    | zero => simp [pz]
    | succ _ ih =>
      rw [Nat.cast_succ, add_smul, one_smul, add _ _ (tones.smul_mem _ v) v, ih]
      ring
  have e := mul n
  dsimp [y] at e
  rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul] at e
  rw [e, pow_two, mul_assoc] at l
  exact ((div_lt_iff₀ he).mp lt).not_ge
    ((le_of_mul_le_mul_left l pos).trans (c y v t.le))

lemma faint {k : ℋ ℕ} {w : ℋ Response} (high : High k w)
    (p : Response → ℂ)
    (add : ∀ x y, Tone x → Tone y → p (x+y) = p x + p y)
    {C : ℝ} (bd : ∀ x, Tone x → power x ≤ 1 → ‖p x‖ ≤ C) :
    Cv (p w) 0 := by
  have pos (L : ℂ →L[ℝ] ℝ) {ε} (he : 0 < ε) : Ev (L (p w) < ε) :=
    faint_pos high _ (fun x y u v => by rw [add x y u v, map_add])
      ⟨‖L‖*C, fun x u c => (le_abs_self _).trans (L.le_of_opNorm_le_of_le le_rfl (bd x u c))⟩ he
  have cv (L : ℂ →L[ℝ] ℝ) : Cv (L (p w)) 0 := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun _ h => pos L h⟩
    exact (pos (-L) (neg_pos.mpr hb)).mono fun h => neg_lt_neg_iff.mp h
  exact (Complex.equivRealProdCLM.symm.continuous.tendsto (0, 0)).comp
    ((cv Complex.reCLM).prodMk_nhds (cv Complex.imCLM))

open Torus

variable {d : ℕ} {s t C : ℝ}
  {k : ℋ ℕ} {w : ℋ Response}

lemma scalar (high : High k w) (f : Response → X d → ℝ)
    (reg : ∀ x, Tone x → Has s (f x))
    (add : ∀ x y, Tone x → Tone y → f (x+y) = f x + f y)
    (bd : ∀ x, Tone x → power x ≤ 1 → Bd s (f x) C)
    (lt : t < s) : Cv (hnorm t (f w)) 0 := by
  have co (i) : Cv ((tor d).read (fcr (f w)) i) ((tor d).read 0 i) := by
    refine faint high (fun x => (tor d).read (fcr (f x)) i) ?_
      (fun x u l => (bd x u l).fcr.coord_le i)
    intro x y u v
    rw [add x y u v, fcr_add_cont (reg _ u).cont (reg _ v).cont]
    rfl
  have b : Ev ((tor d).Bd s (fcr (f w)) C) := by
    evt [high.tone, high.unit] with u l
    exact (bd _ u l.le).fcr
  refine ((proper_tor d).tendsto_norm_sub lt ((tor d).has_zero s) b co).congr' ?_
  evt [high.tone] with u
  rw [sub_zero, ((reg _ u).lower lt.le).hnorm_real]

lemma vector {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (high : High k w) (f : Response → X d → E)
    (reg : ∀ x, Tone x → Has s (f x))
    (add : ∀ x y, Tone x → Tone y → f (x+y) = f x + f y)
    (bd : ∀ x, Tone x → power x ≤ 1 → Bd s (f x) C)
    (lt : t < s) : Cv (hnorm t (f w)) 0 := by
  let g i x z := Auer.proj E i (f x z)
  have cv (i) : Cv (hnorm t (g i w)) 0 :=
    scalar high (g i)
      (fun _ h => (reg _ h).clm _)
      (fun x y u v => by funext; simp [g, add x y u v])
      (fun _ u l => (bd _ u l).clm (Auer.proj E i)) lt
  have sum := tendsto_finsetSum Finset.univ (fun i _ =>
    (cv i).const_mul ‖Auer.incl E i‖)
  simp only [mul_zero, Finset.sum_const_zero] at sum
  refine squeeze_zero' (Ev.all (hnorm_nonneg ..)) ?_ sum
  evt [high.tone] with u
  nth_rw 1 [← Auer.sum_fun (f w)]
  exact (bd_sum fun i _ => (((reg _ u).lower lt.le).clm _).bd.clm (Auer.incl E i)).le

/-- Compactness in the localized-torus norm used here. -/
lemma fading (high : High k w) (f : Response → Met)
    (reg : ∀ x, Tone x → Gear.Has 1 s (f x))
    (add : ∀ x y, Tone x → Tone y → f (x+y) = f x + f y)
    (bd : ∀ x : ℋ Response, Ev (Tone x ∧ power x ≤ 1) → Gear.O 1 s (f x) 1)
    (lt : t < s) : Gear.o 1 t (f w) 1 := by
  obtain ⟨b, _, h⟩ := Gear.pace_uniform f (fun _ => 1) (fun x => Tone x ∧ power x ≤ 1) bd
  have B x (u : Tone x) (l : power x ≤ 1) : DSS.Bd 1 s (f x) (b*1) :=
    ⟨(reg _ u).2, (Ev.const_iff.mp h x ⟨u, l⟩).2⟩
  have cv := vector high (fun x => DSS.loc DSS.χ 0 (f x))
    (fun _ u => (reg _ u).2.has _)
    (fun x y u v => by rw [add x y u v, DSS.window_χ.loc_add])
    (fun x u l => (B x u l).ub (by decide) 0) lt
  apply Gear.tiny_of_norm (high.tone.mono fun u => (reg _ u).lower lt.le)
  change Cv (DSS.hnorm 1 t (f w)) 0
  simpa [DSS.hnorm, DSS.periodNorm, Real.sqrt_sq (hnorm_nonneg ..)] using cv

/-! ## Stress gain -/

variable {a : Model} {L : Response →ₗ[ℝ] GasDir}

lemma bounded {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]
    {f : F} (h : Gear.Has 1 s f) : Gear.Bounded 1 s f :=
  ((Gear.big_norm (Ev.all h)).dom (Gauge.Dom.const _) (Ev.all zero_le_one)).uloc
    (Ev.all Nat.one_pos)

-- Used twice: on the direct launch, then again on its correction.

lemma gain {h : ℋ Cell} {j : ℕ} (hj : j ≤ a.q) {e : ℋ ℝ}
    (g : Ev (Gear.Has 1 (a.q+1) h.g)) (b : Ev (Gear.Has 1 a.q h.β))
    (gs : Gear.O 1 (j+1) h.g e) (bs : Gear.O 1 j h.β e) :
    Gear.O 1 (j+0.01) (dG a.u.cell h) e :=
  a.roomy.dG_gain a.large (bounded a.βhas) (bounded a.bright_has)
    g b (by positivity) (by exact_mod_cast hj) (.inr ⟨j, rfl⟩) gs bs

lemma stress_grow (h : Launch a L) {j : ℕ} (hj : j ≤ a.q)
    (u : Ev (Tone w)) {e : ℋ ℝ} (s : Gear.O 1 j (L w) e) :
    Gear.O 1 (j+0.01) (a.stress (L w)) e :=
  gain (h := Model.raw (L w)) hj (Ev.all Gear.has_zero)
    (u.mono fun t => (h.ok _ t).2) (Gear.pace_zero s.nn) s

def directFrame (a : Model) (l : GasDir) : Frame := (Model.raw l, a.response l)

lemma lin (h : Launch a L) (u : Tone x) (v : Tone y) (c d : ℝ) :
    directFrame a (L (c • x + d • y)) =
      c • directFrame a (L x) + d • directFrame a (L y) ∧
    a.stress (L (c • x + d • y)) = c • a.stress (L x) + d • a.stress (L y) := by
  have r := a.room.dbright_lin a.large a.βhas a.bright_has
    (h := Model.raw (L x)) (h' := Model.raw (L y))
    Gear.has_zero (h.ok _ u).2 Gear.has_zero (h.ok _ v).2 c d
  have e : c • Model.raw (L x) + d • Model.raw (L y) = Model.raw (L (c • x + d • y)) := by
    simp [Model.raw]
  rw [e] at r
  exact ⟨Prod.ext e.symm r.1, r.2⟩

lemma works (h : Launch a L) (u : Tone x) : a.Direct (L x) :=
  a.direct (h.ok _ u).2 (h.ok _ u).1

lemma stress_fades (h : Launch a L) (high : High k w) :
    Gear.o 1 0 (a.stress (L w)) 1 :=
  fading high (fun x => a.stress (L x))
    (fun x u => (works h u).hstress.lower
      (show ((0:ℕ):ℝ)+0.01 ≤ a.q by push_cast; linarith [a.a_large]))
    (fun _ _ u v => by simpa using (lin h u v 1 1).2)
    (fun _ b => stress_grow h (Nat.zero_le _) (b.mono And.left)
      (by simpa using h.bound b))
    (by norm_num)

lemma stress_tiny (h : Launch a L) (high : High k w) (j : ℕ) (hj : j ≤ 2) :
    Gear.o 1 j (a.stress (L w)) ((k:ℝ)^j) := by
  have lo := stress_fades h high
  have top : Gear.O 1 (2+0.01) (a.stress (L w)) ((k:ℝ)^2) := by
    have aq : 2 ≤ a.q := by have := a.large; omega
    simpa using stress_grow h aq high.tone (e := (k:ℝ)^2)
      (by simpa using h.pitched high)
  interval_cases j
  · simpa using lo
  · have mid := top.interp_tiny (θ := 1/2) lo (by norm_num) (by norm_num)
    refine (mid.lower (by norm_num)).rcongr ?_
    evt []
    rw [Real.one_rpow, mul_one, pow_one, show (1:ℝ)-1/2 = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  · refine top.squeeze (lo.mono ?_) (by norm_num)
    evt [high.high 1] with l
    exact one_le_pow₀ (by exact_mod_cast l)

/-! ## Correction -/

lemma framed (h : Launch a L) (u : Tone x) :
    a.Packet (directFrame a (L x)) (-a.stress (L x)) := by
  have r := works h u
  obtain ⟨c, b⟩ := h.ok _ u
  refine ⟨⟨⟨⟨Gear.has_zero, b, Gear.has_zero⟩, r.has⟩,
    (Gear.css_zero.prod (c.prod Gear.css_zero)).prod r.css, ?_⟩, ?_⟩
  · exact ⟨⟨fun _ _ _ => rfl, ⟨fun _ _ _ => rfl, fun _ h => (h rfl).elim, nofun⟩⟩, nofun⟩
  unfold Frame.derr
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change dE a.u.g 0 - (dmom a.u.g 0 a.u.b + mom a.u.g (a.response (L x))) - 0 = _
    have : dE a.u.g 0 = 0 := by ext; simp [dE]
    rw [this, a.flatMom, ← r.stress, zero_add, sub_zero, zero_sub]
  · exact congrArg (fun e => e.2.1) a.derr_zero
  · exact congrArg (fun e => e.2.2.1) a.derr_zero
  · exact add_eq_zero_iff_eq_neg.mpr (a.flatTr.trans (neg_eq_zero.mpr r.wind).symm)
  · change pack (initial (a.response (L x)) - 2 * a.u.β * L x) = 0
    rw [r.launch, sub_self, pack_zero]

lemma handles (h : Launch a L) (corr : Corrector a) :
    ∃ (R : Met →ₗ[ℝ] Frame) (B : ℝ), ∀ x, Tone x →
      Handles a (a.stress (L x)) (R (a.stress (L x))) B := by
  obtain ⟨R, B, s⟩ := corr
  refine ⟨R, B, fun x u => ?_⟩
  have r := works h u
  have c : Gear.CSS (a.stress (L x)) := by
    intro t p
    rw [r.stress, ← mom_scale, a.seed.css.fst.fst t p, r.css t p]
  exact s _ (by rw [r.stress]; exact mom_symm) r.conserves r.hstress c

lemma split {f g} (p : a.Packet g f) :
    dE a.u.g g.g = f + g.S + dG a.u.cell g.cell := by
  rw [p.rhs, sub_add_cancel, dG, p.rays.eq (k := g.cell) p.gas, a.bright_eq, sub_add_cancel]

lemma response_bound {f : ℋ Met} {g : ℋ Frame} {B} (h : Ev (Handles a f g B))
    {j : ℕ} (hj : j ≤ a.q) {d : ℋ ℝ} (s : Gear.O 1 j f d) :
    Gear.O 1 j g d ∧ Gear.O 1 (j+1) g.g d ∧ Gear.O 1 j (dE a.u.g g.g) d := by
  have c := s.norm_dom.const_mul B
  have bulk : Gear.O 1 j g d :=
    Gear.Pace.dom (Gear.pace_big (h.mono fun u => (u.2.2 _ hj).1)) c s.nn
  have metric : Gear.O 1 (j+1) g.g d :=
    Gear.Pace.dom (Gear.pace_big (h.mono fun u => (u.2.2 _ hj).2)) c s.nn
  have stress := gain (h := g.cell) hj (h.mono fun u => (u.2.2 _ le_rfl).2.has)
    (h.mono fun u => u.1.1.fst.snd.fst) metric bulk.fst.snd.fst
  have v := (s.add bulk.fst.snd.snd.snd).add (stress.lower (by linarith only))
  exact ⟨bulk, metric, v.congr (h.mono fun u => (split u.packet).symm)⟩

lemma reacts (h : Launch a L) (high : High k w)
    {g : ℋ Frame} {B} (b : Ev (Handles a (a.stress (L w)) g B)) :
    Reaction a k g (a.stress (L w)) where
  packets := b.mono fun u => u.packet
  bulk j hj := by
    obtain ⟨t, c, _, f⟩ := (stress_tiny h high j hj).factor
    have : j ≤ a.q := by have := a.large; omega
    exact ⟨t, c, response_bound b this (Gear.pace_big f)⟩

end Bridge

open Amp.Bridge

/-- Add the correction so the Einstein residual cancels.
Extend the linear map arbitrarily outside tones. -/
public theorem support (a : Model) {L} (h : Launch a L) (corr : Corrector a) :
    ∃ r c, 0 < c ∧ Supported a r c := by
  obtain ⟨R, B, u⟩ := handles h corr
  let s (x : Response) := directFrame a (L x) + R (a.stress (L x))
  have linear (x y : tones) (p q : ℝ) :
      s (p • x.val + q • y.val) = p • s x + q • s y := by
    obtain ⟨e, f⟩ := lin h x.property y.property p q
    unfold s
    rw [e, f, map_add, map_smul, map_smul, smul_add, smul_add]
    exact add_add_add_comm ..
  have ok (x) (v : Tone x) : a.Packet (s x) 0 :=
    Model.cancel (framed h v) (u x v).packet
  let l : tones →ₗ[ℝ] Canvas a.q := {
    toFun x := ⟨s x, (ok _ x.property).adm⟩
    map_add' x y := Canvas.ext (by
      change s (_ + _) = s x + s y
      simpa using linear x y 1 1)
    map_smul' p x := Canvas.ext (by
      change s (_ • _) = p • s x
      simpa using linear x x p 0) }
  obtain ⟨r, j⟩ := l.exists_extend
  have eq (x) (v : Tone x) : (r x).frame = s x :=
    congrArg Canvas.frame (LinearMap.congr_fun j ⟨x, v⟩)
  obtain ⟨c, cpos, p⟩ := h.excite
  refine ⟨r, c, cpos, ⟨fun x v => ?_, fun {k w} high => ?_⟩⟩
  · rw [eq _ v]
    exact (ok x v).eq
  · refine ⟨(fun [Cur] => R (a.stress (L w))), (fun [Cur] => a.stress (L w)),
      reacts h high (high.tone.mono fun v => u _ v), ?_, ?_⟩
    · evt [high.tone] with v
      rw [Canvas.g, eq _ v]
      exact (zero_add _).symm
    · evt [high.tone, high.unit] with v b
      exact p _ v b

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp
