module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.Joint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DProduction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickBill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice

/-!
# Local tilted transfer

Ri3.

First, the symbol and packet calculus shared between transfers.
`Badge` tracks cost through a pair of desks to allow mixed source
estimates. In `gain` we plug in the hyperbolic estimate after
reducing to componentwise box by principal symbol calculus.
Next, the reduction itself on our patch (`reducible_lhs`).

Then the weak estimates on the leading field's equation
(`Primary.wave`) and the local quadratic division in tilted time
(`divide`).

Finally, synthesis (`transfer`, `second`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stat Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N
local notation "lead" => N ^ (-1.5 : ℝ) / N

section

open Stat.ExchangeProof (Principal)

variable [Freq]
variable {J : Hy Type} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {p A B : Hy ℝ} {f : Family (J → Film4 ι)}
local notation "opL" => act capFreq 0

section
variable [PacketAPI] [SymbolAPI] [Testable J]

theorem compactify (hp : High p)
    (hf : ∀ i : Family J, Packet p (f i))
    {a : Hy (MSym 4 ι κ)}
    (per : Ev (∀ ξ, TPer (fun x => a (x, ξ))))
    (hg : ∀ x ξ : Hy (V 4), ‖ξ‖ ≐ₛ p → GoodAt subpow p 1 A a x ξ) :
    ∃ b : Hy (MSym 4 ι κ), CompactBand p 1 A b ∧
      ∀ (i : Family J) (k : Hy (Λ 4)), Spect (f i) k →
        ∀ x : Hy (V 4), Ev (b (x, freq k) = a (x, freq k)) := by
  classical
  obtain ⟨m, hm, one⟩ := Principal.buffer_symbol hp hf
  refine ⟨fun z => a z * m z, ⟨?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [per, hm.per] with i ha hb ξ x k
    exact congrArg₂ (· * ·) (ha ξ x k) (hb ξ x k)
  · intro x ξ
    by_cases h : Ev ((x, ξ) ∈ tsupport m)
    · simpa only [mul_one] using (hg x ξ (hm.tsupp h)).mat_mul (hm.good x ξ)
    · refine GoodAt.zero.congr ((ev_not.mpr h).mono fun hh => ?_)
      exact (notMem_tsupport_iff_eventuallyEq.mp hh).mono fun z hz => by simp [hz]
  · intro x ξ h
    refine hm.supp (x := x) (h.mono fun hh eq => hh ?_)
    simp only [eq, Matrix.mul_zero]
  · intro i k hk x
    exact (one i k hk).mono fun h => by simp [h]

end

/-! ## Badges -/

structure Pass (p : Hy ℝ) (d : Desk J) : Prop where
  high : High p
  valid : d.Valid
  moves : d.Moves p p

structure Badge (p : Hy ℝ) (d e : Desk J) (f : Family (J → Film4 ι)) (A : Hy ℝ) : Prop where
  lp : Pass p d
  rp : Pass p e
  parts : ∃ g h : Family (J → Film4 ι),
    (∀ i : Family J, Packet p (g i)) ∧
    (∀ i : Family J, Packet p (h i)) ∧
    d.cost g A ∧ e.cost h A ∧ Ev (f = g + h)

variable {d e : Desk J} {g : Family (J → Film4 ι)}

namespace Badge

theorem high (hf : Badge p d e f A) : High p := hf.lp.high

theorem tame (hf : Badge p d e f A) : Tame A := by
  obtain ⟨_, _, _, _, hg, _⟩ := hf.parts
  exact hf.lp.valid.tame hg

theorem packet (hf : Badge p d e f A) (i : Family J) : Packet p (f i) := by
  obtain ⟨_, _, hg, hh, _, _, eq⟩ := hf.parts
  exact ((hg i).add (hh i)).congr (eq.mono fun h => by rw [h]; rfl)

theorem reg (hf : Badge p d e f A) (i : Family J) : TReg (f i) := (hf.packet i).reg

theorem left (hd : Pass p d) (he : Pass p e)
    (pkt : ∀ i : Family J, Packet p (f i)) (cost : d.cost f A) :
    Badge p d e f A :=
  ⟨hd, he, f, 0, pkt, fun _ => .zero, cost, he.valid.zero (hd.valid.tame cost),
    .of_forall (add_zero _).symm⟩

theorem swap (hf : Badge p d e f A) : Badge p e d f A := by
  obtain ⟨u, v, pu, pv, cu, cv, eq⟩ := hf.parts
  exact ⟨hf.rp, hf.lp, v, u, pv, pu, cv, cu, eq.mono fun h => h.trans (add_comm ..)⟩

theorem zero (hd : Pass p d) (he : Pass p e) (ha : Tame A) :
    Badge p d e (0 : Family (J → Film4 ι)) A :=
  left hd he (fun _ => .zero) (hd.valid.zero ha)

theorem issue (hd : Pass p d)
    (pkt : ∀ i : Family J, Packet p (f i)) (cost : d.cost f A) :
    Badge p d d f A :=
  left hd hd pkt cost

theorem cost (hf : Badge p d d f A) : d.cost f A := by
  obtain ⟨_, _, _, _, cu, cv, eq⟩ := hf.parts
  exact hf.lp.valid.congr (hf.lp.valid.add cu cv) (eq.mono fun h => h.symm)

theorem also (hf : Badge p d d f A) (he : Pass p e) : Badge p d e f A :=
  left hf.lp he hf.packet hf.cost

theorem mono (hf : Badge p d e f A) (hb : Tame B) (h : A ≲ₛ B) : Badge p d e f B := by
  obtain ⟨u, v, pu, pv, cu, cv, eq⟩ := hf.parts
  exact ⟨hf.lp, hf.rp, u, v, pu, pv, hf.lp.valid.mono cu hb h, hf.rp.valid.mono cv hb h, eq⟩

theorem congr (hf : Badge p d e f A) (eq : Ev (f = g)) : Badge p d e g A := by
  obtain ⟨u, v, pu, pv, cu, cv, eq'⟩ := hf.parts
  exact ⟨hf.lp, hf.rp, u, v, pu, pv, cu, cv, by
    filter_upwards [eq, eq'] with i h h' using h.symm.trans h'⟩

theorem add (hf : Badge p d e f A) (hg : Badge p d e g A) : Badge p d e (f + g) A := by
  obtain ⟨u, v, pu, pv, cu, cv, e1⟩ := hf.parts
  obtain ⟨u', v', pu', pv', cu', cv', e2⟩ := hg.parts
  refine ⟨hf.lp, hf.rp, u + u', v + v', fun i => (pu i).add (pu' i), fun i => (pv i).add (pv' i),
    hf.lp.valid.add cu cu', hf.rp.valid.add cv cv', ?_⟩
  filter_upwards [e1, e2] with i h h'
  rw [h, h', add_add_add_comm]

theorem neg (hf : Badge p d e f A) : Badge p d e (-f) A := by
  obtain ⟨u, v, pu, pv, cu, cv, eq⟩ := hf.parts
  exact ⟨hf.lp, hf.rp, -u, -v, fun i => (pu i).neg, fun i => (pv i).neg,
    hf.lp.valid.neg cu, hf.rp.valid.neg cv, eq.mono fun h => by rw [h, neg_add]⟩

theorem sub (hf : Badge p d e f A) (hg : Badge p d e g A) : Badge p d e (f - g) A :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

theorem hsum (hd : Pass p d) (ha : Tame A)
    {s : Hy (Finset ℕ)} {u : Family (ℕ → J → Film4 ι)}
    (hs : (fun [UIdx] => (s.card : ℝ)) ≲ₛ 1)
    (hu : ∀ k : Hy ℕ, Ev (k ∈ s) → Badge p d d (u k) A) :
    Badge p d d (∑ k ∈ s, u k) A :=
  issue hd (fun i => by
    simp only [Finset.sum_apply]
    exact Packed.hsum (hs.mono subpow_le_poly) fun k hk => (hu k hk).packet i)
  (hd.valid.hsum (w := fun _ => A) ha (by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ugrow [hs]) fun k hk => (hu k hk).cost)

theorem shift (hf : Badge p d d f A) {q : Hy ℝ} (hd : Pass q d) (eq : p ≐ₛ q) :
    Badge q d d f A :=
  issue hd (fun i => (hf.packet i).mono eq) hf.cost

theorem sum {α : Type*} (s : Finset α) {u : Family (α → J → Film4 ι)}
    (hd : Pass p d) (he : Pass p e) (ha : Tame A)
    (hu : ∀ k ∈ s, Badge p d e (u k) A) :
    Badge p d e (fun i => ∑ k ∈ s, u k i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hd he ha
  | @insert k s hk ih =>
    simp only [Finset.forall_mem_insert] at hu
    simp only [Finset.sum_insert hk]
    exact hu.1.add (ih hu.2)

variable [PacketAPI]

theorem fuzz (hf : Badge p d e f A) (hr : ∀ i : Family J, TReg (g i))
    (eq : ∀ i : Family J, f i ≋ g i) : Badge p d e g A := by
  have r i := (hr i).sub (hf.reg i)
  have z i := (Fuzz.sub_zero_iff.mpr (eq i).symm).symm
  have h : Badge p d e (g - f) A :=
    left hf.lp hf.rp (fun i => Packed.zero.fuzz (r i) (z i))
      (hf.lp.valid.fuzz (hf.lp.valid.zero hf.tame) (fun _ => .zero) r z)
  exact (h.add hf).congr (.of_forall (sub_add_cancel ..))

variable [SymbolAPI] [HardAPI]

theorem compact (hf : Badge p d e f A) {a : Hy (MSym 4 ι κ)}
    (ha : CompactBand p 1 B a) (hb : Tame B) :
    Badge p d e (fun i => opL a (f i)) (B * A) := by
  have hp := hf.high
  have reg := (ha.band hp.scale .one hb).reg
  obtain ⟨u, v, pu, pv, cu, cv, eq⟩ := hf.parts
  refine ⟨hf.lp, hf.rp, fun i => opL a (u i), fun i => opL a (v i),
    fun i => reg.act_packet hp.gap 0 (pu i), fun i => reg.act_packet hp.gap 0 (pv i),
    hf.lp.valid.act_ball hf.lp.moves cu (fun i => (pu i).low) hp.scale hp.scale hb ha.ballSym,
    hf.rp.valid.act_ball hf.rp.moves cv (fun i => (pv i).low) hp.scale hp.scale hb ha.ballSym, ?_⟩
  exact eq.mono fun h => funext fun i => by simp [h]

variable [Testable J]

theorem act (hf : Badge p d e f A) {a : Hy (MSym 4 ι κ)}
    (ha : Band p 1 B a) (hb : Tame B) :
    Badge p d e (fun i => opL a (f i)) (B * A) := by
  have hp := hf.high
  obtain ⟨b, cb, eq⟩ := compactify hp hf.packet ha.reg.per ha.good
  refine (hf.compact cb hb).fuzz
    (fun i => (ha.reg.act_packet hp.gap 0 (hf.packet i)).reg) ?_
  intro i
  refine (cb.band hp.scale .one hb).reg.act_left_fuzz ha.reg .one (hf.reg i) ?_
  exact fun k hk _ x => Tiny.of_zero ((eq i k hk x).mono fun h => by rw [h, sub_self, norm_zero])

variable {F : Prop} {K : Hy (Film4 ι → Film4 κ)} {a : Hy (MSym 4 ι κ)}

theorem principal (hf : Badge p d e f A)
    (h : Principal F p K a B) :
    Badge p d e (fun i => K (f i)) (B * A) := by
  obtain ⟨_, m, _, _, k⟩ := h.data
  have out i := k ((hf.packet i).low.mono hf.high.upper)
  exact (hf.act m h.tame).fuzz (fun i => (out i).1.reg) (fun i => (out i).2.symm)

/-- Principal vanishing on spectrum. -/
theorem cancel (hf : Badge p d e f A)
    (h : Principal F p K a B)
    (zero : ∀ (i : Family J) (k : Hy (Λ 4)), Spect (f i) k →
      ∀ x : Hy (V 4), Ev (a (x, freq k) = 0)) :
    Badge p d e (fun i => K (f i)) (B / p * A) := by
  obtain ⟨_, m, err, _, k⟩ := h.data
  have out i := k ((hf.packet i).low.mono hf.high.upper)
  refine (hf.act err (h.tame.div hf.high.tame)).fuzz (fun i => (out i).1.reg) ?_
  intro i
  refine .trans (err.reg.act_left_fuzz m.reg .one (hf.reg i) ?_) (out i).2.symm
  exact fun l hl _ x => .of_zero ((zero i l hl x).mono fun h => by simp [h])

end Badge

variable [PacketAPI] [HardAPI]

theorem scalar [DecidableEq ι] (hp : High p) {m : Hy (V 4 → ℝ)}
    (hm : Nice subpow 1 1 m) (per : Ev (TPer m)) :
    Principal (ι := ι) (κ := ι) False p (fun f x => m x • f x) (fun z => m z.1 • 1) 1 := by
  have n : Nice subpow 1 1 (fun x => m x • (1 : Matrix ι ι ℂ)) :=
    hm.map (.smulRight (.id ℝ ℝ) 1)
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec] using
    Principal.position hp .one n (per.mono fun h x k => by simp [h x k])

variable [SymbolAPI] [Testable J]

theorem Badge.scalar (hf : Badge p d e f A) {m : Hy (V 4 → ℝ)}
    (hm : Nice subpow 1 1 m) (per : Ev (TPer m)) :
    Badge p d e (fun i x => m x • f i x) A := by
  classical
  simpa only [one_mul] using hf.principal (Tilt.scalar hf.high hm per)

/-! ## Recovering from a gradient -/

section
omit [PacketAPI] [SymbolAPI] [HardAPI]

variable [DecidableEq ι]

def anti (j : Fin 4) (z : PS 4) : Matrix ι ι ℂ :=
  ((rad z.2 ^ 2)⁻¹ * z.2 j) • ((-Complex.I) • 1)

theorem good_anti (hp : Scale p) (j : Fin 4) (x ξ : Hy (V 4)) (hξ : ‖ξ‖ ≐ₛ p) :
    GoodAt subpow p 1 p⁻¹ (anti (ι := ι) j) x ξ := by
  have r : p ≲ₛ rad ξ := by ugrow [hξ, (show Ev (‖ξ‖ ≤ rad ξ) from .of_forall (norm_le_rad _))]
  have c k : GoodAt subpow p 1 p (fun z => z.2 k) x ξ := (GoodAt.snd hξ.1 .rfl).apply k
  have sq : GoodAt subpow p 1 (p ^ 2) (fun z => rad z.2 ^ 2) x ξ := by
    simp only [rad_sq, dotProduct]
    simp only [pow_two]
    exact .sum fun i _ => (c i).mul (c i)
  have inv : GoodAt subpow p 1 ((p ^ 2)⁻¹) (fun z => (rad z.2 ^ 2)⁻¹) x ξ := by
    intro k
    refine JPrice.inv (sq.jet k) ?_
    simp only [Prod.snd_zero, smul_zero, add_zero]
    ugrow [r, hp.pos]
  exact (((inv.mul (c j)).smul (.const (.const _)))).mono (by ugrow [])

end

omit [Fintype ι] [Freq] [PacketAPI] [HardAPI] [SymbolAPI] in
theorem anti_eq [DecidableEq ι] (z : PS 4) (hz : ‖z.2‖ ≠ 0) :
    ∑ j : Fin 4, (Complex.I * z.2 j) • anti (ι := ι) j z = 1 := by
  have eq j : (Complex.I * z.2 j) • anti (ι := ι) j z =
      ((rad z.2 ^ 2)⁻¹ * (z.2 j * z.2 j)) • 1 := by
    simp only [anti, ← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
    congr 1
    linear_combination - ((rad z.2 ^ 2)⁻¹ : ℝ) * z.2 j * z.2 j * Complex.I_sq
  simp only [eq, ← Finset.sum_smul, ← Finset.mul_sum]
  rw [← show rad z.2 ^ 2 = ∑ j, z.2 j * z.2 j from rad_sq _,
    inv_mul_cancel₀, one_smul]
  exact pow_ne_zero 2 (rad_eq_zero.not.mpr (norm_ne_zero_iff.mp hz))

theorem Badge.from_gradient (pf : ∀ i : Family J, Packet p (f i))
    (grad : ∀ j, Badge p d e (fun i => pd j (f i)) A) :
    Badge p d e f (A / p) := by
  classical
  have hp := (grad 0).high
  have ti := hp.tame.inv
  choose b hb he using fun j => compactify hp pf
    (.of_forall (fun [_] _ => fun _ _ => rfl)) (good_anti hp.scale j)
  have band j := (hb j).band hp.scale .one ti
  let c : Hy (Fin 4 → MSym 4 ι ι) :=
    fun j z => (Complex.I * z.2 j) • b j z
  have bc j : Band p 1 (p * p⁻¹) (c j) := by
    simpa only [c, smul_mul_assoc, Matrix.one_mul] using
      (Principal.pd (ι := ι) hp j).band.mat_mul (band j)
  have sum : Badge p d e (fun i => ∑ j : Fin 4, opL (b j) (pd j (f i))) (p⁻¹ * A) :=
    .sum _ (grad 0).lp (grad 0).rp (ti.mul (grad 0).tame)
      fun j _ => (grad j).act (band j) ti
  refine (sum.mono ((grad 0).tame.div hp.tame) (by ugrow [])).fuzz (fun i => (pf i).reg) ?_
  intro i
  have heq : Ev (∀ j, opL (b j) (pd j (f i)) = opL (c j) (f i)) :=
    Filter.eventually_all.mpr fun j => act_left_pd _ (pf i).reg j
  have e1 : (∑ j, opL (b j) (pd j (f i))) ≋ opL (∑ j, c j) (f i) :=
    .of_eq (heq.mono fun h => by simp [h])
  have e2 : opL (fun _ => 1) (f i) ≋ f i := by
    simpa only [Matrix.one_mulVec] using act_position (m := fun _ => (1 : Matrix ι ι ℂ))
      (.const .one (.const _)) .one 0 ((pf i).low.safe hp.scale)
  refine e1.trans (Fuzz.trans ?_ e2)
  refine (Band.sum (fun j _ => bc j)).reg.act_left_fuzz
    (.const (.const _)) .one (pf i).reg ?_
  intro k hk _ x
  refine Tiny.of_zero ?_
  have hz : Ev (‖freq k‖ ≠ 0) := by ugrow [hp.lower, (pf i).spect hk]
  have all : Ev (∀ j, b j (x, freq k) = anti j (x, freq k)) :=
    Filter.eventually_all.mpr fun j => he j i k hk x
  filter_upwards [all, hz] with l e n
  simp only [Finset.sum_apply, c, e]
  exact norm_eq_zero.mpr (sub_eq_zero.mpr (anti_eq (x, freq k) n))

end

/-! ## General local transfer -/

section

open Stat.D
open Stat.ExchangeProof (Principal)

variable [Freq] {p A B : Hy ℝ}
    {J : Hy Type} {d e : Desk J}
    {ι : Type} [Fintype ι]
    {F : Hy Form} {φ : Hy (V 3 → ℝ)}
    {η : Hy (V 4 → ℝ)}

open Cyl

theorem sheet [Later] (h : Screen 1 η) : Nice subpow 1 1 (wrapFun η) := by
  simpa only [Function.comp_def, stretch_one] using h.wrap.mono_budget sharp_le

theorem interior_sheet {f : Hy (Film4 ι)}
    (h : Screen 1 η) (hn : Ev (Nest η F.cut))
    (r : TReg (fun y => wrapFun η y • f y)) :
    Ev (Interior F (fun y => wrapFun η y • f y)) := by
  filter_upwards [h.short, hn, r.per, r.cd 2] with i s n per cd
  refine ⟨cd, per, ?_⟩
  intro y hy
  have out : y ∉ tsupport (wrapFun η) := by
    intro ht
    rcases hy with hy|hy
    · have b := (norm_le_pi_norm (wrap y) 0).trans
        (mem_closedBall_zero_iff.mp (s.tsupp ((wrap_tsupport s).mp ht)))
      obtain ⟨j, eq⟩ := exists_wrap_grid y
      rw [←eq, Pi.add_apply, hy, Real.norm_eq_abs] at b
      change |-1 / 2 + (j 0 : ℝ)| ≤ _ at b
      rcases show j 0 ≤ 0 ∨ 1 ≤ j 0 from by omega with hj|hj
      · have : (j 0 : ℝ) ≤ 0 := by exact_mod_cast hj
        linarith [abs_le.mp b]
      · have : (1 : ℝ) ≤ j 0 := by exact_mod_cast hj
        linarith [abs_le.mp b]
    · exact hy (n.wrap s y ht).self_of_nhds
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with z hz
  simp [hz]

def boxScalar (F : Form) (z : PS 4) : ℝ :=
  - ∑ i, ∑ j, material F z.1 i j * (z.2 i * z.2 j)

variable [PacketAPI] [HardAPI] [SymbolAPI]

variable [Later]

omit [SymbolAPI] in
theorem principal_box [DecidableEq ι]
    (hf : Form.Good F) (dt : DualTime φ F) (hp : High p) :
    Principal (ι := ι) False p (box F) (fun z => boxScalar F z • 1) (p ^ 2) := by
  have term i j :
      Principal (ι := ι) (κ := ι) False p
        (fun f y => material F y i j • pd i (pd j f) y)
        (fun z => (-(material F z.1 i j * (z.2 i * z.2 j))) • 1) (p ^ 2) := by
    have n : Nice subpow 1 1 (fun y => material F y i j) :=
      ((material_nice hf dt).mono_budget sharp_le).map
        (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have m := (scalar (ι := ι) hp n
      (.of_forall fun [_] x k => by simp [material_per _ x k])).comp
        ((Principal.pd hp i).comp (Principal.pd hp j))
    simp only [or_self, one_mul, ← pow_two, smul_mul_assoc] at m
    convert m using 1
    funext i' z
    simp only [← Complex.coe_smul, smul_smul, Complex.ofReal_neg, Complex.ofReal_mul]
    congr 1
    linear_combination - ↑(material F z.1 i j) * z.2 i * z.2 j * Complex.I_sq
  have t := hp.tame.pow 2
  have m := Principal.sum (s := Finset.univ) hp t fun i _ =>
    Principal.sum (s := Finset.univ) hp t fun j _ => term i j
  convert m using 1
  · funext k u y
    simp only [box, Finset.sum_apply]
  · funext k z
    simp only [boxScalar, Finset.sum_apply, ← Finset.sum_smul, Finset.sum_neg_distrib]

/-- Wave-reducible equation: a second order operator whose principal
symbol has an order-zero left factor giving the box symbol. -/
def Reducible (F : Hy Form) (p : Hy ℝ)
    [DecidableEq ι] (L : Hy (Film4 ι → Film4 ι)) : Prop :=
  ∃ a r : Hy (MSym 4 ι ι),
    Principal False p L a (p ^ 2) ∧
    Ev (∀ ξ, TPer (fun x => r (x, ξ))) ∧
    (∀ x ξ : Hy (V 4), ‖ξ‖ ≐ₛ p → GoodAt subpow p 1 1 r x ξ) ∧
    ∀ x ξ : Hy (V 4), ‖ξ‖ ≐ₛ p →
      Ev (r (x, ξ) * a (x, ξ) = boxScalar F (x, ξ) • 1)

theorem reduce [Testable J] [DecidableEq ι]
    {L : Hy (Film4 ι → Film4 ι)} {f : Family (J → Film4 ι)}
    (hf : Form.Good F) (dt : DualTime φ F) (h : Screen 1 η)
    (red : Reducible F p L)
    (cost : Badge p d e f (B / p))
    (src : Badge p d e (fun i y => wrapFun η y • L (f i) y) B) :
    Badge p d e (fun i => box F (fun y => wrapFun η y • f i y)) B := by
  have hp := cost.high
  obtain ⟨a, r, m, per, good, rel⟩ := red
  obtain ⟨s, cs, eq⟩ := compactify hp cost.packet per good
  have cut := scalar (ι := ι) hp (sheet h) (.of_forall (tPer_wrapFun _))
  have left := (principal_box hf dt hp).comp cut
  have right := (Principal.compact hp .one cs 0).comp (cut.comp m)
  simp only [mul_one, or_self] at left
  simp only [one_mul] at right
  have z := cost.cancel (left.sub (right.focus False.elim)) (by
    intro i k hk u
    filter_upwards [eq i k hk u, rel u _ ((cost.packet i).spect hk)] with j equal relate
    rw [Pi.sub_apply, sub_eq_zero, equal, smul_mul_assoc (wrapFun η u), one_mul, mul_smul_comm, mul_one,
      mul_smul_comm, relate])
  have w := src.act (cs.band hp.scale .one .one) .one
  simp only [one_mul] at w
  exact ((z.mono src.tame (by ugrow [hp.pos])).add w).congr
    (.of_forall (funext fun _ => sub_add_cancel ..))

variable {P I : Hy Type}

abbrev strong (φ : Hy (V 3 → ℝ)) (m : Family (Stat.Mask I)) (x : Bool) : Desk (P × I) :=
  levelDesk φ (masked subpow m x)

variable [∀ [UIdx], Nonempty (P × I)]
    {m : Family (Stat.Mask I)} {x : Bool}

abbrev EitherCost (φ : Hy (V 3 → ℝ)) (m : Family (Stat.Mask I)) (x : Bool) (p : Hy ℝ)
    (f : Family (P × I → Film4 ι)) (B : Hy ℝ) : Prop :=
  Badge p (strong φ m x) (weakDesk m x) f B

abbrev StrongCost (φ : Hy (V 3 → ℝ)) (m : Family (Stat.Mask I)) (x : Bool) (p : Hy ℝ)
    (f : Family (P × I → Film4 ι)) (B : Hy ℝ) : Prop :=
  Badge p (strong φ m x) (strong φ m x) f B

abbrev WeakCost (m : Family (Stat.Mask I)) (x : Bool) (p : Hy ℝ)
    (f : Family (P × I → Film4 ι)) (B : Hy ℝ) : Prop :=
  Badge p (weakDesk m x) (weakDesk m x) f B

variable [MaskTheory]
omit [HardAPI] [SymbolAPI] [Later] in
theorem pass_weak (hp : High p) :
    Pass p (weakDesk (P := P) m x) :=
  ⟨hp, weakDesk_valid, weakDesk_moves hp.scale.upper⟩

variable [SliceFeeAPI] [BridgeAPI]

omit [HardAPI] [SymbolAPI] in
theorem pass_strong (h : Slope φ) (hp : High p) :
    Pass p (strong (P := P) φ m x) :=
  ⟨hp, level_valid h masked.isReal, level_moves h hp.scale⟩

/-- General local transfer to strong price in tilted time.
The field and (localized) equation are priced by sums: strong
horizontal plus weak tilted. -/
theorem gain [PDE.VarSymAPI] [DecidableEq ι]
    {L : Hy (Film4 ι → Film4 ι)} {f : Family (P × I → Film4 ι)}
    (hf : Form.Good F) (dt : DualTime φ F) (h : Screen 1 η) (hn : Ev (Nest η F.cut))
    (red : Reducible F p L)
    (cost : EitherCost φ m x p f (B / p))
    (src : EitherCost φ m x p (fun i y => wrapFun η y • L (f i) y) B) :
    StrongCost 0 m x p (fun i y => wrapFun η y • f i y) (B / p) := by
  have pc := cost.scalar (sheet h) (.of_forall (tPer_wrapFun _))
  obtain ⟨u, v, pu, pv, cu, cv, eq⟩ := (reduce hf dt h red cost src).swap.parts
  refine Badge.from_gradient pc.packet (fun j => ?_)
  have hp := pc.high
  refine Badge.issue (pass_strong .zero hp) (fun i => (pc.packet i).pd j)
    (level_zero.mpr ⟨src.tame, ?_⟩)
  refine box_transfer (u := fun i y => wrapFun η y • f i y) (f := u) (g := v) hf dt
    (fun i => interior_sheet (f := f i) h hn (pc.reg i))
    (fun i => eq.mono fun h => congrFun h i)
    cu (fun i => (pu i).low.mono hp.scale.upper)
    cv (fun i => (pv i).low.mono hp.scale.upper) j

variable {f : Family (P × I → Film4 ι)}

section
omit [HardAPI] [SymbolAPI]

theorem of_level (hφ : Slope φ) (hp : High p)
    (hf : (masked subpow m x).Bill True p (fun i => f i ∘ fromLevel φ) A) :
    StrongCost φ m x p f A :=
  Badge.issue (pass_strong hφ hp)
    (fun i => ((hφ.bundle hp.scale).mp (hf.bundle i)).packet trivial hp)
    ⟨hf.tame, hf.cost⟩

omit [Later] [SliceFeeAPI] [BridgeAPI]

theorem either_level (hf : StrongCost φ m x p f A) : EitherCost φ m x p f A :=
  hf.also (pass_weak hf.high)

theorem to_weak (hf : StrongCost 0 m x p f A) : WeakCost m x p f A :=
  Badge.issue (pass_weak hf.high) hf.packet
    (WeakField.strong hf.tame (level_zero.mp hf.cost).2)

omit [PacketAPI] [MaskTheory] [∀ [UIdx], Nonempty (P × I)]

theorem to_bill (hf : StrongCost 0 m x p f A) :
    (masked subpow m x).Bill True p f A :=
  ⟨hf.high.scale, hf.tame,
    fun i => ⟨(hf.packet i).low, fun _ _ => hf.packet i⟩, (level_zero.mp hf.cost).2⟩

end

end

/-! ## Principal symbol and reduction to box -/

section

open Stat.D Stat.D.Division Render EAlg Stat.D.Wave
open Stat.ExchangeProof (Principal)
open scoped ContDiff

def factor (s : Setting) (k : V 4) : Osc :=
  -cm (res s.arg.g0 s.arg.b0 (s.W *ᵥ k))

def residue (F : Form) (p : ℝ) (z : PS 4) : Osc :=
  F.wrap (fun s => factor s (p⁻¹ • z.2)) z.1

theorem boxScalar_eq (F : Form) (z : PS 4) :
    boxScalar F z = -(F.cut (Cyl.wrap z.1) ^ 2 *
      quadChar (F.val (Cyl.wrap z.1)).arg.g0 ((F.val (Cyl.wrap z.1)).W *ᵥ z.2)) := by
  rw [quadChar, ← bil, ← bil_pull, boxScalar, material, shell, Form.wrap_apply, co]
  simp only [veil, Cyl.wrapFun, Matrix.smul_apply, smul_eq_mul, bil, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section
open SmoothBranching.Extensions
variable [PolarBase]

theorem factor_cd {z : Setting × V 4} (h : z.1.Valid) (hk : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry factor) z := by
  have hs : ContDiffAt ℝ ∞ Prod.fst z := contDiffAt_fst
  have hr := res_cd (Setting.g0_cd hs) (Setting.b0_cd hs)
    (hs.snd.fst.matrix_mulVec contDiffAt_snd) h.pair (h.image hk)
  exact (cm.toContinuousLinearMap.contDiff.contDiffAt.comp z hr).neg

theorem link {s : Setting} (h : s.Valid) {k : V 4} (hk : k ≠ 0) :
    factor s k * cm (s.ell 1 k) = -(quadChar s.arg.g0 (s.W *ᵥ k) • 1) := by
  rw [factor, Setting.ell, stretch_one, Setting.symbol, neg_mul, ← cm_mul,
    h.pair.res_sym (h.image hk), map_smul, cm_one]

theorem residue_link {F : Form} (rate : F.rate = 1)
    (valid : ∀ y ∈ tsupport F.cut, (F.val y).Valid)
    {p : ℝ} (hp : p ≠ 0) (z : PS 4) (hk : z.2 ≠ 0) :
    residue F p z * (p ^ 2 • ell F p z) = boxScalar F z • 1 := by
  rw [boxScalar_eq, residue, Form.wrap_apply, ell, paint_eq, rate]
  by_cases c : F.cut (Cyl.wrap z.1) = 0
  · simp [c]
  rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    link (valid _ (subset_closure c)) (smul_ne_zero (inv_ne_zero hp) hk),
    Matrix.mulVec_smul, quadChar_smul]
  simp only [smul_neg, smul_smul, neg_smul]
  congr 2
  field_simp

theorem residue_good [Freq] {F : Hy Form} {p : Hy ℝ}
    (h : Room subpow F) (hp : High p) (x ξ : Hy (V 4)) (hξ : ‖ξ‖ ≐ₛ p) :
    GoodAt subpow p 1 1 (residue F p) x ξ := by
  simp only [GoodAt, inv_one, one_smul]
  have v := Var.id (X := PS 4) (b := subpow) (x := 0)
  have w := ((v.snd.grow p).const_add ξ).normalize
  let k : Hy (PS 4 → V 4) := fun z => p⁻¹ • (ξ + p • z.2)
  have size : ‖k 0‖ ≐ₛ 1 := by
    simp only [k, Prod.snd_zero, smul_zero, add_zero, norm_smul]
    ugrow [hξ, hp.pos]
  refine h.wrapJ (v.fst.const_add x) (fun z s => factor s (k z)) (fun s g => ?_)
  refine g.homogeneous factor ⟨.of_forall one_ne_zero, size, w.jet size.1⟩ (fun _ => 1)
    ?_ (fun _ _ => .rfl) (fun _ => factor_cd)
  intro t K a ha
  rw [one_smul, factor, factor, Matrix.mulVec_smul, res_smul _ _ ha.ne']

end

variable [Freq] {F : Hy Form} {p : Hy ℝ}
    [PacketAPI] [HardAPI] [Later]

theorem principal_lhs (h : Form.Good F) (hp : High p) :
    Principal False p F.lhs (p ^ 2 • ell F p) (p ^ 2) := by
  have m := (Line.principal h hp).smul (c := fun [_] => ((p ^ 2 : ℝ) : ℂ)) (by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    ugrow []) (hp.tame.pow 2)
  simp only [mul_one, Complex.coe_smul] at m
  refine m.congr (fun _ => hp.pos.mono fun pos => ?_)
  rw [Line.line_apply, smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 pos.ne'), one_smul]

theorem reducible_lhs [PolarBase] (h : Form.Good F) (rate : Ev (F.rate = 1)) (hp : High p) :
    Reducible F p F.lhs := by
  refine ⟨_, residue F p, principal_lhs h hp, .of_forall
    (fun [_] ξ => F.per_wrap (fun s => factor s (p⁻¹ • ξ))),
    residue_good ⟨h, sharp_le, by ugrow [rate]⟩ hp, ?_⟩
  intro x ξ hξ
  have nz : Ev (‖ξ‖ ≠ 0) := by ugrow [hξ, hp.lower]
  filter_upwards [rate, h.valid, hp.pos, nz] with i r v pos k
  exact residue_link r v pos.ne' (x, ξ) (norm_ne_zero_iff.mp k)

end

/-!
## The leading wave's equation in tilted time

To divide the leading quadratic vertex, we need a tilted estimate
for the wave equation applied to the leading field. We establish it
at the *weak* price.

The low-high forcing term pairs the leading wave with an unlabeled
lower-frequency field. On a fixed tilted slice, we invoke the usual
spatial pairing estimate via spacetime bills: on the low side we use
a scaled jet, constant in time. Its spatial cost has a time-weight,
as horizontal slice estimates give RMS estimates after tilting.
The weight thus fits the weak price.
-/

section

open EAlg Stat.D Render

variable [Freq] {p A : Hy ℝ}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Freq] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem static_per {f : V 3 → E} (h : TPer f) : TPer (f ∘ sp) :=
  fun y k => h (sp y) (fun i => k i.succ)

theorem static_nice {f : Hy (V 3 → E)} (h : Nice subpow p A f) :
    Nice subpow p A (f ∘ sp) := by
  intro x
  have i : AllJetAt subpow 1 (fun y : V 4 => y) 0 := .id (.const _)
  exact (i.map (spCLM 3)).comp_left (h (sp x))

variable [PacketAPI] [FiniteDimensional ℝ E]

theorem static_low {f : Hy (V 3 → E)} (hp : Scale p) (h : Low p f) :
    Low p (f ∘ sp) := by
  obtain ⟨A, ta, n⟩ := h.speed hp
  exact ((static_nice n).stamp hp ta (h.reg.per.mono static_per)).low

variable [Later] [BridgeAPI] [SliceFeeAPI]
    {φ : Hy (V 3 → ℝ)} {f : Hy (V 4 → E)}

theorem level_pd (s : Slope φ)
    (h : Slip False p (f ∘ fromLevel φ) A) (j : Fin 4) :
    Slip False p (pd j f ∘ fromLevel φ) (p * A) := by
  have hp := h.scale
  have cd := ((s.bundle hp).mp h.bundle).low.reg.cd 1
  have d := s.neg.cd 1
  simp only [level_eq] at h ⊢
  have fst : Slip False p (pd 0 f ∘ shear (-φ)) (p * A) := by
    refine (h.pd 0).congr ?_
    filter_upwards [cd, d] with i a b
    exact funext fun _ => pd_comp_shear_zero (a.differentiable (by simp) _) (b.differentiable (by simp) _)
  cases j using Fin.cases with
  | zero => exact fst
  | succ j =>
    have n := (s.neg.nice.mono_budget sharp_le).pd (.of_forall one_ne_zero) j
    simp only [one_mul] at n
    have m := (static_nice n).stamp .one .one (s.neg.per.mono fun h => static_per (h.pd _))
    have mix : BandMix False 1 False p False p := ⟨hp, hp.lower, .rfl, False.elim⟩
    have u := fst.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) m mix
    simp only [one_mul] at u
    refine ((h.pd j.succ).sub u).congr ?_
    filter_upwards [cd, d] with i a b
    exact funext fun _ => sub_eq_iff_eq_add.mpr
      (pd_comp_shear_succ (a.differentiable (by simp) _) (b.differentiable (by simp) _) j)

theorem level_pds (s : Slope φ)
    (h : Slip False p (f ∘ fromLevel φ) A) (l : List (Fin 4)) :
    Slip False p (pds l f ∘ fromLevel φ) (p ^ l.length * A) := by
  induction l with
  | nil => simpa only [pds_nil, List.length_nil, pow_zero, one_mul]
  | cons j l ih =>
    simpa only [pds_cons, List.length_cons, pow_succ', mul_assoc] using level_pd s ih j

end

variable [PacketAPI] [Later] [BridgeAPI] [SliceFeeAPI]
    {φ : Hy (V 3 → ℝ)} {q B : Hy ℝ}

/-- Scale a two-jet at frequency q. -/
def axle (q : ℝ) (f : V 4 → Ten ℂ) (y : V 4) := (jham 1 f y).scale q⁻¹

theorem axle_level {f : Hy (V 4 → Ten ℂ)} (s : Slope φ) (hq : Scale q) (pq : p ≲ₛ q)
    (h : Slip False p (f ∘ fromLevel φ) A) :
    Slip False p (axle q f ∘ fromLevel φ) A := by
  refine .pi h.scale h.tame fun ⟨d, i⟩ => ?_
  have part : Slip False p (fun y => (jham 1 f (fromLevel φ y)).part d) (p ^ d.order * A) := by
    refine (level_pds s h d.list).congr ?_
    filter_upwards [((s.bundle h.scale).mp h.bundle).low.reg.cd 2] with _ c
    funext y
    have cd : ContDiffAt ℝ 2 f (fromLevel φ y) := c.contDiffAt
    rw [jham_eq _ cd, one_pow, one_smul]
    rfl
  have small : (q⁻¹) ^ d.order * p ^ d.order ≲ₛ 1 := by
    simpa only [mul_pow, one_pow] using (show q⁻¹ * p ≲ₛ 1 by ugrow [pq]).pow d.order
  exact ((part.rsmul (.refl (q⁻¹ ^ d.order)) (hq.tame.inv.pow _)).trans
    (by ugrow [small]) h.tame).apply i

variable [MaskTheory] {P I : Hy Type}

omit [Later] [BridgeAPI] [SliceFeeAPI] in
theorem pause {ι : Type} [Fintype ι]
    {f : Family (P → Film4 ι)} (hp : Scale p)
    (lo : ∀ u : Family P, Low p (f u))
    (ha : Tame A) (s : Hy ℝ) :
    (masked subpow (mask true) true).Bill False p
      (fun i : P × Unit => (timeLoad (f i.1) A s)⁻¹ • (snap s (f i.1) ∘ sp)) A where
  scale := hp
  tame := ha
  bundle i := by
    have h : Ev (1 ≤ timeLoad (f i.1) A s) := .of_forall (timeLoad_lower ..)
    exact ((static_low hp ((lo i.1).slice s)).const_smul (by ugrow [h])).bundle
  cost t := by
    refine Tariff.Cost.masked_unit (Tariff.cost_basic.mpr ⟨ha.nz, ?_⟩)
    intro i
    simpa only [Pi.smul_apply, Function.comp_apply, sp_tx,
      ← Pi.smul_def, ← Complex.coe_smul, map_smul] using
        timeLoad_cost (lo i.1).reg.cont ha s

section
omit [PacketAPI] [BridgeAPI] [Later] [SliceFeeAPI] [MaskTheory]

theorem bern_min_left (hp : Scale p) (hq : Scale q) :
    bern (min p q) ≲ₛ bern p :=
  .of_le ((hp.pos.and hq.pos).mono fun h => Real.rpow_nonneg (lt_min h.1 h.2).le _)
    ((hp.pos.and hq.pos).mono fun h =>
      Real.rpow_le_rpow (lt_min h.1 h.2).le (min_le_left ..) (by norm_num))

theorem tame_bern (hp : Scale p) : Tame (bern p) :=
  hp.tame.rpow_posBase hp.pos _

theorem pay_low (hp : Scale p) (hq : Scale q) (x : Bool) :
    CanPay subpow p q q false (!x) x (bern p) := by
  cases x
  · exact .inr (.inr ⟨rfl, by decide, by simpa only [min_comm] using bern_min_left hp hq⟩)
  · exact .inl ⟨rfl, by decide, bern_min_left hp hq⟩

end

def pairLM (ι κ : Type) [Fintype ι] [Fintype κ] :
    (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] ι × κ → ℂ :=
  LinearMap.toContinuousLinearMap.symm.toLinearMap.comp (pairFields ℂ).toLinearMap

variable [ExchangeAPI] [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty I]
    {m : Family (Mask I)} {x : Bool} {F : Hy Form}

theorem weak_pair {u : Family (P → V 4 → Ten ℂ)} {v : Family (P × I → V 4 → Ten ℂ)}
    (s : Slope φ) (hf : Form.Good F) (hp : Scale p) (pq : p ≲ₛ q) (ha : Tame A)
    (lo : ∀ i : Family P, Slip False p (u i ∘ fromLevel φ) A)
    (hi : (masked subpow m x).Bill True q v B) :
    WeakField m x (fun i => F.quadOp (u i.1) (v i)) (q ^ 2 * (bern p * A * B)) := by
  have hq := hi.scale
  have lw i := axle_level s hq pq (lo i)
  have bw i := ((s.bundle hp).mp (lw i).bundle).low
  have tn := hq.tame.pow 2
  refine WeakField.of_weight (tn.mul (((tame_bern hp).mul ha).mul hi.tame))
    (fun t i => timeLoad (axle q (u i)) A t)
    (.of_forall fun _ _ => (zero_lt_one.trans_le (timeLoad_lower ..)).ne') ?_ ?_
  · intro a i
    refine timeLoad_mean (bw i).reg s ha ?_ a
    exact fun t => (Tariff.sliceCost_basic.mp (lw i).pay.cost).2 t ()
  · intro t
    have pair := masked.pairs_unit_left (P := P) (u := mask true) (n := m) (x := true)
      (pay_low hp hq x) (tame_bern hp)
    have mix : BandMix False p True q False q := ⟨hq, pq, .rfl, False.elim⟩
    have both := pair.bill mix (pause (f := fun i => axle q (u i)) hp bw ha t)
      (hi.scaled_jham hq .rfl) (pairLM ..)
    have y := (both.pack₁ (tensor₂ ℂ) (hf.weight_Q hq)).rsmul .rfl tn
    refine (y.cost t).congr (hq.tame.nz.mono fun nz => ?_)
    funext i z
    simp only [Pi.smul_apply, Function.comp_apply, id_eq, sp_tx]
    rw [← Complex.coe_smul (timeLoad _ _ _)⁻¹, map_smul,
      LinearMap.smul_apply, map_smul, Complex.coe_smul, smul_comm]
    congr 1
    change _ = F.quadOp (u i.1) (v i) (tx t z)
    rw [Form.quadOp_apply]
    exact tensor₂_weight nz (F.coeffQ_graded (tx t z)) (jham 1 (u i.1) _) _

omit [MaskTheory] [ExchangeAPI] in
theorem crude_real {g : Family (P → I → Tensor)} (s : Slope φ)
    (h : HCost φ m x True p g A) :
    WeakField m x (fun i : P × I => injectField ℂ (g i.1 i.2)) (A * p) := by
  have z := crude (f := fun i : P × I => injectField ℂ (g i.1 i.2))
    (t := masked subpow m x) (A := A)
    s h.scale ⟨h.tame, h.cost⟩ (fun i => ((s.bundle h.scale).mp (h.bundle i)).low)
  simpa only [mul_comm] using WeakField.strong (h.scale.tame.mul h.tame) z

theorem Primary.wave {w : Family (P → Tensor)} {v : Family (P → I → Tensor)}
    (h : Primary φ F w v)
    (s : Slope φ) (hf : Form.Good F) (a : Bool) :
    WeakField (mask a) (!a) (fun i : P × I => injectField ℂ (F.lhs (v i.1 i.2))) (lead * N) := by
  have src := crude_real s (h.motion a)
  have hi := h.value a
  obtain ⟨t, u, size, lo, eq⟩ := h.low
  let term : Family (ℕ → P × I → V 4 → Ten ℂ) :=
    fun j i => injectField ℂ (F.quadOp (u j i.1) (v i.1 i.2))
  have sum : WeakField (mask a) (!a) (∑ j ∈ t, term j) (lead * N) := by
    refine WeakField.hsum (w := fun _ => lead * N) src.tame (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ugrow [size]) ?_
    intro j hj
    obtain ⟨p, hp, pq, g⟩ := lo j hj
    have tp := tame_bern hp
    have pair := weak_pair (u := fun r => injectField ℂ (u j r)) s hf hp pq
      (Tame.one.div (hi.scale.tame.mul tp)) (fun r =>
        (g r).map ((injectVec ℂ).toContinuousLinearMap)) hi
    refine (pair.mono src.tame (by ugrow [tp.nz, hi.scale.pos])).congr ?_
    exact .of_forall (funext fun _ => (Form.injectField_quadOp ..).symm)
  have weak := weakDesk_valid (P := P) (I := I) (m := mask a) (x := !a)
  have rem : WeakField (mask a) (!a)
      (-((∑ j ∈ t, term j) + (∑ j ∈ t, term j))) (lead * N) :=
    weak.neg (sum.add sum)
  refine (src.add rem).congr (eq.mono fun eq => ?_)
  funext i
  have q : F.quadOp (w i.1) (v i.1 i.2) =
      ∑ j ∈ t, F.quadOp (u j i.1) (v i.1 i.2) := by
    change w = ∑ j ∈ t, u j at eq
    rw [eq, Finset.sum_apply]
    exact map_sum ((F.quadOpL ℝ).flip (v i.1 i.2)) _ _
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, q,
    two_smul, map_add, map_sum, term]
  abel

end

section
open scoped Stat.MGrow

open Stat.D Stat.D.Division Render

/-! ## The tilted division -/

variable [Freq] {p q : Hy ℝ} {a b x : Bool}

theorem tame_zPrice (a b : Bool) (hp : Scale p) : Tame (zPrice a b p) := by
  unfold zPrice
  split
  · exact (Freq.tame.rpow_posBase Freq.huge.pos _).div hp.tame
  · exact Freq.tame.rpow_posBase Freq.huge.pos _

theorem zPrice_congr (a b : Bool) (eq : p ≐ₛ q) :
    zPrice a b p ≐ₛ zPrice a b q := by
  unfold zPrice; split
  · fgrow [eq]
  · exact ⟨.rfl, .rfl⟩

def toll (a b : Bool) (p : Hy ℝ) : Hy ℝ :=
  if a = b then bern N else bern p

theorem toll_budget (a b : Bool) (hp : Scale p) (h : p ≲ₛ N) :
    toll a b p * lead * lead * N ^ 2 / p ≲ₛ zPrice a b p := by
  unfold toll zPrice
  split <;> unfold bern <;> fgrow [hp.pos, h, Freq.huge.pos]

theorem pay_toll (hp : Scale p) (prop : a ≠ x ∨ b ≠ x) :
    CanPay subpow N N p a b x (toll a b p) := by
  unfold toll
  split
  next e =>
    exact .inl ⟨e, by simpa only [e, or_self] using prop, by simp only [min_self]; exact .rfl⟩
  next n =>
    rcases show x = b ∨ x = a from by cases x <;> cases a <;> cases b <;> simp_all with e|e
    · exact .inr (.inl ⟨e.symm, by tauto, by
        simpa only [min_comm] using bern_min_left hp Strong.N.scale⟩)
    · exact .inr (.inr ⟨e, n, bern_min_left hp Strong.N.scale⟩)

theorem cast_pkt {f : Hy Tensor} :
    Packet p (injectField ℂ f) ↔ Packet p f :=
  ⟨fun h => h.map ((Complex.reLm.compLeft _).toContinuousLinearMap),
    fun h => h.map (injectVec ℂ).toContinuousLinearMap⟩

variable {P I : Hy Type} [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty I]
    {m : Family (Mask I)}
    [PacketAPI] [MaskTheory] [ExchangeAPI] [HardAPI] [SymbolAPI]

def levels (m : Family (Mask I)) (x : Bool) : Two (P × I) where
  strong := StrongRate m x
  weak := weakRate m x
  strong_valid := Tariff.sliced_valid _
  weak_valid := weakRate_valid
  relax := relax m x

theorem mix (hp : Scale p) (prop : a ≠ x ∨ b ≠ x) :
    Mix N N p
      (levels (P := P) (I := I) (mask a) (!a)) (levels (I := I) (mask b) (!b))
      (levels (mask2 a b) x)
      (fun i => (i.1, i.2.1)) (fun i => (i.1, i.2.2)) (toll a b p) := by
  have pay := masked.pairs (P := P) (I := I) (J := I) (m := mask a) (n := mask b)
    (x := !a) (y := !b) (z := x) (p := N) (q := N) (r := p) (L := toll a b p)
    (by simpa only [Bool.not_not] using pay_toll hp prop)
    (by unfold toll; split; exact tame_bern Strong.N.scale; exact tame_bern hp)
  exact ⟨pay.sliced, pairs_left pay, pairs_right pay⟩

/-- Feed adjusted bilinear angular prices. -/
theorem divide [Division.LocalAPI] [Later] [SliceFeeAPI] [BridgeAPI]
    {φ : Hy (V 3 → ℝ)} {t : Hy Terrain}
    {w : Family (P → Tensor)} {v : Family (P → I → Tensor)}
    (ht : Terrain.Good t) (s : Slope φ) (hv : Primary φ t.form w v)
    (hp : High p) (pn : p ≲ₛ N) (prop : a ≠ x ∨ b ≠ x) :
    ∃ u : Family (P × (I × I) → Tensor),
      StrongCost 0 (mask2 a b) x p (fun i => injectField ℂ (u i)) (zPrice a b p / p) ∧
      WeakCost (mask2 a b) x p (fun i => injectField ℂ (
        tLP p (t.inner.quadOp (v i.1 i.2.1) (v i.1 i.2.2)) - t.form.lhs (u i))) (zPrice a b p) := by
  obtain ⟨op, h⟩ := Division.LocalAPI.bilinear
  have c u : Priced (levels (mask u) (!u)).strong N
      (fun i : P × I => v i.1 i.2) lead :=
    ⟨fun i => cast_pkt.mp (((hv.value u).bundle i).packet trivial Strong.N.high),
      (Tariff.sliced_field _).mpr ⟨(hv.value u).tame, (hv.value u).cost⟩⟩
  have r := h ht Strong.N Strong.N hp (mix hp.scale prop)
    masked.isReal.sliced_real weakRate_real (c a) (c b)
    (WeakField.iff_rate.mp (hv.wave s ht.form a))
    (WeakField.iff_rate.mp (hv.wave s ht.form b))
  simp only [max_self] at r
  let u : Family (P × (I × I) → Tensor) :=
    fun i => op t N N p (v i.1 i.2.1) (v i.1 i.2.2)
  have strong := (Tariff.sliced_field _).mp r.cost.field
  have weak := WeakField.iff_rate.mpr r.error.field
  have bound := toll_budget a b hp.scale pn
  have tz := tame_zPrice a b hp.scale
  refine ⟨u, Badge.mono (Badge.issue (pass_strong .zero hp)
    (fun i => cast_pkt.mpr (r.cost.packet i)) (level_zero.mpr strong))
    (tz.div hp.tame) ?_, Badge.mono (Badge.issue (pass_weak hp)
      (fun i => cast_pkt.mpr (r.error.packet i)) weak) tz ?_⟩ <;>
    mgrow [pn, hp.scale.pos, Freq.huge.pos, bound]

end

section

open Stat.D Stat.D.Division Render EAlg Cyl

/-! ## Outer proof on the patch

Here we handle price bookkeeping: summation,
discarding separated packets, using the division, and the nested
screens.
-/

def conflict (F : Form) (p : ℝ) : PortField →ₗ[ℝ] PortField :=
  let l : PortField →ₗ[ℝ] PortField := F.lhsL ℝ
  let k : PortField →ₗ[ℝ] PortField := tLP p
  l ∘ₗ k - k ∘ₗ l

variable [Freq] {p q A B : Hy ℝ} {P I : Hy Type}
    {φ : Hy (V 3 → ℝ)} {m : Family (Stat.Mask I)} {x : Bool} {F : Hy Form}

variable [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty I]
    [PacketAPI] [HardAPI] [SymbolAPI]
    {f : Family (P × I → PortField)}

theorem lap (c : StrongCost φ m x p f A) :
    StrongCost φ m x p (fun i => tLP p (f i)) A := by
  simpa only [one_mul] using c.principal (passing c.high)

variable [Later]

theorem linear (hf : Form.Good F) (c : StrongCost φ m x p f A) :
    StrongCost φ m x p (fun i => F.lhs (f i)) (p ^ 2 * A) :=
  c.principal (principal_lhs hf c.high)

theorem comm (hf : Form.Good F) (c : StrongCost φ m x p f A) :
    StrongCost φ m x p (fun i => conflict F p (f i)) (p * A) := by
  have hp := c.high
  have m := principal_lhs hf hp
  have k := passing hp
  have left := m.comp k
  have right := k.comp m
  simp only [false_or, mul_one] at left
  simp only [or_false, one_mul] at right
  have z := c.cancel (left.sub right) (by
    intros
    exact .of_forall (by
      intro
      rw [Pi.sub_apply, bandpass, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, sub_self]))
  exact z.mono (hp.tame.mul c.tame) (by ugrow [])

variable [SliceFeeAPI] [MaskTheory] [BridgeAPI]

omit [HardAPI] [SymbolAPI] in
theorem sep (s : Slope φ) (hp : High p) (h : StrongCost φ m x q f A)
    (hne : ¬ p ≐ₛ q) (hb : Tame B) :
    StrongCost φ m x p (fun i => tLP p (f i)) B := by
  refine (Badge.zero (pass_strong s hp) (pass_strong s hp) hb).fuzz
    (fun i => (h.reg i).tLP _) ?_
  intro i
  have pq := h.packet i
  have u : Bundle True q (f i) := ⟨pq.low, fun _ _ => pq⟩
  exact (u.tLP_fuzz h.high.scale hp.scale (fun z => hne ⟨z.1, z.2 trivial⟩)).symm

theorem select (s : Slope φ) (hp : High p)
    (h : StrongCost φ m x q f A) (hb : Tame B) (eq : p ≐ₛ q → A ≲ₛ B) :
    StrongCost φ m x p (fun i => tLP p (f i)) B := by
  by_cases he : p ≐ₛ q
  · exact lap ((h.shift (pass_strong s hp) he.symm).mono hb (eq he))
  · exact sep s hp h he hb

theorem conflict_select (s : Slope φ)
    (hf : Form.Good F) (hp : High p)
    (h : StrongCost φ m x q f A) (hb : Tame B) (eq : p ≐ₛ q → p * A ≲ₛ B) :
    StrongCost φ m x p (fun i => conflict F p (f i)) B := by
  by_cases he : p ≐ₛ q
  · exact (comm hf (h.shift (pass_strong s hp) he.symm)).mono hb (eq he)
  · have left := linear hf (sep s hp h he (hb.div (hp.tame.pow 2)))
    exact (left.mono hb (by ugrow [])).sub (sep s hp (linear hf h) he hb)

omit [HardAPI] [SymbolAPI] in
theorem test {g : Family (P → I → Tensor)}
    {ok : Family (P → I → Tensor) → Prop}
    (s : Slope φ) (hp : High p) (hb : Tame B) (h : Pile ok g)
    (L : Hy (PortField →ₗ[ℝ] PortField))
    (pay : ∀ u, ok u → StrongCost φ m x p
      (fun i : P × I => L (injectField ℂ (u i.1 i.2))) B) :
    StrongCost φ m x p (fun i : P × I => L (injectField ℂ (g i.1 i.2))) B := by
  obtain ⟨t, u, size, ok', eq⟩ := h
  have z := Badge.hsum (u := fun j (i : P × I) => L (injectField ℂ (u j i.1 i.2)))
    (pass_strong s hp) hb size (fun j hj => pay _ (ok' j hj))
  refine z.congr (eq.mono fun e => ?_)
  change g = ∑ j ∈ t, u j at e
  funext i
  simp only [e, Finset.sum_apply, map_sum]

omit [PacketAPI] [SliceFeeAPI] [MaskTheory] [Later] [BridgeAPI] [Freq] [HardAPI] [SymbolAPI] in
theorem tLP_inj (p : ℝ) (f : Tensor) :
    tLP p (injectField ℂ f) = injectField ℂ (tLP p f) :=
  tLP_map p (injectVec ℂ) f

variable {v : Family (P → I → Tensor)}
    {Z : Family (P → I × I → Tensor)} {a b : Bool}

theorem sum_lap (s : Slope φ)
    (hs : Secondary φ F v Z a b x) (hp : High p) :
    StrongCost φ (mask2 a b) x p
      (fun i : P × (I × I) => injectField ℂ (tLP p (Z i.1 i.2))) (zPrice a b p / p) := by
  have t := (tame_zPrice a b hp.scale).div hp.tame
  simp only [← tLP_inj]
  refine test s hp t hs.value (tLP p) ?_
  rintro u ⟨q, hq, h⟩
  exact select s hp (of_level s hq h) t
    (fun eq => by ugrow [eq, zPrice_congr a b eq])

theorem drive (s : Slope φ)
    (hf : Form.Good F)
    (hs : Secondary φ F v Z a b x) (hp : High p)
    (bot : N ^ (0.46 : ℝ) ≺ₛ p) :
    StrongCost φ (mask2 a b) x p (fun i : P × (I × I) => injectField ℂ (
      F.lhs (tLP p (Z i.1 i.2)) + tLP p (F.quadOp (v i.1 i.2.1) (v i.1 i.2.2))))
      (zPrice a b p) := by
  have t := tame_zPrice a b hp.scale
  have comm := test (m := mask2 a b) (x := x) s hp t hs.value (conflict F p) (by
    rintro u ⟨q, hq, h⟩
    exact conflict_select s hf hp (of_level s hq h) t
      (fun eq => by ugrow [eq, zPrice_congr a b eq]))
  obtain ⟨low, lo, pile⟩ := hs.source
  have dr := test (m := mask2 a b) (x := x) s hp t pile (tLP p) (by
    rintro u ⟨q, hq, h⟩
    exact select s hp (of_level s hq h) t
      (fun eq => (zPrice_congr a b eq).2))

  have bot' (i : Family (P × (I × I))) :
      Low (N ^ (0.46 : ℝ)) (injectField ℂ (low i.1 i.2)) :=
    (lo _ _).map (injectVec ℂ).toContinuousLinearMap
  have hidden : StrongCost φ (mask2 a b) x p
      (fun i : P × (I × I) => tLP p (injectField ℂ (low i.1 i.2))) (zPrice a b p) := by
    refine (Badge.zero dr.lp dr.rp t).fuzz (fun i => (bot' i).reg.tLP _) (fun i => ?_)
    refine (((bot' i).reg.tLP _).fuzz_iff.mpr (fun k hk => bot ?_)).symm
    have pos := hp.scale.pos
    exact (subpow.of_bound (hk.tLP_lower pos hp.ne_one_tLP)).trans
      ((bot' i).spect (hk.of_tLP pos))
  refine ((comm.add dr).add hidden).congr (.of_forall (funext fun i => ?_))
  have cf (z : PortField) : conflict F p z = F.lhs (tLP p z) - tLP p (F.lhs z) := rfl
  simp only [Pi.add_apply, cf, map_add, map_sub, Form.injectField_lhs, ← tLP_inj]
  abel

variable {η : Hy (V 4 → ℝ)}

omit [Freq] [PacketAPI] [SliceFeeAPI] [MaskTheory] [Later] [BridgeAPI]
  [HardAPI] [SymbolAPI] in
theorem cast_screen (u : Tensor) (η : V 4 → ℝ) :
    (fun y => η y • injectField ℂ u y) = injectField ℂ (fun y => η y • u y) :=
  funext fun _ => (map_smul (injectVec ℂ) _ _).symm

variable [PDE.VarSymAPI] [Wave.PolarBase]

theorem transfer
    (hf : Form.Good F) (dt : DualTime φ F) (h : Screen 1 η)
    (hn : Ev (Nest η F.cut)) (hp : High p)
    (cost : HCost φ m x True p v (B / p))
    (src : HCost φ m x True p (fun t i => F.lhs (v t i)) B) :
    TCost m x True p (fun t i y => wrapFun η y • v t i y) (B / p) := by
  have c : StrongCost φ m x p (fun i : P × I => injectField ℂ (v i.1 i.2)) (B / p) :=
    of_level dt.slope hp cost
  have s : StrongCost φ m x p (fun i : P × I => injectField ℂ (F.lhs (v i.1 i.2))) B :=
    of_level dt.slope hp src
  simp only [Form.injectField_lhs] at s
  have u := gain hf dt h hn (reducible_lhs hf dt.rate hp) (either_level c)
    (either_level (s.scalar (sheet h) (.of_forall (tPer_wrapFun _))))
  exact to_bill (u.congr (.of_forall (funext fun _ => cast_screen ..)))

theorem second [Division.LocalAPI] [ExchangeAPI]
    {t : Hy Terrain} {w : Family (P → Tensor)}
    (ht : Terrain.Good t) (dt : DualTime φ t.form) (h : Screen 1 η)
    (hn : Ev (Nest η t.m₀))
    (hv : Primary φ t.form w v)
    (hs : Secondary φ t.inner v Z a b x)
    (hp : High p) (bot : N ^ (0.46 : ℝ) ≺ₛ p) (pn : p ≲ₛ N) :
    TCost (mask2 a b) x True p
      (fun j i y => wrapFun η y • tLP p (Z j i) y) (zPrice a b p / p) := by
  obtain ⟨u, prim, err⟩ := divide ht dt.slope hv hp pn hs.proper
  have lap := sum_lap dt.slope hs hp
  have dr := drive dt.slope ht.inner hs hp bot
  have val := (either_level lap).add (((to_weak prim).also lap.lp).swap)
  have ηnice := sheet h
  have ηper : Ev (TPer (wrapFun η)) := .of_forall (tPer_wrapFun _)
  have source := ((either_level dr).sub ((err.also lap.lp).swap)).scalar ηnice ηper
  have hn' := (hn.and ht.n₀').mono fun e => e.1.trans e.2
  have fee := gain ht.form dt h hn' (reducible_lhs ht.form dt.rate hp) val (source.congr (by
    filter_upwards [ht.n₀', hn, h.short] with k n₀ n sh
    funext i y
    by_cases hy : wrapFun η y = 0
    · rw [hy, zero_smul, zero_smul]
    have one := (n.wrap sh).eq_one (subset_closure hy)
    simp only [map_add, map_sub, Pi.sub_apply, Pi.add_apply, Form.injectField_lhs, Form.lhs_add,
      Terrain.inner, Form.lhs_withCut n₀, one, one_smul]
    congr 1
    abel))
  refine to_bill ((fee.sub (prim.scalar ηnice ηper)).congr (.of_forall (funext fun i => ?_)))
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, smul_add, add_sub_cancel_right]
  exact congrFun (cast_screen (tLP p (Z i.1 i.2)) _) y

omit [Freq] [Later] in
public theorem local_provider [Division.LocalAPI] [ExchangeAPI] : Tilt.LocalAPI where
  transfer := transfer
  second := second

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Ri.Tilt.local_provider

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt
