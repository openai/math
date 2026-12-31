module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Diagonal


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

/-!
## The saddle solve
-/

open Realm

variable {R : Realm X ι}

omit [Scale] in
theorem Triad.pair_dual {A : Type} [CommRing A] {F C G : Mat A}
    (h : Triad F C G) (a b) : C *ᵥ a ⬝ᵥ F *ᵥ b = a ⬝ᵥ b := by
  rw [dotProduct_comm, h.pair, dotProduct_comm]

namespace Packet

variable {p : Packet R} {q : ℕ} {n : Frame R}

theorem div_shift (x) :
    div (p.D q) x = 0 ↔ p.ξ q ⬝ᵥ x = cI • div (p.D₀ q) x := by
  simp only [div_apply, D_eq, Finset.sum_add_distrib, ← Finset.smul_sum, dotProduct]
  have ne : cI ≠ 0 := norm_pos_iff.mp (by rw [norm_cI]; exact zero_lt_one)
  rw [← smul_eq_zero_iff_right ne, smul_add, smul_smul, cI_mul_cI,
    neg_one_smul, neg_add_eq_zero]

theorem Here.free_D₀ (h : p.Here q) {a l} (ha : R.free l a) (j) :
    R.free l (p.D₀ q j a) := by
  rw [D₀_apply]
  exact free_sum fun _ hi => ((h.k hi).free.mono (Nat.zero_le l) j).mul (ha.d _)

/-! ### Iteration in a pair of unknowns -/

abbrev Pair (R : Realm X ι) := Vec R.A × R.A

variable (p)

def through : Set (Pair R) := {a | R.freeV (p.b + 1) a.1 ∧ R.free (p.b + 1) a.2}

theorem through_zero : 0 ∈ p.through := ⟨freeV_zero, free_zero⟩

theorem closed_through : IsClosed p.through := isClosed_freeV.prod isClosed_free

def wave (n : Frame R) := n.C *ᵥ p.ξ p.b

local notation "d" => p.D₀ p.b
local notation "ξ₀" => p.ξ p.b

/-- Diagonal step. Both angular derivatives lagged. -/
structure Saddle (n : Frame R) (r : Vec R.A) (x y : Pair R) : Prop where
  moment : ξ₀ ⬝ᵥ y.1 = cI • div d x.1
  force :
    n.G *ᵥ y.1 + cI • (y.2 • ξ₀) =
      r - grad d x.2 - n.B *ᵥ vec R.P x.1

variable {p}

theorem Saddle.fixed {r x} :
    p.Saddle n r x x ↔
      div (p.D p.b) x.1 = 0 ∧ grad (p.D p.b) x.2 = r - n.act x.1 := by
  rw [div_shift, grad_split, Frame.act_apply]
  constructor
  · rintro ⟨m, e⟩
    refine ⟨m, ?_⟩
    rw [← add_sub_cancel_left (n.G *ᵥ x.1) (cI • (x.2 • ξ₀)), e]
    abel
  · rintro ⟨m, e⟩
    refine ⟨m, ?_⟩
    rw [← add_sub_cancel_right (cI • (x.2 • ξ₀)) (grad d x.2), e]
    abel

theorem Saddle.sub {r x y x' y'} (e : p.Saddle n r x y) (e' : p.Saddle n r x' y') :
    p.Saddle n 0 (x - x') (y - y') := by
  constructor
  · simp only [Prod.fst_sub, dotProduct_sub, map_sub, smul_sub, e.moment, e'.moment]
  · simp only [Prod.fst_sub, Prod.snd_sub, Matrix.mulVec_sub, sub_smul, map_sub, smul_sub]
    rw [← add_sub_add_comm, e.force, e'.force]
    abel

variable (h : p.Here p.b) (hn : p.Framed (p.b + 1) n)
include h hn

theorem wave_nonzero (x θ) :
    R.eval x θ (p.wave n ⬝ᵥ p.wave n) ≠ 0 := by
  rw [← norm_pos_iff, eval_dotProduct, wave, ve_mulVec,
    hn.elliptic _ _ _ (h.xi.real x θ)]
  trop [h.freq_pos, h.xi_lower x θ, hn.lower_dual x θ (R.ve x θ ξ₀), h.valid.price]

set_option backward.isDefEq.respectTransparency false in
/-- Solve an algebraic saddle system in symbols. -/
theorem saddle_invert (recip : Reciprocal (p.wave n ⬝ᵥ p.wave n))
    {b} (hb : R.freeV (p.b + 1) b) {ν} (hν : R.free (p.b + 1) ν) :
    ∃ y ∈ p.through, ξ₀ ⬝ᵥ y.1 = ν ∧ n.G *ᵥ y.1 + cI • (y.2 • ξ₀) = b := by
  let M := n.Cᵀ * n.C
  have fm := hn.freeC.transpose.mul hn.freeC
  have fx := h.xi.free.mono (Nat.zero_le (p.b + 1))
  let v := M *ᵥ b
  have fv := fm.mulVec hb
  have fw : R.freeV (p.b + 1) (p.wave n) := hn.freeC.mulVec fx
  let ρ := pack _ recip
  have fr : R.free (p.b + 1) ρ :=
    fun _ _ _ e => by rw [eval_pack, eval_pack, (fw.dot fw) _ _ _ e]
  have inv : ρ * (ξ₀ ⬝ᵥ M *ᵥ ξ₀) = 1 := by
    rw [← Matrix.mulVec_mulVec, dot_transpose]
    ext x θ
    rw [map_mul, eval_pack, map_one]
    exact inv_mul_cancel₀ (wave_nonzero h hn x θ)
  let a := (ξ₀ ⬝ᵥ v - ν) * ρ
  have fa := ((fx.dot fv).sub hν).mul fr
  refine ⟨(v - a • (M *ᵥ ξ₀), -cI • a),
    ⟨fv.sub (fa.smulVec (fm.mulVec fx)), fa.smul _⟩, ?_, ?_⟩
  · dsimp only
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_assoc, inv, mul_one,
      sub_sub_cancel]
  · have e (w) : n.G *ᵥ M *ᵥ w = w := by
      rw [Matrix.mulVec_mulVec, hn.triad.gram_inv, Matrix.one_mulVec]
    dsimp only
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, e, e, smul_assoc, smul_smul,
      mul_neg, cI_mul_cI, neg_neg, one_smul, sub_add_cancel]

theorem saddle_step (recip : Reciprocal (p.wave n ⬝ᵥ p.wave n))
    {r} (hr : R.freeV (p.b + 1) r) (x) (hx : x ∈ p.through) :
    ∃ y ∈ p.through, p.Saddle n r x y := by
  have fg : R.freeV (p.b + 1) (grad d x.2) := h.free_D₀ hx.2
  have fd : R.free (p.b + 1) (div d x.1) :=
    free_sum (s₀ := Finset.univ) fun i _ => h.free_D₀ (hx.1 i) i
  obtain ⟨y, hy, m, e⟩ := saddle_invert h hn recip
    ((hr.sub fg).sub (hn.freeB.mulVec hx.1.prim)) (fd.smul cI)
  exact ⟨y, hy, m, e⟩

end Packet

/-! ### Pointwise estimate -/

/-- Cost in the large-shift iteration. K and v in physical coordinates. -/
def score (γ : ℝ) (K v : Vec 𝓒) (φ : 𝓒) :=
  max ‖v‖ (max (‖K‖ * ‖φ‖ / γ ^ 10) (γ ^ 20 * ‖K ⬝ᵥ v‖ / ‖K‖))

theorem norm_le_score (γ K v φ) : ‖v‖ ≤ score γ K v φ :=
  le_max_left ..

/-- One step in physical units. We exploit that S vanishes on the tangent
plane: on near-tangent input, S contributes almost exclusively in the
K direction. -/
theorem score_step {γ M : ℝ} (hg : 1 < γ) (hm : 0 ≤ M)
    {K : Vec 𝓒} (pos : 0 < ‖K‖) (ell : ‖K ⬝ᵥ K‖ = ‖K‖ ^ 2)
    {S : Mat 𝓒} (curl : ‖S‖ ≤ γ)
    (plan : ∀ a b, K ⬝ᵥ a = 0 → K ⬝ᵥ b = 0 → a ⬝ᵥ S *ᵥ b = 0)
    {y} (hy : ‖y‖ ≤ γ * M) (tangent : ‖K ⬝ᵥ y‖ ≤ ‖K‖ * M / γ ^ 19)
    {v φ} (moment : ‖K ⬝ᵥ v‖ ≤ ‖K‖ * M / γ ^ 100)
    {e} (small : ‖e‖ ≤ M / γ)
    (force : v + cI • φ • K = e - S *ᵥ y) :
    score γ K v φ ≤ γ⁻¹ * M := by
  have ne : K ⬝ᵥ K ≠ 0 := norm_pos_iff.mp (by trop [pos, ell])
  let c z := (K ⬝ᵥ z) / (K ⬝ᵥ K)
  have peel z : K ⬝ᵥ (z - c z • K) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne, sub_self]
  have transverse (b : Vec 𝓒) (hb : K ⬝ᵥ b = 0) :
      ‖b ⬝ᵥ v‖ ≤ ‖b‖ * (M / γ) := by
    have drop := plan _ _ hb (peel y)
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_eq_zero] at drop
    rw [eq_sub_of_add_eq force, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_comm b K, hb, smul_zero, smul_zero, sub_zero, dotProduct_sub, drop]
    unfold c
    trop [hg, hm, pos, ell, tangent, curl, small]
  have test (a : Vec 𝓒) : ‖a ⬝ᵥ v‖ ≤ ‖a‖ * (M / γ) := by
    conv_lhs => rw [← sub_add_cancel a (c a • K), add_dotProduct, smul_dotProduct]
    have b := transverse _ (peel a)
    unfold c at b ⊢
    trop [hg, hm, pos, ell, moment, b]
  have hv : ‖v‖ ≤ M / γ := by trop [hg, hm, test (star v), star_dot_norm v]
  have cost := congrArg norm (eq_sub_of_add_eq' force)
  rw [norm_smul, norm_smul, norm_cI] at cost
  unfold score
  trop [hg, hm, pos, moment, cost, curl, small, hy, hv]

/-!
## Large-shift estimate

Continue the saddle iteration. The slot derivative is a small error
compared with the shift in this regime, even in the divergence
constraint. We charge the near-tangency of lagged inputs to treat the
skew term.
-/

open Packet

variable {p : Packet R} {T : Tube X}

/-- A constant for norm equivalence only; not used as a conclusion price. -/
def Packet.loss (p : Packet R) :=
  p.C ^ 100 * max 1 (max ‖p.ξ p.b‖ (p.freq p.b)⁻¹)

theorem Packet.Here.loss_pos (h : p.Here p.b) : 0 < p.loss := by
  unfold Packet.loss
  trop [h.valid.price, h.freq_pos]

namespace Fiber

variable (f : Fiber p p.b T)

abbrev K (n : Frame R) (t θ) := f.me t θ n.C *ᵥ f.xi

/-- Pointwise score. -/
def level (n : Frame R) (γ : ℝ) (t θ) (x : Pair R) :=
  score γ (f.K n t θ) (f.me t θ n.F *ᵥ f.ve t θ x.1) (f.ev t θ x.2)

variable {f} {n : Frame R} {γ : ℝ} {t : 𝓡} {θ : Θ ι} {x : Pair R} {M : ℝ}

theorem physical (hx : f.level n γ t θ x ≤ M) :
    ‖f.me t θ n.F *ᵥ f.ve t θ x.1‖ ≤ M :=
  (norm_le_score ..).trans hx

theorem potential (hx : f.level n γ t θ x ≤ M) :
    ‖f.K n t θ‖ * ‖f.ev t θ x.2‖ / γ ^ 10 ≤ M :=
  (max_le_iff.mp (max_le_iff.mp hx).2).1

variable (h : p.Here p.b) (hn : p.Framed (p.b + 1) n) (hg : γ ∈ Ioc 1 p.C)

include hn

theorem moment (hx : f.level n γ t θ x ≤ M) :
    γ ^ 20 * ‖f.xi ⬝ᵥ f.ve t θ x.1‖ / ‖f.K n t θ‖ ≤ M := by
  rw [← (hn.point (T.path t) θ).pair_dual f.xi]
  exact (max_le_iff.mp (max_le_iff.mp hx).2).2

include h

theorem label (hx : f.level n γ t θ x ≤ M) :
    ‖f.ve t θ x.1‖ ≤ p.C ^ 2 * M :=
  (hn.lower (T.path t) θ _).trans (by trop [h.valid.price, physical hx])

/-! ### Crude equivalence -/

section
variable (f)

theorem K_lower (t θ) : p.freq p.b ≤ p.C * ‖f.K n t θ‖ :=
  (h.xi_lower ..).trans (hn.lower_dual ..)

theorem K_pos (t θ) : 0 < ‖f.K n t θ‖ := by
  trop [h.valid.price, h.freq_pos, f.K_lower h hn t θ]

include hg

theorem level_upper (t θ x) : f.level n γ t θ x ≤ p.loss * ‖x‖ := by
  have hb : ‖f.K n t θ‖ ≤ p.C ^ 2 * ‖p.ξ p.b‖ := by
    unfold K xi
    trop [hn.sizeC (T.path t) θ, R.norm_ve_le (T.path T.o) f.center (p.ξ p.b)]
  unfold level score loss
  trop [hg.1, hg.2, h.freq_pos, hb, f.K_pos h hn t θ, hn.sizeF (T.path t) θ,
    (R.norm_ve_le (T.path t) θ x.1).trans (norm_fst_le x),
    (eval_norm_le x.2 (T.path t) θ).trans (norm_snd_le x)]

theorem level_lower (hx : f.level n γ t θ x ≤ M) :
    max ‖f.ve t θ x.1‖ ‖f.ev t θ x.2‖ ≤ p.loss * M := by
  unfold loss
  trop [hg.1, hg.2, h.freq_pos, label h hn hx, physical hx, potential hx, f.K_lower h hn t θ]

end

/-! ### Perturbative terms -/

omit h hn in
theorem Line.div_formula {i k} (line : f.Line i k)
    (ht : t ∈ T.I) (hθ : θ ∈ f.circle) {v} (hv : R.freeV (p.b + 1) v) :
    f.ev t θ (div (p.D₀ p.b) v) = f.ev t θ (R.d i (∑ j, k j • v j)) := by
  simp only [div_apply, map_sum, line.eq t ht θ hθ _ (hv _), map_smul, smul_eq_mul]

namespace Large

variable {late : Set 𝓡} (large : f.Large n late γ) (hT : T ∈ R.tubes)

include large hg

/-- Price the derivative from information at all angles of the fiber. -/
theorem angular (ht : t ∈ T.I ∩ late) (hθ : θ ∈ f.circle)
    (hx : x ∈ p.through) (hm : 0 ≤ M)
    (bound : ∀ η ∈ f.circle, f.level n γ t η x ≤ M) :
    ‖f.ev t θ (div (p.D₀ p.b) x.1)‖ ≤ ‖f.K n t θ‖ * M / γ ^ 100 ∧
    ‖f.me t θ n.C *ᵥ f.ve t θ (grad (p.D₀ p.b) x.2)‖ ≤ M / γ ^ 90 := by
  obtain ⟨i, k, line, ratio⟩ := large.ratio
  have r := R.one_le_rate p.b
  constructor
  · rw [line.div_formula ht.1 hθ hx.1]
    refine le_trans (f.bernstein line.slot hθ (B := ‖f.K n t θ‖ * M / γ ^ 100 / R.rate p.b) ?_)
      (by trop [hg.1, hm, r])
    intro η hη
    simp only [map_sum, map_smul]
    change ‖k ⬝ᵥ f.ve t η x.1‖ ≤ _
    rw [← (hn.point (T.path t) η).pair_dual k]
    trop [hg.1, hm, r, ratio t ht η hη θ hθ, physical (bound η hη)]
  · rw [line.grad₀ hx.2 ht.1 hθ, Matrix.mulVec_smul]
    rcases (norm_nonneg (f.me t θ n.C *ᵥ k)).eq_or_lt with e | pos
    · trop [hg.1, hm, e]
    have d := f.bernstein line.slot hθ (t := t) (a := x.2)
      (B := M / γ ^ 90 / R.rate p.b / ‖f.me t θ n.C *ᵥ k‖)
      (fun η hη => by
        trop [hg.1, hm, r, pos, ratio t ht θ hθ η hη,
          potential (bound η hη), f.K_pos h hn t η])
    trop [hg.1, hm, r, pos, d]

include hT

/-- The primitive retains the tangency, by late submotion.
Outside the late part, only need entering cost on the vector component. -/
theorem primitive (ht : t ∈ T.I ∩ late) (hθ : θ ∈ f.circle)
    (hm : 0 ≤ M)
    (past : ∀ s ∈ Icc T.o t ∩ late, f.level n γ s θ x ≤ M)
    (enter : ∀ s ∈ Icc T.o t, s ∉ late → ‖f.ve s θ x.1‖ ≤ M / p.C ^ 100) :
    let y := f.me t θ n.F *ᵥ f.ve t θ (vec R.P x.1)
    ‖y‖ ≤ γ * M ∧ ‖f.K n t θ ⬝ᵥ y‖ ≤ ‖f.K n t θ‖ * M / γ ^ 19 := by
  have tri := hn.point (T.path t) θ
  dsimp only
  rw [K, tri.pair_dual]
  have lag s (hs : s ∈ Icc T.o t) :
      ‖f.me t θ n.F *ᵥ f.ve s θ x.1‖ ≤ γ * M ∧
      ‖f.xi ⬝ᵥ f.ve s θ x.1‖ ≤ ‖f.K n t θ‖ * M / γ ^ 19 := by
    by_cases hl : s ∈ late
    · have tr := large.travels t ht s ⟨Tube.mem ht.1 hs, hl⟩ θ hθ
      have b := past s ⟨hs, hl⟩
      refine ⟨?_, ?_⟩
      · rw [← (hn.point (T.path s) θ).recover (f.ve s θ x.1), Matrix.mulVec_mulVec]
        trop [hg.1, hm, tr, physical b]
      · have compare : ‖f.K n s θ‖ ≤ γ * ‖f.K n t θ‖ :=
          large.travels.compare hn ht ⟨Tube.mem ht.1 hs, hl⟩ hθ f.xi
        trop [hg.1, hm, compare, moment hn b, f.K_pos h hn s θ]
    · have e := enter s hs hl
      have small : ‖f.me t θ n.F *ᵥ f.ve s θ x.1‖ ≤ M / γ ^ 19 := by
        trop [hg.1, hg.2, hm, e, hn.sizeF (T.path t) θ]
      refine ⟨small.trans (by trop [hg.1, hm]), ?_⟩
      rw [← tri.pair_dual f.xi]
      trop [hg.1, hm, small]
  exact ⟨R.prim_test hT ht.1 (f.me t θ n.F).mulVecLin (fun s hs => (lag s hs).1),
    R.prim_test hT ht.1 (dotProductBilin 𝓒 𝓒 f.xi) (fun s hs => (lag s hs).2)⟩

/-- Lagged derivatives and primitive terms in the saddle system are cheap
in score. All-angle bounds on the input are used for the derivative terms;
tangency in the score is used to price the primitive. -/
theorem improve (ht : t ∈ T.I ∩ late) (hx : x ∈ p.through)
    {r y} (step : p.Saddle n r x y)
    (hm : 0 ≤ M) (small : f.Bound t r (M / p.C ^ 100))
    (past : ∀ s ∈ Icc T.o t ∩ late, ∀ θ ∈ f.circle, f.level n γ s θ x ≤ M)
    (enter : ∀ s ∈ Icc T.o t, s ∉ late → f.Bound s x.1 (M / p.C ^ 100)) :
    ∀ θ ∈ f.circle, f.level n γ t θ y ≤ γ⁻¹ * M := by
  intro θ hθ
  obtain ⟨prim, tangent⟩ := large.primitive h hn hg hT ht hθ hm
    (fun s hs => past s hs θ hθ) (fun s hs out => enter s hs out θ hθ)
  obtain ⟨div, gradCost⟩ := large.angular h hn hg ht hθ hx hm
    (past t ⟨Tube.now ht.1, ht.2⟩)
  have tri := hn.point (T.path t) θ
  let e := f.me t θ n.C *ᵥ f.ve t θ (r - grad (p.D₀ p.b) x.2)
  have xi := f.ve_xi h hT ht.1 θ
  refine score_step hg.1 hm (f.K_pos h hn t θ) (hn.elliptic _ _ _ (f.real_xi h))
    (large.curl t ht θ hθ) ?_ prim tangent ?_ (e := e) ?_ ?_
  · -- Planarity in physical units.
    intro a b ha hb
    have tr := dot_transpose a (f.me t θ n.C)ᵀ
    simp only [Matrix.transpose_transpose] at tr
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tr]
    apply large.plan t ht θ hθ
    · rw [dot_transpose]; exact ha
    · rw [dot_transpose]; exact hb
  · have m := congrArg (f.ev t θ) step.moment
    rw [eval_dotProduct, xi, map_smul] at m
    rw [K, tri.pair_dual, m, norm_smul, norm_cI, one_mul]
    exact div
  · unfold e
    rw [map_sub, Matrix.mulVec_sub]
    trop [hg.1, hg.2, hm, gradCost, small θ hθ, hn.sizeC (T.path t) θ]
  · unfold e
    rw [← Matrix.mulVec_mulVec, tri.recover, ← Matrix.mulVec_mulVec, ← ve_mulVec (A := n.B),
      ← Matrix.mulVec_sub, ← map_sub, ← step.force, map_add, ve_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, tri.co_gram, map_smul, ve_smul, xi,
      Matrix.mulVec_smul, Matrix.mulVec_smul]

public theorem stable (he : f.Early n late) (w : T.Weight) :
    f.Stable w n := by
  intro a r hr ha eq M cost
  have hp := h.valid.price
  have hm := cost.nonneg
  have early {t} (ht : t ∈ T.I) := he.estimate h hT hn ha eq cost ht
  obtain ⟨φ, free, grad⟩ := h.leaf_potential (hr.sub (hn.free_act ha.free)) eq
  let x := (a, φ)
  have step : p.Saddle n r x x := Saddle.fixed.mpr ⟨ha.sol, grad⟩
  let Y := ↥(T.I ∩ late) × ↥f.circle
  suffices ∀ i : Y, f.level n γ i.1 i.2 x ≤ p.C ^ 2300 * M * w.w i.1 by
    intro t ht
    by_cases hl : t ∈ late
    · have b := this (⟨t, ht, hl⟩, ⟨f.center, f.mem⟩)
      exact (label h hn b).trans (by trop [hp, hm, w.pos t ht])
    · exact (early ht hl _ f.mem).trans (by trop [hp, hm, w.pos t ht])
  refine absorb (w := w) (fun i : Y => i.1) _ (fun i => i.1.2.1)
    ⟨_, fun i => f.level_upper h hn hg i.1 i.2 x⟩
    (δ := γ⁻¹) ⟨by trop [hg.1], by trop [hg.1]⟩ (by trop [hp, hm]) ?_
  rintro B less maj ⟨⟨t, ht⟩, ⟨θ, hθ⟩⟩
  have hb : 0 ≤ B := le_trans (by trop [hp, hm]) less
  have wt := w.pos t ht.1
  refine large.improve h hn hg hT ht ⟨ha.free, free⟩ step (mul_nonneg hb wt.le) ?_ ?_ ?_ θ hθ
  · exact fun _ _ => (cost t ht.1 _).trans (by trop [hp, hm, hb, wt, less])
  · intro s hs η hη
    exact (maj (⟨s, Tube.mem ht.1 hs.1, hs.2⟩, ⟨η, hη⟩)).trans
      (mul_le_mul_of_nonneg_left (w.less ht.1 hs.1) hb)
  · intro s hs out
    have hs' := Tube.mem ht.1 hs
    exact (early hs' out).mono
      (by trop [hp, hm, hb, wt, less, w.pos s hs', w.less ht.1 hs])

end Large

/-! ### Existence in RX -/

include hg

theorem Large.decay (large : f.Large n univ γ) (hT : T ∈ R.tubes)
    (z : ℕ → Pair R) (hz : ∀ i, z i ∈ p.through ∧ p.Saddle n 0 (z i) (z (i + 1)))
    (i : ℕ) :
    ∀ t ∈ T.I, ∀ θ ∈ f.circle,
      f.level n γ t θ (z i) ≤ γ⁻¹ ^ i * (p.loss * ‖z 0‖) := by
  induction i with
  | zero =>
    intro t _ θ _
    rw [pow_zero, one_mul]
    exact f.level_upper h hn hg t θ _
  | succ i ih =>
    intro t ht
    rw [pow_succ', mul_assoc]
    have m : 0 ≤ γ⁻¹ ^ i * (p.loss * ‖z 0‖) :=
      mul_nonneg (pow_nonneg (by trop [hg.1]) i) (mul_nonneg h.loss_pos.le (norm_nonneg _))
    refine large.improve h hn hg hT ⟨ht, trivial⟩ (hz i).1 (hz i).2 m ?_
      (fun s hs => ih s (Tube.mem ht hs.1)) (fun _ _ out => (out trivial).elim)
    intro θ _
    rw [map_zero, norm_zero]
    exact div_nonneg m (by trop [h.valid.price])

public theorem large_solver [CompleteSpace R.A]
    (recip : Reciprocal ((n.C *ᵥ p.ξ p.b) ⬝ᵥ (n.C *ᵥ p.ξ p.b)))
    (large : ∀ T ∈ R.tubes, ∀ f : Fiber p p.b T, f.Large n univ γ) :
    p.SlotSolver p.b n.act := by
  intro r hr
  suffices ∃ x ∈ p.through, p.Saddle n r x x by
    obtain ⟨x, through, step⟩ := this
    obtain ⟨hz, eq⟩ := Saddle.fixed.mp step
    exact ⟨x.1, ⟨proj_leafV through.1, hz⟩, by rw [← eq]; exact h.grad_closed _⟩
  refine fixed_of_trail p.closed_through ⟨0, p.through_zero⟩ _
    (fun x y => x ∈ p.through ∧ p.Saddle n 0 x y)
    (saddle_step h hn recip hr) ?_
    (δ := γ⁻¹) ⟨by trop [hg.1], by trop [hg.1]⟩ (sq_nonneg p.loss) ?_
  · exact fun _ hx _ _ step _ hy _ _ step' =>
      ⟨⟨hx.1.sub hy.1, hx.2.sub hy.2⟩, step.sub step'⟩
  intro z hz i
  let B := p.loss ^ 2 * γ⁻¹ ^ i * ‖z 0‖
  have hb : 0 ≤ B :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by trop [hg.1]) i)) (norm_nonneg _)
  have atPoint a θ : max ‖R.ve a θ (z i).1‖ ‖R.eval a θ (z i).2‖ ≤ B := by
    obtain ⟨T, hT, t, ht, rfl⟩ := R.cover a
    let f : Fiber p p.b T := ⟨θ⟩
    have cost := (large T hT f).decay h hn hg hT z hz i t ht θ f.mem
    exact (f.level_lower h hn hg cost).trans (by unfold B; exact le_of_eq (by ring))
  exact max_le (vec_norm_le hb (fun _ _ => (max_le_iff.mp (atPoint ..)).1))
    (Realm.norm_le hb (fun _ _ => (max_le_iff.mp (atPoint ..)).2))

end Fiber

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
