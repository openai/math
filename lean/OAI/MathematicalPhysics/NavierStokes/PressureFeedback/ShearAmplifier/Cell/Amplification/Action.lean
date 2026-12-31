module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Battery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.PortResolventsAndVerticalInverse
import Mathlib.Analysis.Calculus.Deriv.Shift


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.Amplification

open Analysis.AsymptoticField Set
open scoped FastCol Estimates Costs

variable [Scale]

/-- Generator: the drive at a single time. -/
def K (b : Bed) (s : State) (q : Pitch) (f : Row) : Row :=
  (-cI) • H b s q f

/-- Conditions on the fixed geometry for applying $K$. -/
structure Ready (b : Bed) (s : State) (q : Pitch) : Prop where
  bed : b.OK
  pos : s.1.Pos
  pitch : 0 < q.ν

/-- A path of such geometries. -/
structure Line (c : Channel) (q : Pitch) (I : Set 𝓡) : Prop extends c.OK I where
  pitch : 0 < q.ν
  ord : I.OrdConnected

variable {b : Bed} {s : State} {q : Pitch} {f g : Row} {σ : 𝓡}

lemma sign_pos : sign 1 := Or.inl rfl
lemma sign_neg : sign (-1) := Or.inr rfl

lemma loop_charge (h : b.OK) (hf : Loop f) : Loop (b.charge f) :=
  h.loopEdge.smul hf

lemma loop_scale (hf : Loop f) (v : 𝓒) : Loop (v • f) :=
  (Loop.const v).mul hf

namespace Ready

variable (h : Ready b s q)
include h

lemma port (hσ : sign σ) : Laplace.Duct b s q σ :=
  Laplace.duct h.bed h.pos h.pitch hσ

lemma k_pos : 0 < q.k s := (h.port sign_pos).k

lemma k : 0 < ‖q.k s‖ := norm_pos_iff.mpr h.k_pos.ne'

lemma loop_H (hf : Loop f) : Loop (H b s q f) :=
  (Loop.const s.D).smul ((((h.port sign_pos).loop (loop_charge h.bed hf)).add
    ((h.port sign_neg).loop (loop_charge h.bed hf))).div_const _)

lemma loop (hf : Loop f) : Loop (K b s q f) := loop_scale (h.loop_H hf) _

lemma add (hf : Loop f) (hg : Loop g) :
    K b s q (f + g) = K b s q f + K b s q g := by
  replace hf := loop_charge h.bed hf
  replace hg := loop_charge h.bed hg
  funext y
  have hc : b.charge (f + g) = b.charge f + b.charge g :=
    funext fun _ => smul_add ..
  simp only [K, Pi.add_apply, Pi.smul_apply, H, hc, (h.port sign_pos).add hf hg,
    (h.port sign_neg).add hf hg, smul_eq_mul, Algebra.smul_def s.D]
  ring

lemma sub (hf : Loop f) (hg : Loop g) :
    K b s q (f - g) = K b s q f - K b s q g :=
  eq_sub_iff_add_eq.mpr ((h.add (f := f - g) (hf.sub hg) hg).symm.trans
    (congrArg _ (sub_add_cancel f g)))

lemma smul (hf : Loop f) (v : 𝓒) :
    K b s q (v • f) = v • K b s q f := by
  replace hf := loop_charge h.bed hf
  funext y
  have hc : b.charge (v • f) = v • b.charge f :=
    funext fun _ => smul_comm _ v _
  simp only [K, Pi.smul_apply, H, hc, (h.port sign_pos).smul hf,
    (h.port sign_neg).smul hf, smul_eq_mul, Algebra.smul_def s.D]
  ring

end Ready

variable {c : Channel} {I : Set 𝓡} {v g : Cloth 𝓒} {a t : 𝓡}
namespace Line

variable (h : Line c q I)
include h

lemma at_time (ht : t ∈ I) : Ready c.toBed (c.s t) q :=
  ⟨h.bed, h.pos t ht, h.pitch⟩

lemma mono {J} (sub : J ⊆ I) (ord : J.OrdConnected) : Line c q J :=
  ⟨⟨h.bed, h.ni.mono sub, fun t ht => h.pos t (sub ht)⟩, h.pitch, ord⟩

lemma ni_k : NearlyInternalOn (fun t => q.k (c.s t)) I :=
  (NearlyInternalOn.const _).mul (h.ni.fst.fst.fst.div h.ni.fst.snd fun t ht => (h.pos t ht).2.ne')

lemma port (hv : Wrap I v) (hσ : sign σ) :
    Wrap I (fun t => R c.toBed (c.s t) q σ (c.charge (v t))) :=
  ((Wrap.liftY h.loopEdge).smul hv).pipe h.toOK h.pitch hσ

lemma drive (hv : Wrap I v) : Wrap I (c.drive q v) :=
  (Wrap.const _).mul ((Wrap.liftT h.ni.fst.snd).smul
    (((h.port hv sign_pos).add (h.port hv sign_neg)).div_const _))

lemma step_wrap (ha : a ∈ I) (hf : Loop f) (hg : Wrap I g)
    (hv : Wrap I v) : Wrap I (step c q a f g v) :=
  (Wrap.liftY hf).add (((h.drive hv).add hg).prim ha h.ord)

end Line

/-! ## Covariant derivative

Can take the derivative of $Kf$ directly, with the local charge canceling
between the two ports. Then differentiate under time integrals, with a
*frozen* slope to get the identity for the covariant derivative of the primitive.
-/

def nabla (b : Bed) (s : State) (q : Pitch) (f : Row) (y : 𝓡) :=
  deriv f y - cI * q.drift b s y * f y

lemma change_nabla (b s r q f y) : nabla b r q f y =
    nabla b s q f y + cI * (q.ν * (b.slope s y - b.slope r y) : 𝓡) * f y := by
  simp only [nabla, Pitch.drift, map_mul, map_sub]
  ring

/-- Differentiable loop with near-internal derivative. -/
structure Dab (f : Row) : Prop extends Loop f where
  diff : Differentiable 𝓡 f
  ni_deriv : NearlyInternal (deriv f)

lemma loop_drift (h : b.OK) (s q) : Loop (Pitch.drift q b s) :=
  ((Loop.const _).mul ((Loop.const _).add ((Loop.const _).mul h.loopW))).sub (.const _)

lemma Dab.loop_deriv (hf : Dab f) : Loop (deriv f) :=
  ⟨hf.ni_deriv, fun _ => by rw [← deriv_comp_add_const, funext hf.periodic]⟩

lemma Dab.loop_nabla (hf : Dab f) (h : b.OK) (s q) : Loop (nabla b s q f) :=
  hf.loop_deriv.sub (((Loop.const _).mul (loop_drift h s q).ofReal).mul hf.toLoop)

/-- Covariant derivative of $K$ expressed by port difference. -/
def dPort (b : Bed) (s : State) (q : Pitch) (f : Row) (y : 𝓡) :=
  -cI * (s.D * q.k s) *
    ((R b s q (-1) (b.charge f) y - R b s q 1 (b.charge f) y) / 2)

lemma Ready.deriv_K (h : Ready b s q) (hf : Loop f) (y) : HasDerivAt (K b s q f)
    (dPort b s q f y + cI * q.drift b s y * K b s q f y) y := by
  replace hf := loop_charge h.bed hf
  refine (((((h.port sign_pos).solves hf y).add ((h.port sign_neg).solves hf y)).div_const
    2).const_smul s.D).const_mul (-cI) |>.congr_deriv ?_
  simp only [K, Pi.smul_apply, smul_eq_mul, dPort, H]
  simp only [Algebra.smul_def, map_one, map_neg]
  ring

lemma Ready.nabla_K (h : Ready b s q) (hf : Loop f) : nabla b s q (K b s q f) =
    dPort b s q f :=
  funext fun y => by rw [nabla, (h.deriv_K hf y).deriv, add_sub_cancel_right]

def lower (b : Bed) (s : State) (q : Pitch) (σ : 𝓡) (f : Row) (y : 𝓡) :=
  b.W y • (nabla b s q f y + (σ * q.k s) • f y)

lemma loop_lower (h : b.OK) (hf : Dab f) (s q σ) : Loop (lower b s q σ f) :=
  h.loopW.smul ((hf.loop_nabla h s q).add ((Loop.const _).smul hf.toLoop))

/-- Integration by parts against a port kernel; proved via ODE. -/
lemma Ready.port_charge (h : Ready b s q) (hσ : sign σ) (hf : Dab f) :
    R b s q σ (b.charge f) =
      fun y => (σ * b.W y) • f y - R b s q σ (lower b s q σ f) y := by
  have hc := loop_charge h.bed hf.toLoop
  have hl := loop_lower h.bed hf s q σ
  have hw := ((Loop.const σ).mul h.bed.loopW).smul hf.toLoop
  have hp := h.port hσ
  have hu := hp.unique (hc.add hl) hw (fun y =>
    (((h.bed.dW y).const_mul _).smul (hf.diff y).hasDerivAt).congr_deriv (by
      simp only [Bed.charge, lower, nabla, Algebra.smul_def, map_mul]
      ring))
  exact eq_sub_of_add_eq ((hp.add hc hl).symm.trans hu.symm)

/-- Homogeneous Picard step; with scalar in front e.g. for arc dilation. -/
def L (c : Channel) (q : Pitch) (w a : 𝓡) (v : Cloth 𝓒) (t y : 𝓡) :=
  w • intervalIntegral a t (fun u => c.drive q v u y)

namespace Line

variable (h : Line c q I)
include h

lemma l_wrap (ha : a ∈ I) (hv : Wrap I v) (w) : Wrap I (L c q w a v) :=
  (Wrap.const w).smul ((h.drive hv).prim ha h.ord)

lemma deriv_drive (hv : Wrap I v) :
    Wrap I (fun t => deriv (c.drive q v t)) := by
  have hd : Wrap I (fun t => dPort c.toBed (c.s t) q (v t)) :=
    ((Wrap.const _).mul (((Wrap.liftT h.ni.fst.snd).ofReal).mul
        ((Wrap.liftT h.ni_k).ofReal))).mul
      (((h.port hv sign_neg).sub (h.port hv sign_pos)).div_const _)
  have hs : Wrap I (fun t => q.drift c.toBed (c.s t)) :=
    ((Wrap.const _).mul ((Wrap.liftT h.ni.fst.fst.snd).add
      ((Wrap.liftT h.ni.snd).mul (Wrap.liftY h.loopW)))).sub (Wrap.const _)
  exact (hd.add (((Wrap.const _).mul hs.ofReal).mul (h.drive hv))).congr
    (fun _ ht => funext fun y => ((h.at_time ht).deriv_K (hv.loop ht) y).deriv)

lemma nabla_drive (hv : Wrap I v) (s) :
    Wrap I (fun t => nabla c.toBed s q (c.drive q v t)) :=
  (h.deriv_drive hv).sub
    (((Wrap.const _).mul (Wrap.liftY (loop_drift h.bed s q).ofReal)).mul (h.drive hv))

variable (ha : a ∈ I) (hv : Wrap I v) (w : 𝓡) (ht : t ∈ I)
include ha hv ht

lemma deriv_l (y) : HasDerivAt (L c q w a v t)
    (w • intervalIntegral a t (fun u => deriv (c.drive q v u) y)) y := by
  let op (f : Cloth 𝓒) (hf : Wrap I f) :
      NearlyInternalOn (Function.uncurry (fun y u => f u y)) (univ ×ˢ uIcc a t) :=
    hf.pull NearlyInternalOn.id.snd NearlyInternalOn.id.fst (fun _ hx => h.ord.uIcc_subset ha ht hx.2)
  refine HasDerivAt.const_smul (f := fun y => intervalIntegral a t (fun u => c.drive q v u y)) w ?_
  refine hasDerivWithinAt_univ.mp (derive_intervalIntegral ordConnected_univ
    (f := fun y u => c.drive q v u y) (g := fun y u => deriv (c.drive q v u) y)
    (op _ (h.drive hv)) (op _ (h.deriv_drive hv))
    (fun x _ u hu => ?_) (mem_univ y))
  have hu' := h.ord.uIcc_subset ha ht hu
  exact ((h.at_time hu').deriv_K
    (hv.loop hu') x).differentiableAt.hasDerivAt.hasDerivWithinAt

lemma dab_l : Dab (L c q w a v t) :=
  ⟨(h.l_wrap ha hv w).loop ht, fun y => (h.deriv_l ha hv w ht y).differentiableAt,
    ((Loop.const _).smul
      ((h.deriv_drive hv).integral (h.ord.uIcc_subset ha ht))).ni.congr
        fun y _ => (h.deriv_l ha hv w ht y).deriv⟩

lemma nabla_l (s y) : nabla c.toBed s q (L c q w a v t) y =
    w • intervalIntegral a t (fun u => nabla c.toBed s q (c.drive q v u) y) := by
  rw [nabla, (h.deriv_l ha hv w ht y).deriv, L, mul_smul_comm, ← smul_sub]
  have sub := h.ord.uIcc_subset ha ht
  exact congrArg _ ((((h.deriv_drive hv).time y).mono sub).hasCI.sub
    ((((h.drive hv).time y).mono sub).hasCI.const_mul _)).eq.symm

end Line

lemma Line.l_sub (h : Line c q I) (ha : a ∈ I) (hv : Wrap I v)
    (hg : Wrap I g) (w) :
    EqOn (L c q w a (v - g)) (L c q w a v - L c q w a g) I := by
  intro t ht
  funext y
  have sub := h.ord.uIcc_subset ha ht
  rw [Pi.sub_apply, Pi.sub_apply, L, L, L, ← smul_sub,
    ← intervalIntegral_sub ((h.drive hv).time y |>.mono sub) ((h.drive hg).time y |>.mono sub)]
  exact congrArg _ (intervalIntegral_congr fun u hu => congrFun ((h.at_time (sub hu)).sub
    (hv.loop (sub hu)) (hg.loop (sub hu))) y)

/-! ## Short-scale iteration

After the initial smoothing step, propagate the pair of bounds `Good`
at low cost. The weight $p$ in `Short` can absorb some change in the good
norm.
-/

/-- The good norm: plain bound plus covariant derivative normalized by $k$. -/
def Good (b : Bed) (s : State) (q : Pitch) (f : Row) (M : ℝ) :=
  (∀ y, ‖f y‖ ≤ M) ∧
    ∀ y, ‖nabla b s q f y‖ ≤ M * ‖q.k s‖

/-- Multiplicative price for changing the good norm. -/
structure Exchange (b : Bed) (s₁ s₂ : State) (P : ℝ) : Prop where
  one : 1 ≤ P
  ratio : ‖s₁.r‖ ≤ P * ‖s₂.r‖
  slope (y) : ‖b.slope s₁ y - b.slope s₂ y‖ ≤ P * ‖s₂.r‖

variable {P M : ℝ}

lemma Exchange.good {s₂} (h : Exchange b s s₂ P) (hf : Good b s q f M) :
    Good b s₂ q f (M * P) := by
  have k : ‖q.k s‖ ≤ P * ‖q.k s₂‖ := by unfold Pitch.k; trop [h.one, h.ratio]
  refine ⟨fun y => by trop [hf.1 y, h.one], fun y => ?_⟩
  rw [change_nabla b s]
  have k₂ : ‖q.k s₂‖ = ‖q.ν‖ * ‖s₂.r‖ := norm_mul ..
  trop [hf.1 y, hf.2 y, k, k₂, h.slope y, h.one]

namespace Ready
variable (h : Ready b s q)
include h

lemma good_of_port (hf : Loop f)
    (hp : ∀ σ, sign σ → ∀ y, ‖R b s q σ (b.charge f) y‖ ≤ P) :
    Good b s q (K b s q f) (‖s.D‖ * P) := by
  constructor
  · intro y; rw [K, Pi.smul_apply, H]; trop [hp _ sign_pos y, hp _ sign_neg y]
  · intro y; rw [h.nabla_K hf, dPort]; trop [hp _ sign_pos y, hp _ sign_neg y]

/-- First smoothing step: raw norm to good norm, paying edge size over $k$. -/
lemma good_first (hf : Loop f) (hb : ∀ y, ‖f y‖ ≤ M)
    {E} (he : ∀ y, ‖b.edge y‖ ≤ E) :
    Good b s q (K b s q f) (‖s.D‖ * (E * M / ‖q.k s‖)) := by
  refine h.good_of_port hf fun σ hσ =>
    (h.port hσ).bound (loop_charge h.bed hf) fun y => ?_
  rw [Bed.charge]
  trop [he y, hb y]

/-- Good norm to good norm: now pay vorticity size instead. -/
lemma good_next (hf : Dab f) (hb : Good b s q f M) {W} (hw : ∀ y, ‖b.W y‖ ≤ W) :
    Good b s q (K b s q f) (‖s.D‖ * (W * M)) := by
  refine h.good_of_port hf.toLoop fun σ hσ y => ?_
  rw [h.port_charge hσ hf]
  have hn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hlow z : ‖lower b s q σ f z‖ ≤ W * M * ‖q.k s‖ := by
    rw [lower]; trop [hb.1 z, hb.2 z, hw z, hn]
  have hR := (h.port hσ).bound (loop_lower h.bed hf _ _ _) hlow y
  trop [hR, h.k, hw y, hb.1 y, hn]

end Ready

lemma Line.good_l (h : Line c q I) (ha : a ∈ I) (hv : Wrap I v) {w} (ht : t ∈ I)
    (hb : ∀ u ∈ uIcc a t, ∃ B, Good c.toBed (c.s t) q (c.drive q v u) B ∧
      ‖u - a‖ * ‖w‖ * B ≤ M) :
    Good c.toBed (c.s t) q (L c q w a v t) M := by
  have sub := h.ord.uIcc_subset ha ht
  constructor
  · intro y
    apply ((((h.drive hv).time y).mono sub).hasCI.smul w).bound_center a
    intro u hu; obtain ⟨B, hg, hm⟩ := hb u hu
    trop [hg.1 y, hm]
  · intro y
    rw [h.nabla_l ha hv w ht]
    apply ((((h.nabla_drive hv _).time y).mono sub).hasCI.smul w).bound_center a
    intro u hu; obtain ⟨B, hg, hm⟩ := hb u hu
    trop [hg.1 y, hg.2 y, hm]

/-- Hypotheses for direct Picard iteration.

* $p$ is the weight with uniform cost $V$.
* First step takes a plain unit bound to cost $p A$ in the good norm.
* Further steps contract by $r$ there (relative to $p$).
-/
structure Short (c : Channel) (q : Pitch) (I : Set 𝓡) (w a : 𝓡) (p : 𝓡 → ℝ)
    (V A r E W : ℝ) : Prop extends Line c q I where
  mem : a ∈ I
  weight : ∀ t ∈ I, p t ∈ Icc 1 V
  first : 0 ≤ A
  rate : r ∈ Ioo 0 1
  edge (y) : ‖c.edge y‖ ≤ E
  vorticity (y) : ‖c.W y‖ ≤ W
  exchange : ∀ t ∈ I, ∀ u ∈ uIcc a t, ∃ P,
    Exchange c.toBed (c.s u) (c.s t) P ∧
    ‖u - a‖ * ‖w‖ * P * ‖(c.s u).D‖ * E / ‖q.k (c.s u)‖ ≤ p t * A ∧
    ‖u - a‖ * ‖w‖ * P * ‖(c.s u).D‖ * W * p u ≤ p t * r

lemma within_nonneg (hv : Within I v M) (ha : a ∈ I) : 0 ≤ M :=
  (norm_nonneg _).trans (hv a ha 0)

/-- Decay estimate for powers of $L$. -/
lemma Short.powers {w p V A r E W} (h : Short c q I w a p V A r E W)
    (f : ℕ → Cloth 𝓒)
    (h₀ : Wrap I (f 0)) (hb : Within I (f 0) M)
    (step : ∀ n, EqOn (f (n + 1)) (L c q w a (f n)) I) (n) :
    Within I (f (n + 1)) (V * A * r ^ n * M) := by
  have hM := within_nonneg hb h.mem
  have wrap n : Wrap I (f n) := by
    induction n with
    | zero => exact h₀
    | succ n ih => exact (h.l_wrap h.mem ih w).congr (step n)
  have rp n : 0 < r ^ (n : ℕ) := pow_pos h.rate.1 _
  have good m : ∀ t ∈ I, Good c.toBed (c.s t) q (f (m + 1) t) (p t * A * r ^ m * M) := by
    induction m with
    | zero =>
      intro t ht; rw [step 0 ht]
      apply h.good_l h.mem h₀ ht
      intro u hu
      obtain ⟨P, hP, e, -⟩ := h.exchange t ht u hu
      have ui := h.ord.uIcc_subset h.mem ht hu
      refine ⟨_, hP.good ((h.at_time ui).good_first (h₀.loop ui) (hb u ui) h.edge), ?_⟩
      trop [e, hP.one, hM, h.edge 0, h.first, (h.weight t ht).1]
    | succ m ih =>
      intro t ht; rw [step (m + 1) ht]
      apply h.good_l h.mem (wrap _) ht
      intro u hu
      obtain ⟨P, hP, -, e⟩ := h.exchange t ht u hu
      have ui := h.ord.uIcc_subset h.mem ht hu
      have hd : Dab (f (m + 1) u) := by rw [step m ui]; exact h.dab_l h.mem (wrap m) w ui
      refine ⟨_, hP.good ((h.at_time ui).good_next hd (ih u ui) h.vorticity), ?_⟩
      rw [pow_succ]
      trop [e, hP.one, hM, h.vorticity 0, h.first, rp m,
        (h.weight t ht).1, (h.weight u ui).1, h.rate.1]
  intro t ht y
  trop [(good n t ht).1 y, (h.weight t ht).1, (h.weight t ht).2, rp n, h.first, hM]

end PressureFeedback.ShearAmplifier.Cell.Amplification

end

end OAI.MathematicalPhysics.NavierStokes
