module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make.Host
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Forming and propagating the frame estimates

Algebra and derivatives for ribbons with an edge part and a
core-supported periodic carrier. The split rates calculus, the
computation of the leading estimates themselves and their propagation
through the required combinations of operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open scoped Dominance

section

open Axial Rough ER Filter Topology

open Gauge

/-! ## Caps -/

abbrev Dial := Pack → ℝ
abbrev Size := Pack → X 4 → ℝ

/-- Host cost with adjustable dial for soft losses. -/
def slow (q : Dial) (p : Pack) (x : X 4) (i : Fin 4) := q p * uc p x i

/-- Extra cost per screen partial for edge and carrier. -/
def tax (p : Pack) (x : X 4) (i : Fin 4) :=
  if i.val < 2 then 1 else (b p x)⁻¹

def edge (q : Dial) (p : Pack) (x : X 4) (i : Fin 4) :=
  slow q p x i * tax p x i

/-- Cap on the carrier before restricting to the oscillating phase. -/
def wave (q : Dial) (p : Pack) (x : X 4) : Fin 4 ⊕ Unit → ℝ :=
  Sum.elim (edge q p x) (fun _ => q p)

lemma b_bounds {p : Pack} (hp : Base p) (x) :
    p.ℓ ≤ b p x ∧ b p x ≤ 1 :=
  ⟨le_min hp.pos.2.1 (le_add_of_nonneg_right (norm_nonneg _)), min_le_left _ _⟩

lemma b_pos {p : Pack} (hp : Base p) (x) : 0 < b p x :=
  hp.pos.1.trans_le (b_bounds hp x).1

lemma tax_ge {p : Pack} (hp : Base p) (x i) : 1 ≤ tax p x i := by
  unfold tax
  split
  · exact le_rfl
  · exact (one_le_inv₀ (b_pos hp x)).mpr (b_bounds hp x).2

lemma tax_screen (p : Pack) (x a) :
    tax p x (screen a) = (b p x)⁻¹ := by
  unfold tax; rw [ite_eq_right]; fin_cases a <;> decide

lemma edge_R (p : Pack) (x : X 4) : edge Pack.R p x = edgeCap p x := by
  funext i
  unfold edge slow tax edgeCap highCap uc
  cases i using cases4
  · simp [unit0]
  · simp [unit1]
  · rename_i a
    have : ¬(screen a).val < 2 := by fin_cases a <;> decide
    simp [this, div_eq_mul_inv]

variable {G : Gauge} {P : ℋ Pack} {x : ℋ (X 4)} {q q' : Dial}

lemma slow_edge (hb : Ev (Base P)) (i) :
    G.Dom (slow q P x i) (edge q P x i) := by
  have z : Ev (1 ≤ tax P x i) := hb.mono fun hp => tax_ge hp _ _
  unfold edge; dominance

lemma edge_mono (hq : G.Dom (q P) (q' P)) (i) :
    G.Dom (edge q P x i) (edge q' P x i) := by
  unfold edge slow; dominance

lemma wave_mono (hq : G.Dom (q P) (q' P)) (i) :
    G.Dom (wave q P x i) (wave q' P x i) := by
  cases i
  · exact edge_mono hq _
  · exact hq

/-! ## Phase substitution -/

abbrev Strip := X 4 × ℝ

section

variable (p : Pack)

def phase (x : X 4) : Strip := (x, p.Ω * x 0)

def fast (i : Fin 4) : ℝ := if i = 0 then p.Ω else 0

/-- Partial derivative including variation through the phase. -/
def phaseD (i : Fin 4) (H : Strip → ℝ) (z : Strip) : ℝ :=
  pd (Sum.inl i) H z + fast p i * pd (Sum.inr ()) H z

lemma phase_diff (x) : DifferentiableAt ℝ (phase p) x := by unfold phase; fun_prop

variable {p} {x : X 4} {H : Strip → ℝ}

lemma pd_phase (h : DifferentiableAt ℝ H (phase p x)) (i) :
    pd i (fun y => H (phase p y)) x = phaseD p i H (phase p x) := by
  have e : pd i (phase p) x =
      axis Strip (Sum.inl i) + fast p i • axis Strip (Sum.inr ()) := by
    unfold phase
    rw [pd_prod i (by fun_prop) (by fun_prop), pd_id, pd_mul _ (by fun_prop) (by fun_prop),
      pd_const, pd_apply (f := fun x : X 4 => x) i (by fun_prop), pd_id]
    by_cases hi : i = 0
    · simp [fast, hi, Prod.add_def]
    · simp [fast, hi, Ne.symm hi]
  rw [pd_chain i h (phase_diff _ _), e, map_add, map_smul]
  rfl

lemma period_phaseD
    (hp : ∀ᶠ y in 𝓝 x, ∀ θ, H (y, θ + 2 * Real.pi) = H (y, θ)) (i θ) :
    phaseD p i H (x, θ + 2 * Real.pi) = phaseD p i H (x, θ) := by
  let a : Strip := (0, 2 * Real.pi)
  have s : (fun z => H (z + a)) =ᶠ[𝓝 (x, θ)] H := by
    filter_upwards [continuousAt_fst.eventually hp] with z hz
    simpa [a, Prod.add_def] using hz z.2
  have d := s.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right,
    show (x, θ) + a = (x, θ + 2 * Real.pi) from Prod.ext (add_zero x) rfl] at d
  unfold phaseD pd
  rw [d]

end

/-! ## Shells -/

def Core (p : Pack) (x : X 4) := b p x ≤ p.R * p.ℓ

lemma off_open (p : Pack) : IsOpen {x | ¬Core p x} := by
  simp only [Core, not_le]
  refine isOpen_lt continuous_const ?_
  unfold b X.tail
  fun_prop

/-- Pointwise-symbol quantifier. -/
abbrev On (P : ℋ Pack) (T : (ℋ (X 4)) → Prop) :=
  ∀ x : ℋ (X 4), Ev (x ∈ P.dom) → T x

/-- Estimates on a scalar perturbation 'shell' around the host.
As in `Split`, with costs adjusted by the dial and local carrier
estimates stated only on the core (recover global via `witness`). -/
def Shell (G : Gauge) (P : ℋ Pack) (q : Dial) (k : ℕ∞) (a c : Size)
    (f : ℋ (X 4 → ℝ)) :=
  ∃ (g : ℋ (X 4 → ℝ)) (H : ℋ (Strip → ℝ)),
    Ev (∀ x ∈ P.dom,
      f x = g x + H (phase P x) ∧
      (∀ θ, H (x, θ+2*Real.pi) = H (x, θ)) ∧
      (¬Core P x → ∀ θ, H (x, θ) = 0)) ∧
    On P (fun x => G.Sym k g x (edge q P x) (a P x)) ∧
    On P (fun x => Ev (Core P x) →
      ∀ θ : ℋ ℝ, G.Sym k H (x, θ) (wave q P x) (c P x))

variable {k k' : ℕ∞} {a c a' c' : Size} {f g : ℋ (X 4 → ℝ)}

lemma off_germ {p : Pack} (hb : Base p) {x} (hx : x ∈ p.dom) (hf : ¬Core p x)
    {H : Strip → ℝ} (hz : ∀ y ∈ p.dom, ¬Core p y → ∀ θ, H (y, θ) = 0) (θ) :
    H =ᶠ[𝓝 (x, θ)] (fun _ => 0) :=
  let e := (hb.act.open_dom.eventually_mem hx).and ((off_open p).eventually_mem hf)
  (continuousAt_fst.eventually e).mono fun _ h => hz _ h.1 h.2 _

namespace Shell

lemma witness (hf : Shell G P q k a c f) (hb : Ev (Base P)) :
    ∃ (g : ℋ (X 4 → ℝ)) (H : ℋ (Strip → ℝ)),
      Ev (∀ x ∈ P.dom, f x = g x + H (phase P x) ∧
        (∀ θ, H (x, θ+2*Real.pi) = H (x, θ)) ∧ (¬Core P x → ∀ θ, H (x, θ) = 0)) ∧
      On P (fun x => G.Sym k g x (edge q P x) (a P x)) ∧
      On P (fun x => ∀ θ : ℋ ℝ, G.Sym k H (x, θ) (wave q P x) (c P x)) := by
  obtain ⟨g, H, e, l, r⟩ := hf
  refine ⟨g, H, e, l, fun x hx θ => ?_⟩
  by_cases z : Ev (Core P x)
  · exact r x hx z θ
  exact Sym.zero.congr (by
    evt [hb, hx, e, Ev.not_iff.mpr z] with hb hx e z
    exact off_germ hb hx z (fun _ h => (e _ h).2.2) _)

lemma of_split {K : Scale} (h : Split K P k f (a P) (c P)) :
    Shell K.g P Pack.R k a c f := by
  obtain ⟨g, H, e, h⟩ := h
  refine ⟨g, H, ?_, fun x hx => ?_, fun x hx _ θ => ?_⟩
  · simpa only [Core, not_le, phase] using e
  · simp only [edge_R]; exact (h x hx).1
  · simp only [wave, edge_R]; exact (h x hx).2 _

lemma zero : Shell G P q k a c (fun _ => 0) :=
  ⟨(fun _ => 0), (fun _ => 0), by evt []; simp, fun _ _ => .zero, fun _ _ _ _ => .zero⟩

lemma congr (h : Shell G P q k a c f) (e : Ev (∀ x ∈ P.dom, g x = f x)) :
    Shell G P q k a c g := by
  obtain ⟨u, H, v, l, r⟩ := h
  refine ⟨u, H, ?_, l, r⟩
  evt [e, v] with e v
  intro x hx
  rw [e x hx]; exact v x hx

lemma mono (h : Shell G P q k a c f)
    (ha : On P fun x => G.Dom (a P x) (a' P x))
    (hc : On P fun x => G.Dom (c P x) (c' P x)) :
    Shell G P q k a' c' f := by
  obtain ⟨g, H, e, l, r⟩ := h
  exact ⟨g, H, e, fun x hx => (l x hx).mono (ha x hx), fun x hx z θ =>
    (r x hx z θ).mono (hc x hx)⟩

lemma widen (h : Shell G P q k a c f)
    (hq : G.Dom (q P) (q' P)) (hk : k' ≤ k) :
    Shell G P q' k' a c f := by
  obtain ⟨g, H, e, l, r⟩ := h
  exact ⟨g, H, e, fun x hx => ((l x hx).lower hk).cost (edge_mono hq),
    fun x hx z θ => ((r x hx z θ).lower hk).cost (wave_mono hq)⟩

lemma neg (h : Shell G P q k a c f) :
    Shell G P q k a c (fun y => -f y) := by
  obtain ⟨g, H, e, l, r⟩ := h
  refine ⟨(fun y => -g y), (fun y => -H y), ?_, fun x hx => (l x hx).neg,
    fun x hx z θ => (r x hx z θ).neg⟩
  evt [e] with e
  intro x hx
  obtain ⟨m, p, s⟩ := e x hx
  exact ⟨by rw [m]; ring, by simp only [p, implies_true], fun h θ => by rw [s h, neg_zero]⟩

lemma add (hf : Shell G P q k a c f) (hg : Shell G P q k a c g) :
    Shell G P q k a c (fun y => f y + g y) := by
  obtain ⟨u, H, d, l, r⟩ := hf
  obtain ⟨v, F, e, m, s⟩ := hg
  refine ⟨(fun y => u y + v y), (fun y => H y + F y), ?_,
    fun x hx => (l x hx).add (m x hx), fun x hx z θ => (r x hx z θ).add (s x hx z θ)⟩
  evt [d, e] with d e
  intro x hx
  obtain ⟨f, i, o⟩ := d x hx
  obtain ⟨g, j, p⟩ := e x hx
  exact ⟨by rw [f, g]; ring, fun θ => by rw [i, j], fun h θ => by rw [o h, p h, add_zero]⟩

end Shell

lemma lift {s : ℋ ℝ} (hf : G.Sym k f x (edge q P x) s) (θ : ℋ ℝ) :
    G.Sym k (fun z : Strip => f z.1) (x, θ) (wave q P x) s := by
  exact hf.liftLeft.mask (fun _ _ => trivial)

/-- Symbol estimate with varying weights, at host costs. -/
def Host (G : Gauge) (P : ℋ Pack) (q : Dial) (k : ℕ∞) (w : Size) (f : ℋ (X 4 → ℝ)) :=
  On P fun x => G.Sym k f x (slow q P x) (w P x)

variable {w : Size}

namespace Shell

lemma smul (hg : Shell G P q k a c g) (hb : Ev (Base P)) (hf : Host G P q k w f) :
    Shell G P q k (w*a) (w*c) (fun y => f y * g y) := by
  obtain ⟨u, H, e, l, r⟩ := hg
  refine ⟨(fun y => f y * u y), (fun z => f z.1 * H z), ?_,
    fun x hx => ((hf x hx).cost (slow_edge hb)).mul (l x hx),
    fun x hx z θ => (lift ((hf x hx).cost (slow_edge hb)) θ).mul (r x hx z θ)⟩
  evt [e] with e
  intro x hx
  obtain ⟨m, p, s⟩ := e x hx
  refine ⟨?_, fun θ => by rw [p], fun h θ => by rw [s h, mul_zero]⟩
  rw [m, mul_add]; rfl

lemma mul (hf : Shell G P q k a c f) (hg : Shell G P q k a' c' g) {A C : Size}
    (bd : On P fun x =>
      G.Dom (a P x * a' P x) (A P x) ∧
      (Ev (Core P x) →
        G.Dom (a P x * c' P x) (C P x) ∧ G.Dom (c P x * a' P x) (C P x) ∧
        G.Dom (c P x * c' P x) (C P x))) :
    Shell G P q k A C (fun y => f y * g y) := by
  obtain ⟨u, H, d, l, r⟩ := hf
  obtain ⟨v, F, e, m, s⟩ := hg
  refine ⟨(fun x => u x * v x), (fun z => u z.1 * F z + H z * v z.1 + H z * F z), ?_,
    fun x hx => ((l x hx).mul (m x hx)).mono (bd x hx).1, ?_⟩
  · evt [d, e] with d e
    intro x hx
    obtain ⟨f, i, o⟩ := d x hx
    obtain ⟨g, j, p⟩ := e x hx
    exact ⟨by rw [f, g]; unfold phase; ring, fun θ => by rw [i, j], fun h θ => by simp [o h, p h]⟩
  · intro x hx z θ
    obtain ⟨i, j, b⟩ := (bd x hx).2 z
    specialize r x hx z θ
    specialize s x hx z θ
    exact ((((lift (l x hx) θ).mul s).mono i).add ((r.mul (lift (m x hx) θ)).mono j)).add
      ((r.mul s).mono b)

end Shell

lemma phaseD_sym {cap : ℋ (Fin 4 ⊕ Unit → ℝ)} {s t : ℋ ℝ}
    {H : ℋ (Strip → ℝ)} {z : ℋ Strip} (h : G.Sym k H z cap s)
    (hk : k'+1 ≤ k) (i)
    (hl : G.Dom (s * cap (.inl i)) t)
    (hr : G.Dom (fast P i * (s * cap (.inr ()))) t) :
    G.Sym k' (phaseD P i H) z cap t :=
  ((h.pd _ hk).mono hl).add
    (((Sym.const (Dom.refl : G.Dom (fast P i) (fast P i))).mul (h.pd _ hk)).mono hr)

def wavePrice (q : Dial) (p : Pack) (x : X 4) (i : Fin 4) :=
  |edge q p x i| + |fast p i * q p|

lemma ev_on {T : ℋ (X 4 → Prop)} (h : On P fun x => Ev (T x)) :
    Ev (∀ x ∈ P.dom, T x) := by
  rw [Ev.forall_iff]
  intro x
  rw [Ev.imp_iff]
  exact h x

lemma Shell.derivative (hb : Ev (Base P)) (hf : Host G P q k w f)
    (hs : Shell G P q k a c (fun y => g y - f y))
    (hk : k'+1 ≤ k) (i) :
    Shell G P q k' (fun p x => a p x * edge q p x i) (fun p x => c p x * wavePrice q p x i)
      (fun y => pd i g y - pd i f y) := by
  obtain ⟨u, H, e, l, r⟩ := hs.witness hb
  have hk1 : 1 ≤ k := (le_add_self).trans hk
  refine ⟨pd i u, phaseD P i H, ev_on ?_, fun x hx => (l x hx).pd _ hk, ?_⟩
  · intro x hx
    evt [hb, hx, e, (hf x hx).uc.diff hk1, (l x hx).uc.diff hk1,
      (r x hx (P.Ω * x 0)).uc.diff hk1] with hb hx e df du dH
    change DifferentiableAt ℝ H (phase P x) at dH
    have hn := hb.act.open_dom.eventually_mem hx
    have eq : g =ᶠ[𝓝 x] (fun y => f y + (u y + (H ∘ phase P) y)) :=
      hn.mono fun y hy => sub_eq_iff_eq_add'.mp (e y hy).1
    refine ⟨?_, period_phaseD (hn.mono fun y hy => (e y hy).2.1) _, fun hz θ => ?_⟩
    · have d := dH.comp _ (phase_diff P x)
      have dd : DifferentiableAt ℝ (fun y => u y + (H ∘ phase P) y) x := du.add d
      rw [pd_congr _ eq, pd_add _ df dd, pd_add _ du d,
        show H ∘ phase P = fun y => H (phase P y) from rfl, pd_phase dH]
      ring
    · simp only [phaseD, pd_congr _ (off_germ hb hx hz
        (fun y hy => (e y hy).2.2) θ), pd_const, mul_zero, add_zero]
  · intro x hx _ θ
    apply phaseD_sym (r x hx θ) hk <;> simp only [wave, Sum.elim_inl, Sum.elim_inr, wavePrice] <;>
      dominance only

/-! ## Inverse and square root -/

def Tiny (G : Gauge) (s : ℋ ℝ) := ¬G.Dom (1 : ℋ ℝ) s

lemma Tiny.small {s : ℋ ℝ} (h : Tiny G s) : G.Dom s 1 := by unfold Tiny at h; dominance

lemma pos_of_tiny {s t : ℋ ℝ} (h : G.Dom (1 : ℋ ℝ) s) (hs : Ev (0 < s))
    (ht : Tiny G (t - s)) : Ev (0 < t) := by
  have e : Ev (|t - s| < s) := by unfold Tiny at ht; dominance
  evt [e] with e; linarith only [(abs_lt.mp e).1]

/-- For taking nonlinear functions via rationalized differences. -/
inductive Unary
  | inv
  | sqrt

def Unary.eval : Unary → ℝ → ℝ
  | .inv => Inv.inv
  | .sqrt => Real.sqrt

namespace Unary

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x : ℋ E} {f u : ℋ (E → ℝ)} {cap : ℋ (ι → ℝ)} {s t : ℋ ℝ} {op : Unary}

def Safe (op : Unary) (G : Gauge) (t : ℋ ℝ) :=
  G.Dom (1 : ℋ ℝ) t ∧ (op = .sqrt → Ev (0 < t))

lemma add_safe (hf : op.Safe G (f x))
    (hu : G.Sym k u x cap s) (hst : Tiny G s) :
    op.Safe G (f x + u x) := by
  unfold Tiny at hst
  refine ⟨by dominance only [hf.1, hu.val, hst], fun ho => pos_of_tiny hf.1 (hf.2 ho) ?_⟩
  simp only [add_sub_cancel_left]
  unfold Tiny; dominance only [hu.val, hst]

lemma cast_sym (hf : G.Sym k f x cap 1) (hl : op.Safe G (f x)) :
    G.Sym k (fun y => op.eval (f y)) x cap 1 := by
  cases op
  · exact inv_sym hf hl.1
  · exact sqrt_sym hf hl.1 (hl.2 rfl)

lemma diff_sym (hf : G.Sym k f x cap 1) (hl : op.Safe G (f x))
    (hu : G.Sym k u x cap s) (hst : Tiny G s) :
    G.Sym k (fun y => op.eval (f y + u y) - op.eval (f y)) x cap s := by
  have ha := hf.add (hu.mono hst.small)
  have hz := add_safe hl hu hst
  cases op with
  | inv =>
    refine (mul_one_sym hu.neg (one_mul_sym (inv_sym ha hz.1) (inv_sym hf hl.1))).congr ?_
    have a : Ev (f x ≠ 0) := by dominance only [hl.1]
    have b : Ev (f x + u x ≠ 0) := by dominance only [hz.1]
    evt [hf.uc.continuous, ha.uc.continuous, a, b] with c d a b
    filter_upwards [c.eventually_ne a, d.eventually_ne b] with y ay by'
    simp only [eval]
    field_simp
    ring
  | sqrt =>
    have a := hl.2 rfl
    have b := hz.2 rfl
    have d := (sqrt_sym ha hz.1 b).add (sqrt_sym hf hl.1 a)
    refine (mul_one_sym hu (inv_sym d (by dominance only [hl.1, a]))).congr ?_
    evt [hf.uc.continuous, ha.uc.continuous, a, b] with c d a b
    filter_upwards [c.eventually (lt_mem_nhds a), d.eventually (lt_mem_nhds b)] with y ay by'
    change 0 < f y at ay
    change 0 < f y + u y at by'
    simp only [eval]
    field_simp
    linear_combination Real.sq_sqrt by'.le - Real.sq_sqrt ay.le

end Unary

lemma Shell.unary {op : Unary} (hb : Ev (Base P))
    (hf : Host G P q k 1 f) (hl : On P fun x => op.Safe G (f x))
    (hs : Shell G P q k a c (fun y => g y - f y))
    (ht : On P fun x => Tiny G (a P x) ∧ Tiny G (c P x)) :
    Shell G P q k a c (fun y => op.eval (g y) - op.eval (f y)) := by
  obtain ⟨u, H, e, l, r⟩ := hs
  refine ⟨(fun y => op.eval (f y + u y) - op.eval (f y)),
    (fun z => op.eval (f z.1 + u z.1 + H z) - op.eval (f z.1 + u z.1)), ?_, ?_, ?_⟩
  · evt [e] with e
    intro x hx
    obtain ⟨m, p, s⟩ := e x hx
    refine ⟨?_, fun θ => by rw [p], fun h θ => by rw [s h, add_zero, sub_self]⟩
    rw [sub_eq_iff_eq_add'.mp m, ← add_assoc]; unfold phase; ring
  · exact fun x hx =>
      Unary.diff_sym ((hf x hx).cost (slow_edge hb)) (hl x hx) (l x hx) (ht x hx).1
  · intro x hx z θ
    exact Unary.diff_sym (lift (((hf x hx).cost (slow_edge hb)).add
      ((l x hx).mono (ht x hx).1.small)) θ)
      (Unary.add_safe (hl x hx) (l x hx) (ht x hx).1) (r x hx z θ) (ht x hx).2

/-! ## Ribbon rates -/

/-- Tiers for `Band` estimates. In increasing order; the last five
are the flag system of `Tagged` (and there are three better levels,
including clear for zero shell). -/
inductive Tier
  | clear | nu | r | d | b | B | s | S
  deriving DecidableEq

def tier : Axial.Flag → Tier
  | .d => .d
  | .b => .b
  | .B => .B
  | .s => .s
  | .S => .S

def Tier.level : Tier → ℕ
  | .clear => 0
  | .nu => 1
  | .r => 2
  | .d => 3
  | .b => 4
  | .B => 5
  | .s => 6
  | .S => 7

instance : Preorder Tier := Preorder.lift Tier.level
instance (i j : Tier) : Decidable (i ≤ j) :=
  inferInstanceAs (Decidable (i.level ≤ j.level))

lemma tier_mono {i j} (h : i ≤ j) : tier i ≤ tier j := by
  have e (i) : (tier i).level = 3 + i.level := by cases i <;> rfl
  change (tier i).level ≤ (tier j).level
  rw [e, e]; exact Nat.add_le_add_left h 3

lemma tier_d (i) : Tier.d ≤ tier i := by cases i <;> decide

lemma clear_bot (i) : Tier.clear ≤ i := Nat.zero_le _

section

variable (i : Tier) (p : Pack) (x : X 4)

def edgeSize := match i with
  | .clear => 0
  | .nu | .r => p.ℓ * b p x
  | .d | .b => p.ℓ
  | .B | .s => p.ℓ / b p x
  | .S => p.ℓ / b p x ^ 2

def carrierSize := match i with
  | .clear => 0
  | .nu => p.ℓ^2 * Real.sqrt p.ℓ
  | .r | .d => p.ℓ * Real.sqrt p.ℓ
  | .b | .B => Real.sqrt p.ℓ
  | .s => (Real.sqrt p.ℓ)⁻¹
  | .S => p.ℓ⁻¹

end

/-- Soft factor allowed on shell (quadratic in the last two tiers,
so e.g. multiplying two B errors fits in s). -/
def fee (q : Dial) : Tier → Dial
  | .s | .S => fun p => q p ^ 2
  | _ => q

def edgeRate (q : Dial) (i : Tier) : Size :=
  fun p x => fee q i p * p.d x ^ 2 * edgeSize i p x

def carrierRate (q : Dial) (i : Tier) : Size :=
  fun p x => fee q i p * p.d x ^ 2 * carrierSize i p

/-- Assumptions on `P` and the dial `q`, the amount of room
for losses. In particular q itself is large but still extremely small
compared with `ℓ⁻¹`. -/
structure Air (G : Gauge) (P : ℋ Pack) (q : Dial) : Prop where
  base : Ev (Base P)
  r : ¬ G.Dom P.R 1
  margin : G.Dom (P.R ^ (10^12) * P.ℓ) 1
  freq : G.Dom (P.Ω * P.ℓ ^ 2) P.R
  gain : On P fun x => G.Dom (P.d x) 1
  lo : G.Dom P.R (q P)
  hi : G.Dom (q P) (P.R ^ (10^8))

variable {i j t : Tier}

namespace Air

variable (h : Air G P q)
include h

lemma ell : Ev (0 < P.ℓ) := h.base.mono fun hp => hp.pos.1
lemma b_low (x : ℋ (X 4)) : Ev (P.ℓ ≤ b P x) := h.base.mono fun hp => (b_bounds hp _).1
lemma b_hi (x : ℋ (X 4)) : Ev (b P x ≤ 1) := h.base.mono fun hp => (b_bounds hp _).2
lemma b_positive (x : ℋ (X 4)) : Ev (0 < b P x) := h.base.mono fun hp => b_pos hp _

lemma big : ¬G.Dom (q P) 1 := by dominance only [h.lo, h.r]

lemma small : G.Dom (q P ^ 1000 * P.ℓ) 1 := by dominance only [h.hi, h.margin, h.r]

lemma omega : G.Dom (P.Ω * P.ℓ ^ 2) (q P) := h.freq.trans h.lo

lemma core (hc : Ev (Core P x)) : G.Dom (b P x) (q P * P.ℓ) := by
  unfold Core at hc
  dominance only [hc, h.b_positive x, h.lo]

lemma fee_unit : G.Dom (q P) (fee q i P) := by
  unfold fee; split <;> dominance only [h.big]

lemma fee_max : G.Dom (fee q i P) ((q P)^2) := by
  unfold fee; split <;> dominance only [h.big]

end Air

def Tier.next : Tier → Tier
  | .clear => .nu
  | .nu => .r
  | .r => .d
  | .d => .b
  | .b => .B
  | .B => .s
  | .s | .S => .S

lemma Tier.chain (R : Tier → Tier → Prop)
    (r : ∀ a, R a a) (tr : ∀ {a u c}, R a u → R u c → R a c)
    (step : ∀ i, R i i.next) {i j} (h : i ≤ j) : R i j := by
  by_cases e : i = j
  · exact e ▸ r _
  have jump : i.next.level = i.level + 1 ∧ i.next ≤ j := by
    revert h e
    cases i <;> cases j <;> decide
  exact tr (step i) (Tier.chain R r tr step jump.2)
termination_by j.level - i.level
decreasing_by
  have : i.next.level ≤ j.level := jump.2
  omega

namespace Air

variable (h : Air G P q)
include h

lemma mono (x : ℋ (X 4)) (e : i ≤ j) :
    G.Dom (edgeRate q i P x) (edgeRate q j P x) ∧
    G.Dom (carrierRate q i P x) (carrierRate q j P x) := by
  refine Tier.chain (fun i j => G.Dom (edgeRate q i P x) (edgeRate q j P x) ∧
    G.Dom (carrierRate q i P x) (carrierRate q j P x))
    (fun _ => ⟨.refl, .refl⟩) (fun a b => ⟨a.1.trans b.1, a.2.trans b.2⟩) ?_ e
  intro i
  cases i <;> simp only [Tier.next, edgeRate, carrierRate, fee, edgeSize, carrierSize] <;>
    constructor <;> dominance only [h.big, h.ell, h.b_positive x, h.b_low x, h.b_hi x]

lemma tiny (hx : Ev (x ∈ P.dom)) (hi : i ≤ .b) :
    Tiny G (edgeRate q i P x) ∧ Tiny G (carrierRate q i P x) := by
  have b : Tiny G (edgeRate q .b P x) ∧ Tiny G (carrierRate q .b P x) := by
    simp only [edgeRate, carrierRate, fee, edgeSize, carrierSize, Tiny]
    constructor <;> dominance only [h.ell, h.gain x hx, h.big, h.small]
  exact ⟨fun g => b.1 (g.trans (h.mono x hi).1), fun g => b.2 (g.trans (h.mono x hi).2)⟩

end Air

/-- Rather like multiplication in a two-level filtered algebra:
bounds for the four terms in shell-times-shell (everything except
edge times edge goes to carrier; only estimate those on core). -/
def Cross (G : Gauge) (P : ℋ Pack) (q : Dial) (i j t : Tier) :=
  On P fun x =>
    G.Dom (edgeRate q i P x * edgeRate q j P x) (edgeRate q t P x) ∧
    (Ev (Core P x) →
      G.Dom (edgeRate q i P x * carrierRate q j P x) (carrierRate q t P x) ∧
      G.Dom (carrierRate q i P x * edgeRate q j P x) (carrierRate q t P x) ∧
      G.Dom (carrierRate q i P x * carrierRate q j P x) (carrierRate q t P x))

namespace Air
variable (h : Air G P q)
include h

lemma cross_d (i) (hj : j ≤ .d) : Cross G P q i j i := by
  intro x hx
  obtain ⟨b, c⟩ := h.tiny hx (hj.trans (by decide : Tier.d ≤ .b))
  refine ⟨by dominance only [b.small], fun hc => ⟨?_, by dominance only [b.small],
    by dominance only [c.small]⟩⟩
  apply (Dom.refl.mul (h.mono x hj).2).trans
  cases i <;> simp only [edgeRate, carrierRate, fee, edgeSize, carrierSize] <;>
    dominance only [h.ell, h.gain x hx, h.big, h.small, h.core hc, h.b_low x, h.b_positive x]

lemma cross_extra :
    Cross G P q .r .r .nu ∧ Cross G P q .r .s .b ∧ Cross G P q .B .B .s := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro x hx
    simp only [edgeRate, carrierRate, fee, edgeSize, carrierSize]
    constructor
    · dominance only [h.gain x hx, h.ell, h.big, h.small, h.b_low x, h.b_hi x, h.b_positive x]
    · intro hc
      refine ⟨?_, ?_, ?_⟩ <;>
        dominance only [h.gain x hx, h.ell, h.big, h.small, h.b_low x, h.b_positive x, h.core hc]

end Air

/-! ## Bands

`Band h k i w f`: pair of fields `f` has estimates at dial of `h`
through order `k` in tier `i`, relative to size `w`.
-/

structure Band {G : Gauge} {P : ℋ Pack} {q : Dial} (_h : Air G P q)
    (k : ℕ∞) (i : Tier) (w : Size) (f : Field) : Prop where
  host : Host G P q k w (f P P.host)
  shell : Shell G P q k (w * edgeRate q i) (w * carrierRate q i)
    (fun x => f P P.act x - f P P.host x)

/-- Field zero on host. -/
def Null (P : ℋ Pack) (f : Field) := Ev (∀ x ∈ P.dom, f P P.host x = 0)

lemma base_germ (hb : Ev (Base P))
    (he : Ev (∀ x ∈ P.dom, f x = g x)) (hx : Ev (x ∈ P.dom)) :
    Ev (f =ᶠ[𝓝 x] g) := by
  evt [hb, he, hx] with hb he hx
  exact (hb.act.open_dom.eventually_mem hx).mono fun y => he y

namespace Band

variable {h : Air G P q} {w' : Size} {f g : Field}

lemma clean (hf : Host G P q k w (f P P.host))
    (he : Ev (∀ x ∈ P.dom, f P P.act x = f P P.host x)) :
    Band h k i w f :=
  ⟨hf, Shell.zero.congr (he.mono fun e _ hx => sub_eq_zero.mpr (e _ hx))⟩

lemma reference (hf : Band h k i w f) :
    Band h k .clear w (reference f) :=
  clean hf.host (by evt []; exact fun _ _ => rfl)

lemma zero : Band h k i w 0 := clean (fun _ _ => .zero) (by evt []; exact fun _ _ => rfl)

lemma fixed (a : ℝ) : Band h k i 1 (fun _ _ _ => a) :=
  clean (fun _ _ => .fixed a) (by evt []; exact fun _ _ => rfl)

lemma congr (hf : Band h k i w f)
    (eh : Ev (∀ x ∈ P.dom, g P P.host x = f P P.host x))
    (ea : Ev (∀ x ∈ P.dom, g P P.act x = f P P.act x)) :
    Band h k i w g :=
  ⟨fun x hx => (hf.host x hx).congr (base_germ h.base eh hx),
    hf.shell.congr (by
      evt [eh, ea] with e d
      intro x hx; rw [e x hx, d x hx])⟩

lemma add (hf : Band h k i w f) (hg : Band h k i w g) :
    Band h k i w (fun p B x => f p B x + g p B x) :=
  ⟨fun x hx => (hf.host x hx).add (hg.host x hx),
    (hf.shell.add hg.shell).congr (by evt []; intro _ _; ring)⟩

lemma neg (hf : Band h k i w f) : Band h k i w (fun p B x => -f p B x) :=
  ⟨fun x hx => (hf.host x hx).neg,
    hf.shell.neg.congr (by evt []; intro _ _; ring)⟩

lemma sub (hf : Band h k i w f) (hg : Band h k i w g) :
    Band h k i w (fun p B x => f p B x - g p B x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type} [Fintype ι] {f : ι → Field}
    (hf : ∀ a, Band h k i w (f a)) :
    Band h k i w (fun p B x => ∑ a, f a p B x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => add) .zero fun a _ => hf a

lemma mono (hf : Band h k i w f) (e : i ≤ j) : Band h k j w f :=
  ⟨hf.host, hf.shell.mono (fun x _ => Dom.refl.mul (h.mono x e).1)
    (fun x _ => Dom.refl.mul (h.mono x e).2)⟩

lemma lower (hf : Band h k i w f) (e : k' ≤ k) :
    Band h k' i w f :=
  ⟨fun x hx => (hf.host x hx).lower e, hf.shell.widen .refl e⟩

/-- Shift costs to frequency and error allowance using a separate
pointwise host bound. -/
lemma trade {h' : Air G P q'}
    (hf : Band h k i w f)
    (hq : G.Dom (q P) (q' P))
    (hv : On P fun x => G.Dom (f P P.host x) (w' P x))
    (hs : On P fun x => G.Dom (w P x * q P) (w' P x * q' P)) :
    Band h' k i w' f := by
  have a : On P fun x => G.Dom (w P x * fee q i P) (w' P x * fee q' i P) := by
    intro x hx
    unfold fee; split <;> dominance only [hq, hs x hx]
  constructor
  · intro x hx
    refine ((hf.host x hx).drift.reprice ?_ ?_).sym (hv x hx)
    · exact fun _ => hq.mul .refl
    · intro j; unfold slow; dominance only [hs x hx]
  · apply (hf.shell.widen hq le_rfl).mono <;> intro x hx <;>
      simp only [Pi.mul_apply, edgeRate, carrierRate] <;> dominance only [a x hx]

lemma widen {h' : Air G P q'} (hf : Band h k i w f) (hq : G.Dom (q P) (q' P)) :
    Band h' k i w f :=
  hf.trade hq (fun x hx => (hf.host x hx).val) (fun _ _ => Dom.refl.mul hq)

lemma size (hf : Band h k i w f)
    (e : On P fun x => G.Dom (w P x) (w' P x)) :
    Band h k i w' f :=
  hf.trade .refl (fun x hx => (hf.host x hx).val.trans (e x hx))
    (fun x hx => (e x hx).mul .refl)

/-- In addition to `Cross`, the two pairings of shell with host.
When that host term vanishes we can assign a tier **better** than the
input shell tier. -/
lemma mul_cross (hf : Band h k i w f) (hg : Band h k j w' g)
    (cr : Cross G P q i j t)
    (hi : i ≤ t ∨ Null P g) (hj : j ≤ t ∨ Null P f) :
    Band h k t (w*w') (fun p B x => f p B x * g p B x) := by
  let target := Shell G P q k (w*w' * edgeRate q t) (w*w' * carrierRate q t)
  have z : target (fun x => (f P P.act x - f P P.host x) * (g P P.act x - g P P.host x)) := by
    refine hf.shell.mul hg.shell ?_
    intro x hx
    simp only [Pi.mul_apply]
    refine ⟨?_, fun hc => ⟨?_, ?_, ?_⟩⟩
    · dominance only [(cr x hx).1]
    · dominance only [((cr x hx).2 hc).1]
    · dominance only [((cr x hx).2 hc).2.1]
    · dominance only [((cr x hx).2 hc).2.2]
  have l : target (fun x => g P P.host x * (f P P.act x - f P P.host x)) := by
    rcases hi with e | e
    · simpa only [← mul_assoc, mul_comm w' w] using
        (hf.mono e).shell.smul h.base hg.host
    · exact Shell.zero.congr (by evt [e] with e; intro x hx; rw [e x hx, zero_mul])
  have r : target (fun x => f P P.host x * (g P P.act x - g P P.host x)) := by
    rcases hj with e | e
    · simpa only [← mul_assoc] using (hg.mono e).shell.smul h.base hf.host
    · exact Shell.zero.congr (by evt [e] with e; intro x hx; rw [e x hx, zero_mul])
  exact ⟨fun x hx => (hf.host x hx).mul (hg.host x hx),
    ((Shell.add l r).add z).congr (by evt []; intro _ _; ring)⟩

lemma mul (hf : Band h k i w f) (hg : Band h k j w' g)
    (hi : j ≤ i) (hd : j ≤ .d) :
    Band h k i (w*w') (fun p B x => f p B x * g p B x) :=
  hf.mul_cross hg (h.cross_d i hd) (.inl le_rfl) (.inl hi)

lemma mul_left (hf : Band h k j 1 f) (hg : Band h k i w g)
    (hi : j ≤ i := by decide) (hd : j ≤ .d := by decide) :
    Band h k i w (fun p B x => f p B x * g p B x) := by
  simpa only [mul_one, mul_comm (g _ _ _)] using hg.mul hf hi hd

lemma mul_right (hf : Band h k i w f) (hg : Band h k j 1 g)
    (hi : j ≤ i := by decide) (hd : j ≤ .d := by decide) :
    Band h k i w (fun p B x => f p B x * g p B x) := by
  simpa only [mul_one] using hf.mul hg hi hd

lemma nu_null (hf : Band h k .nu 1 f) (hn : Null P f)
    (hg : Band h k j w g) (hd : j ≤ .d := by decide) :
    Band h k .nu w (fun p B x => f p B x * g p B x) := by
  simpa only [one_mul] using hf.mul_cross hg (h.cross_d _ hd) (.inl le_rfl) (.inr hn)

/-- In particular the determinant of a pure Gram perturbation
has improved estimate nu (lower carrier). -/
lemma nu_square (hf : Band h k .r 1 f) (hn : Null P f)
    (hg : Band h k .r 1 g) (hm : Null P g) :
    Band h k .nu 1 (fun p B x => f p B x * g p B x) := by
  simpa only [one_mul] using hf.mul_cross hg h.cross_extra.1 (.inr hm) (.inr hn)

lemma r_null (hf : Band h k .r 1 f) (hn : Null P f)
    (hg : Band h k .s w g) :
    Band h k .b w (fun p B x => f p B x * g p B x) := by
  simpa only [one_mul] using hf.mul_cross hg h.cross_extra.2.1 (.inl (by decide)) (.inr hn)

lemma mul_B (hf : Band h k .B 1 f) (hg : Band h k .B 1 g) :
    Band h k .s 1 (fun p B x => f p B x * g p B x) := by
  simpa only [one_mul] using hf.mul_cross hg h.cross_extra.2.2 (.inl (by decide)) (.inl (by decide))

lemma unary {op : Unary} (hf : Band h k i 1 f) (hi : i ≤ .d)
    (hl : On P fun x => op.Safe G (f P P.host x)) :
    Band h k i 1 (fun p B x => op.eval (f p B x)) := by
  refine ⟨fun x hx => Unary.cast_sym (hf.host x hx) (hl x hx),
    Shell.unary h.base hf.host hl hf.shell (fun x hx => ?_)⟩
  simpa only [one_mul] using h.tiny hx (hi.trans (by decide))

lemma inv (hf : Band h k i 1 f)
    (hl : On P fun x => G.Dom (1 : ℋ ℝ) (f P P.host x))
    (hi : i ≤ .d := by decide) :
    Band h k i 1 (fun p B x => (f p B x)⁻¹) :=
  hf.unary (op := .inv) hi (fun x hx => ⟨hl x hx, nofun⟩)

lemma sqrt (hf : Band h k i 1 f)
    (hl : On P fun x => G.Dom (1 : ℋ ℝ) (f P P.host x))
    (hp : Ev (∀ x ∈ P.dom, 0 < f P P.host x)) (hi : i ≤ .d := by decide) :
    Band h k i 1 (fun p B x => Real.sqrt (f p B x)) :=
  hf.unary (op := .sqrt) hi (fun x hx => ⟨hl x hx, fun _ => by
    evt [hp, hx] with hp hx; exact hp _ hx⟩)

lemma err (hf : Band h k i w f) (hx : Ev (x ∈ P.dom)) {s : ℋ ℝ}
    (he : G.Dom (w P x * edgeRate q i P x) s)
    (hc : Ev (Core P x) → G.Dom (w P x * carrierRate q i P x) s) :
    G.Dom (f P P.act x - f P P.host x) s := by
  obtain ⟨u, H, e, l, r⟩ := hf.shell
  have a : Ev (f P P.act x - f P P.host x = u x + H (phase P x)) := by
    evt [hx, e] with hx e; exact (e _ hx).1
  have b : G.Dom (u x) s := (l x hx).val.trans he
  have c : G.Dom (H (phase P x)) s := by
    by_cases z : Ev (Core P x)
    · exact (r x hx z (P.Ω * x 0)).val.trans (hc z)
    · have d : Ev (H (phase P x) = 0) := by
        evt [hx, e, Ev.not_iff.mpr z] with hx e z
        exact (e _ hx).2.2 z _
      dominance only [d]
  dominance only [a, b, c]

lemma tiny (hf : Band h k i 1 f) (hx : Ev (x ∈ P.dom)) (hi : i ≤ .b := by decide) :
    Tiny G (f P P.act x - f P P.host x) := by
  have z := hf.err hx (s := max |edgeRate q i P x| |carrierRate q i P x|)
    (by simp only [Pi.one_apply]; dominance only)
    (fun _ => by simp only [Pi.one_apply]; dominance only)
  obtain ⟨a, b⟩ := h.tiny hx hi
  unfold Tiny at *
  dominance only [a, b, z]

lemma act (hf : Band h k i w f) (hx : Ev (x ∈ P.dom)) (hi : i ≤ .b := by decide) :
    G.Dom (f P P.act x) (w P x) := by
  obtain ⟨a, b⟩ := h.tiny hx hi
  have d := hf.err hx (s := w P x)
    (by dominance only [a.small]) (fun _ => by dominance only [b.small])
  dominance only [d, (hf.host x hx).val]

lemma act_lower (hf : Band h k i 1 f) (hx : Ev (x ∈ P.dom))
    (hl : G.Dom (1 : ℋ ℝ) (f P P.host x)) (hi : i ≤ .b := by decide) :
    G.Dom (1 : ℋ ℝ) (f P P.act x) := by
  have a := hf.tiny hx hi
  unfold Tiny at a
  dominance only [a, hl]

lemma act_pos (hf : Band h k i 1 f) (hx : Ev (x ∈ P.dom))
    (hl : G.Dom (1 : ℋ ℝ) (f P P.host x)) (hp : Ev (0 < f P P.host x))
    (hi : i ≤ .b := by decide) :
    Ev (0 < f P P.act x) :=
  pos_of_tiny hl hp (hf.tiny hx hi)

end Band

/-! ## Directions with controlled coefficients -/

/-- Extra size factor after differentiating. -/
def spent (q : Dial) (w : Size) : Size :=
  fun p x => w p x * q p ^ 2

def lengthSize (d : Fin 4) : Size := fun p x => unit p d x

/-- Field bounds needed to control directional derivatives (in
addition to `Air`). -/
structure AxialBounds {G : Gauge} {P : ℋ Pack} {q : Dial} (h : Air G P q) (k : ℕ∞) : Prop where
  unit (d) : Host G P q k (lengthSize d) (unit P d)
  row (a d : Fin 4) : Band h k .d 1 (row a d)
  beta (a : Fin 2) : Band h k .nu 1 (β a)

/-- Allowed transitions on a screen partial. -/
inductive Across : Tier → Tier → Prop
  | nu : Across .nu .d
  | r : Across .r .b
  | d : Across .d .B
  | b : Across .b .s
  | B : Across .B .S

/-- Allowed transitions on an arbitrary partial. -/
inductive Along : Tier → Tier → Prop
  | clear : Along .clear .d
  | nu : Along .nu .b
  | d : Along .d .s

lemma Across.high (a : Across i j) : Tier.d ≤ j := by cases a <;> decide
lemma Along.high (a : Along i j) : Tier.d ≤ j := by cases a <;> decide

namespace Air

variable (h : Air G P q)
include h

lemma across (a : Across i j) (x : ℋ (X 4)) :
    G.Dom (edgeRate q i P x * (b P x)⁻¹) (edgeRate q j P x) ∧
    G.Dom (carrierRate q i P x * (b P x)⁻¹) (carrierRate q j P x) := by
  cases a <;> simp only [edgeRate, carrierRate, fee, edgeSize, carrierSize] <;>
    constructor <;> dominance only [h.ell, h.b_low x, h.b_positive x, h.b_hi x, h.big]

lemma along (a : Along i j) (x : ℋ (X 4)) :
    G.Dom (edgeRate q i P x * (b P x)⁻¹) (edgeRate q j P x) ∧
    G.Dom (carrierRate q i P x * (P.ℓ^2)⁻¹) (carrierRate q j P x) := by
  cases a <;> simp only [edgeRate, carrierRate, fee, edgeSize, carrierSize] <;>
    constructor <;> dominance only [h.ell, h.b_low x, h.b_positive x, h.b_hi x, h.big]

lemma tax_bound (d) (x : ℋ (X 4)) :
    G.Dom (tax P x d) (b P x)⁻¹ := by
  by_cases z : d.val < 2 <;> simp only [tax, z, ite_true, ite_false]
  · dominance only [h.b_positive x, h.b_hi x]
  · exact .refl

end Air

lemma wave_tangent {d} (hd : d ≠ 0) :
    G.Dom (unit P d x * wavePrice q P x d) (q P * tax P x d) := by
  simp only [wavePrice, fast, hd, ite_false, edge, slow, uc]
  dominance only

lemma Air.wave_all (h : Air G P q) (d) :
    G.Dom (unit P d x * wavePrice q P x d) (q P ^ 2 * (P.ℓ ^ 2)⁻¹) := by
  by_cases z : d = 0
  · simp only [wavePrice, fast, z, ite_true, edge, slow, uc, tax, unit0]
    norm_num
    dominance only [h.big, h.small, h.omega, h.ell]
  · exact (wave_tangent z).trans (by
      dominance only [h.tax_bound d x, h.b_low x, h.ell, h.b_positive x, h.big, h.small])

namespace Band

variable {h : Air G P q} {f : Field}

/-- General rule at an arbitrary partial; check the host, edge
and carrier prices. -/
lemma grad (hf : Band h k i w f) (bnd : AxialBounds h k) (hk : k'+1 ≤ k) (d)
    {v : Size} (cost : ∀ x : ℋ (X 4),
      G.Dom (w P x * q P) (v P x) ∧
      G.Dom (w P x * edgeRate q i P x * (q P * tax P x d)) (v P x * edgeRate q j P x) ∧
      G.Dom (w P x * carrierRate q i P x * (unit P d x * wavePrice q P x d))
        (v P x * carrierRate q j P x)) :
    Band h k' j v (partialUnit d f) := by
  have u : Host G P q k' (lengthSize d) (unit P d) :=
    fun x hx => (bnd.unit d x hx).lower ((le_self_add).trans hk)
  constructor
  · intro x hx
    refine ((u x hx).mul ((hf.host x hx).pd d hk)).mono ?_
    unfold lengthSize slow uc; dominance only [(cost x).1]
  · have s := (Shell.derivative h.base hf.host hf.shell hk d).smul h.base u
    apply (s.congr _).mono
    · intro x _
      simp only [Pi.mul_apply, lengthSize, edge, slow, uc]
      dominance only [(cost x).2.1]
    · intro x _
      simp only [Pi.mul_apply, lengthSize]
      dominance only [(cost x).2.2]
    · evt []
      intro _ _
      exact (mul_sub ..).symm

lemma screen_grad (hf : Band h k i w f) (bnd : AxialBounds h k) (hk : k'+1 ≤ k)
    (ac : Across i j) (d) :
    Band h k' j (spent q w) (partialUnit (screen d) f) := by
  apply hf.grad bnd hk
  intro x
  have a := (wave_tangent (G := G) (q := q) (P := P) (x := x) (screen.ne_zero d))
  simp only [tax_screen, spent] at a ⊢
  obtain ⟨e, c⟩ := h.across ac x
  exact ⟨by dominance only [h.big], by dominance only [e, h.big], by dominance only [a, c, h.big]⟩

lemma E (hf : Band h k i w f) (bnd : AxialBounds h k) (hk : k'+1 ≤ k)
    (ac : Across i j) (a) :
    Band h k' j (spent q w) (der (screen a) f) := by
  rw [der_E]
  refine .sum fun d => ?_
  have r := bnd.row (screen a) (screen d)
  simp only [row, fourE] at r
  exact (r.lower (le_trans le_self_add hk)).mul_left (hf.screen_grad bnd hk ac d) ac.high

lemma any (hf : Band h k i w f) (bnd : AxialBounds h k) (hk : k'+1 ≤ k)
    (ac : Along i j) (a) :
    Band h k' j (spent q w) (der a f) := by
  rw [der_eq]
  refine .sum fun d => ((bnd.row a d).lower (le_trans le_self_add hk)).mul_left
    (hf.grad bnd hk d (fun x => ?_)) ac.high
  obtain ⟨e, c⟩ := h.along ac x
  unfold spent
  exact ⟨by dominance only [h.big], by dominance only [h.tax_bound d x, e, h.big],
    by dominance only [h.wave_all (x := x) d, c]⟩

/-- The smallness of `β` absorbs a screen derivative. -/
lemma beta_paid (bnd : AxialBounds h k) (d) : Band h k .d b (β d) where
  host x hx := Sym.zero.congr (base_germ h.base
    (h.base.mono fun hp _ hy => β_host hp hy d) hx)
  shell := (bnd.beta d).shell.mono
    (fun x _ => by simp only [Pi.mul_apply, Pi.one_apply, edgeRate, edgeSize, fee]; dominance only)
    (fun x _ => by
      simp only [Pi.mul_apply, Pi.one_apply, carrierRate, carrierSize, fee]
      dominance only [h.ell, h.b_low x])

lemma D (hf : Band h k i w f) (bnd : AxialBounds h k) (hk : k'+1 ≤ k)
    (hi : Tier.d ≤ i := by decide) :
    Band h k' i (spent q w) (der 0 f) := by
  rw [der_D]
  apply add
  · apply hf.grad bnd hk
    intro x
    have a := (wave_tangent (G := G) (q := q) (P := P) (x := x) one_ne_zero)
    have e : Ev (tax P x 1 = 1) := by evt []; simp [tax]
    unfold spent
    refine ⟨by dominance only [h.big], by dominance only [h.big, e], ?_⟩
    dominance! only [a, e, h.big]
  refine .sum fun d => ?_
  have g : Band h k' i (spent q w / b) (partialUnit (screen d) f) := by
    apply hf.grad bnd hk
    intro x
    have a := (wave_tangent (G := G) (q := q) (P := P) (x := x) (screen.ne_zero d))
    simp only [tax_screen, Pi.div_apply, spent] at a ⊢
    exact ⟨by dominance only [h.big, h.b_positive x, h.b_hi x],
      by dominance only [h.big], by dominance only [h.big, a]⟩
  have z := g.mul ((beta_paid bnd d).lower (le_trans le_self_add hk)) hi le_rfl
  simp only [mul_comm (partialUnit _ _ _ _ _)] at z
  exact z.size fun x _ => by simp only [Pi.div_apply, Pi.mul_apply]; dominance only

lemma spend (hf : Band h k i w f) : Band h k i (spent q w) f :=
  hf.size fun _ _ => by unfold spent; dominance only [h.big]

lemma restore {h' : Air G P q'} (hf : Band h k i (spent q w) f)
    (hq : G.Dom (q P ^ 3) (q' P))
    (hv : On P fun x => G.Dom (f P P.host x) (w P x)) :
    Band h' k i w f :=
  hf.trade (by dominance only [h.big, hq]) hv
    (fun _ _ => by unfold spent; dominance only [hq])

lemma prod {ι : Type} [Fintype ι] {f : ι → Field} (hi : i ≤ .d)
    (hf : ∀ a, Band h k i 1 (f a)) :
    Band h k i 1 (fun p B x => ∏ a, f a p B x) := by
  simp only [← Finset.prod_apply]
  exact Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul_left hb le_rfl hi)
    (.fixed _) fun a _ => hf a

lemma det {n} {A : Pack → Box → X 4 → Mat n} (hi : i ≤ .d)
    (ha : ∀ j k', Band h k i 1 (fun p B x => A p B x j k')) :
    Band h k i 1 (fun p B x => (A p B x).det) := by
  simp only [Mat.det, Matrix.det_apply']
  exact .sum fun _ => (fixed _).mul_left (.prod hi fun _ => ha _ _) le_rfl hi

lemma inverse {n} {A : Pack → Box → X 4 → Mat n} (hi : i ≤ .d)
    (ha : ∀ j k', Band h k i 1 (fun p B x => A p B x j k'))
    (hl : On P fun x => G.Dom (1 : ℋ ℝ) (A P P.host x).det) (j l) :
    Band h k i 1 (fun p B x => (A p B x).inv j l) := by
  let F (p) (B) (x) : Mat n := (A p B x).toMatrix.updateRow l (Pi.single j 1)
  have z : ∀ a b, Band h k i 1 (fun p B x => F p B x a b) := by
    intro a b
    by_cases e : a = l
    · simp only [F, e, Matrix.updateRow_self]; exact .fixed _
    · simp only [F, Matrix.updateRow_ne e]; exact ha _ _
  simp only [Mat.inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, Matrix.adjugate_apply]
  exact ((det hi ha).inv hl hi).mul_left (det hi z) le_rfl hi

end Band

end

open Axial Rough ER Filter Topology
open Gauge

/-! ## From the inputs to estimates with bands -/

/-- Loss after m differentiations; only need through 11. -/
def dial (m : ℕ) : Dial := fun p => p.R ^ (2 * 3 ^ min 11 m)

lemma dial_zero (p) : dial 0 p = p.R ^ 2 := by simp [dial]

/-- Setup to estimate frames and prove the five bounds.
After readiness (`ready_act`), we estimate the commutators and do
the induction for all `Tagged` coefficients. -/
structure Study (K : Scale) (P : ℋ Pack) (k : ℕ∞) : Prop where
  input : Input K P k
  budget : 25 ≤ k

variable {K : Scale} {P : ℋ Pack} {k : ℕ∞} {x : ℋ (X 4)}

namespace Study
variable (h : Study K P k)
include h

lemma pt (hx : Ev (x ∈ P.dom)) : Point K.g P x := ⟨h.input.base, hx, h.input.mild x hx⟩

lemma R_ge : Ev (1 ≤ P.R) := h.input.base.mono fun hp => hp.pos.2.2.1

lemma dom_power {a b : ℕ} (e : a ≤ b) : K.g.Dom (P.R^a) (P.R^b) := by
  apply Dom.of_le
  evt [h.R_ge] with r
  simp only [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_right₀ (r.trans (le_abs_self _)) e

lemma dial_mono {a b : ℕ} (e : a ≤ b) : K.g.Dom (dial a P) (dial b P) := by
  apply h.dom_power
  gcongr

lemma air (n : ℕ) : Air K.g P (dial n) where
  base := h.input.base
  r := h.input.r
  margin := h.input.margin
  freq := h.input.phase
  gain x hx := (h.input.gain x hx).1
  lo := by
    apply Dom.trans _ (h.dial_mono (Nat.zero_le n))
    simp only [dial_zero]; dominance only [h.input.r]
  hi := by
    apply h.dom_power
    calc
      _ ≤ 2 * 3 ^ 11 := by gcongr; omega
      _ ≤ _ := by norm_num

omit h in
lemma cube {m : ℕ} (hm : m ≤ 10) :
    K.g.Dom ((dial m P)^3) (dial (m+1) P) := by
  unfold dial
  simp only [min_eq_right (show m ≤ 11 by omega),
    min_eq_right (show m+1 ≤ 11 by omega), pow_succ (n := m), ← pow_mul, mul_assoc]
  exact .refl

/-! Inputs give the initial bands. -/

local notation "got " i:arg f:arg => (Band (air h 0) k i 1 f)

variable {i : Tier} {w : Size} {f : Field}

lemma initial_slow (f : Field) (w : Size)
    (h₁ : On P fun x => K.g.Sym k (f P P.host) x (highCap P x) (P.R * w P x))
    (h₂ : On P fun x => K.g.Dom (f P P.host x) (w P x)) :
    Host K.g P (dial 0) k w (f P P.host) := by
  intro x hx
  refine ((h₁ x hx).drift.reprice ?_ ?_).sym (h₂ x hx)
  · exact fun _ => (h.air 0).lo.mul .refl
  · intro j; simp only [highCap, slow, dial_zero]; dominance only

lemma initial_shell
    (hs : Split K P k (f P P.act - f P P.host)
      (fun x => P.R * P.d x ^ 2 * edgeSize i P x)
      (fun x => P.R * P.d x ^ 2 * carrierSize i P)) :
    Shell K.g P (dial 0) k (1 * edgeRate (dial 0) i) (1 * carrierRate (dial 0) i)
      (fun x => f P P.act x - f P P.host x) := by
  have h' := Shell.of_split
    (a := fun p x => p.R * p.d x ^ 2 * edgeSize i p x)
    (c := fun p x => p.R * p.d x ^ 2 * carrierSize i p) hs
  apply (h'.widen (h.air 0).lo le_rfl).mono <;> intro x _ <;>
    simp only [one_mul, edgeRate, carrierRate] <;>
    exact (((h.air 0).lo.trans (h.air 0).fee_unit).mul .refl).mul .refl

lemma record
    (hf : Record K P k (f P) (edgeSize i P) (carrierSize i P))
    (hv : On P fun x => K.g.Dom (f P P.host x) 1) :
    got i f :=
  ⟨h.initial_slow f 1 (fun x hx => by simp only [Pi.one_apply, mul_one]; exact hf.host x hx) hv,
    h.initial_shell hf.pert⟩

lemma g (i) : got .d (cf (CF.g i)) :=
  h.record (h.input.g i) fun _ hx => ((h.pt hx).mild.g i).val

lemma aux (i) : got .d (cf (CF.aux i)) :=
  h.record (h.input.aux i) fun _ hx => ((h.pt hx).mild.aux i).val

lemma dg (μ i) : got .s (fun _ => Frame.dg μ i) :=
  h.record (h.input.dg μ i) fun _ hx => ((h.pt hx).mild.dg μ i).val

lemma daux (μ i) : got .d (fun _ => Frame.daux μ i) :=
  h.record (h.input.daux μ i) fun _ hx => ((h.pt hx).mild.daux μ i).val

lemma jac (i j) : got .d (fun p B => J p B i j) :=
  h.record (h.input.jac i j) fun _ hx => ((h.pt hx).mild.jac i j).val

lemma m00 : got .d (fun p B => m p B 0 0) :=
  h.record h.input.m00 fun _ hx => ((h.pt hx).mild.metric 0 0).val

lemma m01 : got .r (fun p B => m p B 0 1) :=
  h.record h.input.m01 fun _ hx => ((h.pt hx).mild.metric 0 1).val

lemma m0 (a) : got .r (fun p B => m p B 0 (screen a)) :=
  h.record (h.input.m0 a) fun _ hx => ((h.pt hx).mild.metric 0 (screen a)).val

lemma cut (a b) : got .r (fun p B x => cut p B x a b) :=
  h.record (h.input.screen a b) fun _ hx =>
    ((h.pt hx).mild.metric (screen a) (screen b)).val

lemma m1_null (a) : Null P (fun p B => m p B 1 (screen a)) :=
  h.input.base.mono fun hp _ hx => m1_host hp hx a

lemma m1 (a) : got .nu (fun p B => m p B 1 (screen a)) where
  host _ hx := Sym.zero.congr (base_germ h.input.base (h.m1_null a) hx)
  shell := h.initial_shell (i := .nu) (f := fun p B => m p B 1 (screen a)) (h.input.m1 a)

lemma unit_band (d) : Band (h.air 0) k .clear (lengthSize d) (length d) :=
  .clean (h.initial_slow _ _ (h.input.unit d) (fun _ _ => .refl)) (by evt []; exact fun _ _ => rfl)

def depthSize : Size := fun p => p.host.depth

lemma depth : Band (h.air 0) k .clear depthSize (cf Box.depth) :=
  .clean (h.initial_slow _ _ h.input.depth (fun _ _ => .refl))
    (h.input.base.mono fun hp => hp.depth)

lemma depth_plain : got .d (cf Box.depth) :=
  (h.depth.size (w' := 1) fun _ hx => (h.pt hx).mild.depth_bound).mono (clear_bot _)

lemma unit_inv (d) : Band (h.air 0) k .clear (lengthSize d)⁻¹ (length d)⁻¹ :=
  .clean (fun x hx => inv_rel ((h.unit_band d).host x hx) ((h.pt hx).unit_pos d))
    (by evt []; exact fun _ _ => rfl)

lemma depth_inv : Band (h.air 0) k .clear depthSize⁻¹ (cf Box.depth)⁻¹ :=
  .clean (fun x hx => inv_rel (h.depth.host x hx) (h.pt hx).depth_pos)
    (h.input.base.mono fun hp x hx => congrArg Inv.inv (hp.depth x hx))

/-! Nondegeneracy and leading bands. -/

lemma u (i j) : got .d (cf (CF.u i j)) :=
  Band.inverse (A := fun _ B x => tensor B.g (B.y x)) le_rfl
    (fun _ _ => h.g _) (fun _ hx => (h.pt hx).mild.gdet) i j

lemma inv00 : got .d (cf (CF.u 0 0)⁻¹) :=
  (h.u _ _).inv fun _ hx => (h.pt hx).mild.inv00

lemma cut_inv (a b) : got .r (fun p B x => (Frame.cut p B x).inv a b) :=
  Band.inverse (by decide) h.cut (fun _ hx => (h.pt hx).mild.cutdet) a b

lemma beta (a) : got .nu (β a) := by
  have z := (Band.sum fun j => (h.m1 j).nu_null (h.m1_null j) (h.cut_inv a j)).neg
  simp only [mul_comm (m _ _ _ _ _)] at z
  exact z

lemma beta_null (a) : Null P (β a) := h.input.base.mono fun hp _ hx => β_host hp hx a

lemma shift_band (a) : got .r (shift a) :=
  .neg (.sum fun j => (h.cut_inv a j).mul_left (h.m0 j))

lemma lapse_band : got .r lapse :=
  .neg (h.m01.add (.sum fun j => (h.beta j).mul_left (h.m0 j)))

lemma lapse_inv : got .r lapse⁻¹ :=
  h.lapse_band.inv fun _ hx => (h.pt hx).calm.lap

lemma correction_band : got .r correction :=
  .sum fun j => (h.shift_band j).mul_left (h.m0 j)

lemma v_band : got .d v :=
  (h.lapse_inv.mul_right (.fixed (i := .r) _)).mul_left
    (h.m00.add (h.correction_band.mono (by decide)))

lemma rowL_screen (a) : got .r (row 1 (screen a)) := by
  rw [row, four1, fourE]
  exact h.lapse_inv.mul_left ((h.shift_band a).add
    (((h.beta a).nu_null (h.beta_null a) h.v_band).mono (by decide)))

lemma rowD (i) : got .nu (row 0 i) := by
  rw [row, four0]
  cases i using cases4
  · exact .zero
  · exact .fixed _
  · rw [fourE]; exact h.beta _

lemma vecD (i) : got .d (cf (CF.fr 0 i)) := by
  rw [cf_fr]
  exact .sum fun j => (h.rowD j).mul_left (h.jac _ _)

/-! The screen frame. -/

lemma base_frame (a b) : got .clear (fun p _ x => F₀ p x a b) := by
  refine Band.clean (fun x hx => ?_) (by evt []; exact fun _ _ => rfl)
  have c : K.g.Sym k (Frame.cut P P.host) x (slow (dial 0) P x) 1 :=
    .pi fun a => .pi fun b => (h.cut a b).host x hx
  exact ((root_sym c (h.pt hx).root_cost).apply a).apply b

lemma gram_band (a b) : got .r (fun p B x => gram p B x a b) :=
  .sum fun y => (Band.sum fun z => (h.base_frame a z).mul_left (h.cut z y)).mul_right
    (h.base_frame b y)

lemma gram_trace : got .nu (fun p B x => diag (gram p B x)) where
  host := (Band.add (h.gram_band 0 0) (h.gram_band 1 1)).host
  shell := (h.initial_shell (f := fun p => tr p) (i := .nu) h.input.trace).congr
    (h.input.base.mono fun hp _ hx => congrArg₂ (· - ·) (diag_gram hp hx _) (diag_gram hp hx _))

lemma gram_det : got .nu (fun p B x => (gram p B x).det) := by
  let f (a b) : Field := fun p B x => gram p B x a b - Mat.one 2 a b
  have bf (a b) : got .r (f a b) := (h.gram_band a b).sub (.fixed _)
  have n (a b) : Null P (f a b) := h.input.base.mono fun hp _ hx => by
    simp [f, gram_host hp hx]
  have e : (fun p B x => (gram p B x).det) = fun p B x =>
      diag (gram p B x) - 1 + f 0 0 p B x * f 1 1 p B x - f 0 1 p B x * f 1 0 p B x := by
    funext p B x
    simp only [diag, det2, f, Mat.one, zero_ne_one, one_ne_zero, ite_true, ite_false]
    ring
  rw [e]
  exact ((h.gram_trace.sub (.fixed _)).add
    ((bf _ _).nu_square (n _ _) (bf _ _) (n _ _))).sub
    ((bf _ _).nu_square (n _ _) (bf _ _) (n _ _))

lemma ready_host_ev : Ev (Ready P P.host) := h.input.base.mono fun hp => ready_host hp

lemma gram_delta : got .nu (fun p B x => delta (gram p B x)) :=
  h.gram_det.sqrt (fun _ hx => (h.pt hx).calm.gram_cost.det)
    (h.ready_host_ev.mono fun hr _ hx => (hr.spd _ hx).det)

lemma gram_delta_inv : got .nu (fun p B x => (delta (gram p B x))⁻¹) :=
  h.gram_delta.inv fun x hx => by
    have z : Ev (0 < (gram P P.host x).det) := (h.pt hx).calm.gram_cost.spd.mono fun a => a.det
    unfold delta
    dominance only [z, (h.pt hx).calm.gram_cost.det]

lemma gram_tau : got .nu (fun p B x => tau (gram p B x)) :=
  h.gram_trace.add ((Band.fixed (i := .nu) _).mul_left h.gram_delta)

lemma gram_sqrt : got .nu (fun p B x => Real.sqrt (tau (gram p B x))) :=
  h.gram_tau.sqrt (fun _ hx => (h.pt hx).calm.gram_cost.tau)
    (h.ready_host_ev.mono fun hr _ hx => (hr.spd _ hx).positive)

lemma gram_sqrt_inv : got .nu (fun p B x => (Real.sqrt (tau (gram p B x)))⁻¹) :=
  h.gram_sqrt.inv fun x hx => by
    have z : Ev (0 < tau (gram P P.host x)) := (h.pt hx).calm.gram_cost.spd.mono fun a => a.positive
    dominance only [z, (h.pt hx).calm.gram_cost.tau]

lemma S_band (a b) : got .r (S a b) :=
  (h.gram_delta_inv.mul_left h.gram_sqrt_inv).mul_left
    ((((h.gram_trace.add h.gram_delta).mul_right (.fixed (i := .nu) _)).mono (by decide)).sub
      (h.gram_band a b))

lemma face_band (a b) : got .r (face a b) :=
  .sum fun j => (h.S_band a j).mul_right (h.base_frame j b)

lemma back_band (a b) : got .r (back a b) :=
  .sum fun j => (h.cut a j).mul_left (h.face_band b j)

lemma rowE (a i) : got .r (row (screen a) i) := by
  rw [row, fourE]
  cases i using cases4
  · exact .zero
  · exact .zero
  · rw [fourE]; exact h.face_band _ _

lemma rows (a i) : got .d (row a i) := by
  cases a using cases4
  · exact (h.rowD i).mono (by decide)
  · cases i using cases4
    · exact h.lapse_inv.mono (by decide)
    · exact h.lapse_inv.mul_left h.v_band
    · exact (h.rowL_screen _).mono (by decide)
  · exact (h.rowE _ i).mono (by decide)

lemma col_t (a) : got .r (col 1 (screen a)) := by
  rw [col, four1, fourE]
  exact .neg (.sum fun j => (h.beta j).mul_left (h.back_band j a))

lemma col_t_null (a) : Null P (col 1 (screen a)) :=
  h.input.base.mono fun hp _ hx => by simp [col, four1, fourE, β_host hp hx]

lemma cols (a i) : got .d (col a i) := by
  cases a using cases4 <;> cases i using cases4
  · exact h.v_band.neg
  · exact h.lapse_band.mono (by decide)
  · rw [col, four0, fourE]
    exact (Band.neg (.sum fun j => (h.shift_band j).mul_left (h.back_band j _))).mono (by decide)
  · exact .fixed _
  · exact .zero
  · exact (h.col_t _).mono (by decide)
  · rw [col, fourE, four0]; exact .zero
  · rw [col, fourE, four1]; exact .zero
  · rw [col, fourE, fourE]; exact (h.back_band _ _).mono (by decide)

lemma fr (a i) : got .d (cf (CF.fr a i)) := by
  rw [cf_fr]; exact .sum fun j => (h.rows _ j).mul_left (h.jac _ _)

/-! Readiness; trace gain for the orthonormalization. -/

lemma cut_det : got .r (fun p B x => (Frame.cut p B x).det) :=
  Band.det (by decide) h.cut

lemma actual_ok (hx : Ev (x ∈ P.dom)) :
    Ev ((Frame.cut P P.act x).det ≠ 0 ∧ SPD (gram P P.act x) ∧
      0 < lapse P P.act x ∧ 0 < cf (CF.fr 0 0) P P.act x) := by
  have cf_host : Ev (cf (CF.fr 0 0) P P.host x = P.host.J x 0 1) := by
    evt [h.input.base, hx] with hp hx
    rw [cf_fr_D hp hx, J, unit1, mul_one]
  have d : Ev (0 < lapse P P.host x ∧ 0 < cf (CF.fr 0 0) P P.host x) := by
    evt [h.ready_host_ev, hx] with hr hx
    exact ⟨hr.lap _ hx, hr.future _ hx⟩
  have pt := h.pt hx
  have c := pt.calm.gram_cost
  have n : Ev ((Frame.cut P P.act x).det ≠ 0) := by
    dominance only [h.cut_det.act_lower hx pt.mild.cutdet]
  evt [n, h.gram_det.act_pos hx c.det (c.spd.mono fun z => z.det),
    h.gram_tau.act_pos hx c.tau (c.spd.mono fun z => z.positive),
    h.lapse_band.act_pos hx pt.calm.lap (d.mono fun z => z.1),
    (h.vecD 0).act_pos hx (by dominance only [cf_host, pt.mild.future]) (d.mono fun z => z.2)]
    with n a b u v
  exact ⟨n, ⟨gram_symm _ _ _, a, b⟩, u, v⟩

lemma ready_act : Ev (Ready P P.act) := by
  have z : Ev (∀ x ∈ P.dom, (Frame.cut P P.act x).det ≠ 0 ∧ SPD (gram P P.act x) ∧
      0 < lapse P P.act x ∧ 0 < cf (CF.fr 0 0) P P.act x) := ev_on (fun _ hx => h.actual_ok hx)
  evt [h.input.base, z] with hp z
  exact ⟨hp, hp.act, rfl, fun x hx => (z x hx).1, fun x hx => (z x hx).2.1,
    fun x hx => (z x hx).2.2.1, fun x hx => (z x hx).2.2.2, hp.opt⟩

lemma valid :
    Ev ((install P P.host).Valid ∧ (install P P.act).Valid ∧
      ∀ x ∈ P.dom, (install P P.host).D x = axis (X 4) 1) := by
  evt [h.ready_act, h.ready_host_ev] with ha hr
  exact ⟨hr.valid, ha.valid, fun _ hx => straight hr.base hx⟩

lemma congr {q : Dial} {ha : Air K.g P q} {l : ℕ∞} {g : Field}
    (hf : Band ha l i w f)
    (e : ∀ {p B x}, Ready p B → x ∈ p.dom → g p B x = f p B x) :
    Band ha l i w g :=
  hf.congr (h.ready_host_ev.mono fun hr _ hx => e hr hx)
    (h.ready_act.mono fun hr _ hx => e hr hx)

/-- Improved perturbation (`nu`) of the trace of `rect`. -/
lemma rect_trace : got .nu (S 0 0 + S 1 1) :=
  h.congr (h.gram_sqrt.mul_left h.gram_delta_inv)
    fun hr hx => diag_root (hr.spd _ hx)

/-! ## One directional derivative; keep the extra fee until Marks -/

local notation "paid " i:arg f:arg => (Band (air h 0) (k-1) i (spent (dial 0) 1) f)

lemma avenues : AxialBounds (air h 0) k :=
  ⟨fun d => (h.unit_band d).host, h.rows, h.beta⟩

lemma next : k-1+1 ≤ k :=
  le_of_eq (tsub_add_cancel_of_le (le_trans (by decide) h.budget))

lemma lower1 {w} (hf : Band (air h 0) k i w f) :
    Band (air h 0) (k-1) i w f := hf.lower tsub_le_self

lemma log_band (hf : Band (air h 0) k .clear w f)
    (hi : Band (air h 0) k .clear w⁻¹ f⁻¹) (a) : paid .d (der a f * f⁻¹) := by
  apply ((hf.any h.avenues h.next .clear a).mul (h.lower1 hi) (by decide) (by decide)).size
  intro x _; simp only [Pi.mul_apply, spent, Pi.inv_apply, Pi.one_apply]
  dominance only

lemma zoom_band (a i) : paid .d (zoom a i) :=
  h.log_band (h.unit_band _) (h.unit_inv _) _

lemma dlog_band (a) : paid .d (cf (CF.dlog a)) :=
  h.log_band h.depth h.depth_inv a

lemma change_of_der {a b c}
    (hi : Tier.d ≤ i) (hf : paid i (der a (row b c))) :
    paid i (changeRow a b c) :=
  hf.add (((h.zoom_band a c).mul_right (h.lower1 (h.rows b c))).mono hi)

lemma change_D (b c) : paid .d (changeRow 0 b c) :=
  h.change_of_der le_rfl ((h.rows b c).D h.avenues h.next)

lemma bracket {a b} (hi : Tier.d ≤ i) (hf : ∀ j, paid i (comm a b j)) (c) :
    paid i (cf (CF.br a b c)) :=
  h.congr (Band.sum fun j => (h.lower1 (h.cols j c)).mul_left (hf j) hi)
    fun hr hx => hr.br hx a b c

lemma bracket_L {a b} (hi : Tier.d ≤ i) (hf : paid i (comm a b 0)) :
    paid i (cf (CF.br a b 1)) :=
  h.congr ((h.lower1 h.lapse_band).mul_left hf (le_trans (by decide) hi))
    fun hr hx => hr.br_L hx a b

lemma DL (c) : paid .b (cf (CF.br 0 1 c)) :=
  h.bracket (by decide)
    (fun j => ((h.change_D 1 j).mono (by decide)).sub
      (h.change_of_der (by decide) ((h.rowD j).any h.avenues h.next .nu _))) c

lemma DL_L : paid .d (cf (CF.br 0 1 1)) := by
  apply h.bracket_L le_rfl
  rw [comm, change0 1 0, show row 0 0 = 0 from rfl, der_zero, sub_zero]
  exact h.change_D _ _

lemma DE (a c) : paid .d (cf (CF.br 0 (screen a) c)) :=
  h.bracket le_rfl
    (fun j => (h.change_D _ j).sub
      (h.change_of_der le_rfl ((h.rowD j).E h.avenues h.next .nu a))) c

lemma EE (a b c) : paid .b (cf (CF.br (screen a) (screen b) c)) :=
  h.bracket (by decide) (fun j =>
    (h.change_of_der (by decide) ((h.rowE b j).E h.avenues h.next .r a)).sub
      (h.change_of_der (by decide) ((h.rowE a j).E h.avenues h.next .r b))) c

/-- General bound, including the cost of fast variation. -/
lemma LE_comm (a j) : paid .s (comm 1 (screen a) j) :=
  (h.change_of_der (by decide) ((h.rows _ j).any h.avenues h.next .d _)).sub
    (h.change_of_der (by decide) ((h.rows _ j).any h.avenues h.next .d _))

lemma LE (a c) : paid .s (cf (CF.br 1 (screen a) c)) :=
  h.bracket (by decide) (h.LE_comm a) c

/-- Label component has improved bound (just a screen derivative). -/
lemma LE_good (a) : paid .b (comm 1 (screen a) 0) := by
  rw [comm, change0, row, fourE, four0, der_zero, zero_sub, change0,
    show row 1 0 = lapse⁻¹ from rfl]
  exact (h.lapse_inv.E h.avenues h.next .r a).neg

lemma LE_L (a) : paid .b (cf (CF.br 1 (screen a) 1)) :=
  h.bracket_L (by decide) (h.LE_good a)

/-- Improved LE skew and trace via symmetric orthonormalization.
First bound everything except the derivative of `rect`. -/
lemma err (a b) : paid .b (cf (CF.br 1 (screen a) (screen b)) - shear a b) := by
  refine h.congr ?_ (fun hr hx => hr.shear_err hx a b)
  refine Band.add (Band.add
    ((h.lower1 (h.cols 0 _)).mul_left (h.LE_good a))
    ((h.lower1 (h.col_t b)).r_null (h.col_t_null b) (h.LE_comm a 1))) ?_
  refine .sum fun j => ?_
  have v := h.back_band j b
  have d := h.face_band a j
  have vd := v.sub (v.reference.mono (clear_bot _))
  have fd := (d.mono (j := .d) (by decide)).any h.avenues h.next .d 1
  have z := (h.zoom_band 1 (screen j)).mul_right (h.lower1 d)
  have c : paid .b (changeRow (screen a) 1 (screen j)) :=
    h.change_of_der (by decide) ((h.rowL_screen j).E h.avenues h.next .r a)
  have dc := (z.mono (by decide : Tier.d ≤ .b)).sub c
  refine Band.sub (Band.add ((h.lower1 vd).r_null ?_ fd) ((h.lower1 v).mul_left dc))
    (((h.lower1 d).mul_left (v.reference.any h.avenues h.next .clear 1)).mono (by decide))
  evt []; intro _ _; exact sub_self _

lemma LE_skew (a b) :
    paid .b (cf (CF.br 1 (screen a) (screen b) - CF.br 1 (screen b) (screen a))) := by
  refine h.congr ((h.err a b).sub (h.err b a)) (fun hr hx => ?_)
  simp only [cf, Pi.sub_apply, hr.shear_symm hx a b]
  ring

lemma LE_trace : paid .b (cf (∑ a, CF.br 1 (screen a) (screen a))) := by
  rw [Fin.sum_univ_two]
  have tr := h.rect_trace.any h.avenues h.next .nu 1
  refine h.congr (((h.err 0 0).add (h.err 1 1)).add tr) (fun hr hx => ?_)
  simp only [cf, Pi.add_apply, Pi.sub_apply, ← hr.shear_trace hx]
  ring

lemma to_paid (hf : got i f) : paid i f := (h.lower1 hf).spend

/-- Flag system checked on the marked coefficients, before
restoring cost. -/
lemma mark_cost {r f} (hf : Mark r f) : paid (tier r) (cf f) := by
  cases hf with
  | g i => exact h.to_paid (h.g i)
  | u i j => exact h.to_paid (h.u i j)
  | aux i => exact h.to_paid (h.aux i)
  | depth => exact h.to_paid h.depth_plain
  | fr a i => exact h.to_paid (h.fr a i)
  | dg μ i => exact h.congr (h.to_paid (h.dg μ i)) fun hr hx => hr.cf_dg hx _ _
  | daux μ i => exact h.congr (h.to_paid (h.daux μ i)) fun hr hx => hr.cf_daux hx _ _
  | dlogD | dlogL | dlogE => exact (h.dlog_band _).mono (tier_d _)
  | DL_L => exact h.DL_L
  | DL_D | DL_E => exact h.DL _
  | DE_E => exact h.DE _ _
  | LE_L => exact h.LE_L _
  | LE_D | LE_E => exact h.LE _ _
  | LE_skew => exact h.LE_skew _ _
  | LE_trace => exact h.LE_trace
  | EE_E => exact h.EE _ _ _

/-! ## Propagation -/

lemma mark {r f} (hf : Mark r f) :
    Band (h.air 1) (k-1) (tier r) 1 (cf f) :=
  (h.mark_cost hf).restore (cube (by decide)) fun _ hx => ((h.pt hx).mark hf).val

def reserve (k : ℕ∞) (n : ℕ) := k - (n+1 : ℕ)

lemma reserve_step {n} (hn : n+1 ≤ 10) :
    reserve k (n+1)+1 ≤ reserve k n := by
  have z : ((n+1+1 : ℕ) : ℕ∞) ≤ k :=
    le_trans (by exact_mod_cast (show n+1+1 ≤ 25 by omega)) h.budget
  unfold reserve
  generalize k = t at z ⊢
  cases t with
  | top => rw [ENat.top_sub_natCast, ENat.top_sub_natCast]; exact le_top
  | coe t =>
    have : n+1+1 ≤ t := by exact_mod_cast z
    exact_mod_cast (show t - (n+1+1) + 1 ≤ t - (n+1) by omega)

lemma widen_axial {l} (n) (e : l ≤ k) : AxialBounds (h.air n) l := by
  have z := h.dial_mono (Nat.zero_le n)
  refine ⟨fun d => ?_, fun a i => ((h.rows a i).lower e).widen z,
    fun a => ((h.beta a).lower e).widen z⟩
  exact (((h.unit_band d).lower e).widen (h' := h.air n) z).host

local notation "ranked " n:arg r:arg f:arg => (Band (air h (n+1)) (reserve k n) (tier r) 1 (cf f))

lemma tagged {n r f} (hf : Tagged n r f) (hn : n ≤ 10) : ranked n r f := by
  induction hf with
  | rat => exact .fixed _
  | mark z => exact h.mark z
  | add _ _ ih jh => exact (ih hn).add (jh hn)
  | mul _ _ ih jh => exact (ih hn).mul_left (jh hn) (tier_d _) le_rfl
  | mulB _ _ ih jh => exact (ih hn).mul_B (jh hn)
  | congr _ e ih => exact h.congr (ih hn) fun hr hx => (e _ hr.valid (hr.mem hx)).symm
  | mono _ e t ih =>
    refine (((ih (e.trans hn)).mono (tier_mono t)).lower ?_).widen (h.dial_mono (by omega))
    exact tsub_le_tsub_left (by exact_mod_cast Nat.succ_le_succ e) k
  | @der n r a t f ha hf ih =>
    have z := h.widen_axial (n+1) (show reserve k n ≤ k from tsub_le_self)
    have l := h.reserve_step hn
    specialize ih (by omega)
    have step : Band (h.air (n+1)) (reserve k (n+1)) (tier t) (spent (dial (n+1)) 1)
        (cf (CF.der a f)) := by
      cases ha with
      | D => exact ih.D z l (tier_d _)
      | L => exact ih.any z l .d _
      | Ed => exact ih.E z l .d _
      | Eb => exact ih.E z l .b _
      | EB => exact ih.E z l .B _
    exact step.restore (cube hn) fun _ hx =>
      ((h.pt hx).tagged (j := 0) (hf.der ha) (by omega)).val

/-! ## Frame output; coarse geometry -/

lemma frame (hx : Ev (x ∈ P.dom)) (i j) :
    K.g.Dom ((install P P.host).fr i x j) (unit P j x) ∧
    K.g.Dom ((install P P.act).fr i x j) (unit P j x) ∧
    K.g.Dom ((install P P.act).fr i x j - (install P P.host).fr i x j)
      (unit P j x * (P.d x ^ 2 * Real.sqrt P.ℓ)) := by
  have d := h.rows i j
  have a := (d.host x hx).val
  have c := d.act hx
  have b := h.air 0
  have e := d.err hx (s := P.d x ^ 2 * Real.sqrt P.ℓ) (by
    simp only [Pi.one_apply, edgeRate, edgeSize, fee]; dominance only [b.small, b.big, b.ell])
    (fun _ => by
      simp only [Pi.one_apply, carrierRate, carrierSize, fee];
      dominance only [b.small, b.big, b.ell])
  simp only [Pi.one_apply] at a c
  simp only [install, ← sub_mul]
  exact ⟨by dominance only [a], by dominance only [c], by dominance only [e]⟩

lemma m11 : got .d (fun p B => m p B 1 1) := by
  refine h.congr ?_ (fun hr hx => hr.opt _ hx)
  unfold Mat.bil
  exact .sum fun i => .sum fun j =>
    (((h.cut_inv i j).mul_right (h.m1 i)).mul_right (h.m1 j)).mono (by decide)

lemma metric (i j) : got .d (fun p B => m p B i j) := by
  cases i using cases4 <;> cases j using cases4
  · exact h.m00
  · exact h.m01.mono (by decide)
  · exact (h.m0 _).mono (by decide)
  · exact h.congr (h.m01.mono (by decide)) fun _ _ => m_symm _ _ _ _ _
  · exact h.m11
  · exact (h.m1 _).mono (by decide)
  · exact h.congr ((h.m0 _).mono (by decide)) fun _ _ => m_symm _ _ _ _ _
  · exact h.congr ((h.m1 _).mono (by decide)) fun _ _ => m_symm _ _ _ _ _
  · exact (h.cut _ _).mono (by decide)

end Study

namespace Large

variable {R : ℋ ℝ}

local notation "basic " f:arg => (K.g.Sym ⊤ f x (fun _ => R) R)
local notation "mids " f:arg => (K.g.Sym ⊤ f x (fun _ => R^4) R)
local notation "high " f:arg s:arg => (K.g.Sym ⊤ f x (fun _ => R^20) s)

/-- For coarse estimates: at a point, add expensive high
bounds. Use the sharp estimates just for value bounds; then use
`Calm` with no mask. -/
structure Site (K : Scale) (P : ℋ Pack) (k : ℕ∞) (x : ℋ (X 4)) (R : ℋ ℝ) : Prop where
  study : Study K P k
  mem : Ev (x ∈ P.dom)
  highData : Big K P x R

variable (s : Site K P k x R)

namespace Site
include s

lemma big : ¬ K.g.Dom R 1 := s.highData.big

lemma pt : Point K.g P x := s.study.pt s.mem

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}

lemma raise (hf : basic f) : mids f := hf.cost (fun _ => by dominance only [s.big])

lemma raise₂ (hf : mids f) : high f R := hf.cost (fun _ => by dominance only [s.big])

lemma tighten (hf : basic f) (h : K.g.Dom (f x) 1) : high f 1 := by
  refine (hf.drift.reprice ?_ ?_).sym h <;> intro <;> dominance only [s.big]

end

lemma inv_mid {f : ℋ (X 4 → ℝ)} (hf : basic f) (hp : Ev (0 < f x))
    (hi : K.g.Dom (f x)⁻¹ R) : mids f⁻¹ := by
  apply (inv_rel _ hp).mono hi
  refine (hf.drift.reprice ?_ ?_).sym .refl
  · intro; dominance only [s.big]
  · intro; dominance only [s.big, hp, hi]

lemma depthH_inv : mids P.host.depth⁻¹ :=
  s.inv_mid s.highData.depth s.pt.depth_pos s.highData.dinv

lemma depth_germ : Ev (P.act.depth =ᶠ[𝓝 x] P.host.depth) :=
  base_germ s.pt.base (s.pt.base.mono fun hp => hp.depth) s.mem

lemma depth_inv : mids P.act.depth⁻¹ :=
  s.depthH_inv.congr (s.depth_germ.mono fun e => e.inv)

lemma unit_mid (j) : mids (unit P j) := s.raise (s.highData.unit j).1

lemma metric_high {B : ℋ Box} (di : mids B.depth⁻¹)
    (j : basic B.J) (g : basic (B.g ∘ B.y))
    (i l) (val : K.g.Dom (m P B i l x) 1) :
    high (m P B i l) 1 := by
  have a : K.g.Sym ⊤ (m P B i l) x (fun _ => R^4) (R * (R * (R * R)) * R * R) := by
    have met (v u) : mids (fun y => tensor B.g (B.y y) v u) := (s.raise g).apply _
    exact ((di.mul (.sum Finset.univ fun v _ => (((s.raise j).apply v).apply i).mul
      (.sum Finset.univ fun u _ => (met v u).mul (((s.raise j).apply u).apply l)))).mul
      (s.unit_mid i)).mul (s.unit_mid l)
  refine (a.drift.reprice ?_ ?_).sym val <;> intro <;> dominance only [s.big]

lemma m_host (i l) : high (m P P.host i l) 1 :=
  s.metric_high s.depthH_inv s.highData.j.1 s.highData.g.1 i l (s.pt.mild.metric i l).val

lemma m_act (i l) : high (m P P.act i l) 1 :=
  s.metric_high s.depth_inv s.highData.j.2 s.highData.g.2 i l ((s.study.metric i l).act s.mem)

lemma spd_act : Ev (SPD (gram P P.act x)) := by
  evt [s.study.ready_act, s.mem] with h hx; exact h.spd _ hx

lemma calm : Calm K.g P P.act x ⊤ (fun _ => R^20) ⊤ where
  metric := s.m_act
  baseFrame := root_sym (.pi fun _ => .pi fun _ => s.m_host _ _) s.pt.root_cost
  gram_cost := ⟨s.spd_act,
    s.study.gram_det.act_lower s.mem s.pt.calm.gram_cost.det,
    s.study.gram_tau.act_lower s.mem s.pt.calm.gram_cost.tau⟩
  cut_det := s.study.cut_det.act_lower s.mem s.pt.mild.cutdet
  lap := s.study.lapse_band.act_lower s.mem s.pt.calm.lap

lemma tensor_high : high (fun z => tensor P.act.g (P.act.y z)) 1 :=
  .pi fun _ => .pi fun _ => s.tighten (s.highData.g.2.apply _) ((s.study.g _).act s.mem)

lemma tensor_inv : high (fun z => (tensor P.act.g (P.act.y z)).inv) 1 := by
  apply inverse_sym s.tensor_high
  have d := Band.det (A := fun _ B y => tensor B.g (B.y y))
    le_rfl (fun _ _ => s.study.g _)
  exact d.act_lower s.mem s.pt.mild.gdet

lemma inv00 : high ((CF.u 0 0 P.act)⁻¹) 1 :=
  inv_sym ((s.tensor_inv.apply 0).apply 0) ((s.study.u 0 0).act_lower s.mem s.pt.mild.inv00)

lemma frame : high (install P P.act).frame R :=
  .pi fun a => .pi fun i => one_mul_sym (s.calm.rows a i) (s.raise₂ (s.unit_mid i))

lemma frame_inv : high (fun z => ((install P P.act).frame z).inv) R := by
  refine Sym.congr ?_ (s.pt.germ (s.study.ready_act.mono fun h _ hy => h.inv_fr hy))
  exact .pi fun i => .pi fun j => one_mul_sym (s.calm.cols i j)
    (s.raise₂ (s.inv_mid (s.highData.unit i).1 (s.pt.unit_pos i) (s.highData.unit i).2))

lemma vec (a i) : high (cf (CF.fr a i) P P.act) (R*R) :=
  .sum Finset.univ fun j _ =>
    (((s.raise₂ (s.raise s.highData.j.2)).apply i).apply j).mul ((s.frame.apply a).apply j)

lemma J_inv : high (fun z => (P.act.J z).inv) ((R*R)*(R*R)) := by
  refine .pi fun i => .pi fun j => Sym.congr ?_
    (s.pt.germ (s.study.ready_act.mono fun h _ hy => h.J_inv hy i j))
  exact ((s.raise₂ s.depth_inv).mul (s.raise₂ (s.unit_mid i))).mul
    (.sum _ fun a _ => .sum _ fun b _ => .sum _ fun z _ =>
      mul_one_sym (one_mul_sym (one_mul_sym (s.calm.rows a i) (.fixed (Box.η a b))) (s.vec b z))
        ((s.tensor_high.apply z).apply j))

lemma finish_word {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℋ (X 4 → V)} {b : ℋ ℝ}
    (hf : high f b) (hb : K.g.Dom b (R^4)) (w : List (Fin 4)) :
    Ev (‖pds w f x‖ ≤ R ^ (1000 * (w.length + 1))) := by
  have z := (hf.mono hb).bound w le_top
  simp only [List.map_const', List.prod_replicate] at z
  have p : Ev (0 ≤ R ^ (1000*(w.length+1))) := by
    evt []
    rw [pow_mul]; exact pow_nonneg ((by decide : Even 1000).pow_nonneg _) _
  dominance only [z, s.big, p]

lemma coarse (w : List (Fin 4)) :
    Ev (CoarseAt (install P P.act) x w (R ^ (1000*(w.length+1)))) := by
  have d := s.highData
  have one : K.g.Dom (1 : ℋ ℝ) (R^4) := by dominance only [s.big]
  have r : K.g.Dom R (R^4) := by dominance only [s.big]
  have σ : Ev (0 < P.act.σ x) := by
    evt [s.study.input.base, s.mem] with hp hx; exact hp.act.σ_pos x hx
  evt [s.finish_word (s.raise₂ (s.raise d.g.2)) r w,
    s.finish_word s.tensor_inv one w,
    s.finish_word s.inv00 one w,
    s.finish_word (s.raise₂ (s.raise d.aux)) r w,
    s.finish_word (s.raise₂ (s.raise d.σ)) r w,
    s.finish_word (s.raise₂ (s.inv_mid d.σ σ d.σinv)) r w,
    s.finish_word (s.raise₂ (s.raise (d.depth.congr s.depth_germ))) r w,
    s.finish_word (s.raise₂ s.depth_inv) r w,
    s.finish_word (s.raise₂ (s.raise d.j.2)) r w,
    s.finish_word s.J_inv (by dominance only) w,
    s.finish_word s.frame r w, s.finish_word s.frame_inv r w]
    with a b c d e f g h i j k l
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩

end Site
end Large

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make
