module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run.Ramp

/-!
# Linear short reproduction

A homogeneous input can be injected back into the evolution (to high
precision in full energy) by a short smooth pulse of controlled type,
after a logarithmic number of cycles. One first computes the whole
homogeneous orbit on that time scale; this costs only polynomially,
by triangularity of the cycle estimates. Then we use the scanner on
this orbit and combine it with a ramp in time.

We also assemble some uniform geometric parameters shared with the
nonlinear high-order estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Short.Cycle PDE Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

@[expose] public section
open SmoothBranching.Extensions

/-! ## Grid setup -/

structure Rig (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  H : Hardware P
  f : Frame P
  δ : ℝ
  χ : Y → ℝ
  K : Set Mat4
  eps : ℝ

structure Load (P : Type) extends Program P where
  ε : ℕ → ℝ

namespace Rig

variable (r : Rig P)

abbrev plant (j : ℕ) (u : Load P) : Plant P :=
  ⟨r.H, u.toProgram, r.χ, j, u.ε⟩

abbrev grid (B : ℝ) : Grid :=
  ⟨⟨r.H.T, r.H.o, r.δ, r.χ, r.K, B⟩, r.f.bounds.K, r.f.bounds.κ,
    r.f.C, r.f.c, min 1 (r.f.ρ/2)⟩

lemma complete {s : Plant P} {j} (m : Model s r.H r.χ j) :
    ∃ u : Load P, s = r.plant j u := by
  use ⟨s.toProgram, s.ε⟩
  change s = Plant.mk r.H _ r.χ j _
  rw [← m.1, ← m.2.1, ← m.2.2]

def inverse (H : Hardware P) (z : P × Z) : Mat4 := (H.W.g z)⁻¹

lemma inverse_dual (H : Hardware P) {z} (hz : z ∈ H.W.dom) : Sliced (inverse H z)⁻¹ := by
  have g := H.W.sliced z hz
  rwa [inverse, g.inv_inv]

lemma inverse_cd (H : Hardware P) {z} (hz : z ∈ H.W.dom) :
    ContDiffAt ℝ ∞ (inverse H) z :=
  (H.W.smooth_g.contDiffAt (H.W.open_dom.mem_nhds hz)).matrix_inv (H.W.sliced z hz).det_ne

structure Ok : Prop where
  valid : Short.Valid r.H r.f
  δ : r.δ ∈ Ioo 0 0.000001
  slope : 8 * r.δ / r.H.T ≤ r.f.c / 2
  cutoff : Cutoff r.χ
  supp : ∀ y, ‖y‖ ≤ 0.5 → 0.1304 + 2*r.δ ≤ rad y → r.χ y = 0
  compact : IsCompact r.K
  sliced : ∀ a ∈ r.K, Sliced a⁻¹
  eps : 0 < r.eps
  mem : ∀ z ∈ r.f.compact, ∀ a : Mat4, a.IsSymm →
    dist a (inverse r.H (z,0)) ≤ r.eps → a ∈ r.K

theorem build (H : Hardware P) (f : Frame P) (v : Short.Valid H f) :
    ∃ r : Rig P, r.H = H ∧ r.f = f ∧ r.Ok := by
  have t : 0 < H.T := by rarith [v.margin, v.period]
  have p : 0 < f.c * H.T / 16 := by rarith [v.speed*t]
  have w : (0:ℝ) < 0.000001 := by norm_num
  obtain ⟨δ, d, d'⟩ := exists_between (lt_min w p)
  have di := lt_min_iff.mp d'
  have slope : 8*δ / H.T ≤ f.c/2 := (div_le_iff₀ t).mpr (by rarith [di.2])
  obtain ⟨χ, χc, χp, idle, supp⟩ := cutoff_disk
    (show 0.1304 < 0.1304 + 2*δ by rarith [d]) (by norm_num)
  let m : P → Mat4 := fun z => inverse H (z,0)
  have compact : IsCompact (m '' f.compact) :=
    v.compact.image_of_continuousOn (fun z hz =>
      ((inverse_cd H (v.dom z hz)).comp (f := fun y => (y,(0:Z))) z
        (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt)
  have sub : m '' f.compact ⊆ interior {a | a.IsSymm → Sliced a⁻¹} := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (dual_nhds (inverse_dual H (v.dom z hz)))
  obtain ⟨ε, e, adapt⟩ := compact.exists_cthickening_subset_open isOpen_interior sub
  let K := Metric.cthickening ε (m '' f.compact) ∩ {a | a.IsSymm}
  refine ⟨⟨H,f,δ,χ,K,ε⟩, rfl,rfl,?_⟩
  refine ⟨v, ⟨d,di.1⟩, slope, ⟨χc, χp, fun y h => idle y h.le⟩, ?_, ?_, ?_, e, ?_⟩
  · rw [radii.2.2.2.2]
    exact supp
  · exact compact.cthickening.inter_right isClosed_isSymm
  · intro a ha
    exact (interior_subset (adapt ha.1)) ha.2
  · intro z hz a symm h
    exact ⟨Metric.mem_cthickening_of_dist_le a (m z) _ _ (mem_image_of_mem m hz) h, symm⟩

def baseline := max 1 r.f.bounds.B

structure Ready (B : ℝ) : Prop extends Ok r where
  large : r.baseline ≤ B

variable {r} {B : ℝ} {j : ℕ} {u : Load P} {l n i : ℕ}

local notation "s" => r.grid B
local notation "p" => r.plant j u

namespace Ready

variable (v : r.Ready B)
include v

lemma one : 1 ≤ B := (le_max_left ..).trans v.large

lemma grid : (s).Ok where
  o := v.valid.margin
  period := v.valid.period
  δ := v.δ
  cutoff := v.cutoff.1
  per := v.cutoff.2.1
  supp := v.supp
  compact := v.compact
  sliced := v.sliced
  bound := v.one
  idle := v.cutoff.2.2
  ref_ok := ⟨v.valid.bounds.compact, v.valid.bounds.sliced, zero_lt_one.trans_le v.one,
    v.valid.bounds.κ⟩
  duration := v.valid.duration
  speed := v.valid.speed
  proximity := lt_min zero_lt_one (half_pos v.valid.proximity)
  slope := v.slope

lemma join {E : Type} {a b : X → E} (h : (p).Join a b) : (s).Join a b := by
  intro y hy
  exact h y ((continuous_rad.continuousAt.eventually (gt_mem_nhds hy)).mono
    fun z hz => v.grid.idle z hz)

end Ready

variable (r B j u l n) in
structure Scene (h η Q : ℝ) (g : X → Mat4) : Prop where
  rays : (s).Rays l n g h η Q
  ref : ∀ i ∈ Icc l n, ∀ x ∈ (s).cylinder,
    jnorm 1 (fun y => (p).a i y - (g (y + (s).jump i))⁻¹) x ≤ h ^ r.f.ρ

variable {h η Q : ℝ}

lemma Ready.scene (v : r.Ready B) (geo : Geometry p r.f l n h η Q) :
    ∃ g, r.Scene B j u l n h η Q g := by
  obtain ⟨g, hg, test, out, ref⟩ := geo
  refine ⟨g, ⟨?_,test,out⟩,ref⟩
  intro x hx
  obtain ⟨a,b,c⟩ := hg x hx
  exact ⟨a,b,c.trans ((le_max_right ..).trans v.large)⟩

variable (r B h) in
structure Focus : Prop extends Ready r B where
  tiny : Tiny h
  small : fee h (-2) ≤ r.eps
  allowance : fee h (-2) + h ^ r.f.ρ ≤ h ^ (s).σ
  outward : (s).Outward h

lemma Ready.focus (v : r.Ready B) : ∀ᶠ h in 𝓝[>] 0, r.Focus B h := by
  filter_upwards [tiny, (decay (show (0:ℝ)<2 by rarith)).eventually
      (ge_mem_nhds v.eps), (decay v.grid.proximity).eventually
      (ge_mem_nhds (show (0:ℝ)<1/2 by rarith)), v.grid.outward] with h t small w out
  refine ⟨v, t, by rwa [fee_neg], ?_, out⟩
  have a : (s).σ ≤ 1 := min_le_left ..
  have b : (s).σ ≤ r.f.ρ/2 := min_le_right ..
  rw [← fee_neg, ← fee_neg]
  apply le_trans (b := fee h (-(s).σ + -(s).σ) + fee h (-(s).σ + -(s).σ))
  · exact add_le_add (t.mono (by rarith [a])) (t.mono (by rarith [b]))
  · have c : fee h (-(s).σ) ≤ 1/2 := by rwa [fee_neg]
    rw [t.fee_add]
    rarith [c * t.fee_pos (-(s).σ)]

namespace Focus

variable (v : r.Focus B h)
include v

variable {a g : X → Mat4}

lemma maps (low : LowBase p r.f i)
    (symm : ∀ x ∈ slab (s).J, (a x).IsSymm)
    (near : ∀ x ∈ slab (s).J, jnorm 1 (a - (p).a i) x ≤ fee h (-2)) :
    MapsTo a (slab (s).J) r.K := by
  intro x hx
  apply v.mem _ (low.compact (show x ∈ slab (p).I from v.grid.range.subset hx)) _ (symm x hx)
  rw [dist_eq_norm]
  exact (norm_le_jnorm 1 (a - (p).a i) x).trans ((near x hx).trans v.small)

lemma close (sc : r.Scene B j u l n h η Q g) (hi : i ∈ Icc l n)
    (ra : Regular (s).I a) (rb : Regular (s).I ((p).a i))
    (near : ∀ x ∈ slab (s).J, jnorm 1 (a - (p).a i) x ≤ fee h (-2)) :
    (s).Close g h i a := by
  intro x hx
  have hxJ := v.grid.cyl_mem hx
  have hxI : x ∈ slab (s).I := v.grid.range.subset hxJ
  have b := rb.cd (m:=1) v.grid.range.isOpen hxI
  let f (y) := (g (y + (s).jump i))⁻¹
  have cd : ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) f x := by
    obtain ⟨reg,hg,_⟩ := sc.rays.base _ (v.grid.add_mem hi hx)
    exact (((reg.cd.of_le (by decide)).comp x (f := (· + (s).jump i))
      (contDiffAt_id.add contDiffAt_const))).matrix_inv (v.grid.ref_ok.sliced _ hg).det_ne
  change jnorm 1 (a - f) x ≤ _
  rw [← sub_add_sub_cancel a ((p).a i) f]
  exact (jnorm_add ((ra.cd v.grid.range.isOpen hxI).sub b) (b.sub cd)).trans
    ((add_le_add (near x hxJ) (sc.ref i hi x hx)).trans v.allowance)

end Focus

end Rig

namespace Parts

abbrev Input (P : Type) := (P × Z) × (Fin 4 → Z)

variable (H : Hardware P)

def blank (p : P) : Input P := ((p,0),0)

lemma smooth {z : Input P} (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ H.W.F z :=
  H.W.smooth_F.contDiffAt ((H.W.open_dom.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩)

open ContinuousLinearMap (fst snd inr)

def field (z : Input P) : High.Lower Z :=
  (fderiv ℝ H.W.F z).comp (((inr ℝ P Z).comp (fst ℝ _ _)).prod (snd ℝ _ _))

def param (z : Input P) : P →L[ℝ] Z :=
  (fderiv ℝ H.W.F z).comp ((ContinuousLinearMap.inl ℝ P Z).prod 0)

lemma split (z : Input P) (p w v) : fderiv ℝ H.W.F z ((p,w),v) =
    field H z (w,v) + param H z p := by
  change _ = fderiv ℝ H.W.F z ((0,w),v) + fderiv ℝ H.W.F z ((p,0),0)
  rw [← map_add]
  simp

lemma field_cd {z : Input P} (hz : z.1 ∈ H.W.dom) :
    ContDiffAt ℝ ∞ (field H) z :=
  ((smooth H hz).fderiv_right (by decide)).clm_comp contDiffAt_const

lemma param_cd {z : Input P} (hz : z.1 ∈ H.W.dom) :
    ContDiffAt ℝ ∞ (param H) z :=
  ((smooth H hz).fderiv_right (by decide)).clm_comp contDiffAt_const

end Parts

lemma jet_comp_ceiling {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hk : IsCompact K)
    {f : E → F} (cd : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) (M : ℕ) :
    ∃ C : ℝ, ∀ k ≤ M, ∀ z ∈ K, k.factorial * jnorm k f z ≤ C := by
  have c : ContinuousOn (jnorm M f) K :=
    fun z hz => ((cd z hz).of_le (Grid.nat_le_infty _)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨D,hD⟩ := hk.bddAbove_image c
  refine ⟨M.factorial * D, fun k h z hz => ?_⟩
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le h))
    ((jnorm_mono h).trans (hD (mem_image_of_mem _ hz))) (jnorm_nonneg ..) (Nat.cast_nonneg _)

lemma jet_compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hk : IsCompact K)
    {f : E → F} (cd : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) {B : ℝ} (hb : 1 ≤ B) (k : ℕ) :
    ∃ C : ℝ, ∀ (u : X → E) x, u x ∈ K → ContDiffAt ℝ k u x →
      jnorm k u x ≤ B → jnorm k (f ∘ u) x ≤ C := by
  obtain ⟨d,hd⟩ := jet_comp_ceiling hk cd k
  refine ⟨d * B ^ k, fun u x mem cu low => ?_⟩
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.factorial) (jnorm_nonneg k f (u x))
  have bound := hd k le_rfl (u x) mem
  have z : 0 ≤ max 1 (jnorm k u x) := le_max_of_le_left zero_le_one
  exact (jnorm_comp ((cd _ mem).of_le (Grid.nat_le_infty _)) cu).trans
    (mul_le_mul bound (pow_le_pow_left₀ z (max_le hb low) _) (pow_nonneg z _) (nn.trans bound))

end

/-! ## Checking the coefficient and seam hypotheses -/

lemma hom_eqn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Spec} {L : Op E} {f} (hf : Hom s L f) {x} (hx : x ∈ slab s.J) :
    wavePrincipal (L.a x) f x = L.b x (f x, grad f x) + L.signal f x :=
  sub_eq_zero.mp (hf.eqn hx)

namespace Linear

variable (p : Plant P) (i : ℕ)

def drift (x : X) := Parts.field p.toHardware (Parts.blank (p.base i x))

def sensor (x : X) := Parts.param p.toHardware (Parts.blank (p.base i x))

def model (x : X) : Pair Z := (p.a i x, drift p i x)

def op (e : X → Mat4) : Op Z where
  a := p.a i + e
  b := drift p i
  signal u x := sensor p i x (p.push i u x)

lemma apply (e) : (op p i e).apply = p.L i e := by
  funext w x
  unfold Plant.L Plant.lin
  rw [Parts.split]
  rfl

end Linear

namespace Linear

variable {r : Rig P} {B : ℝ} {j M : ℕ} {h : ℝ} {u : Load P}
  {i : ℕ} {e : X → Mat4} {m k : ℕ} {x : X}

local notation "s" => r.grid B
local notation "p" => r.plant j u
local notation "L" => op p i e

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (r B M h) in
structure Painted (f : X → E) : Prop where
  reg : Regular (s).I f
  low : ∀ x ∈ slab (s).I, jnorm 24 f x ≤ B - 1
  weighted : ∀ x ∈ slab (s).I, 2 ^ 6 * jnorm 24 f x * r.f.low ≤ B
  high : ∀ k ≤ M, ∀ x ∈ slab (s).I, jnorm k f x ≤ fee h (1+k)

lemma painted (o : r.Ok) (f : P → E) (cd : ∀ z ∈ r.f.compact, ContDiffAt ℝ ∞ f z) :
    ∀ᶠ B in atTop, ∀ M, ∀ᶠ h in 𝓝[>] 0, ∀ j u i,
      Coeff (r.plant j u) r.f i h M → Painted r B M h (f ∘ (r.plant j u).base i) := by
  obtain ⟨c,low⟩ := jet_compact o.valid.compact cd o.valid.low 24
  filter_upwards [eventually_ge_atTop (c+1), eventually_ge_atTop (2^6*c*r.f.low)] with B hc hw M
  obtain ⟨d,hd⟩ := jet_comp_ceiling o.valid.compact cd M
  filter_upwards [tiny, absorb d zero_lt_one] with h t pay j u i coeff
  have agg (x) (hx : x ∈ slab (r.grid B).I) :=
    low _ x (coeff.low.compact hx) (coeff.regular.cd isOpen_Ioo hx) (coeff.low.low x hx)
  refine ⟨coeff.regular.comp (fun _ hx => cd _ (coeff.low.compact hx)),
    fun x hx => (agg x hx).trans (by rarith [hc]), ?_, ?_⟩
  · intro x hx
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (agg x hx) (by positivity))
      (zero_le_one.trans o.valid.low)).trans hw
  intro k hk x hx
  rw [t.fee_add, t.fee_nat, ← inv_pow]
  have one : 1 ≤ h⁻¹ := by rarith [t.fee_two, t.fee_one]
  refine (jnorm_comp' ((cd _ (coeff.low.compact hx)).of_le (Grid.nat_le_infty k))
    (coeff.regular.cd isOpen_Ioo hx) one ?_).trans ?_
  · intro l hl hlk
    rw [inv_pow]
    exact (iteratedFDeriv_le_jnorm le_rfl).trans (coeff.high l ⟨hl,hlk.trans hk⟩ x hx)
  · exact mul_le_mul_of_nonneg_right ((hd k hk _ (coeff.low.compact hx)).trans pay)
      (pow_nonneg (zero_le_one.trans one) _)

lemma Painted.sharp {f : X → E} (a : Painted r B M h f) (g : (s).Ok) :
    (s).Sharp h 1 M f :=
  fun k hk x hx => a.high k hk x (g.range.subset hx)

end

variable (r B j M h u i e m) in
structure Slot : Prop extends r.Focus B h where
  ramping : (s).Ramping Z h M
  coeff : Coeff p r.f i h M
  order : 50 ≤ j
  depth : j ≤ M
  level : m ∈ Icc 10 j
  pert : Pert p m e (h^M)
  paint_a : Painted r B M h ((p).a i)
  paint_b : Painted r B M h (drift p i)
  paint_d : Painted r B M h (sensor p i)

variable (r B j M h) in
def Awake : Prop :=
  ∀ u i, Coeff (r.plant j u) r.f i h M → ∀ m ∈ Icc 10 j, ∀ e,
    Pert (r.plant j u) m e (h^M) → Slot r B j M h u i e m

variable (r B) in
structure Primed : Prop extends r.Ready B where
  awake : ∀ j, 50 ≤ j → ∀ M, j ≤ M → ∀ᶠ h in 𝓝[>] 0, Awake r B j M h

lemma prime (o : r.Ok) : ∀ᶠ B in atTop, Primed r B := by
  have blank : ContDiff ℝ ∞ (Parts.blank (P:=P)) :=
    (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  have ha := painted o (fun z => Rig.inverse r.H (z,0)) (fun z hz =>
    (Rig.inverse_cd r.H (o.valid.dom z hz)).comp z (f := fun y => (y,(0:Z)))
      (contDiffAt_id.prodMk contDiffAt_const))
  have hb := painted o (Parts.field r.H ∘ Parts.blank) (fun z hz =>
    (Parts.field_cd r.H (z:=Parts.blank z) (o.valid.dom z hz)).comp z blank.contDiffAt)
  have hd := painted o (Parts.param r.H ∘ Parts.blank) (fun z hz =>
    (Parts.param_cd r.H (z:=Parts.blank z) (o.valid.dom z hz)).comp z blank.contDiffAt)
  filter_upwards [ha,hb,hd,eventually_ge_atTop r.baseline] with B pa pb pd b
  have ready : r.Ready B := ⟨o,b⟩
  refine ⟨ready, fun j hj M hM => ?_⟩
  filter_upwards [ready.focus, ready.grid.ramping Z M, pa M,pb M,pd M]
    with h vf ramp a b d u i coeff m hm e pe
  exact ⟨vf,ramp,coeff,hj,hM,hm,pe,a j u i coeff,b j u i coeff,d j u i coeff⟩

namespace Slot

variable (w : Slot r B j M h u i e m)
include w

lemma paid : (s).Paid h (m-1) e (-M) :=
  ⟨w.grid, w.tiny, w.pert.regular, by rw [fee_decay]; exact w.pert.small⟩

lemma perturb (hk : k+3 ≤ m) :
    ∀ x ∈ slab (s).J, jnorm k e x ≤ fee h (-2) := by
  intro x hx
  have c : (3:ℝ) ≤ M := by exact_mod_cast le_trans (by decide : 3 ≤ 50) (w.order.trans w.depth)
  exact (w.paid.sup w.ramping.toFund (k:=k) (by omega) x hx).trans (w.tiny.mono (by rarith [c]))

lemma near : ∀ x ∈ slab (s).J, jnorm 1 ((L).a - (p).a i) x ≤ fee h (-2) := by
  rw [show (L).a - (p).a i = e from add_sub_cancel_left ..]
  exact w.perturb ((by decide : 4 ≤ 10).trans w.level.1)

lemma reg_a : Regular (s).I (L).a := w.paint_a.reg.add w.pert.regular

lemma symm (x) (hx : x ∈ slab (s).I) : ((L).a x).IsSymm :=
  (dual_lorentz (Rig.inverse_dual r.H
    (w.valid.dom _ (w.coeff.low.compact hx)))).isSymm.add (w.pert.symm x hx)

lemma low_a (hk : k ≤ 24) (hm : k+3 ≤ m) (x) (hx : x ∈ slab (s).J) :
    jnorm k (L).a x ≤ B := by
  have hi : x ∈ slab (s).I := w.grid.range.subset hx
  have one : fee h (-2) ≤ 1 := by
    rw [← fee_zero h]
    exact w.tiny.mono (by rarith)
  exact (jnorm_add (w.paint_a.reg.cd isOpen_Ioo hi)
    (w.pert.regular.cd isOpen_Ioo hi)).trans (by
      rarith [(jnorm_mono hk).trans (w.paint_a.low x hi), w.perturb hm x hx, one])

lemma low_b (hk : k ≤ 24) (x) (hx : x ∈ slab (s).J) : jnorm k (L).b x ≤ B :=
  ((jnorm_mono hk).trans (w.paint_b.low x (w.grid.range.subset hx))).trans (by rarith)

lemma le_j : m-1 ≤ j := (Nat.sub_le ..).trans w.level.2

lemma le_depth : m-1 ≤ M := w.le_j.trans w.depth

variable {f g : X → Z}

private lemma signal_bound (rf : Regular (s).I f) (k) (hx : x ∈ slab (s).I) :
    jnorm k ((L).signal f) x ≤
      2^k * jnorm k (sensor p i) x * jnorm k ((p).push i f) x :=
  jnorm_clm_apply (w.paint_d.reg.cd isOpen_Ioo hx) ((w.coeff.push.regular rf).cd isOpen_Ioo hx)

lemma delay_low : Delay (s).toSpec L 6 B := by
  intro f rf t ht z hz small x hx xt
  refine (w.signal_bound rf 6 hx).trans ?_
  have k : 6 ≤ 24 := by decide
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (jnorm_mono k) (by positivity))
    ((jnorm_mono k).trans (w.coeff.cost f rf t ht z hz small x hx xt))
    (jnorm_nonneg ..) (mul_nonneg (by positivity) (jnorm_nonneg ..))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (w.paint_d.weighted x hx) hz

lemma delay (hk : k ≤ M) {b : ℝ} (hb : 3 + k ≤ b) :
    Delay (s).toSpec L k (fee h b) := by
  intro f rf t ht z hz small x hx xt
  refine (w.signal_bound rf k hx).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((jnorm_mono hk).trans (w.coeff.cost_more f rf t ht z hz small x hx xt))
    (mul_nonneg (by positivity) (jnorm_nonneg ..))).trans ?_
  rw [← mul_assoc, ← w.tiny.fee_one]
  apply mul_le_mul_of_nonneg_right _ hz
  have d := (w.tiny.rate _).of_le (jnorm_nonneg ..) (w.paint_d.high k hk x hx)
  exact (((w.ramping.lower hk).pw.mul d).mul (w.tiny.rate 1)).pay (by rarith [hb])

lemma good : Good (s).toSpec L m (fee h (3+j)) where
  reg_a := w.reg_a
  reg_b := w.paint_b.reg
  symm := w.symm
  compact := w.maps w.coeff.low (fun x hx => w.symm x (w.grid.range.subset hx)) w.near
  low_a := w.low_a (by decide) ((by decide : 9 ≤ 10).trans w.level.1)
  low_b := w.low_b (by decide)
  high_a := by
    have a := Grid.Paid.pointwise w.grid w.tiny w.paint_a.reg
      (w.paint_a.sharp w.grid _ w.le_depth)
    exact (a.add w.paid).cost.pay (by
      fee_arith [Nat.cast_le (α:=ℝ) |>.mpr w.le_j, Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) M])
  high_b := (Grid.Paid.pointwise w.grid w.tiny w.paint_b.reg
    (w.paint_b.sharp w.grid _ w.le_depth)).cost.pay
      (by rarith [Nat.cast_le (α:=ℝ) |>.mpr w.le_j])
  reg rf := w.paint_d.reg.bilinear (w.coeff.push.regular rf) (ContinuousLinearMap.id ℝ _)
  sub {f g} rf rg x hx := by
    have eq := w.coeff.push.add (rf.sub rg) rg hx
    rw [sub_add_cancel, Pi.add_apply] at eq
    change _ = sensor p i x ((p).push i f x) - _
    rw [eq,map_add]
    exact (add_sub_cancel_right _ (sensor p i x ((p).push i g x))).symm
  smul {f} rf c x hx := by
    change sensor p i x ((p).push i (c • f) x) = _
    rw [w.coeff.push.smul rf c hx, Pi.smul_apply, map_smul]; rfl
  delay := w.delay_low
  delay_high := w.delay w.le_depth (by exact_mod_cast Nat.add_le_add_left w.le_j 3)

variable {g₀ : X → Mat4} {l n : ℕ} {η Q : ℝ}

lemma aligned (sc : r.Scene B j u l n h η Q g₀) (hi : i ∈ Icc l n) :
    (s).Close g₀ h i (L).a :=
  w.close sc hi w.reg_a w.paint_a.reg w.near

lemma out (sc : r.Scene B j u l n h η Q g₀) (hi : i ∈ Icc l n) : Out (s).toSpec L :=
  Grid.Outward.out w.outward w.grid sc.rays hi w.good (w.aligned sc hi)

lemma regular : Regular (s).I (model p i) := w.paint_a.reg.prodMk w.paint_b.reg

lemma sharp : (s).Sharp h 1 M (model p i) :=
  (w.paint_a.sharp w.grid).pair (w.paint_b.sharp w.grid)
    (w.grid.nice w.paint_a.reg) (w.grid.nice w.paint_b.reg)

lemma err : (s).Paid h (m-1) ((fun x => ((L).a x, (L).b x)) - model p i) (-M+1) := by
  have z : (s).Paid h (m-1) (0 : X → High.Lower Z) (-M) :=
    ⟨w.grid,w.tiny,Regular.zero, by rw [full_zero]; exact (w.tiny.fee_pos _).le⟩
  convert w.paid.pair z using 1
  · funext x
    exact Prod.ext (add_sub_cancel_left ..) (sub_self _)
  · rw [max_self]

lemma signal_sharp {a} (paid : (s).Paid h m f a) :
    (s).Sharp h (a+4) M ((L).signal f) := by
  intro k hk x hx
  have small (y) (hy : y ∈ slab (Ioo (s).o (s).T)) :
      jnorm 1 f y ≤ fee h (1+a) :=
    paid.sup w.ramping.toFund ((by decide : 3 ≤ 10).trans w.level.1) _
      (w.grid.Icc_sub ⟨w.grid.o.le.trans hy.1.le,hy.2.le⟩)
  have xt : x 0 < (s).T + 3 * (s).o := by rarith [hx.2,w.grid.o]
  refine (w.delay hk le_rfl f paid.reg (s).T ⟨w.grid.T_pos.le,le_rfl⟩ _
    (w.tiny.fee_pos _).le (fun y hy _ => small y hy) _ (w.grid.J_sub hx) xt).trans ?_
  rw [← w.tiny.fee_add]
  exact w.tiny.mono (by rarith)

variable {e' : X → Mat4}
local notation "L'" => op p (i+1) e'

private lemma overlap (y : Y) :
    ∀ᶠ x in 𝓝 (tx 0 y), x 0 ∈ Ioo (-(s).o) (s).o :=
  (continuous_apply 0).continuousAt.eventually
    (Ioo_mem_nhds (by simpa using w.grid.o) (by simpa using w.grid.o))

variable (w' : Slot r B j M h u (i+1) e' m)

include w'

lemma join_signal (rf : Regular (s).I f) (rg : Regular (s).I g) :
    (s).Join ((L).signal f) ((L').signal g) := by
  intro y _
  filter_upwards [w.overlap y] with x hx
  have xt : (x + tx (s).T 0) ∈ slab (Ioo ((p).T-(p).o) ((p).T+(p).o)) := by
    change (x + tx (s).T 0 : X) 0 ∈ Ioo _ _
    rw [Pi.add_apply, tx_zero]
    exact ⟨by rarith [hx.1],by rarith [hx.2]⟩
  have xi : x ∈ slab (s).J := ⟨hx.1.le,by rarith [hx.2,w.grid.T_pos]⟩
  rw [w'.good.signal_start w.grid.toValid rg (w.grid.J_sub xi) (by rarith [hx.2,w.grid.o])]
  change 0 = sensor p i _ ((p).push i f _)
  rw [w.coeff.push.tail rf _ xt,map_zero]

lemma join_hom [FinitePropagation]
    (ha : (s).Join (L).a (L').a) (hb : (s).Join (L).b (L').b)
    (hf : Hom (s).toSpec L f) (hg : Hom (s).toSpec L' g)
    (init : state g 0 = (s).reset f) : (s).Join f g := by
  intro y hy
  let shift : X := tx (s).T 0
  have plus (z : Y) : tx 0 z + shift = tx (s).T z := by
    rw [show shift = tx (s).T 0 from rfl, ← tx_add, zero_add, add_zero]
  have z0 : tx 0 y ∈ slab (s).J := by simpa [slab] using w.grid.zero_mem_J
  have zT : tx 0 y + shift ∈ slab (s).J := by simpa [plus,slab] using w.grid.T_mem_J
  refine w'.good.eq_germ w.grid.toValid (hg.reg.cd isOpen_Ioo (m:=2) (w.grid.J_sub z0))
    (f' := fun x => f (x + shift)) ?_ ?_ ?_
  · exact (hf.reg.cd isOpen_Ioo (m:=2) (w.grid.J_sub zT)).comp _
      (f := (· + shift)) (contDiffAt_id.add contDiffAt_const)
  · filter_upwards [w.overlap y, ha y hy, hb y hy, w.join_signal w' hf.reg hg.reg y hy]
      with x hx ax bx sx
    have x0 : x ∈ slab (s).J := ⟨hx.1.le,by rarith [hx.2,w.grid.T_pos]⟩
    have xT : x + shift ∈ slab (s).J := by
      change (x + tx (s).T 0 : X) 0 ∈ Icc _ _
      rw [Pi.add_apply,tx_zero]
      exact ⟨by rarith [hx.1,w.grid.T_pos],by rarith [hx.2]⟩
    change _ = (L).a (x + shift) at ax
    change _ = (L).b (x + shift) at bx
    unfold WJ.j1
    rw [hom_eqn hg x0, add_sub_cancel_left, ax,bx, wavePrincipal_translate,
      grad_translate, hom_eqn hf xT, add_sub_cancel_left]
    exact sx
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hy)] with z hz
    rw [init]
    change (s).χ z • f _ = f (tx 0 z + shift) ∧
      (s).χ z • grad f (tx (s).T z) 0 = grad (fun x => f (x + shift)) (tx 0 z) 0
    rw [w.grid.idle z hz, one_smul, one_smul, grad_translate,plus]
    exact ⟨rfl,rfl⟩

end Slot

end Linear

/-! ## Reproduction -/

namespace Linear

lemma loosen {s : Spec} {L : Op Z} {m} {C C' R R' : ℝ}
    (est : Estimates s L m C R) (c : C ≤ C') (r : R ≤ R') :
    Estimates s L m C' R' where
  solve := est.solve
  estimate rf := (est.estimate rf).trans
    (mul_le_mul_of_nonneg_right r (add_nonneg (energy_nonneg ..) (full_nonneg ..)))
  low hu := (est.low hu).trans (mul_le_mul_of_nonneg_right c (energy_nonneg ..))
  triangular hu k hk := (est.triangular hu k hk).trans (add_le_add
    (mul_le_mul_of_nonneg_right c (energy_nonneg ..))
    (mul_le_mul_of_nonneg_right r (energy_nonneg ..)))
  interior out f rf z := (est.interior out f rf z).trans
    (mul_le_mul_of_nonneg_right r (Gauge.L_valid.norm_nonneg _))

def fee_out (h : ℝ) (E : ℕ) := fee h (E + 1)

section

variable {r : Rig P} {B : ℝ} {j E M : ℕ} {h : ℝ} {u : Load P}
  {i : ℕ} {e : X → Mat4} {m k : ℕ} {x : X}

local notation "s" => r.grid B
local notation "p" => r.plant j u
local notation "L" => op p i e

variable (r B j E) in
def Certified : Prop :=
  ∀ m ∈ Icc 10 j, ∀ M h u i e, Slot r B j M h u i e m →
    Estimates (s).toSpec (op (r.plant j u) i e) m E (fee h E)

lemma certified [Theory] (pr : Primed r B) (j : ℕ) :
    ∃ E ≥ 1, Certified r B j E := by
  suffices ∀ᶠ E in atTop, Certified r B j E from
    ((eventually_ge_atTop 1).and this).exists
  unfold Certified
  refine (eventually_all_finite (finite_Icc ..)).mpr ?_
  intro m hm
  obtain ⟨C,-,n,w⟩ := Theory.estimates Z _ pr.grid.toValid m hm.1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((3+(j:ℝ))*n))]
    with E ce ne M h u i e slot
  have t := slot.tiny
  have tp : 2 ≤ fee h (3+j) := t.fee_two.trans (t.mono (by rarith [Nat.cast_nonneg (α:=ℝ) j]))
  exact loosen (w _ tp _ slot.good) ce (by rw [← t.fee_pow]; exact t.mono ne)

lemma single (pr : Certified r B j E) (aw : Awake r B j M h)
    (c : Coeff p r.f i h M) : Single p i (fee_out h E) (h ^ M) := by
  intro m hm e he f rf
  have slot := aw _ _ c m hm e he
  have g := (pr m hm M h u i e slot).estimate rf
  rw [Linear.apply] at g
  exact g.trans (mul_le_mul_of_nonneg_right (slot.tiny.mono (by rarith))
    (add_nonneg (energy_nonneg ..) (full_nonneg ..)))

variable (r B j E M h u i e) in
structure Issued : Prop extends Slot r B j M h u i e j where
  estimates : Estimates (s).toSpec L j E (fee h E)
  out : Out (s).toSpec L

abbrev D := State Z

def selected (s₀ : Grid) (op : Op Z) (d : D) : X → Z :=
  Classical.epsilon fun f => Hom s₀.toSpec op f ∧ state f 0 = d

variable (r B) in
def rule : Rule P :=
  fun q i e d => (s).reset (selected s (op q i e) d)

local notation "next" => rule r B p i e

variable {f g : X → Z} {d : D}

namespace Issued

variable (w : Issued r B j E M h u i e)
include w

lemma solve (hd : GoodState d) :
    Hom (s).toSpec L (selected s L d) ∧ state (selected s L d) 0 = d :=
  Classical.epsilon_spec (w.estimates.solve d hd)

lemma good_state (hd : GoodState d) : GoodState (next d) :=
  w.grid.reset (w.solve hd).1.reg

lemma anchor {R} (rf : Regular (s).I f) (hd : GoodState d)
    (init : Agree (state f 0) d) (sob : Sob (s).foot (j-1) ((L).apply f) R) :
    energy j ((s).reset f - next d) ≤ fee h E * R := by
  obtain ⟨hu, eq⟩ := w.solve hd
  unfold rule
  rw [← w.grid.reset_sub rf hu.reg]
  refine (w.estimates.interior w.out _ (rf.sub hu.reg) ?_).trans ?_
  · rw [rf.state_sub hu.reg isOpen_Ioo w.grid.zero_mem_I, eq]
    intro y hy
    exact ⟨sub_eq_zero.mpr (init y hy).1, sub_eq_zero.mpr (init y hy).2⟩
  refine mul_le_mul_of_nonneg_left (Sob.le ?_) (w.tiny.fee_pos _).le
  refine sob.congr w.grid.foot_compact.measurableSet ?_
  intro x hx
  filter_upwards [w.grid.J_nhds (x:=x) hx.1] with y hy
  rw [w.good.apply_sub rf hu.reg (w.grid.J_sub hy), Pi.sub_apply,
    hu.eqn hy, Pi.zero_apply, sub_zero]

lemma residual (rf : Regular (s).I f) :
    energy j ((s).reset f - next (state f 0)) ≤
      fee_out h E * full (s).J (j-1) ((L).apply f) := by
  refine (w.anchor rf (w.grid.init rf) (fun _ _ => ⟨rfl,rfl⟩)
    (w.grid.sob (w.good.reg_apply rf) w.grid.foot_subset_slabReps _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((w.tiny.rate _).mul w.ramping.vol).le (full_nonneg ..)

lemma unique (hf : Hom (s).toSpec L f) : next (state f 0) = (s).reset f := by
  have e := w.residual hf.reg
  rw [hf.full_eq w.grid.toValid w.good, mul_zero] at e
  exact (sub_eq_zero.mp (((w.grid.reset hf.reg).sub
    (w.good_state (w.grid.init hf.reg))).eq_zero e)).symm

lemma price : fee h E ≤ fee_out h E := w.tiny.mono (by rarith)

lemma region_sub : (s).foot ⊆ region p :=
  fun _ hx => ⟨hx.1, (w.grid.foot_cyl hx).1⟩

lemma step : Step p i e next (fee_out h E) where
  good hd := w.good_state hd
  sub hd hd' := by
    obtain ⟨hf,h⟩ := w.solve hd
    obtain ⟨hg,h'⟩ := w.solve hd'
    have eq := w.unique (hf.sub hg w.grid.toValid w.good)
    rw [hf.reg.state_sub hg.reg isOpen_Ioo w.grid.zero_mem_I,h,h',
      w.grid.reset_sub hf.reg hg.reg] at eq
    exact eq
  smul hd c := by
    obtain ⟨hf,h⟩ := w.solve hd
    have eq := w.unique (hf.smul w.grid.toValid w.good c)
    rw [state_const_smul,h,Spec.reset_smul] at eq
    exact eq
  interior := by
    intro v d R rv hd ini sob
    rw [sub_zero, ← Linear.apply] at sob
    have sob' := Sob.subset (J := region p) sob w.region_sub
    rw [sub_zero,add_zero]
    exact (w.anchor rv hd ini sob').trans (mul_le_mul_of_nonneg_right w.price sob'.nonneg)
  residual rf := by
    unfold Plant.err
    rw [← Linear.apply]
    exact w.residual rf

lemma inject {K : ℕ} (rf : Regular (s).I f) (cg : ContDiff ℝ ∞ g)
    (err : Sob (s).foot (j-1) ((L).apply ((s).ramp • f) - g) (fee h (-K-E))) :
    Injects p i e next (fee_out h E) (h^K) g ((s).reset f) := by
  intro v d R rv hd init sob
  rw [← Linear.apply] at sob
  have sob' := Sob.subset (J := region p) sob w.region_sub
  have rr := (s).ramp_reg.smul rf
  have ms := w.grid.foot_compact.measurableSet
  have less := sob'.sub err ms
    (fun x hx => (w.grid.foot_nice (w.good.reg_apply rv) x hx).sub cg.contDiffAt)
    (fun x hx => (w.grid.foot_nice (w.good.reg_apply rr) x hx).sub cg.contDiffAt)
  have init' : Agree (state (v - (s).ramp • f) 0) d := by
    rwa [rv.state_sub rr isOpen_Ioo w.grid.zero_mem_I, w.grid.ramp_init, sub_zero]
  change energy j ((s).reset v - next d - (s).reset f) ≤ _
  rw [← w.grid.ramp_reset f, sub_right_comm, ← w.grid.reset_sub rv rr]
  refine (w.anchor (rv.sub rr) hd init' (less.congr ms ?_)).trans ?_
  · intro x hx
    filter_upwards [w.grid.J_nhds (x:=x) hx.1] with y hy
    rw [w.good.apply_sub rv rr (w.grid.J_sub hy), sub_sub_sub_cancel_right]
  rw [mul_add, ← w.tiny.fee_add, add_sub_cancel, fee_decay]
  exact add_le_add (mul_le_mul_of_nonneg_right w.price sob'.nonneg) le_rfl

lemma wave {a} (hf : Hom (s).toSpec L f)
    (low : energy j (state f 0) ≤ fee h a) :
    (s).Paid h j f (E+a) := by
  refine ⟨w.grid, w.tiny, hf.reg, (w.estimates.estimate hf.reg).trans ?_⟩
  rw [hf.full_eq w.grid.toValid w.good, add_zero, w.tiny.fee_add]
  exact mul_le_mul_of_nonneg_left low (w.tiny.fee_pos _).le

end Issued

variable (j E h) in
structure Buffered (d : D) (c : ℝ) : Prop where
  good : GoodState d
  bound : ∀ k ∈ Icc 5 j, energy k d ≤ c * fee h (E*k)

lemma buffered (t : Tiny h) (hd : GoodState d) (low : energy j d ≤ 1) :
    Buffered j E h d 1 := by
  refine ⟨hd, fun k hk => (hd.energy_mono hk.2).trans (low.trans ?_)⟩
  rw [one_mul, ← fee_zero h]
  exact t.mono (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma Issued.advance (w : Issued r B j E M h u i e) {c}
    (buf : Buffered j E h d c) (cn : 0 ≤ c) :
    Buffered j E h (next d) (c*(E+1)) := by
  refine ⟨w.good_state buf.good, fun k hk => ?_⟩
  obtain ⟨hf,eq⟩ := w.solve buf.good
  rcases hk.1.eq_or_lt with hk' | hk'
  · subst k
    refine (w.estimates.low hf).trans ?_
    rw [eq]
    rarith [Nat.cast_nonneg (α:=ℝ) E * buf.bound _ hk, cn * w.tiny.fee_pos (E*(5:ℕ))]
  refine (w.estimates.triangular hf k ⟨hk',hk.2⟩).trans ?_
  rw [eq]
  have shift : fee h E * fee h (E*((k-1:ℕ):ℝ)) = fee h (E*k) := by
    rw [← w.tiny.fee_add,Nat.cast_sub (by omega),Nat.cast_one]
    congr 1
    rarith
  have kh : k-1 ∈ Icc 5 j := ⟨by omega,(Nat.sub_le ..).trans hk.2⟩
  rarith [Nat.cast_nonneg (α:=ℝ) E * buf.bound k hk, w.tiny.fee_pos E * buf.bound _ kh,
    congrArg (c * ·) shift]

end

variable {r : Rig P} {B : ℝ} {j E K start limit N M : ℕ} {η Q h : ℝ}

def precision (j E K : ℕ) : ℝ := K + (E:ℝ) + j + 10
def envelope (j E start : ℕ) : ℝ := (E+1:ℝ)*(start+2) + (E:ℝ)*j

local notation "s" => r.grid B
local notation "A" => precision j E K
local notation "G" => envelope j E start
local notation "W" => ((E:ℝ) + G)
local notation "cost" => (W + 5)

lemma env_nn (j E start : ℕ) : 0 ≤ envelope j E start := by
  unfold envelope; positivity

lemma envelope_pow {i : ℕ} (t : Tiny h)
    (hi : (i:ℝ) ≤ (start+2:ℝ) * span h) (j E : ℕ) :
    (E+1:ℝ)^i * fee h ((E:ℝ)*j) ≤ fee h (envelope j E start) := by
  rw [envelope,t.fee_add]
  apply mul_le_mul_of_nonneg_right _ (t.fee_pos _).le
  have ep : (0:ℝ) ≤ E+1 := by positivity
  have e : (E+1:ℝ) ≤ Real.exp (E+1:ℝ) := by rarith [Real.add_one_le_exp (E+1:ℝ)]
  refine (pow_le_pow_left₀ ep e i).trans ?_
  rw [← Real.exp_nat_mul, fee, Real.rpow_def_of_pos t.pos]
  apply Real.exp_le_exp.mpr
  rw [span,Real.log_inv] at hi
  rarith [ep * hi]

variable (r B j E K start limit N M η Q h) in
structure Dial : Prop extends Primed r B where
  order : 50 ≤ j
  wide : cost + 30 ≤ limit
  slack : ∀ k : ℕ, k ≤ N+1 → η * k ≤ 1
  depth : N ≤ M
  accuracy : (K:ℝ)+E+W+20 ≤ M
  tiny : Tiny h
  cert : Certified r B j E
  run : Awake r B j M h
  scan : ∃ n ≤ M, (s).Scan Z j start A (E+1) cost η Q (N+1) n h

variable {u : Load P} {e : ℕ → X → Mat4} {g : X → Mat4} {l n : ℕ} {d : D}

local notation "p" => r.plant j u

variable (r B j E K start limit N M η Q h u e g l n d) in
structure Playback : Prop extends Dial r B j E K start limit N M η Q h where
  issue : ∀ i ∈ Icc l n, Issued r B j E M h u i (e i)
  scene : r.Scene B j u l n h η Q g
  join : ∀ i ∈ Ico l n, (s).Join ((p).base i) ((p).base (i+1))
  seam : ∀ i ∈ Ico l n, (s).Join (e i) (e (i+1))
  le : l ≤ n
  time : ((n-l:ℕ):ℝ) ≤ (start+1:ℝ) * span h
  good : GoodState d
  low : energy j d ≤ 1

local notation "tick" => (fun i => rule r B p i (e i))
local notation "op@" => (fun i => op p i (e i))
local notation "y" => orbit tick l d

lemma start_eq : y l = d := by
  cases l with
  | zero => rfl
  | succ l => rw [orbit,ite_eq_right]; omega

lemma next_eq {i} (hi : l ≤ i) : y (i+1) = tick i (y i) := by
  rw [orbit,ite_eq_left hi]

namespace Playback

variable (w : Playback r B j E K start limit N M η Q h u e g l n d) {i : ℕ}
include w

lemma first : l ∈ Icc l n := ⟨le_rfl,w.le⟩
lemma last : n ∈ Icc l n := ⟨w.le,le_rfl⟩

lemma bounded (hi : i ∈ Icc l (n+1)) :
    GoodState (y i) ∧ energy j (y i) ≤ fee h G := by
  have buf : Buffered j E h (y i) ((E+1:ℝ)^(i-l)) := by
    obtain ⟨il, ih⟩ := hi
    induction i, il using Nat.le_induction with
    | base =>
      rw [start_eq, Nat.sub_self,pow_zero]
      exact buffered w.tiny w.good w.low
    | succ i hli ih' =>
      rw [next_eq hli, show i+1-l = i-l+1 by omega,pow_succ]
      exact (w.issue i ⟨hli,Nat.le_of_succ_le_succ ih⟩).advance (ih' (by omega)) (by positivity)
  refine ⟨buf.good,(buf.bound j ⟨le_trans (by decide) w.order,le_rfl⟩).trans
    (envelope_pow w.tiny ?_ j E)⟩
  have b : ((i-l:ℕ):ℝ) ≤ ((n-l:ℕ):ℝ)+1 := by
    obtain ⟨_,h⟩ := hi
    exact_mod_cast (show i-l ≤ (n-l)+1 by omega)
  rarith [b,w.time,w.tiny.span]

lemma output : energy j (y (n+1)) ≤ (h^limit)⁻¹ := by
  rw [← w.tiny.fee_nat]
  exact (w.bounded (show n+1 ∈ Icc l (n+1) from
    ⟨w.le.trans (Nat.le_succ n),le_rfl⟩)).2.trans
    (w.tiny.mono (by rarith [w.wide,Nat.cast_nonneg (α:=ℝ) E]))

def trace (_w : Playback r B j E K start limit N M η Q h u e g l n d) (i : ℕ) : X → Z := selected s (op@ i) (y i)

lemma solves (hi : i ∈ Icc l n) :
    Hom (s).toSpec (op@ i) (w.trace i) ∧ state (w.trace i) 0 = y i :=
  (w.issue i hi).solve (w.bounded ⟨hi.1, Nat.le_succ_of_le hi.2⟩).1

lemma reset (hi : l ≤ i) : (s).reset (w.trace i) = y (i+1) := (next_eq hi).symm

lemma paid (hi : i ∈ Icc l n) : (s).Paid h j (w.trace i) W := by
  apply (w.issue i hi).wave (w.solves hi).1
  rw [(w.solves hi).2]
  exact (w.bounded ⟨hi.1,Nat.le_succ_of_le hi.2⟩).2

def trip : Grid.Chain Z where
  a i := (op@ i).a
  b i := (op@ i).b
  u := w.trace
  f i := (op@ i).signal (w.trace i)

lemma first_bound : (s).Paid h j (w.trace l) (E+1) := by
  refine ((w.issue l w.first).wave (a:=0) (w.solves w.first).1 ?_).up (by rarith)
  rw [(w.solves w.first).2,start_eq, fee_zero]
  exact w.low

lemma model_join (hi : i ∈ Ico l n) : (s).Join ((p).a i) ((p).a (i+1)) :=
  fun z hz => (w.join i hi z hz).mono fun _ he =>
    congrArg (fun x => Rig.inverse r.H (x,0)) he

lemma join_a (hi : i ∈ Ico l n) : (s).Join (op@ i).a (op@ (i+1)).a :=
  fun z hz => (w.model_join hi z hz).add (w.seam i hi z hz)

lemma join_b (hi : i ∈ Ico l n) : (s).Join (op@ i).b (op@ (i+1)).b :=
  fun z hz => (w.join i hi z hz).mono fun _ he =>
    congrArg (Parts.field r.H ∘ Parts.blank) he

lemma cell (hi : i ∈ Icc l n) : (s).CellOK j h cost g w.trip i where
  low_a := (w.issue i hi).low_a (by decide) (le_trans (by decide) w.order)
  low_b := (w.issue i hi).low_b (by decide)
  symm x hx := (w.issue i hi).symm x (w.grid.J_sub hx)
  close := (w.issue i hi).aligned w.scene hi
  equation _ hx := hom_eqn (w.solves hi).1 hx
  bound := (w.paid hi).cost.pay (by rarith)

lemma train [FinitePropagation] : (s).Train j l n h (E+1) cost g w.trip where
  a := ⟨fun i hi => (w.issue i hi).reg_a, fun _ hi => w.join_a hi⟩
  b := ⟨fun i hi => (w.issue i hi).good.reg_b, fun _ hi => w.join_b hi⟩
  cells _ hi := w.cell hi
  init := w.first_bound.le
  u := by
    refine ⟨fun _ hi => (w.paid hi).reg,fun i hi => ?_⟩
    have left := Ico_subset_Icc_self hi
    have right : i+1 ∈ Icc l n := ⟨Nat.le_succ_of_le hi.1, hi.2⟩
    exact (w.issue i left).join_hom (w.issue _ right).toSlot (w.join_a hi) (w.join_b hi)
      (w.solves left).1 (w.solves right).1 ((w.solves right).2.trans (w.reset hi.1).symm)
  f := by
    refine ⟨fun i hi => (w.issue i hi).good.reg (w.paid hi).reg,fun i hi => ?_⟩
    have left := Ico_subset_Icc_self hi
    have right : i+1 ∈ Icc l n := ⟨Nat.le_succ_of_le hi.1,hi.2⟩
    exact (w.issue i left).join_signal (w.issue _ right).toSlot (w.paid left).reg (w.paid right).reg

omit w in
lemma cost_big (j E start : ℕ) : 1 < (E : ℝ) + envelope j E start + 5 := by
  rarith [env_nn j E start, Nat.cast_nonneg (α:=ℝ) E]

lemma typed {m} (hm : m ≤ M) : (s).Typed j l n h cost m w.trip (p).a where
  model := ⟨fun i hi => (w.issue i hi).paint_a.reg, fun _ hi => w.model_join hi⟩
  err i hi := by
    beta_reduce
    rw [show w.trip.a i - (p).a i = e i from add_sub_cancel_left ..]
    exact (w.issue i hi).paid.cost.pay (neg_le_neg (Nat.cast_le.mpr hm))
  a i hi := (((w.issue i hi).paint_a.sharp w.grid).lower hm).up w.tiny (cost_big ..).le
  b i hi := (((w.issue i hi).paint_b.sharp w.grid).lower hm).up w.tiny (cost_big ..).le
  f i hi := (((w.issue i hi).signal_sharp (w.paid hi)).lower hm).up w.tiny (by rarith)

lemma reproduce [FinitePropagation] (time : start * span h ≤ ((n-l:ℕ):ℝ)) :
    ∃ f, Pulse p f ∧ PulseBound h f limit N ∧
      Injects p n (e n) (tick n) (fee_out h E) (h^K) f (y (n+1)) := by
  obtain ⟨m,hm,scan⟩ := w.scan
  have dur : Grid.Duration start h l n := ⟨w.le,time,w.time⟩
  obtain ⟨v,cv,sv,error⟩ :=
    (scan l n g w.trip dur w.scene.rays w.train).1 _ (w.typed hm)
  have nice : High.Nice (slab (s).J) v := fun _ _ => cv.contDiffAt
  have sharp : (s).Sharp h (cost+21) (N+1) v := fun k hk x _ =>
    (sv k hk x).trans (w.tiny.mono (by rarith [w.slack k hk]))
  have q := w.issue n w.last
  have smooth := w.grid.pulse_cd q.regular nice
  refine ⟨(s).kick (model p n) v, ⟨smooth,fun _ => w.grid.pulse_supp⟩, ?_, ?_⟩
  · intro k hk x
    rw [← w.tiny.fee_nat,Nat.cast_add]
    refine ((q.ramping.lower w.depth).pulse_bound q.regular (q.sharp.lower w.depth)
      nice sharp k hk x).trans (w.tiny.mono (by rarith [w.wide]))
  · rw [← w.reset w.le]
    apply q.inject (w.paid w.last).reg smooth
    have three : 3 ≤ j-1 := by have := w.order; omega
    have pitch := (q.ramping.lower q.le_depth).pitch three (by omega)
      q.good (w.solves w.last).1 (w.paid w.last) q.regular
      (q.sharp.lower q.le_depth) q.err cv error
    refine pitch.mono (w.tiny.mono ?_)
    unfold precision
    fee_arith [w.accuracy,Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le j 1)]

end Playback

lemma Dial.finish [FinitePropagation] (w : Dial r B j E K start limit N M η Q h) {a b}
    (st : SetUp p r.f a b e h M) (geo : Geometry p r.f a b h η Q) :
    (∀ i ∈ Icc a b, Single p i ((h^(E+1))⁻¹) (h^M) ∧
      Step p i (e i) (tick i) ((h^(E+1))⁻¹)) ∧
    Descent p a b e tick h (E+1) K start limit N := by
  obtain ⟨g, sc⟩ := w.scene geo
  have level : j ∈ Icc 10 j := ⟨le_trans (by decide) w.order,le_rfl⟩
  have issues (i) (hi : i ∈ Icc a b) : Issued r B j E M h u i (e i) := by
    have slot := w.run _ _ (st.coeff i hi) j level (e i) (st.pert i hi)
    exact ⟨slot, w.cert j level M h u i _ slot, slot.out sc hi⟩
  have eq : (h^(E+1))⁻¹ = fee_out h E := by
    rw [← w.tiny.fee_nat,Nat.cast_add,Nat.cast_one,fee_out]
  constructor
  · rw [eq]
    exact fun i hi => ⟨single w.cert w.run (st.coeff i hi), (issues i hi).step⟩
  intro n hn l hl d hd low time
  have sub := Icc_subset_Icc hl.1 hn.2
  have seam := Ico_subset_Ico hl.1 hn.2
  have pass : Playback r B j E K start limit N M η Q h u e g l n d := {
    toDial := w
    issue := fun i hi => issues i (sub hi)
    scene := ⟨w.grid.restrict sc.rays hl.1 hn.2, fun i hi => sc.ref i (sub hi)⟩
    join := fun i hi => w.join (st.seam i (seam hi))
    seam := fun i hi => w.join (st.seam_pert i (seam hi))
    le := hl.2
    time := time
    good := hd
    low := low }
  rw [eq]
  exact ⟨pass.output, pass.reproduce⟩

end Linear

@[expose] public def Reproduction (r : Rig P) (j : ℕ) : Prop :=
  ∃ (E : ℕ) (rule : Rule P), ∀ K : ℕ, ∃ start ≥ 1, ∃ limit, ∀ N,
    ∃ η ∈ Ioc 0 1, ∀ Q > 0, ∃ M,
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, Model s r.H r.χ j → ∀ a b p,
    SetUp s r.f a b p h M → Geometry s r.f a b h η Q →
    let step := fun i => rule s i (p i)
    (∀ i ∈ Icc a b, Single s i ((h^E)⁻¹) (h^M) ∧ Step s i (p i) (step i) ((h^E)⁻¹)) ∧
    Descent s a b p step h E K start limit N

open Linear in
public theorem reproduction [Theory] [FinitePropagation] [High.Theory] {r : Rig P} (ok : r.Ok) :
    ∀ᶠ j in atTop, Reproduction r j := by
  obtain ⟨B,pr⟩ := (prime ok).exists
  filter_upwards [pr.grid.scanner Z, eventually_ge_atTop 50] with j scanner order
  obtain ⟨E, -, cert⟩ := certified pr j
  refine ⟨E+1, rule r B, fun K => ?_⟩
  obtain ⟨start, two, request⟩ := scanner (precision j E K) (by unfold precision; positivity)
    ((E:ℝ)+1) (by positivity)
  let W := E + envelope j E start
  have pos : 0 < W+5 := zero_lt_one.trans (Playback.cost_big ..)
  obtain ⟨limit,wide⟩ := exists_nat_gt (W+5+30)
  refine ⟨start, le_trans (by decide) two, limit, fun N => ?_⟩
  let η : ℝ := (N+1:ℝ)⁻¹
  have ep : η ∈ Ioc 0 1 :=
    ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (by rarith [Nat.cast_nonneg (α:=ℝ) N])⟩
  have slack (k : ℕ) (hk : k ≤ N+1) : η*k ≤ 1 :=
    (inv_mul_le_one₀ (by positivity)).mpr (by exact_mod_cast hk)
  refine ⟨η, ep, fun Q qp => ?_⟩
  obtain ⟨n,rn⟩ := request _ pos η ep Q qp (N+1)
  obtain ⟨m,acc⟩ := exists_nat_gt ((K:ℝ)+E+W+20)
  let M := m + n + j + N
  use M
  filter_upwards [rn, pr.awake j order M (by unfold M; omega), tiny] with h scan aw t
  intro s model
  obtain ⟨u,rfl⟩ := r.complete model
  have w : Dial r B j E K start limit N M η Q h := {
    toPrimed := pr
    order := order
    wide := wide.le
    slack := slack
    depth := Nat.le_add_left ..
    accuracy := acc.le.trans (Nat.cast_le.mpr (by unfold M; omega))
    tiny := t
    cert := cert
    run := aw
    scan := ⟨n, by unfold M; omega, scan⟩ }
  exact fun _ _ _ => w.finish

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run
