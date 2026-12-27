module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis.LiftPad
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Jet conventions and reaches on a stadium

Bundles estimates at the degrees occurring in the argument, fixes rotations,
and prepares the space of local tests for padding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis

open DivTable Propagation Scene PowerSeries
open Filter Metric
open Real (exp)
open scoped Classical

variable {T : Tower} {S : DivTable T} {n : ℕ+}
  {C : Scene T} {M : C.Mark S} {σ : Emb} {L : Link T C.τ σ}
  {D : Stadium M} {hs : L.Sync S}

lemma product_bound {x y A B U : ℝ} (hx : x ≤ exp A) (hy : y ≤ exp B)
    (hy0 : 0 ≤ y) (h : A+B ≤ U) : x*y ≤ exp U :=
  (mul_le_mul hx hy hy0 (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h)

lemma both {x y A B U : ℝ} (hx : x ≤ exp A) (hy : y ≤ exp B)
    (hx' : A+1 ≤ U) (hy' : B+1 ≤ U) : x+y ≤ exp U := by
  have hx'' := hx.trans (Real.exp_le_exp.mpr (show A ≤ U-1 by linarith))
  have hy'' := hy.trans (Real.exp_le_exp.mpr (show B ≤ U-1 by linarith))
  calc
    _ ≤ 2 * exp (U-1) := by linarith
    _ ≤ exp U := product_bound (A:=1) (by linarith [Real.add_one_le_exp 1]) le_rfl
      (Real.exp_pos _).le (by linarith)

def peel (σ : Emb) (a : S.Index n) := expand a.mult a.pos.ne' (Δ S σ n)⁻¹

lemma wrap_peel (σ : Emb) (a : S.Index n) : wrap σ a * peel σ a = 1 := by
  rw [wrap, peel, ← map_mul, PowerSeries.mul_inv_cancel, map_one]
  exact (isUnit_iff_constantCoeff.mp ((unitF σ).pow _)).ne_zero

def Degree (d m i : ℕ) : Prop := i=d ∨ i=2*m ∨ i=2*d

/-- Quantitative setup at a selection of degrees.

`R` is the lens radius. `loss` is the **gain** (negative cost) furnished by a lens;
`B` absorbs various log-costs individually. Big enough for grid sizes and row counts
as well as analytic expenses; all uniform in the number of *words*.
-/
structure Run (D : Stadium M) (hs : L.Sync S) (n : ℕ+) where
  d : ℕ
  m : ℕ
  B : ℝ
  unit : 1 ≤ B
  loss : ℝ
  R : ℝ
  radius : 0 ≤ R
  manual : Recipe S σ n
  mid : 2 * manual.b ≤ m
  late : 2*m ≤ d
  slot : shift S n ≤ d
  recipeCost : manual.norm ≤ exp B
  probe {i} (hi : Degree d m i) (φ : Form C S i) {H E : ℝ} :
    φ.Ready D m R H E → Display φ (max (H-loss) E + B)
  screen {i} (hi : Degree d m i) (φ : Form C S i) {H : ℝ} (hd : Display φ H)
    (a) (x) (hx : x ∈ M.disk) : ‖φ.t (M.d a x)‖ ≤ exp (H+B)
  amp {i} (hi : Degree d m i) (G : Ride C L n) (z : S.Mon n i → ℂ)
    (y) (hy : C.foot y ∈ D.safe) : ‖(G.form hs z).f y‖ ≤ exp B * ‖z‖
  print {i} (hi : Degree d m i) (G : Ride C L n) (z : S.Mon n i → ℂ)
    (a) (x) (hx : x ∈ M.disk) : ‖(G.form hs z).t (M.d a x)‖ ≤ exp B * ‖z‖
  fare (a : S.Index n) (q : ℕ) (hq : q ≤ a.mult*(d+m+shift S n)) : ((M.r/2)^q)⁻¹ ≤ exp B
  size (a : S.Index n) : (↑(a.mult*(d+m+shift S n)) : ℝ) + 1 ≤ exp B
  height (a : S.Index n) : (a.mult : ℝ) ≤ exp B
  peelCost (a : S.Index n) (q : ℕ) (hq : q ≤ a.mult*(d+m+shift S n)) :
    ‖(peel σ a).coeff q‖ ≤ exp B

namespace Run

variable (r : Run D hs n)

def N := r.d + r.m + shift S n

def prefixLen := r.d - 2*r.m

lemma aligned (_r : Run D hs n) : Aligned M L := ⟨D.radial, hs⟩

include r

lemma rotation (a : S.Index n) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ {i} (G : Ride C L n), G.Hits M a → ∀ z : S.Mon n i → ℂ,
        rescale u (taylor 0 ((G.form hs z).t ∘ M.d a.base)) = a.read S σ z := by
  obtain ⟨G, hG⟩ := Ride.thru r.aligned a
  obtain ⟨u, hu, e⟩ := G.rescaled r.aligned hG
  refine ⟨u⁻¹, by simp [hu], ?_⟩
  intro i H hH z
  rw [H.unique G hH hG]
  change rescale u⁻¹ (taylor 0 (G.printRef _ ∘ _)) = _
  rw [e, rescale_rescale, mul_inv_cancel₀ (by simp [← norm_ne_zero_iff, hu])]
  simp
  rfl

def spin (a : S.Index n) (f : ℂ → ℂ) :=
  rescale (r.rotation a).choose (taylor 0 f)

lemma spin_norm (a : S.Index n) (f : ℂ → ℂ) (q) :
    ‖(r.spin a f).coeff q‖ = ‖(taylor 0 f).coeff q‖ :=
  Propagation.coeff_rescale (r.rotation a).choose_spec.1 _ _

lemma spin_one (a : S.Index n) : r.spin a 1 = 1 := by simp [spin]

lemma spin_zero (a : S.Index n) : r.spin a 0 = 0 := by simp [spin]

variable {f g : ℂ → ℂ}

lemma spin_add (a : S.Index n) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    r.spin a (f+g) = r.spin a f + r.spin a g := by rw [spin, taylor_add hf hg, map_add]; rfl

lemma spin_sub (a : S.Index n) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    r.spin a (f-g) = r.spin a f - r.spin a g := by
  rw [eq_sub_iff_add_eq, ← r.spin_add a (hf.sub hg) hg, sub_add_cancel]

lemma spin_mul (a : S.Index n) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    r.spin a (f*g) = r.spin a f * r.spin a g := by rw [spin, taylor_mul hf hg, map_mul]; rfl

lemma spin_smul (a : S.Index n) (z : ℂ) (hf : AnalyticAt ℂ f 0) :
    r.spin a (z • f) = z • r.spin a f := by
  change r.spin a ((fun _ => z)*f) = _
  rw [r.spin_mul a analyticAt_const hf, spin, taylor_const]
  rw [smul_eq_C_mul]
  congr 1
  ext q
  rw [PowerSeries.coeff_rescale, coeff_C]
  split <;> simp_all

lemma spin_eq {f g : ℂ → ℂ} (a : S.Index n) (h : Set.EqOn f g M.disk) :
    r.spin a f = r.spin a g :=
  congrArg (rescale _) (taylor_congr (h.eventuallyEq_of_mem (closedBall_mem_nhds _ (half_pos M.pos))))

lemma spin_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f M.disk)
    {H : ℝ} (bound : ∀ x ∈ M.disk, ‖f x‖ ≤ exp H)
    (a : S.Index n) (q : ℕ) (hq : q ≤ a.mult*r.N) :
    ‖(r.spin a f).coeff q‖ ≤ exp (H+r.B) := by
  rw [spin_norm]
  refine (norm_coeff_taylor (half_pos M.pos) hf bound _).trans ?_
  rw [div_eq_mul_inv, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (r.fare a q hq) (Real.exp_pos _).le

def path (_r : Run D hs n) (l : C.Word) (a : S.Index n) := C.act l ∘ M.d a.base

lemma path_mem {l : C.Word} (hl : l.length ≤ r.R)
    (a : S.Index n) {x} (hx : x ∈ M.disk) :
    r.path l a x ∈ C.explore r.R :=
  ⟨l, hl, _, rfl, .inl (M.core _ (disk_sub M hx))⟩

lemma path_loc {l : C.Word} (hl : l.length ≤ r.R)
    (a : S.Index n) {i} {φ : Form C S i} (h : φ.Local r.R) :
    AnalyticOnNhd ℂ (φ.t ∘ r.path l a) M.disk := by
  intro x hx
  refine h.ant (C.plot_act l (M.plot a.base)) x (disk_sub M hx) (r.path_mem hl a hx) ?_
  rw [Function.comp_apply, Form.foot_act]
  exact (D.radial _ _ (disk_sub M hx)).1

lemma path_bob {l : C.Word} (hl : l.length ≤ r.R)
    (a : S.Index n) {V f} (h : C.Bobbin r.R V f) :
    AnalyticOnNhd ℂ (f ∘ r.path l a) M.disk :=
  fun x hx => h.an (C.plot_act l (M.plot a.base)) x (disk_sub M hx) (r.path_mem hl a hx)

lemma path_reads {G : Ride C L n} {l : C.Word} {a : S.Index n}
    (h : (G.move l).Hits M a) {i} (z : S.Mon n i → ℂ) :
    r.spin a ((G.form hs z).t ∘ r.path l a) = a.read S σ z :=
  (r.rotation a).choose_spec.2 (G.move l) h z

lemma path_form (G : Ride C L n) (l : C.Word) (a : S.Index n)
    {i} (z : S.Mon n i → ℂ) :
    AnalyticOnNhd ℂ ((G.form hs z).t ∘ r.path l a) M.disk :=
  ((G.move l).anRef r.aligned (S.sections σ z) _).mono (disk_sub M)

lemma path_cost (G : Ride C L n) (l : C.Word) (a : S.Index n)
    {i} (hi : Degree r.d r.m i) (z : S.Mon n i → ℂ)
    {H : ℝ} (h : ‖z‖ ≤ exp H) (x) (hx : x ∈ M.disk) :
    ‖((G.form hs z).t ∘ r.path l a) x‖ ≤ exp (H+r.B) :=
  (r.print hi (G.move l) z a.base x hx).trans
    (product_bound le_rfl h (norm_nonneg _) (by linarith))

variable (G : Ride C L n)

def Paths (a : S.Index n) :=
  {l : C.Word // l.length ≤ r.R ∧ (G.move l).Hits M a}

instance (a : S.Index n) : Fintype (r.Paths G a) := by
  let Y := Σ i : Fin (⌊r.R⌋₊+1), List.Vector C.moves i.val
  let enc (p : r.Paths G a) : Y :=
    ⟨⟨p.val.length, Nat.lt_succ_of_le (Nat.le_floor p.prop.1)⟩, p.val, rfl⟩
  letI : Fintype C.moves := Fintype.ofFinite _
  exact Fintype.ofInjective enc fun _ _ h =>
    Subtype.ext (congrArg (fun y : Y => y.2.toList) h)

abbrev Ports := Σ a, r.Paths G a

def jets (f : C.D → ℂ) (p : r.Ports G) :=
  r.spin p.1 (f ∘ r.path p.2.val p.1)

abbrev Safe :=
  {x : C.D // x ∈ C.explore r.R ∧ C.foot x ∈ D.safe}

def token (f : C.D → ℂ) (x : r.Safe) : ℂ :=
  ↑(exp (-r.loss)) * f x.val

def tests : Submodule ℂ ((r.Ports G → ℂ⟦X⟧) ×
    lp (fun _ : r.Safe => ℂ) ⊤) where
  carrier := { x | ∃ φ : Form C S (2*r.m), φ.Local r.R ∧
    x.1 = r.jets G φ.t ∧ ∀ y, x.2 y = r.token φ.f y }
  zero_mem' := by
    refine ⟨⟨0, 0, by simp⟩, ⟨fun _ _ _ _ _ => analyticAt_const, fun _ _ _ _ _ => analyticAt_const⟩,
      funext fun p => (r.spin_zero p.1).symm, ?_⟩
    intro; rw [token]; simp
  add_mem' := by
    rintro x y ⟨φ, hφ, uφ, vφ⟩ ⟨ψ, hψ, uψ, vψ⟩
    refine ⟨⟨φ.f + ψ.f, φ.t + ψ.t, fun x h h' => by simp [φ.glue x h h', ψ.glue x h h', mul_add]⟩,
      ⟨fun hp x hx h h' => (hφ.anf hp x hx h h').add (hψ.anf hp x hx h h'),
       fun hp x hx h h' => (hφ.ant hp x hx h h').add (hψ.ant hp x hx h h')⟩,
      funext fun p => ?_, fun z => ?_⟩
    · rw [Prod.fst_add, uφ, uψ]
      exact (r.spin_add p.1
        (r.path_loc p.2.prop.1 p.1 hφ _ (disk_zero M))
        (r.path_loc p.2.prop.1 p.1 hψ _ (disk_zero M))).symm
    · change x.2 z + y.2 z = _
      rw [vφ, vψ]
      simp [token, mul_add]
  smul_mem' := by
    rintro c x ⟨φ, hφ, uφ, vφ⟩
    refine ⟨⟨c • φ.f, c • φ.t, fun x h h' => by simp [φ.glue x h h', mul_left_comm]⟩,
      ⟨fun hp x hx h h' => analyticAt_const.mul (hφ.anf hp x hx h h'),
       fun hp x hx h h' => analyticAt_const.mul (hφ.ant hp x hx h h')⟩,
      funext fun p => ?_, fun z => ?_⟩
    · rw [Prod.smul_fst, uφ]
      exact (r.spin_smul p.1 c (r.path_loc p.2.prop.1 p.1 hφ _ (disk_zero M))).symm
    · change c * x.2 z = _
      rw [vφ]
      simp [token, mul_left_comm]

lemma token_norm (f : C.D → ℂ) (x : r.Safe) :
    ‖r.token f x‖ = exp (-r.loss) * ‖f x.val‖ := by
  rw [token, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma mem_tests {φ : Form C S (2*r.m)} (h : φ.Local r.R) {H : ℝ}
    (bound : ∀ x ∈ C.explore r.R, C.foot x ∈ D.safe → ‖φ.f x‖ ≤ exp H) :
    ∃ y, (r.jets G φ.t, y) ∈ r.tests G ∧ ‖y‖ ≤ exp (H-r.loss) := by
  have hb (x : r.Safe) : ‖r.token φ.f x‖ ≤ exp (H-r.loss) := by
    rw [token_norm]
    exact product_bound le_rfl (bound _ x.prop.1 x.prop.2) (norm_nonneg _) (by linarith)
  exact ⟨⟨_, memℓp_infty ⟨_, Set.forall_mem_range.mpr hb⟩⟩, ⟨φ, h, rfl, fun _ => rfl⟩,
    lp.norm_le_of_forall_le (Real.exp_pos _).le hb⟩

end Run

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis
