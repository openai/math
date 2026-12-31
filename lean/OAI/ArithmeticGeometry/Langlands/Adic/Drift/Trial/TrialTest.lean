module

public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.JensenTest.AC
import OAI.NumberTheory.Langlands.Mean.Tight

/-!
# Trial as a Jensen test

Take a trial with its Jensen data on the drift tower. Regard the three
parts of the experiment (center, terminal and outer samples) as one space.
The resulting comparison is a JensenTest with `AC` for analytic functions
pulled back from the tower.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic.Drift.Trial

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {d : Drift p} (q : d.Trial)

def η : ℝ := (q.denom : ℝ)⁻¹

theorem denom_pos : 0 < q.denom := lt_of_lt_of_le (by decide) q.denom_ge

theorem eta_mem : q.η ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (Nat.cast_pos.mpr q.denom_pos), inv_le_one_of_one_le₀ (by
    exact_mod_cast q.denom_pos)⟩

def ν : Mean q.U := q.jensen.choose

def μ : Mean d.T.X := q.jensen.choose_spec.choose

abbrev Ω := Unit ⊕ q.U ⊕ d.T.X

def pt : q.Ω → d.T.X := Sum.elim (fun _ => q.c) (Sum.elim Subtype.val id)

def J : JensenTest q.Ω := JensenTest.three q.eta_mem q.ν q.μ

def τ : q.Ω → ℝ := JensenTest.amp q.η

lemma scale : q.J.Scale q.τ := JensenTest.scale_amp ..

lemma continuous_pt : Continuous q.pt := continuous_const.sumElim
  (continuous_subtype_val.sumElim continuous_id)

lemma tau_lc : IsLocallyConstant q.τ := by
  let π : q.Ω → Unit ⊕ Unit ⊕ Unit :=
    Sum.elim Sum.inl (Sum.elim (fun _ => .inr (.inl ())) (fun _ => .inr (.inr ())))
  have h : Continuous π :=
    continuous_inl.sumElim (continuous_const.sumElim continuous_const)
  rw [show q.τ = JensenTest.amp q.η ∘ π from funext fun i => by
    rcases i with _|(_|_) <;> rfl]
  exact (IsLocallyConstant.of_discrete _).comp_continuous h

def R : Subalgebra (Cp p) (q.Ω → Cp p) :=
  d.T.R.map (AlgHom.pi (fun i => Pi.evalAlgHom (Cp p) _ (q.pt i)))

lemma mem {f : d.T.X → Cp p} (hf : f ∈ d.T.R) : (fun i => f (q.pt i)) ∈ q.R :=
  ⟨_, hf, rfl⟩

lemma ac : q.J.AC q.R where
  tight := by
    have h : q.μ.Tight := q.jensen.choose_spec.choose_spec.1
    have : CompactSpace q.U := isCompact_iff_compactSpace.mp q.compact
    exact (h.map (continuous_inr.comp continuous_inr)).mix
      ((Mean.tight_of_compactSpace q.ν).map (continuous_inr.comp continuous_inl))
      ⟨q.eta_mem.1.le, q.eta_mem.2⟩
  lc := by
    rintro _ ⟨a,b,h⟩
    rw [funext h]
    exact q.tau_lc.comp (fun x => a + b * x)
  bounded := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨C,hC⟩ := d.T.bdd hf
    exact .of_norm_le fun i => hC (q.pt i)
  continuous := by
    rintro _ ⟨f,hf,rfl⟩
    exact (d.T.uc hf).continuous.comp q.continuous_pt
  log_mean := by
    rintro _ ⟨f,hf,rfl⟩ g hg hm
    have J0 : d.T.IsJensen q.c q.U q.η q.ν q.μ := q.jensen.choose_spec.choose_spec.2
    let k := -(Real.log p)⁻¹
    let cost (x : q.Ω) := k * g x
    have hc : HasBound cost := (.mul (.const k) hg)
    have eq (y : ℝ) : pRad p (k * y) = Real.exp y := by
      convert pRad_log p (Real.exp_pos y) using 2
      rw [Real.log_exp]
      unfold k
      ring
    have h x : Deep p (f (q.pt x)) (cost x) :=
      (hm x).trans_eq (eq _).symm
    let T : q.U → q.Ω := Sum.inr ∘ Sum.inl
    let O : d.T.X → q.Ω := Sum.inr ∘ Sum.inr
    have h0 := J0 f hf (hc.comp T) (hc.comp O) (fun y => h (T y)) (fun y => h (O y))
    rw [add_comm] at h0
    change Deep p _ (q.J.source (fun x => k * g x)) at h0
    rw [Mean.const_mul, Deep, eq] at h0
    exact h0

end OAI.ArithmeticGeometry.Langlands.Adic.Drift.Trial
