module

public import OAI.NumberTheory.Langlands.FiniteRS.Convergence
public import OAI.RepresentationTheory.Langlands.Mirabolic.RS
public import OAI.NumberTheory.Langlands.BZ.ExponentBound
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.FiniteRS.Tiny
import OAI.NumberTheory.Langlands.BinaryDiagramInvolution
import OAI.NumberTheory.Langlands.BZ.WhScale
import OAI.NumberTheory.Langlands.BZ.Model

/-! # Integral results for generic pairs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ}

/-- Inputs for the analytic part (continuation and uniqueness of the ratio). -/
class Analysis : Prop where
  gk : GK.Theory
  unique : Mirabolic.Uniqueness
  embed : Mirabolic.EmbeddingTheory
  sum : SumTheory
  exp : AllExponentBound
  basic : AllBasicTheory
  fourier (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] : Fourier K
  jacobian (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] : Jacobian K


attribute [scoped instance low] Analysis.gk Analysis.unique Analysis.embed Analysis.sum
  Analysis.exp Analysis.basic Analysis.fourier Analysis.jacobian

/-- Generic irreducible with respect to a fixed character. -/
structure Generic (ψ : AddCharacter K) (π : SmRep (MGL m K)) : Prop where
  char : ψ ≠ 1
  irred : π.Irred
  wh : wh ψ π ≠ ⊥

section
variable [MeasurableSpace K]

structure Good (ψ : AddCharacter K) (π : SmRep (MGL (m+d) K))
    (τ : SmRep (MGL m K)) (μ : Measure (MGL m K)) : Prop where
  pos : 0 < m
  left : Generic ψ π
  right : Generic ψ⁻¹ τ
  measure : IsMeasure μ

end

section Generic

lemma generic_rep {x : Irr K} (hx : x.Generic) {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (h : x.rank = m) : Generic ψ (x.repAt h) :=
  ⟨hψ,x.irred_repAt _,(Irr.generic_iff_at hψ h).mp hx⟩


variable {ψ : AddCharacter K} {σ : SmRep (MGL m K)}

omit [LocalFld K] [IsUltrametricDist K] in
lemma Generic.exists_wh (g : Generic ψ σ) : ∃ L : BZ.wh ψ σ, L ≠ 0 :=
  wh_ne_bot_iff_exists.mp g.wh

variable [Analysis]

lemma Generic.adm (g : Generic ψ σ) : σ.Admissible :=
  BasicTheory.admissible g.irred

lemma Generic.model (g : Generic ψ σ) {L : BZ.wh ψ σ} (hL : L ≠ 0)
    {W} (hw : W ∈ Whittaker ψ σ) : ∃ v, whFn L v = W :=
  exists_whFn g.irred g.adm g.char hL hw

lemma Generic.small (g : Generic ψ σ) : Mirabolic.WhSmall ψ σ := by
  intro L M h
  obtain ⟨c,hc⟩ := GK.Theory.wh_unique g.irred g.adm g.char L.property
    (fun e => h (Subtype.ext e)) M.property
  exact ⟨c,Subtype.ext hc⟩

lemma Generic.exps (g : Generic ψ σ) : Mirabolic.FiniteExps σ := by
  intro a b h _
  obtain ⟨_,hc⟩ := blocks_bound (Irr.ofRep σ)
  obtain ⟨p,hp,he,_⟩ := aeval_jacquet_bound _ _ h g.irred _ hc
  exact ⟨p,hp.ne_zero,he⟩

end Generic


variable [Analysis] [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}
variable {ψ : AddCharacter K} {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
  {W : MGL (m+d) K → ℂ} {W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}

lemma Tests.hat (t : Tests ψ π τ W W' Φ) (hψ : ψ ≠ 1) :
    Tests ψ π τ W W' (ψ.fourierVec Φ) :=
  ⟨t.hw,t.hw',sb_hat hψ t.sb⟩

omit [LocalFld K] [Analysis] [IsUltrametricDist K] [BorelSpace K] in
lemma Good.char (g : Good ψ π τ μ) : ψ ≠ 1 :=
  g.left.char

namespace Good

lemma test (g : Good ψ π τ μ) : ∃ W W' Φ, Tests ψ π τ W W' Φ ∧ primalZ μ W W' Φ = 1 := by
  obtain ⟨_,hL⟩ := g.left.exists_wh
  obtain ⟨_,hM⟩ := g.right.exists_wh
  exact primal_one g.pos g.char hL hM g.measure

lemma reg_left (g : Good ψ π τ μ) :
    ∀ᶠ s in leftHalf, ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ → primalZ μ W W' Φ ∈ Mer.Reg s := by
  obtain ⟨_,hb⟩ := exists_growth g.left.irred m
  obtain ⟨_,hc⟩ := exists_growth g.right.irred m
  obtain ⟨L,h⟩ := primal_continue g.measure g.char hb hc
  exact (eventually_left L).mono fun _ hs _ _ _ t => (h t (.inl le_rfl)).2.1 _ hs.le


lemma primal_value (g : Good ψ π τ μ) (t : Tests ψ π τ W W' Φ)
    {b c} (hb : Growth π m b) (hc : Growth τ m c) {s : ℂ} (hs : b+c < s.re) :
    Value μ (primal W W' Φ) (primalZ μ W W' Φ) s :=
  ((primal_continue g.measure g.char hb hc).choose_spec t (.inl le_rfl)).2.2 _ hs

lemma primal_cusp (g : Good ψ π τ μ) (t : Tests ψ π τ W W' Φ)
    (hπ : Cuspidal π) (hd : 0 < d ∨ Φ 0 = 0) (s : ℂ) :
    Value μ (primal W W' Φ) (primalZ μ W W' Φ) s := by
  obtain ⟨c,hc⟩ := exists_growth g.right.irred m
  have hp := g.pos
  have hb := growth_cusp hπ (m := m+d-1) (by omega) (s.re-c-1)
  exact ((primal_continue g.measure g.char hb hc).choose_spec t
    (by rcases hd with hd|hd; exact .inl (by omega); exact .inr ⟨by omega,hd⟩)).2.2 _ (by linarith)

lemma primal_right (g : Good ψ π τ μ) :
    ∀ᶠ s in rightHalf, ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
      Value μ (primal W W' Φ) (primalZ μ W W' Φ) s := by
  obtain ⟨b,hb⟩ := exists_growth g.left.irred m
  obtain ⟨c,hc⟩ := exists_growth g.right.irred m
  exact (eventually_right (b+c)).mono fun _ hs _ _ _ t => g.primal_value t hb hc hs


lemma primal_rat (g : Good ψ π τ μ) (t : Tests ψ π τ W W' Φ) :
    primalZ μ W W' Φ ∈ rational (resCard K) := by
  obtain ⟨_,hb⟩ := exists_growth g.left.irred m
  obtain ⟨_,hc⟩ := exists_growth g.right.irred m
  exact ((primal_continue g.measure g.char hb hc).choose_spec t (.inl le_rfl)).1

omit [MeasurableSpace K] [BorelSpace K] in
private lemma theta_growth {σ : SmRep (MGL m K)} (g : Generic ψ σ) (k : ℕ) :
    ∃ b, Growth (σ.pull GK.theta) k b :=
  exists_growth (g.irred.pull contragredient.surjective) k

lemma dual_left (g : Good ψ π τ μ) :
    ∀ᶠ s in leftHalf, ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
      Value (dualMeasure ψ μ d) (dual W W' Φ) (dualZ ψ μ W W' Φ) s := by
  obtain ⟨b,hb⟩ := theta_growth g.left m
  obtain ⟨c,hc⟩ := theta_growth g.right m
  filter_upwards [(left_reflect 1).eventually (eventually_right (b+c))]
    with s hs W W' Φ t using (dual_continue t g.char g.measure hb hc).2 s hs

lemma dual_rat (g : Good ψ π τ μ) (t : Tests ψ π τ W W' Φ) :
    dualZ ψ μ W W' Φ ∈ rational (resCard K) := by
  obtain ⟨_,hb⟩ := theta_growth g.left m
  obtain ⟨_,hc⟩ := theta_growth g.right m
  exact (dual_continue t g.char g.measure hb hc).1


lemma dual_cusp (g : Good ψ π τ μ) (t : Tests ψ π τ W W' Φ)
    (hπ : Cuspidal π) (hd : 0 < d) (s : ℂ) :
    Value (dualMeasure ψ μ d) (dual W W' Φ) (dualZ ψ μ W W' Φ) s := by
  obtain ⟨c,hc⟩ := theta_growth g.right m
  have hb := growth_cusp hπ.pull_theta (m := m) (by omega) ((1-s).re-c-1)
  exact (dual_continue t g.char g.measure hb hc).2 _ (by linarith)

end Good

end OAI.NumberTheory.Langlands.FiniteRS
