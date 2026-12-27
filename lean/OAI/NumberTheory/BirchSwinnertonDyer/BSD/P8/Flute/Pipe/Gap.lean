module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Curtain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Tempo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Aside
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The cusp-form dimension bound

Multiply a nonzero cusp form starting in degree m by a
function with pole of order m, if m is not a gap. We get
a weight-two modular form vanishing at all other cusps
(we can detect the chosen cusp precisely thanks to
`curtain_test`). Trace to level one for a contradiction.
This bounds the dimension by the genus.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular GF Chimes CategoryTheory Module
open scoped TensorProduct


open UpperHalfPlane Auto CongruenceSubgroup Filter
open scoped MatrixGroups ModularForm LaurentSeries Topology

variable {N : ℕ}


abbrev level (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := Gamma1 N

lemma strict : (1:ℝ) ∈ (level N).strictPeriods := by simp [level]

def note (n : ℕ) : Cusp N →ₗ[ℂ] ℂ where
  toFun f := (qExpansion 1 f).coeff n
  map_add' f g := by
    simp only [_root_.FunLike.coe_add]
    rw [ModularForm.qExpansion_add one_pos strict, map_add]
  map_smul' c f := by
    change (qExpansion 1 (c • (f : ℍ → ℂ))).coeff n = _
    rw [ModularForm.qExpansion_smul one_pos strict, map_smul]
    rfl

def Series (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 z ^ n) (f z)

lemma note_eq {a : ℕ → ℂ} {f : Cusp N} (h : Series f a) (n : ℕ) : note n f = a n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos strict h n).symm

variable [NeZero N]

lemma note_series (f : Cusp N) : Series f (fun n => note n f) :=
  hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f strict) f.holo'
    (ModularFormClass.bdd_at_infty f)


omit [NeZero N] in
lemma note_zero (f : Cusp N) : note 0 f = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos strict

lemma note_ext {f g : Cusp N} (h : ∀ n, note n f = note n g) : f = g := by
  ext z
  exact (note_series f z).unique (by simpa only [h] using note_series g z)

-- No form asymptotic to nonzero c with all translates tending to c or zero.
open SlashInvariantForm


private theorem trace (f : ModularForm (level N) 2) (c : ℂ)
    (hc : Tendsto f atImInfty (𝓝 c))
    (h : ∀ γ : SL(2, ℤ), (f : ℍ → ℂ) ∣[(2:ℤ)] γ = f ∨
      Tendsto ((f : ℍ → ℂ) ∣[(2:ℤ)] γ) atImInfty (𝓝 0)) : c = 0 := by
  classical
  let Q := 𝒮ℒ ⧸ (level N).subgroupOf 𝒮ℒ
  let := Fintype.ofFinite Q
  let u : Q → ℍ → ℂ := quotientFunc f
  let a (q : Q) := if u q = f then c else 0
  have lim (q : Q) : Tendsto (u q) atImInfty (𝓝 (a q)) := by
    have : u q = f ∨ Tendsto (u q) atImInfty (𝓝 0) := by
      induction q using Quotient.inductionOn with
      | _ r =>
        obtain ⟨γ,hγ⟩ := (r⁻¹).property
        unfold u
        rw [quotientFunc_mk,show r.val⁻¹ = _ from hγ.symm]
        exact h γ
    unfold a
    split
    · rename_i e; exact e.symm ▸ hc
    · exact this.resolve_left ‹_›
  have total : Tendsto (ModularForm.trace 𝒮ℒ f) atImInfty (𝓝 (∑ q, a q)) := by
    rw [ModularForm.coe_trace, Finset.sum_fn]
    exact tendsto_finsetSum _ fun q _ => lim q

  have := rank_zero_iff.mp ModularForm.levelOne_weight_two_rank_zero
  rw [Subsingleton.elim (ModularForm.trace 𝒮ℒ f) 0] at total
  have eq : ∑ q, a q = 0 := tendsto_nhds_unique total tendsto_const_nhds
  unfold a at eq
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at eq
  refine (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨⟦(1 : 𝒮ℒ)⟧, ?_⟩).ne')
  simp [u]


open scoped Manifold

private theorem trace' (f : ℍ → ℂ) (hf : MDiff f) (c : ℂ)
    (hc : Tendsto f atImInfty (𝓝 c))
    (hi : ∀ γ ∈ Gamma1 N, f ∣[(2:ℤ)] γ = f)
    (h : ∀ γ : SL(2, ℤ), γ ∉ Gamma1 N → -γ ∉ Gamma1 N →
      Tendsto (f ∣[(2:ℤ)] γ) atImInfty (𝓝 0)) : c = 0 := by
  have all (γ : SL(2,ℤ)) :
      f ∣[(2:ℤ)] γ = f ∨ Tendsto (f ∣[(2:ℤ)] γ) atImInfty (𝓝 0) := by
    by_cases hp : γ ∈ Gamma1 N
    · exact Or.inl (hi _ hp)
    by_cases hm : -γ ∈ Gamma1 N
    · left
      refine Eq.trans ?_ (hi _ hm)
      ext z
      simp [ModularForm.SL_slash_apply]
      left
      simp [denom]
      rw [← neg_add, neg_sq]
    exact Or.inr (h γ hp hm)
  refine trace (N:=N)
    { toFun := f
      holo' := hf
      slash_action_eq' := by rintro _ ⟨γ,hγ,rfl⟩; exact hi γ hγ
      bdd_at_cusps' := ?_ } c hc all
  intro x hx
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hx.mono ?_)]
  · intro γ _
    rcases all γ with eq | hz
    · rw [eq]
      exact hc.isBigO_one ℝ
    · exact hz.isBigO_one ℝ
  · rintro _ ⟨γ,hγ,rfl⟩
    exact ⟨γ,rfl⟩

open HahnSeries

private lemma lead (f : Cusp N) (hf : f ≠ 0) :
    ∃ (m : ℕ), 0 < m ∧ note m f ≠ 0 ∧
    Tendsto (fun z : ℍ => f z / qp 1 z ^ (m : ℤ)) atImInfty (𝓝 (note m f)) := by
  let s : ℂ⸨X⸩ := qExpansion 1 f
  -- As for the level-one case in GF/Forms.
  let g := Mer.ofHol f fun z =>
    (UpperHalfPlane.mdifferentiable_iff.mp f.holo').analyticAt
      ((Complex.continuous_im.tendsto z).eventually (Ioi_mem_nhds z.im_pos))
  have h : g.HasQ 1 s := by
    refine ⟨by decide, .of_forall fun z => ?_⟩
    unfold s
    rw [Reads.powerSeries]
    simpa [qp] using! note_series f z
  have ns : s ≠ 0 := by
    intro he
    have := h.zero_iff.mpr he
    apply hf
    ext z
    change g z = _
    rw [this]
    simp
  have l := leadingCoeff_ne_zero.mpr ns
  have hn : 0 ≤ s.order := by
    by_contra! hn
    apply l
    exact leadingCoeff_eq.trans ((PowerSeries.coeff_coe (qExpansion 1 f) s.order).trans
      (_root_.ite_eq_left hn))
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le hn
  have eq : s.leadingCoeff = note m f := by
    rw [leadingCoeff_eq,hm]
    simp [s,PowerSeries.coeff_coe]
    rfl
  rw [eq] at l
  refine ⟨m,Nat.pos_of_ne_zero (by rintro rfl; exact l (note_zero _)),l,?_⟩
  rw [←hm,←eq]
  exact h.tendsto

attribute [local instance] Sch.integral_curve

variable {Y : Sch ℂ} [Y.IsCurve] (w : Window N Y.ff)

omit [NeZero N] in
private lemma origin : (w.first w.dial).order = -1 := by
  have h := w.first_spec w.dial
  rw [Window.mer,AlgHom.comp_apply,w.dial_eq] at h
  rw [h.unique F.q_j]
  exact F.good_j.order

private lemma zero_side (u : Y.ff) :
    (w.mer u).HasQ N (w.side 1 u) := by
  have h := w.side_spec 1 u
  rw [w.slash u 1 (one_mem _)] at h
  exact h

private lemma neg_side (u : Y.ff) (hu : (w.first u).order < 0) :
    (w.side 1 u).order < 0 := by
  have nz : w.first u ≠ 0 := by intro h; simp [h] at hu
  have h := (w.first_spec u).dilate N
  rw [one_mul] at h
  rw [(zero_side w u).unique h, ← not_le, ← zero_le_orderTop_iff,
    dilate_order, ← order_eq_orderTop_of_ne_zero nz, WithTop.map_coe,
    not_le, WithTop.coe_lt_zero]
  exact mul_neg_of_pos_of_neg (Int.natCast_pos.mpr (NeZero.pos _)) hu

private lemma side_J (γ : SL(2,ℤ)) : w.side γ w.dial = w.side 1 w.dial := by
  apply (w.side_spec _ _).unique
  have h : F.slash (GQ.int γ) (w.showF w.dial) = w.showF w.dial := by
    rw [w.dial_eq,← F.baseQ_X,F.slash_baseQ]
  rw [h]
  exact zero_side w _

private lemma side_separate (γ : SL(2,ℤ)) (e : w.side γ = w.side 1) :
    γ ∈ Gamma1 N ∨ -γ ∈ Gamma1 N := by
  apply curtain_test
  intro r
  obtain ⟨u,hu⟩ := w.contains r
  rw [←hu]
  apply F.ext
  refine (w.side_spec γ u).ext ?_
  rw [e]
  exact zero_side w u

omit [NeZero N] in
private lemma twisted (u : Y.ff) (f : Cusp N) (γ : SL(2,ℤ)) :
    ((f : ℍ → ℂ) * w.mer u) ∣[(2:ℤ)] γ =
      ((f : ℍ → ℂ) ∣[(2:ℤ)] γ) * F.mer (F.slash (GQ.int γ) (w.showF u)) := by
  ext z
  simp only [ModularForm.SL_slash_apply,Window.mer,AlgHom.comp_apply,Pi.mul_apply,F.mer_slash,
    Mer.slash_apply,GQ.real_int]
  exact mul_right_comm ..

private lemma rule_out (f : Cusp N) (u : Y.ff)
    (hh : (w.mer u).Hol)
    (away : ∀ γ : SL(2,ℤ), γ ∉ Gamma1 N → -γ ∉ Gamma1 N → 0 ≤ (w.side γ u).order)
    (c : ℂ) (hc : Tendsto ((f : ℍ → ℂ) * (w.mer u : ℍ → ℂ)) atImInfty (𝓝 c)) : c = 0 := by
  refine trace' (N:=N) ((f : ℍ → ℂ) * w.mer u) (f.holo'.mul ?_) _ hc ?_ ?_
  · intro z
    exact mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt (hh z))
  · intro γ hγ
    have h : (f : ℍ → ℂ) ∣[(2:ℤ)] γ = f :=
      SlashInvariantFormClass.slash_action_eq f _ ⟨γ,hγ,rfl⟩
    rw [twisted,h,w.slash _ γ hγ]
    rfl
  · intro γ hg hn
    rw [twisted]
    have h : Tendsto ((f : ℍ → ℂ) ∣[(2:ℤ)] γ) atImInfty (𝓝 0) :=
      CuspFormClass.zero_at_infty_slash f γ
    simpa only [zero_mul] using! h.mul ((w.side_spec γ u).limit (zero_le_orderTop_iff.mpr (away γ hg hn)))


include w in
/-- The gap coefficients detect cusp forms. -/
theorem gap :
    FiniteDimensional ℂ (Cusp N) ∧ finrank ℂ (Cusp N) ≤ Y.genus := by
  obtain ⟨s,hs⟩ := aside _ _ (origin w)
  let l : Cusp N →ₗ[ℂ] (Fin Y.genus → ℂ) := LinearMap.pi (note ∘ s)
  suffices Function.Injective l from
    ⟨Module.Finite.of_injective _ this, by simpa using l.finrank_le_finrank_of_injective this⟩
  rw [injective_iff_map_eq_zero]
  intro f h
  by_contra hf
  obtain ⟨m,hm,hn,lim⟩ := lead f hf
  have miss : m ∉ Set.range s := by
    rintro ⟨i,rfl⟩
    exact hn (congrFun h i)
  obtain ⟨u,hu,clean,sep⟩ := hs m hm miss
  have neg : (w.first u).order < 0 := by omega
  have hl : (w.first u).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro he; simp [he] at neg)
  refine mul_ne_zero hn hl (rule_out w f u ?_ ?_ _ ?_)
  · intro z
    rw [Mer.reg_iff,zero_le_orderTop_iff]
    refine clean ((Mer.expansion z).comp w.mer) ?_
    rw [AlgHom.comp_apply, ←zero_le_orderTop_iff, ←Mer.reg_iff,
      Window.mer,AlgHom.comp_apply,w.dial_eq]
    exact F.hol_j z
  · intro γ hp hm
    by_contra! neg'
    have := side_separate w γ (sep _ _ neg' (neg_side w u neg) (side_J w γ))
    exact hm (this.resolve_left hp)
  · refine (lim.mul (w.first_spec u).tendsto).congr' ?_
    refine .of_forall fun z => ?_
    beta_reduce
    rw [hu, zpow_neg, div_mul_div_comm, mul_inv_cancel₀ (zpow_ne_zero _ (qp_ne _)), div_one]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
