module

public import OAI.NumberTheory.BSD.C07.Horiz.Folio.API
public import OAI.NumberTheory.BSD.AG.Metric.SupAPI
public import OAI.NumberTheory.BSD.C04.Small.OrdDefs
import OAI.NumberTheory.BSD.C07.Horiz.BookAPI
import OAI.NumberTheory.BSD.AG.FMat.Spectral
import OAI.NumberTheory.BSD.AG.FMat.Det
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.Good

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.Horiz
open RankCircuits.EC Lit ShaFiniteness Filter
open scoped ComplexOrder Topology

-- Avoid costly searches via ℂ-scalar restriction
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

namespace Folio
open FMat Module

variable {E : Geo} {I J : Scope} {U V W : Width} {D : ℕ+}

/-! ## Positive cone -/

lemma posK (D : ℕ+) : 0 < (K D : ℝ) := Nat.cast_pos.mpr (K_pos D)

section
variable [MarkRR]

lemma nonneg {s} (hs : s ∈ sections E false (K D • W)) (hne : s ≠ 0) : 0 ≤ W := by
  have e := nonneg_of_mem_sections hs hne
  rw [← Nat.cast_smul_eq_nsmul ℝ] at e
  have z := smul_nonneg (inv_pos.mpr (posK D)).le e
  rwa [inv_smul_smul₀ (posK D).ne'] at z

lemma norm_model (E : Geo) (hw : RawWidth false (K D • W)) (hp : W.PD J) :
    (finrank Kalg (sections E false (K D • W)) : ℝ) / (K D : ℝ) ^ J.card = (W.det J).re := by
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hw ⊢
  have e := finrank_sections E hw (hp.smul (posK D))
  rw [det_smul] at e
  rw [div_eq_iff (pow_ne_zero _ (posK D).ne'), mul_comm]
  simpa only [Complex.natCast_re, Complex.smul_re, smul_eq_mul] using congrArg Complex.re e

/-- Exact truncated rank. -/
lemma trunc_finrank (E : Geo) (h : Valid J W) :
    ∀ᶠ D in dlarge,
      (finrank Kalg (trunc E J W D) : ℝ) / (K D : ℝ) ^ J.card = posDet J W := by
  filter_upwards [h.ag_scaled] with D hd
  by_cases p : W.PD J
  · rw [trunc_pd p, posDet_pd p]
    exact norm_model E hd.toRawWidth p
  · rw [trunc_not_pd p, posDet_not_pd p]
    simp

variable [MarkAPI]

/-- Shift by a fixed identity width, embedding by a nonzero multiplier. -/
lemma finrank_le_shift (E : Geo) (J : Scope) (W : Width) :
    finrank Kalg (sections E false W) ≤
      finrank Kalg (sections E false (projW J + W)) := by
  have hp := finrank_sections E (W := projW J) .proj (J := J) .proj
  rw [det_proj] at hp
  have p : finrank Kalg (sections E false (projW J)) = 1 := by exact_mod_cast hp
  have := finite_sections E (projW J)
  obtain ⟨s, hs⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank Kalg (sections E false (projW J)) from p.symm ▸ Nat.one_pos)
  have := finite_sections E (projW J + W)
  let m : sections E false W →ₗ[Kalg] sections E false (projW J + W) :=
    ((LinearMap.mul _ _ s.val).comp (sections E false W).subtype).codRestrict _
      (fun t => mul_mem_sections s.prop t.prop)
  apply LinearMap.finrank_le_finrank_of_injective (f := m)
  intro x y e
  exact Subtype.ext (mul_left_cancel_sections s.prop x.prop y.prop
    (fun h => hs (Subtype.ext h)) (congrArg Subtype.val e))

lemma tendsto_sections_finrank (E : Geo) (h : Valid J W) :
    Tendsto (fun D =>
      (finrank Kalg (sections E false (K D • W)) : ℝ) / (K D : ℝ) ^ J.card)
      dlarge (𝓝 (posDet J W)) := by
  by_cases hp : W.PD J
  · apply tendsto_const_nhds.congr'
    filter_upwards [trunc_finrank E h] with D e
    rw [trunc_pd hp] at e
    exact e.symm
  rw [posDet_not_pd hp]
  by_cases hn : ¬ 0 ≤ W
  · apply tendsto_const_nhds.congr
    intro D
    have e : sections E false (K D • W) = ⊥ := by
      apply le_bot_iff.mp
      intro s hs
      rw [Submodule.mem_bot]
      exact not_ne_iff.mp fun hne => hn (nonneg hs hne)
    rw [e]; simp
  have hz := FMat.nonneg_iff.mp (not_not.mp hn)
  have hd : W.det J = 0 := not_ne_iff.mp fun e => hp ((hz.pd_iff h.good.2).mpr e)
  have lim : Tendsto (fun D => (((K D : ℝ)⁻¹ • projW J + W).det J).re)
      dlarge (𝓝 0) := by
    have c : Continuous (fun x : ℝ => ((x • projW J + W).det J).re) := by
      simp_rw [det_eq, slice_add, slice_smul]
      exact Complex.continuous_re.comp
        ((continuous_id.smul continuous_const).add continuous_const).matrix_det
    have e := (c.tendsto 0).comp (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp K_tendsto))
    simpa [hd, Function.comp_def] using e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  filter_upwards [h.ag_scaled] with D hD
  have he : K D • ((K D : ℝ)⁻¹ • projW J + W) = projW J + K D • W := by
    rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (posK D).ne']
  have hw : RawWidth false (K D • ((K D : ℝ)⁻¹ • projW J + W)) := by
    rw [he]; exact .add .proj hD.toRawWidth
  rw [← norm_model E hw ((PD.proj.smul (inv_pos.mpr (posK D))).add_psd h.good.2 hz), he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (finrank_le_shift E J _))
    (pow_nonneg (posK D).le _)

lemma mul_mem_trunc (h : Step J U V W) {s t}
    (hs : s ∈ sections E false (K D • W)) (ht : t ∈ trunc E J U D) :
    s * t ∈ trunc E J V D := by
  by_cases hs0 : s = 0
  · rw [hs0, zero_mul]; exact Submodule.zero_mem _
  by_cases p : U.PD J
  · rw [trunc_pd (h.pos ⟨h.src, p⟩ (nonneg hs hs0)).pd, ← h.add_eq, add_comm, smul_add]
    exact mul_mem_sections hs (trunc_le ht)
  · rw [trunc_not_pd p, Submodule.mem_bot] at ht
    rw [ht, mul_zero]; exact Submodule.zero_mem _

end

/-! ## Cost of read matrices -/

variable {X Y : Space} {v : ∀ D, X.idx D → MarkVal} {d e : Budget ⊤}

section
variable [DefinedOrdAPI]

lemma read_mem {F : Amb} {B : Book} (h : B.IsBasis D (trunc E J W D))
    (hv : ∀ i, DefinedOrd E (K D • W) F (B.vec D i))
    {s} (hs : s ∈ trunc E J W D) (hd : DefinedOrd E (K D • W) F s) (i) :
    (B.read D s i : ℂ) ∈ F := by
  let b : B.space.idx D → sections E false (K D • W) := fun i => ⟨_, (hv i).mem⟩
  have li : LinearIndependent Kalg b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have e : B.write D g = 0 := by
      have p := congrArg Subtype.val hg
      rw [Submodule.coe_sum] at p
      exact p
    rw [← h.read_write g, e, map_zero]
    rfl
  refine (DefinedOrd.projection E hd.raw hd.le_alg hd.real_or).coeff li hv ?_ i
    (Finset.mem_univ i)
  rw [Submodule.coe_sum]
  change DefinedOrd _ _ _ (B.write D _)
  rwa [h.write_read hs]

lemma mat_cost {B : Book} (h : B.Good E J W) (hv : Page E J W v d) :
    (B.mat v).Cost d where
  over_nf := by
    obtain ⟨F, hF, -, f⟩ := h.page.defined
    obtain ⟨G, hG, -, g⟩ := hv.defined
    refine ⟨F ⊔ G, le_top, inferInstance, ?_⟩
    filter_upwards [h.basis, f, g, hv.mem] with D hb hf hg hm i j
    rw [B.mat_entry]
    exact read_mem hb (fun i => (hf i).mono_nf le_sup_left)
      (hm j) ((hg j).mono_nf le_sup_right) i
  bound := by
    obtain ⟨a, ha, ha'⟩ := h.bound
    obtain ⟨b, hb, hb'⟩ := hv.bound
    have e := ha.mul hb (hb'.mono fun _ h => h.1)
    rw [zero_add] at e
    apply e.bound
    filter_upwards [ha', hb', hv.mem] with D ha hb hm w i j
    rw [B.mat_entry]
    exact (ha.2 w _ (hm j) i).trans (mul_le_mul_of_nonneg_left (hb.2 w j) (ha.1 w))

end

/-! ## Column operations -/

section
variable [DefinedOrdAPI] [SupOrdAPI]

lemma one (E : Geo) (hJ : J = ∅) (hV : V = 0) :
    Page E J V (X := .unit) 1 0 := by
  subst J; subst V
  have h : DefinedOrd E 0 gaussField 1 := DefinedOrd.one (le_alg _)
  refine ⟨Pos.empty.toValid, rfl, ?_, ⟨_, inferInstance, I_mem_gaussField, ?_⟩, 1, .of_exact ?_, ?_⟩
  · exact Eventually.of_forall fun D _ => by
      rw [trunc_pd Pos.empty.pd, smul_zero]
      exact h.mem
  · exact Eventually.of_forall fun D _ => by rw [smul_zero]; exact h
  · simp
  · simp [supOrd_one]

lemma pull {M} (hv : Page E I U v d) (h : Changed I J U V M) :
    Page E J V (fun D j => pullM M (v D j)) d := by
  have he D : K D • V = pullW M (K D • U) := by
    rw [pullW_smul, h.pull]
  obtain ⟨F, hF, hi, f⟩ := hv.defined
  have g : ∀ᶠ D in dlarge, ∀ j, DefinedOrd E (K D • V) F (pullM M (v D j)) := by
    filter_upwards [h.src.ag_scaled, f] with D hd hf j
    rw [he]
    exact (hf j).pull h.change.sub hd.pullOK (.inr hi)
  refine ⟨h.tgt, hv.grade.trans h.change.card, ?_, ⟨F, hF, hi, g⟩, ?_⟩
  · filter_upwards [g, hv.mem] with D hg hm j
    by_cases p : U.PD I
    · rw [trunc_pd (h.pd p)]
      exact (hg j).mem
    · have z := hm j
      rw [trunc_not_pd p, Submodule.mem_bot] at z
      rw [z, map_zero]
      exact Submodule.zero_mem _
  · obtain ⟨a, ha, ha'⟩ := hv.bound
    refine ⟨a, ha, ?_⟩
    filter_upwards [ha', h.src.ag_scaled, hv.mem] with D ha hd hm
    refine ⟨ha.1, fun w j => ?_⟩
    rw [he]
    exact (supOrd_pullM_le (trunc_le (hm j)) h.change.sub hd.pullOK w).trans (ha.2 w j)

variable [MarkAPI]

lemma join {I' U'} {w : ∀ D, Y.idx D → MarkVal}
    (hv : Page E I U v d) (hw : Page E I' U' w e)
    (h : Parts₂ I I' J U U' V) :
    Page E J V (X := X.tens Y) (fun D j => v D j.1 * w D j.2) (d + e) where
  valid := h.valid
  grade := by
    rw [Space.grade_tens, hv.grade, hw.grade, ← h.parts.union,
      Finset.card_union_of_disjoint h.parts.disj]
  mem := by
    filter_upwards [hv.mem, hw.mem] with D hm hn j
    have x := hm j.1
    have y := hn j.2
    by_cases p : ¬ U.PD I
    · rw [trunc_not_pd p, Submodule.mem_bot] at x
      rw [x, zero_mul]; exact Submodule.zero_mem _
    by_cases q : ¬ U'.PD I'
    · rw [trunc_not_pd q, Submodule.mem_bot] at y
      rw [y, mul_zero]; exact Submodule.zero_mem _
    rw [trunc_pd (h.pd (not_not.mp p) (not_not.mp q)), ← h.add, smul_add]
    exact mul_mem_sections (trunc_le x) (trunc_le y)
  defined := by
    obtain ⟨F, hF, hi, f⟩ := hv.defined
    obtain ⟨G, hG, -, g⟩ := hw.defined
    refine ⟨F ⊔ G, inferInstance, (le_sup_left : F ≤ F ⊔ G) hi, ?_⟩
    filter_upwards [f, g] with D hf hg j
    rw [← h.add, smul_add]
    exact ((hf _).mono_nf le_sup_left).mul ((hg _).mono_nf le_sup_right)
  bound := by
    obtain ⟨a, ha, ha'⟩ := hv.bound
    obtain ⟨b, hb, hb'⟩ := hw.bound
    refine ⟨_, ha.mul hb (hb'.mono fun _ p => p.1), ?_⟩
    filter_upwards [ha', hb', hv.mem, hw.mem] with D ha hb hm hn
    refine ⟨fun w => mul_nonneg (ha.1 w) (hb.1 w), fun w j => ?_⟩
    rw [← h.add, smul_add]
    exact (supOrd_mul_le (trunc_le (hm _)) (trunc_le (hn _)) w).trans
      (mul_le_mul (ha.2 w _) (hb.2 w _) (supOrd_nonneg ..) (ha.1 w))

lemma mul [MarkRR] (hv : Page E J U v d) (h : Step J U V W) {f} (hf : OK E W f e) :
    Page E J V (fun D j => f D * v D j) (e + d) where
  valid := h.tgt
  grade := hv.grade
  mem := by
    filter_upwards [hf.mem, hv.mem] with D hs ht j
    exact mul_mem_trunc h hs (ht j)
  defined := by
    obtain ⟨F, hF, s⟩ := hf.over_nf
    obtain ⟨G, hG, hi, t⟩ := hv.defined
    refine ⟨F ⊔ G, inferInstance, (le_sup_right : G ≤ F ⊔ G) hi, ?_⟩
    filter_upwards [s, t] with D hs ht j
    rw [← h.add_eq, add_comm, smul_add]
    exact (hs.mono_nf le_sup_left).mul ((ht j).mono_nf le_sup_right)
  bound := by
    obtain ⟨b, hb, hb'⟩ := hv.bound
    refine ⟨_, hf.bound.mul hb (hb'.mono fun _ p => p.1), ?_⟩
    filter_upwards [hb', hf.mem, hv.mem] with D hb hs ht
    refine ⟨fun w => mul_nonneg (supOrd_nonneg ..) (hb.1 w), fun w j => ?_⟩
    rw [← h.add_eq, add_comm, smul_add]
    exact (supOrd_mul_le hs (trunc_le (ht j)) w).trans
      (mul_le_mul_of_nonneg_left (hb.2 w j) (supOrd_nonneg ..))

end

open Real

lemma exists_mask (E : Geo) :
    ∃ d : Budget ⊤, ∀ w, d w = 1 ∨ (d w = 0 ∧ ∃ p, E.Good p ∧ w.base = some p) := by
  classical
  let f (q : Option Nat.Primes) : ℝ := if ∃ p, E.Good p ∧ q = some p then 0 else 1
  have fin : ∀ᶠ p in cofinite, f (some p) = 0 := by
    filter_upwards [goodPrimes_cofinite E] with p hp
    exact ite_eq_left ⟨p, hp, rfl⟩
  let d : Budget ⊤ := Budget.of_av (F := ⊥) bot_le (fun w => f w.base)
    (fun _ _ h => congrArg f (OnField.base h))
    (fin.mono fun _ hp _ => hp)
  refine ⟨d, fun w => ?_⟩
  by_cases h : ∃ p, E.Good p ∧ w.base = some p
  · exact .inr ⟨ite_eq_left h, h⟩
  · exact .inl (ite_eq_right h)

lemma good_of_basis (hp : Pos J W) (hg : X.grade = J.card)
    {P : ∀ D, (X.idx D → MarkVal) → Prop} {err : ℕ+ → ℝ}
    (herr : Tendsto (fun D => err D / K D) dlarge (𝓝 0))
    (h : ∀ᶠ D in dlarge, ∃ b : Basis (X.idx D) Kalg (sections E false (K D • W)),
      OrdBasisSpec E (K D • W) b (err D) ∧ P D (fun i => (b i).val)) :
    ∃ t : Book.Table X, (Book.ofTable X t).Good E J W ∧
      ∀ᶠ D in dlarge, P D (t D).vec := by
  let spec D (x : Book.Entry (X.idx D)) : Prop :=
    P D x.vec ∧ ∃ b : Basis (X.idx D) Kalg (sections E false (K D • W)),
      OrdBasisSpec E (K D • W) b (err D) ∧ x.vec = (fun i => (b i).val) ∧
      ∀ s : sections E false (K D • W), x.read s = b.equivFun s
  let t : Book.Table X := fun D => Classical.epsilon (spec D)
  let B := Book.ofTable X t
  have ht : ∀ᶠ D in dlarge, spec D (t D) := by
    filter_upwards [h] with D hD
    obtain ⟨b, hb, hp⟩ := hD
    obtain ⟨r, hr⟩ := b.equivFun.toLinearMap.exists_extend
    exact Classical.epsilon_spec (p := spec D)
      ⟨⟨fun i => (b i).val, r⟩, hp, b, hb, rfl, DFunLike.congr_fun hr⟩
  have basis : ∀ᶠ D in dlarge, B.IsBasis D (trunc E J W D) := by
    filter_upwards [ht] with D hD
    obtain ⟨b, -, hv, hr⟩ := hD.2
    change B.vec D = _ at hv
    change ∀ s : sections E false (K D • W), B.read D s = _ at hr
    have hw x : B.write D x = (b.equivFun.symm x).val := by
      rw [Book.write_apply, hv, Basis.equivFun_symm_apply, Submodule.coe_sum]
      rfl
    rw [trunc_pd hp.pd]
    refine ⟨fun i => hv.symm ▸ (b i).prop, fun x => ?_, fun {s} hs => ?_⟩
    · rw [hw, hr, b.equivFun.apply_symm_apply]
    · conv_lhs => arg 2; rw [show B.read D s = _ from hr ⟨s, hs⟩]
      rw [hw, b.equivFun.symm_apply_apply]
  obtain ⟨m, hm⟩ := exists_mask E
  let u D w := exp (err D * m w)
  have hu : Allow u 0 := .of_small_log m herr (by simp [u])
  refine ⟨t, ⟨basis,
    ⟨hp.toValid, hg, basis.mono (fun _ h => h.mem),
      ⟨gaussField, inferInstance, I_mem_gaussField, ?_⟩, u, hu, ?_⟩, u, hu, ?_⟩,
    ht.mono (fun _ h => h.1)⟩
  · filter_upwards [ht] with D hD i
    obtain ⟨b, hb, hv, -⟩ := hD.2
    rw [show B.vec D = _ from hv]
    exact hb.defined i
  · filter_upwards [ht] with D hD
    obtain ⟨b, hb, hv, -⟩ := hD.2
    refine ⟨fun _ => (exp_pos _).le, fun w i => ?_⟩
    rw [show B.vec D = _ from hv]
    rcases hm w with he | ⟨he, p, -, hp⟩
    · simpa only [u, he, mul_one] using hb.bound w i
    · cases w <;> cases hp
      simpa only [u, he, mul_zero, exp_zero] using hb.fin _ i
  · filter_upwards [ht] with D hD
    obtain ⟨b, hb, -, hr⟩ := hD.2
    refine ⟨fun _ => (exp_pos _).le, fun w s hs i => ?_⟩
    let x : sections E false (K D • W) := ⟨s, trunc_le hs⟩
    rw [show B.read D s = _ from hr x, Basis.equivFun_apply]
    rcases hm w with he | ⟨he, p, hp, hw⟩
    · simpa only [u, he, mul_one] using hb.coord w x i
    · cases w <;> cases hw
      simpa only [u, he, mul_zero, exp_zero, one_mul] using hb.good hp _ x i

lemma good_not_pd (E : Geo) (h : Valid J W) (hn : ¬ W.PD J) (hg : X.grade = J.card)
    (he : ∀ᶠ D in dlarge, IsEmpty (X.idx D)) (t : Book.Table X) :
    (Book.ofTable X t).Good E J W := by
  have hu : Allow (fun _ _ => 1) 0 := .of_exact (by simp)
  refine ⟨?_, ⟨h, hg, he.mono (fun _ p i => (p.false i).elim),
    ⟨gaussField, inferInstance, I_mem_gaussField, he.mono (fun _ p i => (p.false i).elim)⟩,
    _, hu, he.mono (fun _ p => ⟨fun _ => zero_le_one, fun _ i => (p.false i).elim⟩)⟩, _,
    hu, he.mono (fun _ p => ⟨fun _ => zero_le_one, fun _ _ _ i => (p.false i).elim⟩)⟩
  filter_upwards [he] with D hd
  refine ⟨fun i => (hd.false i).elim, fun _ => funext fun i => (hd.false i).elim, ?_⟩
  intro s hs
  rw [trunc_not_pd hn, Submodule.mem_bot] at hs
  rw [hs, map_zero, map_zero]

lemma canon_good [MarkRR] [OrdBasisAPI] (E : Geo) (h : Valid J W) :
    (canon E J W).Good E J W := by
  apply canon_spec
  by_cases hn : ¬ W.PD J
  · let X : Space := { idx _ := Fin 0, grade := J.card, bound := ⟨0, by simp⟩ }
    let t : Book.Table X := fun _ => ⟨0, 0⟩
    exact ⟨_, good_not_pd E h hn (X := X) rfl
      (Eventually.of_forall fun _ => inferInstanceAs (IsEmpty (Fin 0))) t⟩
  have hp : Pos J W := ⟨h, not_not.mp hn⟩
  let X : Space := {
    idx D := Fin (finrank Kalg (sections E false (K D • W)))
    grade := J.card
    bound := by
      obtain ⟨c, hc⟩ := exists_nat_gt (posDet J W)
      refine ⟨c, ?_⟩
      filter_upwards [trunc_finrank E h] with D hd
      rw [trunc_pd hp.pd] at hd
      have z := (div_le_iff₀ (pow_pos (posK D) _)).mp (hd.le.trans hc.le)
      rw [Fintype.card_fin]
      exact_mod_cast z }
  obtain ⟨err, herr, d, hd, hb⟩ := OrdBasisAPI.exists_ordBasis E J W h.good.1.toRatBlock hp.pd
  suffices ∃ t : Book.Table X, (Book.ofTable X t).Good E J W by
    exact this.elim fun _ h => ⟨_, h⟩
  refine (good_of_basis (E := E) (X := X) (P := fun _ _ => True)
    (err := fun D => err (K D)) hp rfl (herr.comp K_tendsto) ?_).imp (fun _ h => h.1)
  filter_upwards [dlarge_dvd hd] with D hD
  exact (hb _ (K_pos D) (dvd_pow hD (by decide : 2 ≠ 0))).imp fun _ b => ⟨b, trivial⟩

lemma Ztable_good [OrdUnaryAPI] [AG.UnaryBasisAPI] (E : Geo)
    {i : Axis} (hi : i.div = true) (w : ℚ) :
    ZSpec E i w (Ztable E i w) := by
  apply Ztable_spec
  have h : Unary i (w • i.sq) w := ⟨hi, rfl⟩
  have hg : (unarySpace w).grade = ({i} : Scope).card := by
    rw [Finset.card_singleton]; rfl
  rcases le_or_gt w 0 with hn | hp
  · have hd := powerNat_eq_zero (Rat.cast_nonpos (K := ℝ) |>.mpr hn)
    let t : Book.Table (unarySpace w) := fun _ => ⟨0, 0⟩
    refine ⟨t, good_not_pd E h.valid (h.pd_iff.not.mpr hn.not_gt) hg ?_ t,
      Eventually.of_forall fun D n => (n.out (hd D)).elim⟩
    exact Eventually.of_forall fun D => show IsEmpty (Fin _) from by rw [hd]; infer_instance
  have hp' : 0 < (w : ℝ) := Rat.cast_pos.mpr hp
  let G := i.color.geo E
  have lim : Tendsto (fun D => AG.unaryErr G (powerNat w D) / K D)
      dlarge (𝓝 0) := by
    have e := ((AG.UnaryBasisAPI.err_lim G).comp (tendsto_powerNat hp')).mul
      (tendsto_powerNat_div hp'.le)
    rw [zero_mul] at e
    apply e.congr'
    filter_upwards [eventually_powerNat_pos hp'] with D hd
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
  let P D (f : Fin (powerNat w D) → MarkVal) : Prop :=
    ∀ [NeZero (powerNat w D)] (j), AG.toS E i (powerNat w D) (f j) =
      (AG.unaryBasis G (powerNat w D) j).val
  refine (good_of_basis (E := E) (P := P) (h.pos hp) hg lim ?_).imp
    (fun _ h => ⟨h.1, h.2⟩)
  filter_upwards [power_width i.sq hp.le, eventually_powerNat_pos hp'] with D he hd
  rw [he]
  have : NeZero (powerNat w D) := ⟨hd.ne'⟩
  obtain ⟨b, hb, hb'⟩ := OrdUnaryAPI.exists_unary E i (powerNat w D)
  exact ⟨b, hb, fun j => hb' j⟩

end Folio

public theorem pageAPI [MarkRR] [MarkAPI] [DefinedOrdAPI] [SupOrdAPI]
    [OrdBasisAPI] [OrdUnaryAPI] [AG.UnaryBasisAPI] : PageAPI where
  mul_mem_trunc := Folio.mul_mem_trunc
  mat_cost h _ _ _ hv := Folio.mat_cost h hv
  mul hv h hf := Folio.mul hv h hf
  join := Folio.join
  pull := Folio.pull
  one E _ _ h := Folio.one E h
  canon_good E _ _ h := Folio.canon_good E h
  Ztable_good := Folio.Ztable_good
  trunc_finrank E _ _ h := Folio.trunc_finrank E h
  tendsto_sections_finrank E _ _ h := Folio.tendsto_sections_finrank E h

end OAI.NumberTheory.BSD.Horiz
