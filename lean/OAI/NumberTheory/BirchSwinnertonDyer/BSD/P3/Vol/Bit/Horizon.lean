module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.Vane.Traverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Assemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import Mathlib.Algebra.Polynomial.Degree.Lemmas


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial BSD.Bound BSD.Depth

namespace BSD.P3.Vol.Bit.Vane

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [CostCat 𝒞]
    [Linear ℝ 𝒞] [CostLinear ℝ 𝒞]
    {I : Type*} {X : I → PropCat 𝒞}
    {u : I → ℝ} {l : I → Label} {ε : ℝ} {B : ∀ i, Bit (X i)}

abbrev Weigh {I : Type*} {X : I → PropCat 𝒞}
    (u : I → ℝ) (l : I → Label) (w : I → ℝ) (F : ∀ i, End (X i)) :=
  PWt u l w (fun i => (F i).asHom.mat)

omit [Linear ℝ 𝒞] [CostLinear ℝ 𝒞] in
lemma Weigh.mul_at (h : Propagation u l ε B)
    {F G : ∀ i, End (X i)} {w v t : I → ℝ}
    (hf : Weigh u l w F) (hg : Weigh u l v G)
    (ht : ∀ i, v i + w i ≤ t i) :
    Weigh u l t (fun i => F i * G i) := by
  have he : (fun i => l i * l i) = l := by ext <;> simp [h.a,h.b]
  have hc := hg.comp hf
  rw [he] at hc
  exact hc.of_le ht

lemma fixed (h : Propagation u l ε B)
    {n : I → ℕ} (hn : Moderate u fun i => n i) (p : ℝ[X]) :
    Weigh u l (fun _ => 0) (fun i => aeval (B i).dtime p) ∧
    Weigh u l (fun i => -((Real.log 2 - ε) * n i))
      (fun i => aeval (B i).dtime p - aeval ((B i).pref (n i)) p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, sub_self]
    exact ⟨h.id.smul_moderate (a := fun _ => c) (.const ..), DWt.zero h.source h.source h.regular⟩
  | add p q hp hq =>
    simp only [map_add, add_sub_add_comm]
    exact ⟨hp.1.add hq.1, hp.2.add hq.2⟩
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * Polynomial.X ^ k = p at *
    have e (i : I) (a b t u : End (X i)) : a*t - b*u = a*(t-u) + (a-b)*u := by
      rw [mul_sub,sub_mul]; abel
    simp only [map_mul, aeval_X, e]
    refine ⟨Weigh.mul_at h ih.1 h.dtime (by simp), ?_⟩
    exact DWt.add (Weigh.mul_at h ih.1 (h.tail_at hn) (by simp))
      (Weigh.mul_at h ih.2 (h.pref n) (by simp))

open Filter Topology

lemma limit (h : Propagation u l ε B) (i : I) (p : ℝ[X]) :
    Tendsto (fun n => (aeval ((B i).pref n) p).asHom.mat) atTop
      (𝓝 (aeval (B i).dtime p).asHom.mat) := by
  have h' := (h.reindex (fun _ : ℕ => i)).mono
    (Poly.const (fun n : ℕ => ell n) (u i))
  have ht := (fixed h' (n := fun n => n) (by growth_bound) p).2.tendsto_zero
    (sub_pos.mpr h.lt)
  change Tendsto (fun n => (aeval (B i).dtime p).asHom.mat -
    (aeval ((B i).pref n) p).asHom.mat) _ _ at ht
  simpa using (tendsto_const_nhds (x := (aeval (B i).dtime p).asHom.mat)).sub ht

lemma tailBound (h : Propagation u l ε B)
    {p : I → ℝ[X]} (hp : ∀ i, IsTest 0 1 (p i)) (hd : Moderate u fun i => (p i).natDegree)
    {n : I → ℕ} (hn : Moderate u fun i => n i) :
    Weigh u l (fun i => -((Real.log 2 - ε)*n i))
      (fun i => aeval (B i).dtime (p i) - aeval ((B i).pref (n i)) (p i)) := by
  let f i k := (aeval ((B i).pref (k + n i)) (p i)).asHom.mat
  let v (q : I × ℕ) := |u q.1| + ell q.2
  have hv : Poly v (fun q => u q.1) := by unfold v; growth_bound
  have hc := cable_wt ((h.reindex Prod.fst).mono hv)
    (a := fun _ => 0) (b := fun q => q.2 + n q.1 + 1) (fun _ => Nat.zero_lt_succ _)
    (by push_cast; unfold v; growth_bound)
    ((hd.comp Prod.fst).mono hv) (fun _ => true) (fun q => p q.1) (fun _ => 0)
    (fun q => test_zero le_rfl (hp q.1)) (fun _ => ⟨le_rfl,(span_pos ..).le⟩)
  simp only [cable_increment, ite_true, Nat.add_sub_cancel] at hc
  have hf : PWt v (fun q => l q.1)
      (fun q => -((Real.log 2 - ε)*n q.1) - (Real.log 2 - ε)*q.2)
      (fun q => f q.1 (q.2+1) - f q.1 q.2) := by
    refine (hc.of_le ?_).congr fun q => ?_
    · intro q; push_cast; exact le_of_eq (by ring)
    · unfold f; rw [add_right_comm]; rfl
  obtain ⟨hs,hf⟩ := DWt.series_nat (u := u) (l := l) (w := fun i => -((Real.log 2 - ε)*n i))
    (r := fun _ => ()) (f := fun i k => f i (k+1) - f i k) (sub_pos.mpr h.lt) hf
  refine hf.congr fun i => ?_
  apply tendsto_nhds_unique (hs i).hasSum.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub, f, zero_add]
  exact ((tendsto_add_atTop_iff_nat (n i)).mpr (limit h i (p i))).sub_const _

lemma unitBound (h : Propagation u l ε B)
    {p : I → ℝ[X]} (hp : ∀ i, IsTest 0 1 (p i)) (hd : Moderate u fun i => (p i).natDegree) :
    Weigh u l (fun _ => 0) (fun i => aeval (B i).dtime (p i)) := by
  have ht := tailBound h hp hd (n := fun _ => 0) (.const ..)
  simp only [Nat.cast_zero, mul_zero, neg_zero, pref_zero] at ht
  have hc (i) : ‖(p i).eval 0‖ ≤ Real.exp 0 := by simpa using hp i 0 ⟨le_rfl,zero_le_one⟩
  refine (ht.add ((h.id.smul hc).of_le (by simp))).congr fun i => ?_
  have he : aeval (0 : End (X i)) (p i) = (p i).eval 0 • 1 := by
    have h' := aeval_mul (x := 0) (e := (1 : End (X i))) (t := 0) (by simp) (p i)
    rwa [mul_one] at h'
  dsimp only
  rw [he]
  exact sub_add_cancel ..

end BSD.P3.Vol.Bit.Vane

namespace BSD.P3.Vol.Bit

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {I : Type*} {A : I → PropCat C} {u : I → ℝ} {l : I → Label} {ε : ℝ}
    {B : ∀ i, Bit (A i)} {n : I → ℕ}

lemma cell_chain {D : Type*} [Category* D] [Preadditive D]
    {X : D} (B : Bit X) {n : ℕ} (s : Fin n → Bool) :
    (B.cell s).asHom = BSD.chain (X := fun _ => X)
      (fun i => (B.digit i.val (s i)).asHom) := by
  induction n with
  | zero => rw [chain_nil, cell_zero]; rfl
  | succ n ih =>
    let t : Fin n → Bool := fun i => s i.castSucc
    let d := B.digit n (s (Fin.last n))
    have hd : Commute d (B.cell t) :=
      B.commute_cell (fun i => (B.commute_digit (B.commute i) _ _).symm) t
    rw [chain_snoc, cell_succ]
    change ((B.cell t) * d).asHom = _
    rw [← hd.eq]
    exact congrArg (· ≫ d.asHom) (ih t)

lemma Propagation.digit_bound (h : Propagation u l ε B) (hn : Poly u fun i => (n i : ℝ))
    (s : I → Bool) :
    PWt u l (fun _ => 0) (fun i => ((B i).digit (n i) (s i)).asHom.mat) := by
  have hb : PWt u l (fun _ => 0) (fun i => ((B i).bit (n i)).asHom.mat) :=
    (h.bit_at n hn.moderate).of_le_add ((Poly.const _ ε).mul hn)
      (fun _ => (zero_add _).ge)
  apply DWt.glue (fun i => s i = true)
  · exact (hb.reindex Subtype.val).congr fun i => by rw [digit, _root_.ite_eq_left i.property]
  · exact ((h.id.sub hb).reindex Subtype.val).congr fun i => by rw [digit, _root_.ite_eq_right i.property]; rfl

lemma Propagation.cell_bound (h : Propagation u l ε B) (hn : Poly u fun i => (n i : ℝ))
    (s : ∀ i, Fin (n i) → Bool) :
    PWt u l (fun _ => 0) (fun i => ((B i).cell (s i)).asHom.mat) := by
  have hd := (h.reindex Sigma.fst).digit_bound
    (n := fun p : Σ i, Fin (n i) => p.2.val)
    ((hn.comp Sigma.fst).of_le' fun p => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast p.2.isLt.le)
    (fun p => s p.1 p.2)
  have hc := DWt.chain_bound (X := fun i _ => (A i).seq)
    (l := fun i _ => l i) (w := fun _ _ => 0) (r := fun _ _ => ())
    (F := fun i j => ((B i).digit j.val (s i j)).asHom.mat)
    hn h.source hd h.regular (fun i => by constructor <;> simp [h.a,h.b])
  simp only [Finset.sum_const_zero] at hc
  exact hc.congr fun i => by rw [cell_chain, MatSystem.mat_chain]

end BSD.P3.Vol.Bit

namespace BSD.P3.Vol.Bit.Vane

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [CostCat 𝒞]
    [Linear ℝ 𝒞] [CostLinear ℝ 𝒞]
    {I : Type*} {X : I → PropCat 𝒞}
    {u : I → ℝ} {l : I → Label} {ε : ℝ} {B : ∀ i, Bit (X i)}

def zoom (a b : ℝ) (p : ℝ[X]) :=
  p.comp (C a + b • Polynomial.X)

lemma zoom_deg (a b : ℝ) (p : ℝ[X]) : (zoom a b p).natDegree ≤ p.natDegree :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (show (C a + b • Polynomial.X).natDegree ≤ 1
    from natDegree_add_le_of_degree_le (by simp)
      ((natDegree_smul_le ..).trans (by simp)))).trans (by simp))

lemma zoom_val (a b : ℝ) (p : ℝ[X]) (t : ℝ) :
    (zoom a b p).eval t = p.eval (a+b*t) := by simp [zoom]

lemma zoom_eval {R : Type*} [Ring R] [Algebra ℝ R] (a b : ℝ) (p : ℝ[X]) (x : R) :
    aeval x (zoom a b p) = aeval (a • 1 + b • x) p := by
  rw [zoom, aeval_comp, map_add, aeval_C, map_smul, aeval_X, Algebra.algebraMap_eq_smul_one]

private lemma hinge {R : Type*} [Ring R] [Algebra ℝ R] {x y e : R}
    (hc : Commute x e) (he : x*e = y*e) (p : ℝ[X]) :
    aeval x p * e = aeval y p * e := by
  induction p using Polynomial.induction_on with
  | C _ => rw [aeval_C,aeval_C]
  | add _ _ h k => rw [map_add,map_add,add_mul,add_mul,h,k]
  | monomial _ _ h =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval y),aeval_X,aeval_X,mul_assoc,hc.eq,
      ← mul_assoc,h,mul_assoc,← hc.eq,he,← mul_assoc]

variable {n : I → ℕ}

lemma cell_zoom (h : Propagation u l ε B) (i : I) {k : ℕ} (s : Fin k → Bool) (p : ℝ[X]) :
    aeval (B i).dtime p * (B i).cell s =
      aeval ((B i).shift k).dtime (zoom (val s) (mesh k) p) * (B i).cell s := by
  rw [zoom_eval]
  apply hinge ((B i).commute_cell
    (fun j => (h.commute_dtime i ((B i).commute j)).symm) _)
  rw [h.dtime_shift i k, add_mul, pref_mul_cell, add_mul, smul_mul_assoc (val s), one_mul]

lemma unitTwo (h : Propagation u l ε B) {p : I → ℝ[X]}
    (hp : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, |(p i).eval t| ≤ 2)
    (hd : Moderate u fun i => (p i).natDegree) :
    Weigh u l (fun _ => 0) (fun i => aeval (B i).dtime (p i)) := by
  have ht := unitBound h (p := fun i => (2:ℝ)⁻¹ • p i)
    (by
      intro i t ht
      rw [eval_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
      linarith [hp i t ht])
    (hd.of_le' (fun i => by simpa using natDegree_smul_le (2:ℝ)⁻¹ (p i)))
  simp only [map_smul] at ht
  refine (ht.smul_moderate (a := fun _ => (2:ℝ)) (.const ..)).congr fun i => ?_
  exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)
    ((aeval (B i).dtime) (p i)).asHom.mat

/-- A polynomial prescribed per prefix. Joint estimate; sum below. -/
lemma prefixBound (h : Propagation u l ε B) (hn : Poly u fun i => n i)
    (s : ∀ i, Fin (n i) → Bool) {p : I → ℝ[X]}
    (hp : ∀ i, (B i).cell (s i) ≠ 0 →
      ∀ t ∈ Set.Icc (val (s i)) (val (s i) + mesh (n i)), |(p i).eval t| ≤ 2)
    (hd : Moderate u fun i => (p i).natDegree) :
    Weigh u l (fun _ => 0) (fun i => aeval (B i).dtime (p i) * (B i).cell (s i)) := by
  apply DWt.glue (fun i => (B i).cell (s i) = 0)
  · refine ((h.cell_bound hn s).reindex Subtype.val).congr fun i => ?_
    dsimp only
    rw [i.property, mul_zero]
  · have ht := unitTwo ((h.shift hn).reindex
      (Subtype.val (p := fun i => (B i).cell (s i) ≠ 0)))
      (p := fun i => zoom (val (s i)) (mesh (n i)) (p i))
      (fun i t ht => by
        rw [zoom_val]
        apply hp i i.property
        exact ⟨le_add_of_nonneg_right (mul_nonneg (mesh_pos _).le ht.1),
          by gcongr; exact mul_le_of_le_one_right (mesh_pos _).le ht.2⟩)
      ((hd.comp Subtype.val).of_le' fun i => by simpa using zoom_deg _ _ _)
    refine (Weigh.mul_at (h.reindex Subtype.val) ht
      ((h.cell_bound hn s).reindex Subtype.val) (by simp)).congr fun i => ?_
    dsimp only
    rw [← cell_zoom h]

lemma prefixSum (h : Propagation u l ε B)
    {J : I → Type} [∀ i, Fintype (J i)]
    (hJ : Moderate u fun i => Nat.card (J i))
    {n : (Σ i, J i) → ℕ} (hn : Poly (fun t => u t.1) fun t => n t)
    (s : ∀ t, Fin (n t) → Bool) {p : (Σ i, J i) → ℝ[X]}
    (hp : ∀ t, (B t.1).cell (s t) ≠ 0 →
      ∀ x ∈ Set.Icc (val (s t)) (val (s t) + mesh (n t)), |(p t).eval x| ≤ 2)
    (hd : Moderate (fun t => u t.1) fun t => (p t).natDegree) :
    Weigh u l (fun _ => 0)
      (fun i => ∑ j : J i, aeval (B i).dtime (p ⟨i,j⟩) * (B i).cell (s ⟨i,j⟩)) := by
  refine (DWt.sum
    (f := fun i j => (aeval (B i).dtime (p ⟨i,j⟩) * (B i).cell (s ⟨i,j⟩)).asHom.mat)
    h.source h.source h.regular hJ
    (prefixBound (h.reindex Sigma.fst) hn s hp hd)).congr fun i => ?_
  exact (MatSystem.mat_sum ..).symm

private lemma cut {b lo hi : I → ℝ} (hw : ∀ i, lo i < hi i)
    (hw' : Moderate u (fun i => (hi i - lo i)⁻¹)) (hb : Moderate u b)
    {d : I → ℕ} (hd : Moderate u fun i => d i) :
    ∃ n : I → ℕ, Poly u (fun i => n i) ∧
      ∀ i, |b i| * mesh (n i) ≤ (hi i - lo i) * extra (d i) := by
  let r i := |b i| * (hi i - lo i)⁻¹ * (25 * mark (d i))
  have hr : Moderate u r := by unfold r mark; growth_bound
  obtain ⟨n,hn,h⟩ := height_exists (k := fun i => ⌈r i⌉₊) (u := u)
    ((hr.add (.const _ 1)).of_le' (fun i => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have := sub_pos.mpr (hw i)
      have := mark_pos (d i)
      exact (Nat.ceil_lt_add_one (by unfold r; positivity)).le))
  refine ⟨n,hn,fun i => ?_⟩
  have hi : r i ≤ 2^n i := (Nat.le_ceil _).trans (by exact_mod_cast (h i).le)
  have := sub_pos.mpr (hw i)
  have := mark_pos (d i)
  unfold r at hi
  unfold extra mesh
  field_simp at hi ⊢
  linarith only [hi]

lemma touchBound (h : Propagation u l ε B)
    {a b lo hi : I → ℝ} (hw : ∀ i, lo i < hi i)
    (hw' : Moderate u (fun i => (hi i - lo i)⁻¹)) (hb : Moderate u b)
    (ht : ∀ i, (B i).Touch (a i) (b i) (lo i) (hi i))
    {p : I → ℝ[X]} (hp : ∀ i, IsTest (lo i) (hi i) (p i))
    (hd : Moderate u fun i => (p i).natDegree) :
    Weigh u l (fun _ => 0)
      (fun i => aeval (a i • 1 + b i • (B i).dtime) (p i)) := by
  obtain ⟨n,hn,hcut⟩ := cut hw hw' hb hd
  let J i := Fin (n i) → Bool
  have hJ : Moderate u (fun i => Nat.card (J i)) := by
    simp only [J, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    have : Moderate u (fun i => Real.exp (n i * Real.log 2)) := by growth_bound
    simpa [Real.exp_nat_mul, Real.exp_log (show (0:ℝ)<2 by norm_num)] using this
  refine (prefixSum h hJ (hn.comp Sigma.fst) Sigma.snd
    (p := fun t => zoom (a t.1) (b t.1) (p t.1)) ?_
    ((hd.comp Sigma.fst).of_le' fun t => by simpa using zoom_deg _ _ _)).congr fun i => ?_
  · rintro ⟨i,s⟩ hs x hx
    obtain ⟨y,hy,hv⟩ := ht i s hs
    dsimp only at hx ⊢
    rw [zoom_val]
    apply widen (hw i) le_rfl (hp i)
    have hxy : |x-y| ≤ mesh (n i) := by
      exact abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
    have hdiff : |b i*x - b i*y| ≤ (hi i - lo i) * extra (p i).natDegree := by
      rw [← mul_sub,abs_mul]
      exact (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)).trans (hcut i)
    obtain ⟨_,_⟩ := abs_le.mp hdiff
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · dsimp only [J]
    rw [← Finset.mul_sum, sum_cell, mul_one, zoom_eval]

lemma touch (h : Propagation u l ε B)
    {a b lo hi : I → ℝ} (hw : ∀ i, lo i < hi i)
    (hw' : Moderate u (fun i => (hi i - lo i)⁻¹)) (hb : Moderate u b)
    (ht : ∀ i, (B i).Touch (a i) (b i) (lo i) (hi i)) :
    PMWt u l (fun i => (lo i,hi i)) (fun _ => 0)
      (fun i => assemble (Formal.Exp (a i • 1 + b i • (B i).dtime))) := by
  apply DWt.assemble_of_test
  intro J v e hu p hp hd
  exact (touchBound ((h.reindex e).mono hu) (fun i => hw (e i))
    ((hw'.comp e).mono hu) ((hb.comp e).mono hu) (fun i => ht (e i)) hp hd).congr
    fun i => by rw [Formal.moment_Exp]

lemma tail (h : Propagation u l ε B)
    (hn : Moderate u (fun i => n i)) :
    PMWt u l (fun _ => (0,1)) (fun i => -((Real.log 2 - ε)*n i))
      (fun i => assemble (Formal.Exp (B i).dtime - Formal.Exp ((B i).pref (n i)))) := by
  apply DWt.assemble_of_test
  intro J v e hu p hp hd
  refine (tailBound ((h.reindex e).mono hu) hp hd ((hn.comp e).mono hu)).congr fun i => ?_
  erw [map_sub moment, LinearMap.sub_apply, Formal.moment_Exp, Formal.moment_Exp]

end BSD.P3.Vol.Bit.Vane

end OAI.NumberTheory.BirchSwinnertonDyer
