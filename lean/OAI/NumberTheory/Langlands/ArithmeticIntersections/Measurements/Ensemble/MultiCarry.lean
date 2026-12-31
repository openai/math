module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiAudit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window

/-!
# Copying from complete tests in the box
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Classical Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

namespace Ensemble

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Finite ι] [Finite X]
variable {b : Pack p ι X} {s : Finset Plane} {P Q : Pattern p ι} {t : ℝ}
variable {N : Type} {c : LocalScene p N} {a : Apt N}
variable {z : State c.D.data X}
open NumberField

namespace Pack

open ArithmeticGeometry.Langlands

variable (b)

lemma comap_branch {K : Type} [Field K] (σ : K →+* Cp p) (m : ℕ) (w : ι → AinfOrder p K) :
    (branch σ m w).comap b.mat =
    branch σ m (fun x => combine p w (fun i => b.y x i)) := by
  have e : combine p (fun x => combine p w (fun i => b.y x i)) =
      (combine p w).comp b.mat := by
    rw [← combine_of_linear ((combine p w).comp b.mat)]
    simp [mat]
  apply Reading.ext
  · funext d
    simp only [comap_ball,branch,← Submodule.comap_comp,e]
  rfl

lemma comap_basic (i) :
    (b.basic i).comap b.mat =
    arith (algebraMap ℚ (Cp p)) b.m (fun x => b.y x i) := by
  rw [basic, comap_branch, arith]
  congr 1
  let _ := Fintype.ofFinite ι
  funext x
  simp [combine_apply,finsum_eq_sum_of_fintype,Pi.single_apply,Algebra.smul_def]

def basis : Module.Basis Unit ℤ (𝓞 ℚ) :=
  (Module.Basis.singleton Unit ℤ).map
    Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv.symm

lemma basis_repr (n : ℤ) (u : Unit) : basis.repr (n : 𝓞 ℚ) u = n := by
  simp [basis]

def coord (i : ι) := Set.rangeFactorization (fun x => b.y x i)

omit [Finite ι] in
/-- Record gap for full symbol, bounded by sum for coordinates. -/
lemma gap_all [Fintype ι] (v : Book N) (z : State c.D.data X) :
    z.gap (c.D.record v id) ≤ ∑ i, z.gap (c.D.record v (b.coord i)) := by
  have part (s : Finset ι) : ∃ (Y : Type) (_ : Finite Y) (f : X → Y),
      (∀ x x', f x = f x' → ∀ i ∈ s, b.y x i = b.y x' i) ∧
      z.gap (c.D.record v f) ≤ ∑ i ∈ s, z.gap (c.D.record v (b.coord i)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Unit,inferInstance, fun _ => (), by simp, ?_⟩
      simp [State.gap_eq_zero]
    | @insert i s hi ih =>
      obtain ⟨Y,_,f,hf,h⟩ := ih
      refine ⟨_,inferInstance,fun x => (b.coord i x,f x),?_,?_⟩
      · intro x x' he j hj
        obtain ⟨hi,hf'⟩ := Prod.mk.inj he
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact congrArg Subtype.val hi
        · exact hf x x' hf' j hj
      · rw [c.D.record_prod,Finset.sum_insert hi]
        exact (State.gap_sup_increment ..).trans
          (add_le_add le_rfl ((State.gap_mono le_sup_left le_rfl).trans h))
  obtain ⟨Y,_,f,hf,h⟩ := part Finset.univ
  refine (State.gap_mono le_rfl (c.D.record_le _ ?_)).trans h
  exact fun x x' he => b.inj (funext fun i => hf _ _ he i (Finset.mem_univ i))

end Pack

def delta (b : Pack p ι X) (s₁ s₂ t) := ∫ q, g s₂ t q - g s₁ t q ∂b.μ

omit [Finite ι] [Finite X] in
lemma delta_nonneg (b : Pack p ι X) (hs : s.Nonempty) {s'} (h : s ⊆ s') (t) :
    0 ≤ delta b s s' t :=
  integral_nonneg (fun q => sub_nonneg.mpr (g_mono hs h t q))

variable [Nontrivial N] [VerticalSystem] [Nonempty X] [TestAPI] [RectangleSave]

namespace Pattern

lemma Audit.carry_coord (ha : P.Audit b c a t z) (i)
    (hs : recs c a s ≤ z) (ht : axis t ∈ s) {v} (hv : v ∈ P.sites) :
    z.gap (c.D.record (a.site v) (b.coord i)) ≤
      ENNReal.ofReal (b.rate i * delta b s (insert v s) t) := by
  let y : X → 𝓞 ℚ := fun x => b.y x i
  have hdet (x x') (he : y x = y x') : b.coord i x = b.coord i x' := by
    refine Subtype.ext ?_
    change b.y x i = b.y x' i
    simpa [y,Pack.basis_repr] using congrArg (fun z => Pack.basis.repr z ()) he
  rw [← c.gap_const, c.const_record, ← atTime_sub a t]
  refine (c.window.save_rectangle (held_center hs ht) _ _ b.hu b.ha
    (algebraMap ℚ (Cp p)) Pack.basis b.m
    (M := fun _ => b.size i) (fun _ => (b.size_pos i).ne') (fun _ => dvd_mul_right ..) y
    (fun _ => by simpa only [Pack.size,y,Pack.basis_repr] using b.boxed i) _ hdet).trans ?_
  rw [delta,← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
  swap
  · exact ((b.integrable_g ..).sub (b.integrable_g ..)).const_mul _
  swap
  · exact ae_of_all _ fun q => mul_nonneg (b.rate_nonneg i)
      (sub_nonneg.mpr (g_mono ⟨_,ht⟩ (Finset.subset_insert ..) t q))
  refine lintegral_mono_ae ?_
  filter_upwards [ha (.inl i)] with q hq
  change ENNReal.ofReal (g P.sites t q) ≤
    (c.spectrum z).profile a t id ((b.basic i).comap b.mat) q at hq
  rw [b.comap_basic] at hq
  have hc := (ENNReal.ofReal_le_ofReal (inner_le hv t q)).trans hq
  rw [show ENNReal.ofReal ⟪_,_⟫ - (c.window.spectrum _).profile a t id _ q = 0 from
      tsub_eq_zero_of_le hc,
    mul_zero, add_zero,
    ENNReal.ofReal_mul (b.rate_nonneg i), ENNReal.ofReal_sub _ (g_nonneg ht q),
    finsum_unique, b.size_rate,add_sub_cancel_right]
  refine mul_le_mul' le_rfl (tsub_le_tsub
    (ENNReal.ofReal_le_ofReal (inner_le (Finset.mem_insert_self ..) t q)) ?_)
  exact le_iInf fun _ => le_iInf fun _ => g_le_profile hs ht (valid_digit ..) q

lemma Audit.carry (ha : P.Audit b c a t z)
    (hs : recs c a s ≤ z) (ht : axis t ∈ s) {v} (hv : v ∈ P.sites) :
    z.gap (c.D.record (a.site v) id) ≤
      ENNReal.ofReal (base b (insert v s) t - base b s t) := by
  let _ := Fintype.ofFinite ι
  have e : base b (insert v s) t - base b s t = b.η * delta b s (insert v s) t := by
    rw [base,base,integral_const_mul,integral_const_mul,← mul_sub,delta,
      integral_sub (b.integrable_g ..) (b.integrable_g ..)]
  rw [e, show b.η = ∑ᶠ i, b.rate i from rfl, finsum_eq_sum_of_fintype, Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (b.rate_nonneg i)
      (delta_nonneg b ⟨_,ht⟩ (Finset.subset_insert ..) _))]
  exact (b.gap_all _ z).trans (Finset.sum_le_sum fun i _ => ha.carry_coord i hs ht hv)

lemma Valid.deliver (h : P.Valid b t) (hp : P.purchase b c a t ≤ z)
    (hs : recs c a s ≤ z) (ht : axis t ∈ s) (hle : s ⊆ P.sites) :
    z.gap (P.state b c a) ≤ ENNReal.ofReal (base b P.sites t - base b s t) := by
  have step (r : Finset Plane) (hr : r ⊆ P.sites) :
      z.gap (recs c a (r ∪ s)) ≤ ENNReal.ofReal (base b (r ∪ s) t - base b s t) := by
    induction r using Finset.induction_on with
    | empty => simp [State.gap_eq_zero,hs]
    | @insert v r _ ih =>
      obtain ⟨hv,hr⟩ := Finset.insert_subset_iff.mp hr
      have ht' : axis t ∈ r ∪ s := Finset.mem_union_right _ ht
      rw [Finset.insert_union,recs_insert,sup_comm]
      refine (State.gap_sup_increment ..).trans ((add_le_add (ih hr)
        ((h.audit_purchase (hp.trans le_sup_left)).carry le_sup_right ht' hv)).trans ?_)
      rw [← ENNReal.ofReal_add
        (sub_nonneg.mpr (base_mono b ⟨_,ht⟩ Finset.subset_union_right t))
        (sub_nonneg.mpr (base_mono b ⟨_,ht'⟩ (Finset.subset_insert ..) t)),
        add_comm,sub_add_sub_cancel]
  have he := step P.sites le_rfl
  rw [Finset.union_eq_left.mpr hle, ← State.gap_sup] at he
  exact (State.gap_mono le_rfl (h.state_iff.mpr
    ⟨le_sup_right,h.audit_purchase (hp.trans le_sup_left)⟩)).trans he

/-- Box increment for pattern enlargements (robust probe inequality).
Requires a common chosen center, which is automatic if chosen in the first pattern. -/
theorem Valid.increment (c : LocalScene p N) (a : Apt N)
    (h : P.Valid b t) (hQ : Q.Valid b t) (hle : P ≤ Q) :
    (Q.state b c a).val ≤
      (P.state b c a).val.shift ((Q.bill b t - P.bill b t : ℝ) : EReal) := by
  apply (Probe.gap_le_ofReal_iff (sub_nonneg.mpr (h.bill_mono hQ hle))).mp
  let z := P.state b c a ⊔ Q.purchase b c a t
  refine (State.gap_triangle (P.state b c a) z (Q.state b c a)).trans ?_
  dsimp only [z]
  rw [State.gap_sup]
  refine (add_le_add (h.purchase_cost hQ hle le_rfl)
    (hQ.deliver le_sup_right (recs_le.trans le_sup_left) h.center hle.1)).trans ?_
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (h.credit_mono hQ hle))
    (sub_nonneg.mpr (base_mono b h.nonempty hle.1 t)), h.bill_split, hQ.bill_split,
    add_comm, sub_add_sub_comm]

end Pattern

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
