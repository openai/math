module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis.Run.Request.Gift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scale

/-!
# Linear threading of peaks

Peaks are dual to short jet rows. Choose them independently and combine over
any kept sources. Send each basis vector to its twisted head.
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

namespace Run

variable (r : Run D hs n)

def bed (a : S.Index n) :=
  Submodule.span ℂ (Set.range fun j => (r.request a j).peak)

variable (keep : Set (S.Index n))

abbrev Keys := Σ a : keep, r.Ticket a

def vector (i : r.Keys keep) := (r.request i.1 i.2).peak

def extract : (S.Mon n r.d → ℂ) →ₗ[ℂ] (r.Keys keep → ℂ) :=
  LinearMap.pi fun i => (coeff i.2.val).comp (i.1.val.read S σ)

lemma dual (i j : r.Keys keep) :
    r.extract keep (r.vector keep i) j = if j = i then 1 else 0 := by
  rcases i with ⟨a, i⟩
  rcases j with ⟨b, j⟩
  rw [show r.extract keep (r.vector keep ⟨a, i⟩) ⟨b, j⟩ = _ from (r.request a i).peak_low b j.val j.isLt]
  by_cases h : b = a
  · subst b
    simp [coeff_X_pow, Fin.val_inj]
  · simp [show b.val ≠ a.val from fun e => h (Subtype.ext e),
      show (⟨b, j⟩ : r.Keys keep) ≠ ⟨a, i⟩ from fun e => h (congrArg Sigma.fst e)]

def combine := Fintype.linearCombination ℂ (r.vector keep)

lemma read_back : Function.LeftInverse (r.extract keep) (r.combine keep) := by
  intro x
  funext i
  simp [combine, Fintype.linearCombination_apply, Finset.sum_apply, dual]

lemma sup_bed : (⨆ a ∈ keep, r.bed a) = LinearMap.range (r.combine keep) := by
  rw [combine, Fintype.range_linearCombination]
  apply le_antisymm
  · refine iSup₂_le fun a ha => Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨⟨a, ha⟩, i⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨a, i⟩, rfl⟩
    exact (le_iSup₂ (f := fun a (_:a∈keep) => r.bed a) a.val a.prop)
      (Submodule.subset_span ⟨i, rfl⟩)

lemma cost (z) (hz : ‖z‖ ≤ 1) (i) :
    ‖r.extract keep z i‖ ≤ exp (2*r.B) := by
  obtain ⟨G, hG⟩ := Ride.thru r.aligned i.1.val
  rw [extract, LinearMap.pi_apply, LinearMap.comp_apply,
    ← (r.rotation i.1).choose_spec.2 G hG z, two_mul]
  apply r.spin_bound (r.path_form G [] i.1 z)
  · exact fun x hx => (r.print (.inl rfl) G z _ x hx).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le hz)
  · exact i.2.isLt.le.trans (Nat.mul_le_mul_left _ (by unfold prefixLen N; omega))

lemma mass_eq : mass keep * T.deg n = ∑ a : keep, (a.val.mult : ℝ) := by
  have hd : (0:ℝ) < T.deg n := by exact_mod_cast T.deg_pos n
  rw [mass, div_mul_cancel₀ _ hd.ne']
  simp_rw [Set.indicator_apply]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

lemma mass_le : mass keep ≤ 1 := by
  have hd : (0:ℝ) < T.deg n := by exact_mod_cast T.deg_pos n
  rw [mass, div_le_iff₀ hd, one_mul, ← sum_mult_index S n, Nat.cast_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Set.indicator_apply]
  split
  · exact le_rfl
  · positivity

lemma count :
    (Fintype.card (r.Keys keep) : ℝ) = mass keep * T.deg n * r.prefixLen := by
  rw [mass_eq]
  simp [Keys, Ticket, Finset.sum_mul]

lemma count_le :
    (Fintype.card (r.Keys keep) : ℝ) ≤ (T.deg n : ℝ) * r.d := by
  rw [count]
  apply mul_le_mul (mul_le_of_le_one_left (by positivity) (mass_le _)) _
    (by positivity) (by positivity)
  exact_mod_cast Nat.sub_le ..

open Module

lemma dimension {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hl : (1-η)*(r.d+1 : ℝ) ≤ r.prefixLen) :
    Masks.DimGE (⨆ a ∈ keep, r.bed a) (mass keep - η) := by
  have hd : (0:ℝ) < T.deg n := by exact_mod_cast T.deg_pos n
  have m0 : 0 ≤ mass keep :=
    nonneg_of_mul_nonneg_left (by rw [mass_eq]; positivity) hd
  rw [sup_bed, Masks.DimGE,
    LinearMap.finrank_range_of_inj (r.read_back keep).injective,
    finrank_fintype_fun_eq_card, count]
  have mp : mass keep - η ≤ mass keep * (1-η) := by
    linarith only [mul_le_of_le_one_right hη.le (mass_le keep)]
  refine (mul_le_mul mp (S.card_mon_upper n r.d) (by positivity)
    (mul_nonneg m0 (sub_nonneg.mpr hη'))).trans ?_
  rw [mul_comm _ (T.deg n : ℝ), mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left hl (mul_nonneg m0 hd.le)

def twist (c : S.Index n → C.D → ℂ) (i : r.Keys keep) :=
  (r.request i.1 i.2).head (c i.1)

def Y (c : S.Index n → C.D → ℂ) :=
  (Fintype.linearCombination ℂ (r.twist keep c)).comp (r.extract keep)

lemma Y_zero : r.Y keep 0 = 0 := by
  ext
  simp [Y, Fintype.linearCombination_apply, twist, Request.head_zero]

def atPoint (G : Ride C L n) (x : C.D) :
    (S.Mon n r.d → ℂ) →ₗ[ℂ] ℂ :=
  (grLinear (G.g x) r.d).comp (S.sections σ).toLinearMap

lemma twist_display (count : (T.deg n : ℝ) * r.d ≤ exp r.B)
    {c : S.Index n → C.D → ℂ} (z : S.Mon n r.d → ℂ)
    (hz : z ∈ ⨆ a ∈ keep, r.bed a) (nz : ‖z‖ ≤ 1)
    (G : Ride C L n) (f : C.D → ℂ) {E : ℝ}
    (each : ∀ i : r.Keys keep,
      Display ((r.request i.1 i.2).report G (c i.1) f) E) :
    Display ((G.form hs z).error (G.form hs (r.Y keep c z)) f) (E+3*r.B) := by
  rw [sup_bed] at hz
  let w := r.extract keep z
  have e : z = r.combine keep w := by
    dsimp [w]
    obtain ⟨y, rfl⟩ := hz
    rw [r.read_back keep y]
  intro x hx hr

  let W := spanFS (BasisRatio.ratio T.refLow S.low (C.foot x)) ^ r.d
  have hW : 0 ≤ W := by unfold W spanFS; positivity
  let t := r.atPoint G x
  change ‖t (Fintype.linearCombination ℂ (r.twist keep c) w) - f x * t z‖ ≤ exp _ * W
  rw [e, combine, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum, map_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n:=fun _ => exp (2*r.B)*(exp E * W)) ?_).trans ?_
  · intro i _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm (f x), ← mul_sub, norm_mul]
    exact mul_le_mul (r.cost keep z nz i) (each i x hx hr) (norm_nonneg _) (Real.exp_pos _).le
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc _ (exp E), ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (product_bound ((r.count_le keep).trans count) le_rfl (Real.exp_pos _).le (by linarith)) hW

theorem thread {K J η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (count : (T.deg n : ℝ) * r.d ≤ exp r.B)
    (hl : (1-η)*(r.d+1 : ℝ) ≤ r.prefixLen)
    (hr : r.R+r.R ≤ K*J^2)
    (hB : 17*r.B-r.loss ≤ (K-J*η)*r.d) :
    CoreThread M hs n r.d η J K := by
  refine ⟨r.bed, fun keep => ⟨r.dimension keep hη hη' hl, ?_⟩⟩
  intro V _ c hc
  refine ⟨r.Y keep c, fun h => h ▸ r.Y_zero keep, ?_⟩
  intro z hz nz g _ f hf h hg
  let G : Ride C L n := ⟨g, hg⟩
  refine (r.twist_display keep count z hz nz G f (E:=V+14*r.B-r.loss) ?_).mono (by linarith)
  have hrad : r.R ≤ K*J^2 := by linarith [r.radius]
  intro i
  refine (r.request i.1 i.2).display G ?_ ((hc _ i.1.prop).mono hrad) (hf.mono hrad)
  exact fun k hk hit x hx => h k (hk.trans hr) i.1.val hit i.1.prop (C.explore_mono hrad hx)

end Run

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis
