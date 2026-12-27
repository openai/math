module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Fill

/-!
# Coarse gates on high covers

At fixed levels m | n, generate the high sections by pulling low sections
and multiplying by an arbitrary high section of a fixed degree. On BG
coordinates this map has zero exponential rate and admits a right inverse
also of zero rate, so low-cost gates lift across levels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace DivTable

open BSD.P2
open scoped PowerSeries

open Filter LineBundle
open Real (exp)
open scoped Classical

variable {T : Tower} (S : DivTable T) {m n : ℕ+}
    {K : Type} [NormedField K] (σ : AlgebraicClosure ℚ →+* K)

abbrev GenBC (i : S.Gen n) :
    (((T.line n).bc σ) ^ ((S.pencil n).start i)).Section :=
  ((S.data n).split i).bc σ

section
variable {d : ℕ}

abbrev monBC (i : S.Mon n d) := (S.data n).basisBC σ d i

lemma sections_single (i : S.Mon n d) :
    S.sections σ (Pi.single i 1) = S.monBC σ i := by
  simp [sections,GPencilData.sectionsBC_apply,Pi.single_apply,monBC]

lemma sections_sum (z : S.Mon n d → K) :
    S.sections σ z = ∑ i, z i • S.monBC σ i :=
  (S.data n).sectionsBC_apply ..

variable {R : Type} [CommRing R] {f : K →+* R}

lemma read_monBC (u : ((T.line n).bc σ).Total f) (i : S.Mon n d) :
    u.read (S.monBC σ i) = u.read (S.GenBC σ i.1.gen) *
      u.coord ((S.sec n).bc σ) ^ i.1.x *
      u.coord ((T.liftSection n T.R).bc σ) ^ i.1.y := by
  rw [monBC, GPencilData.basisBC_apply, Total.read_bc, GPencilData.read_basis]
  rfl

lemma read_unitGen (u : ((T.line n).bc σ).Total f) :
    u.read (S.GenBC σ (S.pencil n).unit) = 1 := by
  have h := congrArg ((show (T.line n).Total (f.comp σ) from u).read)
    (S.data n).split_unit
  rw [Total.read_regrade,Total.read_one] at h
  exact h

end

variable (h : (m : ℕ) ∣ n)

section
variable {D d : ℕ}

/-- Block injection construction (no injectivity required): multiply
pulled low columns by a high monomial. -/
def block (i : S.Mon n D) :
    (S.Mon m d → K) →ₗ[K] (S.Mon n (D+d) → K) :=
  (S.sections σ).symm.toLinearMap.comp
    ((Section.gmulLinear (S.monBC σ i)).comp
      (((T.drop h).lift σ).comp (S.sections σ).toLinearMap))

lemma sections_block (i : S.Mon n D) (z : S.Mon m d → K) :
    S.sections σ (S.block σ h i z) =
      (S.monBC σ i).gmul ((T.drop h).lift σ (S.sections σ z)) :=
  (S.sections σ).apply_symm_apply _

lemma block_coeffs_zero {U : DivTable T} {a : U.Index n} {z : S.Mon m d → K}
    (i : S.Mon n D) {l : ℕ} (hz : (a.down h).coeffs S σ l z = 0) :
    a.coeffs S σ l (S.block σ h i z) = 0 := by
  obtain ⟨ζ,-,he⟩ := (T.drop h).jet_lift σ a (a.down h) rfl rfl
  rw [Index.coeffs_zero_iff] at hz ⊢
  rw [Index.read_eq,sections_block,Index.jet_eq,Total.read_gmul,
    ← Index.jet_eq _ _ ((T.drop h).lift σ _), he, ← Index.read_eq,
    PowerSeries.order_mul]
  apply le_trans _ (le_add_self)
  refine PowerSeries.nat_le_order _ _ (fun j hj => ?_)
  rw [PowerSeries.coeff_rescale,
    PowerSeries.coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast hj) hz),mul_zero]

lemma block_reaches (hD : S.topStart n ≤ D) (l : S.Mon n (D+d)) :
    ∃ (i : S.Mon n D) (j : S.Mon m d), S.block σ h i (Pi.single j 1) = Pi.single l 1 := by
  rcases l with ⟨⟨g,x,y⟩,hl⟩
  change (S.pencil n).start g + x + y = D+d at hl
  obtain ⟨x₁,y₁,x₂,y₂,h₁,h₂,rfl,rfl⟩ :
      ∃ x₁ y₁ x₂ y₂, (S.pencil n).start g + x₁ + y₁ = D ∧ x₂+y₂ = d ∧
        x = x₁+x₂ ∧ y = y₁+y₂ := by
    have := (S.start_le g).trans hD
    refine ⟨x - d, y - (d - x), min x d, d-x, ?_⟩
    omega
  refine ⟨⟨⟨g,x₁,y₁⟩,h₁⟩, ⟨⟨(S.pencil m).unit,x₂,y₂⟩,?_⟩, ?_⟩
  · simp [PencilData.weight,((S.pencil m).good.start_eq_zero _).mpr rfl,h₂]
  · apply (S.sections σ).injective
    erw [sections_block,sections_single,sections_single]
    apply Section.ext_read
    intro R _ _ f u
    rw [Total.read_gmul, ← Tower.Transfer.push_read,
      read_monBC,read_monBC,read_monBC]
    dsimp only
    rw [read_unitGen]
    unfold sec
    rw [Tower.Transfer.push_coord,Tower.Transfer.push_coord,pow_add,pow_add]
    ring

private def baseCol (i : S.Mon n D) (g : S.Gen m) :
    S.Mon n (D + (S.pencil m).start g) → K :=
  (S.sections σ).symm ((S.monBC σ i).gmul ((T.drop h).lift σ (S.GenBC σ g)))

private def shiftCol (j : S.Mon m d)
    (p : S.Mon n (D + (S.pencil m).start j.1.gen)) : S.Mon n (D+d) :=
  ⟨⟨p.1.gen,p.1.x + j.1.x, p.1.y + j.1.y⟩, by
    have hp := p.2
    have hj := j.2
    unfold PencilData.weight at *
    dsimp only
    omega⟩

private lemma block_single (i : S.Mon n D) (j : S.Mon m d) :
    S.block σ h i (Pi.single j 1) =
      ∑ p, S.baseCol σ h i j.1.gen p • Pi.single (S.shiftCol (n:=n) j p) 1 := by
  apply (S.sections σ).injective
  erw [sections_block,sections_single,map_sum]
  apply Section.ext_read
  intro R _ _ f u
  let x := u.coord ((S.sec n).bc σ)
  let y := u.coord ((T.liftSection n T.R).bc σ)
  let v := S.baseCol σ h i j.1.gen
  have e : u.read ((S.monBC σ i).gmul ((T.drop h).lift σ (S.monBC σ j))) =
      u.read (S.sections σ v) * (x ^ j.1.x * y ^ j.1.y) := by
    unfold v baseCol
    rw [LinearEquiv.apply_symm_apply, Total.read_gmul, Total.read_gmul,
      ← Tower.Transfer.push_read, ← Tower.Transfer.push_read,
      S.read_monBC σ _ j]
    unfold x y sec
    rw [Tower.Transfer.push_coord,Tower.Transfer.push_coord]
    ring
  rw [e, sections_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  erw [map_smul (S.sections σ), sections_single]
  rw [Total.read_smul, Total.read_smul, read_monBC, read_monBC]
  dsimp only [shiftCol]
  rw [pow_add,pow_add]
  unfold x y v
  ring!

end

private lemma bound_single (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d (i : S.Mon n D) (j : S.Mon m d),
      ‖S.block σ h i (Pi.single j 1)‖ ≤ C := by
  let F (p : S.Mon n D × S.Gen m) := ∑ k, ‖S.baseCol σ h p.1 p.2 k‖
  obtain ⟨C,hC⟩ := (Set.finite_range F).bddAbove
  refine ⟨max C 0, le_max_right .., fun d i j => ?_⟩
  rw [block_single]
  apply (norm_sum_le ..).trans
  exact le_trans (by simp [F,norm_smul,Pi.norm_single])
    ((hC (Set.mem_range_self (i,j.1.gen))).trans (le_max_left ..))

private lemma sum_repr {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → K) :
    ∑ i, z i • Pi.single i (1:K) = z := by
  ext; simp [Pi.single_apply]

lemma bound_block (D : ℕ) {E : ℝ} (hE : 0 < E) :
    ∀ᶠ d in atTop, ∀ i : S.Mon n D, ∀ z : S.Mon m d → K,
      ‖S.block σ h i z‖ ≤ exp (E*d)*‖z‖ := by
  obtain ⟨C,hC,hb⟩ := S.bound_single σ h D
  filter_upwards [S.absorb_mon m hE hC] with d hd i z
  conv_lhs => rw [← sum_repr z,map_sum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j : S.Mon m d, ‖z‖*C := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [map_smul,norm_smul]
      exact mul_le_mul (norm_le_pi_norm z j) (hb d i j) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm ‖z‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

lemma block_split {D : ℕ} (hD : S.topStart n ≤ D) (d : ℕ) :
    ∃ v : S.Mon n D → ((S.Mon n (D+d) → K) →ₗ[K] (S.Mon m d → K)),
      (∀ z, ∑ i, S.block σ h i (v i z) = z) ∧
      (∀ i z, ‖v i z‖ ≤ Fintype.card (S.Mon n (D+d))*‖z‖) := by
  choose f g he using S.block_reaches σ h (d:=d) hD
  let A (i : S.Mon n D) (l : S.Mon n (D+d)) : S.Mon m d → K :=
    if i = f l then Pi.single (g l) 1 else 0
  let v i : (S.Mon n (D+d) → K) →ₗ[K] (S.Mon m d → K) :=
    ∑ l, (LinearMap.proj l).smulRight (A i l)
  have hv (i) (z) : v i z = ∑ l, z l • A i l := by simp [v]
  refine ⟨v,fun z => ?_,fun i z => ?_⟩
  · simp only [hv,map_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) (sum_repr z)
    rw [Finset.sum_eq_single_of_mem (f l) (Finset.mem_univ _)]
    · unfold A; rw [map_smul,_root_.ite_eq_left rfl,he]
    · intro j _ hj; simp [A,hj]
  · rw [hv]
    apply (norm_sum_le ..).trans
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_smul]
    unfold A
    split
    · simpa [Pi.norm_single] using norm_le_pi_norm z l
    · simp

variable {S σ} {U : DivTable T} {M : ℕ} {L : ℝ} [CompleteSpace K] [IsAlgClosed K] [RegularField K]

/-- A low assay suffices for gates on pullbacks to a higher level. -/
lemma SetUp.pull_gate (hsetup : U.SetUp S m σ M L)
    (hS : S.Branch) (hU : U.Paired) (b : ℕ) :
    ∃ C, ∀ᶠ d in atTop, ∀ r : U.Index m → ℕ, U.Fits (d+d+b) r →
      ∀ I, U.Gate S σ d (r ∘ Index.down h) C (509*rate M L*d) (Index.down h ⁻¹' I) := by
  let D := S.topStart n
  obtain ⟨C,hC⟩ := hsetup.gate hS hU (D+D+b)
  set E := rate M L
  have hE := hsetup.uu.rate_pos
  refine ⟨∑ _i : S.Mon n D, C, ?_⟩
  have hs : Tendsto (fun d => d-D) atTop atTop :=
    tendsto_atTop.2 fun t => (eventually_ge_atTop (t+D)).mono (fun x hx => by omega)
  filter_upwards [hs.eventually hC,hs.eventually (S.bound_block σ h D hE),
    S.absorb_mon n hE (show (0:ℝ) ≤ 1 by norm_num),
    exp_absorb hE (Fintype.card (S.Mon n D)), eventually_ge_atTop D] with
    d0 hg hb hc hc' hd r hr I
  set d := d0-D
  have he : d0 = D+d := by omega
  -- don't rewrite in d
  rw [he] at hc hc' hr ⊢
  obtain ⟨P,hP,hp⟩ := hg r (by rwa [show d+d+(D+D+b) = D+d+(D+d)+b by omega]) I
  obtain ⟨v,vg,vn⟩ := S.block_split σ h (le_refl D) d
  refine ⟨⨅ i, P.comap (v i), (loss_iInf _).trans (Finset.sum_le_sum
    (fun i _ => (loss_comap ..).trans hP)), fun z hz => ?_⟩
  choose y hy hy1 hy2 using fun i => hp (v i z) ((Submodule.mem_iInf _).mp hz i)
  rw [mul_one] at hc
  have hy' (i) : ‖y i‖ ≤ exp (507*E*↑(D+d))*‖z‖ := by
    refine (hy i).trans (pay ((vn i z).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _) ?_)
    have hd' : (d:ℝ) ≤ ↑(D+d) := by exact_mod_cast Nat.le_add_left d D
    linarith only [mul_le_mul_of_nonneg_left hd' hE.le]
  refine ⟨∑ i, S.block σ h i (y i), ?_, ?_, ?_⟩
  · apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _i : S.Mon n D, exp (508*E*↑(D+d))*‖z‖ := by
        refine Finset.sum_le_sum fun i _ => (hb i _).trans (pay (hy' i) (norm_nonneg _) ?_)
        have hd' : (d:ℝ) ≤ ↑(D+d) := by exact_mod_cast Nat.le_add_left d D
        linarith only [mul_le_mul_of_nonneg_left hd' hE.le]
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans
          (pay le_rfl (norm_nonneg _) (le_of_eq (by ring)))
  · intro a ha
    conv_rhs => rw [← vg z]
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    apply block_coeffs_zero
    rw [map_sub,sub_eq_zero]
    exact hy1 i _ ha
  · intro a ha
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => S.block_coeffs_zero σ h i (hy2 i _ ha)

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
