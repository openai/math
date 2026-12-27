module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Redistribute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Pivot

/-!
# Filling redistributed jets

The cost is a bounded dimension loss: rather than independently forcing
compatibility for every possible prescribed data vector, restrict **inputs**
to a large subspace. Uniformity in requested lengths allows both single-point
correction and selector estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

open BSD.P2 Filter
open Real (exp)

section
open Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Dimension loss of a submodule. -/
def loss (P : Submodule K V) : ℝ := finrank K V - finrank K P

variable [Module.Finite K V] [Module.Finite K W]

theorem loss_eq (P : Submodule K V) : loss P = finrank K (V ⧸ P) := by
  rw [loss, sub_eq_iff_eq_add]
  exact_mod_cast P.finrank_quotient_add_finrank.symm

theorem loss_ker (f : V →ₗ[K] W) : loss (LinearMap.ker f) ≤ finrank K W := by
  rw [loss,sub_le_iff_le_add]
  exact_mod_cast f.finrank_range_add_finrank_ker.symm.le.trans
    (Nat.add_le_add_right (LinearMap.range f).finrank_le _)

theorem loss_comap (P : Submodule K W) (f : V →ₗ[K] W) :
    loss (P.comap f) ≤ loss P := by
  simpa only [LinearMap.ker_comp, Submodule.ker_mkQ, ← loss_eq] using loss_ker (P.mkQ.comp f)

theorem loss_inf (P Q : Submodule K V) : loss (P ⊓ Q) ≤ loss P + loss Q := by
  have h : finrank K P + finrank K Q ≤ finrank K V + finrank K ↥(P ⊓ Q) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add_right (P ⊔ Q).finrank_le _
  unfold loss
  have := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at this
  linarith

theorem loss_iInf {ι : Type} [Fintype ι] (P : ι → Submodule K V) :
    loss (⨅ i, P i) ≤ ∑ i, loss (P i) := by
  have h (s : Finset ι) : loss (⨅ i ∈ s, P i) ≤ ∑ i ∈ s, loss (P i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have : (⨅ i ∈ (∅ : Finset ι), P i) = ⊤ := by simp
      rw [this]
      simp [loss]
    | @insert i s hi ih =>
      rw [Finset.iInf_insert,Finset.sum_insert hi]
      exact (loss_inf ..).trans (add_le_add le_rfl ih)
  simpa using h Finset.univ

theorem dimGE_loss {ι : Type} [Fintype ι] (P : Submodule K (ι → K)) (q : ℝ) :
    Masks.DimGE P q ↔ loss P ≤ (1-q) * Fintype.card ι := by
  rw [Masks.DimGE, loss, Module.finrank_fintype_fun_eq_card, sub_mul,one_mul]
  exact (sub_le_sub_iff_left _).symm

end

namespace DivTable

variable {T : Tower} (U S : DivTable T) {n : ℕ+}

def Orients (I : Set (U.Index n)) : Prop := ∀ a, a ∈ I ↔ a.flip ∉ I

theorem exists_orients (hu : U.Paired) (n : ℕ+) :
    ∃ I : Set (U.Index n), U.Orients I := by
  let f := Fintype.equivFin (U.Index n)
  refine ⟨{a | f a < f a.flip}, fun a => ?_⟩
  simp only [_root_.Set.mem_ofPred_eq,Index.flip_flip,not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (f.injective.ne (a.flip_ne hu).symm)⟩

theorem singleton_orients (hu : U.Paired) (a : U.Index n) :
    ∃ I J : Set (U.Index n), U.Orients I ∧ U.Orients J ∧ I ∩ J = {a} := by
  obtain ⟨I,hI⟩ := U.exists_orients hu n
  let s (R : Set (U.Index n)) := {b | b = a ∨ (b.flip ≠ a ∧ b ∈ R)}
  have h (R) (hR : U.Orients R) : U.Orients (s R) := by
    intro b
    simp only [s,_root_.Set.mem_ofPred_eq,Index.flip_flip,hR b]
    have : b = a → b.flip ≠ a := by rintro rfl; exact b.flip_ne hu
    tauto
  refine ⟨_,_,h I hI,h Iᶜ (fun b => not_congr (hI b)), ?_⟩
  ext
  simp only [s,Set.mem_inter_iff,_root_.Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_singleton_iff]
  tauto

/-- Within-pair budget of rows, per unit multiplicity. -/
def Fits (D : ℕ) (r : U.Index n → ℕ) : Prop :=
  ∀ a, r a + r a.flip ≤ a.mult*D

variable {U}

lemma Fits.extend {D : ℕ} {r : U.Index n → ℕ} (hr : U.Fits D r) (hu : U.Paired) :
    ∃ l : U.Index n → ℕ, r ≤ l ∧ ∀ a, l a + l a.flip = a.mult*D := by
  classical
  obtain ⟨I,hI⟩ := U.exists_orients hu n
  refine ⟨fun a => if a ∈ I then r a else a.mult*D - r a.flip, ?_, ?_⟩
  · intro a
    have := hr a
    simp only
    split <;> omega
  · intro a
    have := hr a
    simp only [Index.flip_mult,Index.flip_flip,hI a]
    split_ifs <;> omega

lemma Fits.card {d b : ℕ} {r : U.Index n → ℕ} (hr : U.Fits (d+d+b) r) :
    Fintype.card (Rows r) ≤ d*T.deg n + b*T.deg n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,U.sum_mult_index] at h
  have e : ∑ a : U.Index n, r a.flip = ∑ a, r a :=
    (Equiv.mk Index.flip Index.flip Index.flip_flip Index.flip_flip).sum_comp r
  rw [e,mul_comm,add_mul,add_mul] at h
  rw [card_rows]; omega

variable (U) {K : Type} [NormedField K] (σ : AlgebraicClosure ℚ →+* K)

/-- A cheap approximate right inverse, up to the displayed dimension loss. -/
def CanFill (d : ℕ) (r : U.Index n → ℕ) (C B : ℝ) : Prop :=
  ∃ P : Submodule K (Rows r → K), loss P ≤ C ∧
    ∃ Q : (Rows r → K) →ₗ[K] (S.Mon n d → K),
      (∀ x, ‖Q x‖ ≤ exp B * ‖x‖) ∧ (∀ x ∈ P, U.jets S σ r (Q x) = x)

/-- Can jointly meet requests: preserve jets of input at I, eliminate elsewhere. -/
def Gate (d : ℕ) (r : U.Index n → ℕ) (C B : ℝ) (I : Set (U.Index n)) : Prop :=
  ∃ P : Submodule K (S.Mon n d → K),
    loss P ≤ C ∧ ∀ z ∈ P, ∃ y : S.Mon n d → K,
      ‖y‖ ≤ exp B * ‖z‖ ∧
      (∀ a ∈ I, a.coeffs S σ (r a) y = a.coeffs S σ (r a) z) ∧
      (∀ a ∉ I, a.coeffs S σ (r a) y = 0)

variable {U S σ} {d : ℕ} {r : U.Index n → ℕ} {C B : ℝ}

lemma Safe.injective (h : U.Safe S σ d r B) : Function.Injective (U.jets S σ (d:=d) r) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  simpa [hz] using h z

open Module in
lemma Safe.fill (h : U.Safe S σ d r B) {D E : ℝ}
    (he : Fintype.card (S.Mon n d) ≤ exp E)
    (hb : E+B ≤ D)
    (hlen : (Fintype.card (Rows r) : ℝ) - Fintype.card (S.Mon n d) ≤ C) :
    U.CanFill S σ d r C D := by
  let P := LinearMap.range (U.jets S σ (d:=d) r)
  have hf : finrank K P = Fintype.card (S.Mon n d) :=
    (LinearMap.finrank_range_of_inj h.injective).trans (finrank_fintype_fun_eq_card ..)
  refine ⟨P, by rwa [loss,hf,finrank_fintype_fun_eq_card],?_⟩
  obtain ⟨p⟩ := BSD.Linear.pivot_exists P
  choose y hy using (fun i => (p.basis i).property)
  refine ⟨∑ i, (LinearMap.proj (p.key i)).smulRight (y i),?_,?_⟩
  · intro x
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _i : Fin (finrank K P), exp B * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : ‖y i‖ ≤ exp B := by
          refine (h (y i)).trans ?_
          rw [hy]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (p.norm_basis _)
        rw [norm_smul,mul_comm]
        exact mul_le_mul hi (norm_le_pi_norm x _) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hf]
        exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (pay le_rfl (norm_nonneg _) hb)
  · intro x hx
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,map_sum,map_smul,hy]
    have hs := congrArg Subtype.val (p.basis.sum_repr ⟨x,hx⟩)
    simpa [p.repr_apply] using hs

lemma CanFill.mono (h : U.CanFill S σ d r C B) {l : U.Index n → ℕ} (hl : l ≤ r) :
    U.CanFill S σ d l C B := by
  obtain ⟨P,hp,Q,hQ,e⟩ := h
  let f : (Rows l → K) →ₗ[K] (Rows r → K) :=
    LinearMap.pi (fun x =>
      if hi : x.2.val < l x.1 then LinearMap.proj ⟨x.1,x.2,hi⟩ else 0)
  refine ⟨P.comap f,(loss_comap P f).trans hp, Q.comp f,?_,?_⟩
  · intro x
    refine (hQ (f x)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simp only [f,LinearMap.pi_apply]
    split
    · rw [LinearMap.proj_apply]
      exact norm_le_pi_norm x _
    · simp
  · intro x hx
    funext ⟨a,i,hi⟩
    have := congrFun (e (f x) hx) ⟨a,i,hi.trans_le (hl a)⟩
    simpa [jets_apply,f,hi] using this

lemma CanFill.gate (h : U.CanFill S σ d r C B)
    {F D : ℝ} (hF : ∀ z : S.Mon n d → K, ‖U.jets S σ r z‖ ≤ exp F * ‖z‖)
    (hle : B+F ≤ D) : ∀ I, U.Gate S σ d r C D I := by
  classical
  intro I
  let f : (S.Mon n d → K) →ₗ[K] (Rows r → K) :=
    LinearMap.pi fun x =>
      if x.1 ∈ I then (LinearMap.proj x).comp (U.jets S σ r) else 0
  obtain ⟨P,hp,Q,hQ,hfill⟩ := h
  refine ⟨P.comap f,(loss_comap P f).trans hp,fun z hz => ?_⟩
  have e := hfill (f z) hz
  refine ⟨Q (f z),(hQ _).trans (pay ((show ‖f z‖ ≤ ‖U.jets S σ r z‖ from ?_).trans (hF z))
    (norm_nonneg _) hle), ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simp only [f,LinearMap.pi_apply]
    split
    · exact norm_le_pi_norm (U.jets S σ r z) i
    · simp
  · intro a ha; funext i
    simpa [f,ha,jets_apply,Index.coeffs_apply] using congrFun e ⟨a,i⟩
  · intro a ha; funext i
    simpa [f,ha,jets_apply,Index.coeffs_apply] using congrFun e ⟨a,i⟩

def Focus (S : DivTable T) (σ : Ω →+* K) (d : ℕ) (a : U.Index n) (k : ℕ) (C B : ℝ) : Prop :=
  ∃ P : Submodule K (S.Mon n d → K), loss P ≤ C ∧ ∀ z ∈ P, ∃ y : S.Mon n d → K,
    ‖y‖ ≤ exp B * ‖a.coeffs S σ k z‖ ∧ a.coeffs S σ k (z-y) = 0

lemma CanFill.focus (h : U.CanFill S σ d r C B) {a : U.Index n} {k : ℕ}
    (ha : r a = k) (hr : ∀ c, c ≠ a → r c = 0) :
    Focus S σ d a k C B := by
  subst k
  obtain ⟨P,hp,Q,hQ,hfill⟩ := h
  refine ⟨_,(loss_comap P (U.jets S σ r)).trans hp,fun z hz => ⟨Q (U.jets S σ r z),?_,?_⟩⟩
  · refine (hQ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    rintro ⟨c,i,hi⟩
    have : c = a := by_contra fun hn => (Nat.not_lt_zero _) ((hr c hn) ▸ hi)
    subst c
    exact norm_le_pi_norm (a.coeffs S σ (r a) z) ⟨i,hi⟩
  · rw [map_sub,sub_eq_zero]
    funext i
    exact (congrFun (hfill (U.jets S σ r z) hz) ⟨a,i⟩).symm

lemma gather (h : ∀ a, Focus S σ d a (r a) C B) :
    ∃ P : Submodule K (S.Mon n d → K), loss P ≤ ∑ _a : U.Index n, C ∧
      ∀ z ∈ P, ∀ a : U.Index n, ∃ y : S.Mon n d → K,
        ‖y‖ ≤ exp B * ‖a.coeffs S σ (r a) z‖ ∧
        a.coeffs S σ (r a) (z-y) = 0 := by
  choose Q hQ hf using h
  exact ⟨⨅ a, Q a, (loss_iInf _).trans (Finset.sum_le_sum (fun a _ => hQ a)),
    fun z hz a => hf a z ((Submodule.mem_iInf _).mp hz a)⟩

variable {M : ℕ} {L : ℝ} [CompleteSpace K] [IsAlgClosed K] [RegularField K]

theorem SetUp.fill (h : U.SetUp S n σ M L) (hS : S.Branch) (hU : U.Paired) (b : ℕ) :
    ∃ C, ∀ᶠ d in atTop, ∀ r : U.Index n → ℕ, U.Fits (d+d+b) r →
      U.CanFill S σ d r C (500*rate M L*d) := by
  set D := T.deg n
  let A := ∑ g, (S.pencil n).start g
  refine ⟨((A+(b+1)*D : ℕ) : ℝ),?_⟩
  filter_upwards [h.redistribute hS,S.absorb_mon n h.uu.rate_pos zero_le_one]
    with d hd he r hr
  rw [mul_one] at he
  have hr' : U.Fits (d+d+(b+1)) r :=
    fun a => (hr a).trans (by gcongr; omega)
  obtain ⟨l,hle,hl⟩ := hr'.extend hU
  have hf : U.Fits (d+d+(b+1)) l := fun a => (hl a).le
  refine ((hd l (fun a => by rw [hl]; gcongr; omega)).fill he (le_of_eq (by ring)) ?_).mono hle
  rw [sub_le_iff_le_add]
  have hs : d*D ≤ Fintype.card (S.Mon n d) + A := by
    dsimp only [D]
    rw [← S.pencil_deg]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ d)).trans (Pencil.card_hMon_lower ..)
  exact_mod_cast hf.card.trans (by change d*D + (b+1)*D ≤ A + (b+1)*D + _; omega)

theorem SetUp.gate (h : U.SetUp S n σ M L) (hS : S.Branch) (hU : U.Paired) (b : ℕ) :
    ∃ C, ∀ᶠ d in atTop, ∀ r : U.Index n → ℕ, U.Fits (d+d+b) r →
      ∀ I, U.Gate S σ d r C (506*rate M L*d) I := by
  obtain ⟨C,hC⟩ := h.fill hS hU b
  refine ⟨C,?_⟩
  filter_upwards [hC,h.us.forward_coeff,eventually_ge_atTop b] with d hd hf hb r hr
  refine (hd r hr).gate (F := 6*rate M L*d) (fun z => ?_) (le_of_eq (by ring))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro ⟨a,i⟩
  exact hf a z i (i.isLt.le.trans ((Nat.le_add_right _ _).trans ((hr a).trans (by
    calc
      _ ≤ M*(4*d) := Nat.mul_le_mul (h.us.cap _) (by omega)
      _ = _ := by ring))))

/-- Shallow corrections through prescribed 'twice' depths.
Input restricted to one large space; outputs can depend on the center. -/
theorem SetUp.correct (h : U.SetUp S n σ M L) (hS : S.Branch) (hU : U.Paired) (b : ℕ) :
    ∃ C, ∀ᶠ d in atTop, ∀ r : U.Index n → ℕ, (∀ a, r a ≤ a.mult*(d+d+b)) →
      ∃ P : Submodule K (S.Mon n d → K), loss P ≤ C ∧ ∀ z ∈ P, ∀ a : U.Index n, ∃ y : S.Mon n d → K,
        ‖y‖ ≤ exp (500*rate M L*d)*‖a.coeffs S σ (r a) z‖ ∧
        a.coeffs S σ (r a) (z-y) = 0 := by
  classical
  obtain ⟨C,hC⟩ := h.fill hS hU b
  refine ⟨∑ _a : U.Index n, C,?_⟩
  filter_upwards [hC] with d hd r hr
  let l (a c : U.Index n) := if c = a then r c else 0
  have hl (a) : U.Fits (d+d+b) (l a) := by
    intro c
    unfold l
    split_ifs with h1 h2 h2
    · exact (c.flip_ne hU (h2.trans h1.symm)).elim
    · simpa using hr c
    · simpa using hr c.flip
    · simp
  exact gather fun a => (hd _ (hl a)).focus (by simp [l]) (fun c hn => by simp [l, hn])

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
