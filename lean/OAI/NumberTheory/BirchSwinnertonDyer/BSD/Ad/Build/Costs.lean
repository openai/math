module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Compact
import Mathlib.Analysis.MeanInequalities

/-! Cost auxiliaries for price construction:
* matrix applications and masking in TF
* LSE duality (linearize Kraus)
* Euclidean joint matrix bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat Filter Topology
open scoped _root_.Matrix Kronecker

variable {E K I J : Type}

namespace BSD.Ad.Build
section
variable [Field K] {a b c : Box E}
variable (F : TF E K)

theorem read_mul_le {f : c.I → a.I} {g : c.I → b.I}
    (hf : c.fmt.Morph a.fmt f) (hg : c.fmt.Morph b.fmt g)
    (x : a.I → K) (y : b.I → K) :
    F (c.tensor fun i => x (f i) * y (g i)) ≤ F (a.tensor x) + F (b.tensor y) := by
  rw [← F.mul]
  exact F.read_le (a.tensor x * b.tensor y).val (fun i => (f i, g i))
    (fun _ _ _ h => ⟨hf h, hg h⟩)

theorem sum_snd_le [Fintype b.I] (x : a.I × b.I → K) :
    F (a.tensor fun i => ∑ j, x (i,j)) ≤ F ((a.prod b).tensor x) := by
  classical
  let k : Ker (a.prod b) a K := Ker.delta K Prod.fst Format.morph_fst
  have e : k.act x = (fun i => ∑ j, x (i,j)) := by
    funext i
    let := Fintype.ofFinite a.I
    rw [Ker.act_apply]
    change ∑ᶠ j : a.I × b.I, x j * k.val j i = _
    unfold k
    simp_rw [Ker.delta_val, finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right]
    simp [mul_ite]
  rw [← e]
  exact F.act_le k (fun i j => by rw [Ker.delta_val]; split <;> simp) x

theorem mulVec_le [Fintype b.I] (M : Matrix a.I b.I K) (x : b.I → K) :
    F (a.tensor (M *ᵥ x)) ≤ F (Ten.choi a b M) + F (b.tensor x) :=
  (sum_snd_le F (a := a) (b := b) (fun z => M z.1 z.2 * x z.2)).trans
    (read_mul_le F (a := a.prod b) (b := b) (c := a.prod b)
    (f := id) (fun _ _ _ h => h) Format.morph_snd
    (fun z => M z.1 z.2) x)

end

theorem dual [Fintype I] {s w : ℝ} (hs : 0 < s) (hw : s < w)
    {x : I → WithBot ℝ} {a : WithBot ℝ} :
    lse s x ≤ a ↔ ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i ≤ 1 →
      ∑ i, credit w (fee (w-s) (p i)) * credit w (x i) ≤ credit w a := by
  have wp := hs.trans hw
  have d := sub_pos.mpr hw
  have sum : (w-s)/w + s/w = 1 := by rw [← add_div, sub_add_cancel, div_self wp.ne']
  constructor
  · intro h p hp hp₁
    obtain ⟨q,hq,hq₁,hx⟩ := (lse_le_iff_weights hs).mp h
    have bound :
        ∑ i, credit w (fee (w-s) (p i)) * credit w (fee s (q i)) ≤ 1 := by
      apply (Finset.sum_le_sum (g := fun i => (w-s)/w * p i + s/w * q i) ?_).trans
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← sum]
        exact add_le_add (mul_le_of_le_one_right (by positivity) hp₁)
          (mul_le_of_le_one_right (by positivity) hq₁)
      intro i _
      rw [credit_fee' wp d (hp i), credit_fee' wp hs (hq i)]
      exact Real.geom_mean_le_arith_mean2_weighted
        (by positivity) (by positivity) (hp _) (hq _) sum
    refine le_trans ?_ (mul_le_of_le_one_left (credit_nonneg ..) bound)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc, ← credit_add _ _ a, add_comm]
    exact mul_le_mul_of_nonneg_left ((credit_le wp).mpr (hx i)) (credit_nonneg ..)
  · intro h
    generalize e : lse s x = b
    induction b with
    | bot => exact bot_le
    | coe b =>
      let p i := credit s (↑(-b) + x i)
      have hp i : 0 ≤ p i := credit_nonneg ..
      have e₁ : ∑ i, p i = 1 := by
        unfold p; rw [← credit_lse hs, add_lse, e, ← WithBot.coe_add, neg_add_cancel,
          WithBot.coe_zero,credit_zero]
      apply (credit_le wp).mp
      apply le_trans _ (h p hp e₁.le)
      have : credit w ↑b = (∑ i, p i) * credit w ↑b := by rw [e₁,one_mul]
      rw [this,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have bnd : fee w (p i) = fee (w-s) (p i) + fee s (p i) := by
        rw [← fee_add_left,sub_add_cancel]
      have eqi : fee s (p i) = ↑(-b) + x i := fee_credit hs _
      conv_lhs => rw [← credit_fee wp (hp i)]
      rw [← credit_add, ← credit_add, bnd, add_assoc,eqi,
        add_right_comm _ (x i), ← WithBot.coe_add,neg_add_cancel,WithBot.coe_zero, zero_add]

section
variable {m : I → Type} {n : Type} [∀ i, Finite (m i)]

/-- Joint operator norm (concatenate outputs). -/
def joint [Finite I] [Finite n] (M : ∀ i, Matrix (m i) n ℂ) : ℝ :=
  Matrix.opNorm (Matrix.of fun (j : Σ i, m i) => M j.1 j.2)

theorem joint_le_iff [Fintype I] [Fintype n]
    (M : ∀ i, Matrix (m i) n ℂ) {r} (hr : 0 ≤ r) :
    joint M ≤ r ↔ ∀ x, (∑ i, l2 (M i *ᵥ x) ^ 2) ≤ (r * l2 x)^2 := by
  rw [joint, Matrix.opNorm_le_iff _ hr]
  exact forall_congr' fun x => by
    rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg hr (l2_nonneg _)), l2_sigma_sq]
    rfl

variable [Finite I] [Finite n]

theorem joint_nonneg (M : ∀ i, Matrix (m i) n ℂ) : 0 ≤ joint M :=
  Matrix.opNorm_nonneg _

theorem joint_kron [Finite J] {p : Type} [Finite p] (M : ∀ i, Matrix (m i) n ℂ)
    (N : Matrix J p ℂ) :
    joint (fun i => M i ⊗ₖ N) = joint M * N.opNorm := by
  let e : (Σ i, m i × J) ≃ (Σ i, m i) × J :=
    ⟨fun x => (⟨x.1,x.2.1⟩,x.2.2), fun y => ⟨y.1.1,y.1.2,y.2⟩, fun _ => rfl,fun _ => rfl⟩
  rw [joint,joint,← Matrix.opNorm_kronecker]
  conv_rhs => rw [← Matrix.opNorm_submatrix_equiv _ e (Equiv.refl (n × p))]
  rfl

theorem continuous_joint : Continuous (joint (m := m) (n := n)) :=
  Matrix.continuous_opNorm.comp (continuous_pi fun j =>
    continuous_pi fun k => by
      change Continuous (fun x : ∀ i, Matrix (m i) n ℂ => x j.1 j.2 k)
      fun_prop)

end

theorem joint_unit [Finite I] [Finite J] (M : Matrix I J ℂ) :
    joint (fun _ : Unit => M) = M.opNorm := by
  let e : (Σ _ : Unit, I) ≃ I := ⟨fun x => x.2, fun i => ⟨(),i⟩,fun _ => rfl,fun _ => rfl⟩
  exact M.opNorm_submatrix_equiv e (Equiv.refl _)

/-- Parameters for local envelope. -/
structure Desk (E K : Type) [Field K] where
  H : TF E K
  σ : K →+* ℂ
  lam : ℝ
  w : ℝ
  pos : 0 < lam
  le : lam ≤ w
  triv : H.Triv

namespace Desk

variable [Field K] (d : Desk E K)

theorem wp : 0 < d.w := d.pos.trans_le d.le
theorem gap : d.lam/2 < d.w := (half_lt_self d.pos).trans_le d.le

/-- Cost before subadditive envelope. -/
def raw (t : Ten E K) : ℝ :=
  credit d.w (d.H t + fee d.lam (t.mapCoeff d.σ).frob)

theorem raw_nonneg (t) : 0 ≤ d.raw t := credit_nonneg ..

/-- Linear inequality system for PF. -/
@[mk_iff]
structure Accept (f : Ten E K → ℝ) : Prop where
  nn (t) : 0 ≤ f t
  add (b : Box E) (x y) : f (b.tensor (x+y)) ≤ f (b.tensor x) + f (b.tensor y)
  act {I : Type} [Fintype I] (c : I → Box E) (b : Box E) [Fintype b.I]
    (M : ∀ i, Matrix (c i).I b.I K)
    (a : WithBot ℝ) (ha : ∀ i, d.H (Ten.choi (c i) b (M i)) ≤ a)
    (r) (hr : joint (fun i => (M i).map d.σ) ≤ r)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i ≤ 1) (x : b.I → K) :
    ∑ i, credit d.w (fee (d.w-d.lam/2) (p i)) * f ((c i).tensor (M i *ᵥ x)) ≤
      credit d.w (a + fee d.lam r) * f (b.tensor x)

theorem isClosed : IsClosed {f | d.Accept f} := by
  simp only [accept_iff,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  repeat' first
    | apply IsClosed.inter
    | apply isClosed_iInter; intro x
    | exact isClosed_le (by fun_prop) (by fun_prop)

namespace Accept

variable {d} {f g : Ten E K → ℝ}

theorem combo (hf : d.Accept f) (hg : d.Accept g) : d.Accept (f+g) where
  nn t := add_nonneg (hf.nn t) (hg.nn t)
  add b x y := (add_le_add (hf.add ..) (hg.add ..)).trans_eq (add_add_add_comm ..)
  act c b _ M a ha r hr p hp h₁ x := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    exact add_le_add (hf.act c b M a ha r hr p hp h₁ x)
      (hg.act c b M a ha r hr p hp h₁ x)

variable (hf : d.Accept f)
include hf

theorem smul {u : ℝ} (hu : 0 ≤ u) : d.Accept (u • f) where
  nn t := mul_nonneg hu (hf.nn t)
  add b x y := (mul_le_mul_of_nonneg_left (hf.add ..) hu).trans_eq (mul_add ..)
  act c b _ M a ha r hr p hp h₁ x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ u, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.act c b M a ha r hr p hp h₁ x) hu

theorem lse_act [Fintype I] (c : I → Box E) (b : Box E) [Fintype b.I]
    (M : ∀ i, Matrix (c i).I b.I K)
    (a : WithBot ℝ) (ha : ∀ i, d.H (Ten.choi (c i) b (M i)) ≤ a)
    (r) (hr : joint (fun i => (M i).map d.σ) ≤ r) (x : b.I → K) :
    lse (d.lam/2) (fun i => fee d.w (f ((c i).tensor (M i *ᵥ x)))) ≤
      (a + fee d.lam r) + fee d.w (f (b.tensor x)) := by
  rw [dual (half_pos d.pos) d.gap]
  simp only [credit_add,fun t => credit_fee d.wp (hf.nn t)]
  intro p hp h₁
  rw [← credit_add]
  exact hf.act c b M a ha r hr p hp h₁ x

theorem single (c b : Box E) [Fintype b.I] (M : Matrix c.I b.I K)
    (a) (ha : d.H (Ten.choi c b M) ≤ a)
    (r) (hr : (M.map d.σ).opNorm ≤ r) (x : b.I → K) :
    f (c.tensor (M *ᵥ x)) ≤ credit d.w (a + fee d.lam r) * f (b.tensor x) := by
  simpa using hf.act (fun _ : Unit => c) b (fun _ => M) a (fun _ => ha) r
    (by rwa [joint_unit]) (fun _ => 1) (fun _ => zero_le_one) (by simp) x

theorem bound (t : Ten E K) : f t ≤ d.raw t * f 1 := by
  let b := Box.unit E
  let : Unique b.I := inferInstanceAs (Unique Unit)
  let := Fintype.ofFinite b.I
  let M : Matrix t.I b.I K := Matrix.of fun i _ => t.val i
  have h := hf.single t.toBox b M (d.H t)
    (d.H.read_le (b := t.toBox.prod b) t.val Prod.fst Format.morph_fst) (t.mapCoeff d.σ).frob
    (Matrix.opNorm_col_eq _).le (fun _ => 1)
  rw [show M *ᵥ (fun _ => 1) = t.val by funext; simp [M,Matrix.mulVec,dotProduct]] at h
  exact h

theorem read_le {b c : Box E} (x : b.I → K) (u : c.I → b.I)
    (hi : Function.Injective u) (hu : c.fmt.Morph b.fmt u) :
    f (c.tensor fun j => x (u j)) ≤ f (b.tensor x) := by
  classical
  let := Fintype.ofFinite b.I
  let k := (Ker.delta K u hu).transpose
  have e : k.matrix.map d.σ = (Ker.delta ℂ u hu).matrixᵀ := by
    ext; simp [k,Ker.matrix,Ker.delta_val]
  simpa only [Ker.mulVec_matrix, show k.act x = (fun j => x (u j)) by funext; simp [k],
    fee_one,add_zero,credit_zero,one_mul] using
    hf.single c b k.matrix 0 (d.triv.choi_ker k) 1
      (by rw [e,Matrix.opNorm_transpose]; exact Ker.opNorm_delta hi hu) x

theorem iso_le {t u : Ten E K} (e : Ten.Iso t u) : f t ≤ f u := by
  have := hf.read_le u.val e.toEquiv e.toEquiv.injective (fun _ _ _ => e.agrees_iff.mpr)
  rw [funext e.val_eq] at this
  exact this

theorem iso {t u : Ten E K} (e : Ten.Iso t u) : f t = f u :=
  le_antisymm (hf.iso_le e) (hf.iso_le e.symm)

theorem shift (t : Ten E K) : d.Accept (fun u => f (u*t)) where
  nn _ := hf.nn _
  add b x y := by
    let B := b.prod t.toBox
    have e : (b.tensor (x+y) * t).val = (b.tensor x * t).val + (b.tensor y * t).val :=
      funext fun _ => add_mul ..
    change f (B.tensor (b.tensor (x+y) * t).val) ≤ _
    rw [e]
    exact hf.add B _ _
  act {I} _ c b _ M a ha r hr p hp h₁ x := by
    classical
    let := Fintype.ofFinite t.I
    let C i := (c i).prod t.toBox
    let B := b.prod t.toBox
    let : Fintype B.I := inferInstanceAs (Fintype (b.I × t.I))
    let L (i) : Matrix (C i).I B.I K := M i ⊗ₖ (1 : Matrix t.I t.I K)
    have low i : d.H (Ten.choi (C i) B (L i)) ≤ a :=
      (d.H.choi_kronecker ..).trans_le
        ((add_le_of_nonpos_right (d.triv.choi_one t.toBox)).trans (ha i))
    have up : joint (fun i => (L i).map d.σ) ≤ r := by
      change joint (fun i => (M i ⊗ₖ (1 : Matrix t.I t.I K)).map d.σ) ≤ r
      have e i : (M i ⊗ₖ (1 : Matrix t.I t.I K)).map d.σ =
          (M i).map d.σ ⊗ₖ (1 : Matrix t.I t.I ℂ) := by
        ext i j; by_cases h : i.2 = j.2 <;> simp [Matrix.one_apply, h]
      simp only [e]
      rw [joint_kron]
      exact (mul_le_of_le_one_right (joint_nonneg _) Matrix.opNorm_one_le).trans hr
    have l i : (C i).tensor (L i *ᵥ (b.tensor x * t).val) =
        ((c i).tensor (M i *ᵥ x)) * t := by
      refine congrArg (C i).tensor (show _ = (((c i).tensor (M i *ᵥ x)) * t).val from ?_)
      funext j
      change ((M i ⊗ₖ (1 : Matrix t.I t.I K)) *ᵥ (fun z => x z.1 * t.val z.2)) j =
        (M i *ᵥ x) j.1 * t.val j.2
      simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,
        ite_mul,Finset.sum_mul,mul_assoc]
    simpa only [l] using! hf.act C B L a low r up p hp h₁ (b.tensor x * t).val

theorem product_bound (t u) : f (t*u) ≤ d.raw t * f u := by
  have h : f (t*u) ≤ d.raw t * f (1*u) := (hf.shift u).bound t
  rwa [hf.iso (.oneMul u)] at h

end Accept

theorem raw_scalar (d : Desk E K) (x : K) :
    d.raw (Ten.scalar x) = credit d.w (fee d.lam ‖d.σ x‖) := by
  change credit _ (d.H (Ten.scalar x) +
    fee d.lam (Ten.scalar (P := E) (d.σ x)).frob) = _
  by_cases h : x = 0
  · simp [h]
  rw [d.H.scalar,d.triv,LogVal.trivial_of_ne h,zero_add,Ten.frob_scalar]

namespace Accept
variable {d} {f : Ten E K → ℝ} (hf : d.Accept f)
include hf

theorem scalar (x : K) :
    f (Ten.scalar x) = credit d.w (fee d.lam ‖d.σ x‖) * f 1 := by
  refine le_antisymm (by simpa only [raw_scalar] using hf.bound (Ten.scalar x)) ?_
  by_cases h : x = 0
  · simpa [h] using hf.nn (Ten.scalar x)
  have b := hf.product_bound (Ten.scalar x⁻¹) (Ten.scalar x)
  rw [hf.iso (.scalarMul ..), raw_scalar] at b
  change f (Ten.scalar (x⁻¹*x)) ≤ _ at b
  rw [inv_mul_cancel₀ h] at b
  apply (mul_le_mul_of_nonneg_left b (credit_nonneg ..)).trans_eq
  rw [← mul_assoc,← credit_add, ← fee_mul _ (norm_nonneg _), ← norm_mul,
    ← map_mul,mul_inv_cancel₀ h]
  simp

theorem entry (h : f 1 = 1) (t : Ten E K) (i : t.I) :
    credit d.w (fee d.lam ‖d.σ (t.val i)‖) ≤ f t := by
  have := hf.read_le (c := Box.unit E) t.val (fun _ => i) (fun _ _ _ => rfl)
    (fun _ _ _ _ => t.fmt.refl ..)
  change f (Ten.scalar (t.val i)) ≤ _ at this
  rwa [hf.scalar,h,mul_one] at this

theorem pos (h : f 1 = 1) {t : Ten E K} (ht : t.NZ) : 0 < f t := by
  obtain ⟨i,hi⟩ := t.nz_iff.mp ht
  exact lt_of_lt_of_le (lt_of_le_of_ne (credit_nonneg ..)
    (Ne.symm (by simp [hi]))) (hf.entry h t i)

theorem zero {t : Ten E K} (ht : ¬ t.NZ) : f t = 0 :=
  le_antisymm (by simpa [raw, (d.H.eq_bot_iff _).mpr ht] using hf.bound t) (hf.nn t)

end Accept
end Desk

end BSD.Ad.Build

end OAI.NumberTheory.BirchSwinnertonDyer
