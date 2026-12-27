module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Voucher


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open Real

def ceiling (T K h x y : ℝ) : ℝ :=
  min (-(max (x - exp (-(0.08*T))*y) 0 / K) + h) 0

/-- Signature of a Taylor price request. -/
structure OrderForm (I : Type*) where
  i : I
  z : ℂ
  l : ℕ

variable {I J : Type*}

/-- Size when only height is adjoined. -/
def OrderForm.size (S : I → ℝ) (v : OrderForm I) : ℝ :=
  |S v.i| + ell (slopeHeight v.z)

abbrev OrderForm.map (e : J → I) (v : OrderForm J) : OrderForm I := ⟨e v.i,v.z,v.l⟩

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable [Linear ℂ C] [CostLinear ℂ C] {X Y : I → EntCat C}

abbrev Sample (X Y : I → EntCat C) :=
  Entry (fun v : OrderForm I => (X v.i).seq.toShape) (fun v => (Y v.i).seq.toShape)

/-- Sampled entry. -/
abbrev fee (T B : I → ℝ) (W : ∀ i, X i ⟶ Y i) (s : Sample X Y) :=
  (voucher (T s.i.i) (B s.i.i) s.i.z s.i.l (W s.i.i)).mat s.y s.x

def Prices (T S K B : I → ℝ) (W : ∀ i, X i ⟶ Y i) : Prop :=
  Weight (Entry.param (OrderForm.size S))
    (fun s : Sample X Y => ceiling (T s.i.i) (K s.i.i) (slopeHeight s.i.z) s.dx s.dy)
    (fee T B W)

variable {T S K B : I → ℝ} {W : ∀ i, X i ⟶ Y i}

namespace Prices

theorem reindex (p : Prices T S K B W) (e : J → I) :
    Prices (fun j => T (e j)) (fun j => S (e j)) (fun j => K (e j))
      (fun j => B (e j)) (fun j => W (e j)) :=
  ScaledWeight.reindex p (Entry.map (OrderForm.map e))

theorem mono (p : Prices T S K B W) {S' : I → ℝ} (le : Poly S' S) :
    Prices T S' K B W := by
  have h : Poly (OrderForm.size S') (fun v => S' v.i) :=
    (Poly.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))
  have g : Poly (OrderForm.size S') (fun v => ell (slopeHeight v.z)) :=
    (Poly.refl _).of_le' fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
  exact ScaledWeight.mono p (Entry.poly_param ((h.trans (le.comp OrderForm.i)).abs.add g))

theorem widen (p : Prices T S K B W) {K' : I → ℝ}
    (pos : ∀ i, 0 < K i) (le : ∀ i, K i ≤ K' i) :
    Prices T S K' B W :=
  ScaledWeight.of_le p fun _ =>
    min_le_min (add_le_add (neg_le_neg (div_le_div_of_nonneg_left
      (le_max_right ..) (pos _) (le _))) le_rfl) le_rfl

theorem pay (p : Prices T S K B W) :
    Weight (Entry.param (OrderForm.size S))
      (fun s : Sample X Y => -tag (T s.i.i) (B s.i.i) s.i.z s.i.l +
        ceiling (T s.i.i) (K s.i.i) (slopeHeight s.i.z) s.dx s.dy)
      (fun s => ((W s.i.i).mat.center s.i.z 1).coeff s.i.l s.y s.x) := by
  unfold Prices at p
  let a (s : Sample X Y) := token (T s.i.i) (B s.i.i) s.i.z s.i.l
  have ha (s : Sample X Y) :
      ‖(a s)⁻¹‖ ≤ exp (-tag (T s.i.i) (B s.i.i) s.i.z s.i.l) := by
    rw [norm_inv,norm_token,exp_neg]
  exact (p.smul ha).congr fun _ => inv_smul_smul₀ (token_ne _ _ _ _) _

/-- Gain available when enlarging B. -/
theorem adjust (p : Prices T S K B W) {B' : I → ℝ}
    (pos : ∀ i, 0 < B i) (pos' : ∀ i, 0 < B' i) :
    Weight (Entry.param (OrderForm.size S))
      (fun s : Sample X Y => log ((B s.i.i / B' s.i.i)^s.i.l) +
        ceiling (T s.i.i) (K s.i.i) (slopeHeight s.i.z) s.dx s.dy)
      (fee T B' W) := by
  unfold Prices at p
  have ha (s : Sample X Y) :
      ‖(((B s.i.i / B' s.i.i)^s.i.l : ℝ) : ℂ)‖ ≤ exp (log ((B s.i.i / B' s.i.i)^s.i.l)) := by
    have h := pow_pos (div_pos (pos s.i.i) (pos' s.i.i)) s.i.l
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, exp_log h]
  refine (p.smul ha).congr fun s => ?_
  unfold fee
  rw [voucher_change _ _ _ _ _ _ (pos _) (pos' _)]
  rfl

theorem resize (p : Prices T S K B W) {B' : I → ℝ}
    (pos : ∀ i, 0 < B i) (le : ∀ i, B i ≤ B' i) :
    Prices T S K B' W := by
  have pos' i := (pos i).trans_le (le i)
  exact (p.adjust pos pos').of_le fun s => add_le_of_nonpos_left
    (log_nonpos (pow_nonneg (div_pos (pos _) (pos' _)).le _)
      (pow_le_one₀ (div_pos (pos _) (pos' _)).le ((div_le_one (pos' _)).mpr (le _))))

end Prices

omit [Linear ℂ C] [CostLinear ℂ C] in
theorem pay_min {u v w : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (h : Weight u v f) (k : Weight u w f) :
    Weight u (fun i => min (v i) (w i)) f := by
  apply ScaledWeight.cases (fun i => v i ≤ w i)
  · exact (h.reindex Subtype.val).of_le (fun i => le_min le_rfl i.property)
  · exact (k.reindex Subtype.val).of_le (fun i => le_min (le_of_not_ge i.property) le_rfl)

abbrev menu (T B : I → ℝ) (W : ∀ i, X i ⟶ Y i) (v : OrderForm I) :=
  (voucher (T v.i) (B v.i) v.z v.l (W v.i)).mat

theorem Prices.of_pair {l m : OrderForm I → Label}
    (h : PWt (OrderForm.size S) l (fun v => slopeHeight v.z) (menu T B W))
    (k : PWt (OrderForm.size S) m (fun _ => 0) (menu T B W))
    (hl : ∀ v, 0.08 * T v.i ≤ (l v).a)
    (hk : ∀ v, (l v).K ≤ K v.i)
    (hy : ∀ i, (Y i).seq.toShape.Nonneg) :
    Prices T S K B W := by
  refine (pay_min h.entries.weight k.entries_weak.weight).of_le fun s =>
    min_le_min ?_ le_rfl
  rw [add_comm]
  refine add_le_add ?_ le_rfl
  have hdy : 0 ≤ (s.dy : ℝ) := by exact_mod_cast hy _ s.y
  rw [Label.phi, (l s.i).s_of_nonneg hdy]
  refine neg_le_neg (div_le_div₀ (by positivity) ?_ (l s.i).pos (hk _))
  gcongr
  exact hl _

theorem tag_pay {T B : ℝ} (pos : 0 < B) (z : ℂ) (l : ℕ) :
    tag T B z l + (headwind T z + log (B^l / l.factorial)) = 0 := by
  have hp : 0 < (l.factorial : ℝ) := by positivity
  rw [tag, log_div hp.ne' (by positivity), log_div (by positivity) hp.ne']
  ring

/-- Normalizing a Taylor estimate. -/
theorem voucher_paid {l : I → Label} {a b : I → ℝ} {z : I → ℂ} {n : I → ℕ}
    (h : PWt S l a (fun i => ((W i).mat.center (z i) 1).coeff (n i)))
    (pos : ∀ i, 0 < B i)
    (pay : ∀ i, a i ≤ b i + headwind (T i) (z i) + log (B i^n i / (n i).factorial)) :
    PWt S l b (fun i => (voucher (T i) (B i) (z i) (n i) (W i)).mat) := by
  refine (h.smul (fun i => (norm_token (T i) (B i) (z i) (n i)).le)).of_le (fun i => ?_)
  linarith [pay i, tag_pay (T := T i) (pos i) (z i) (n i)]

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
