module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Uniform
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Field energy update

Around the middle-degree weight bound. Carry a marked d-block v
and phase l. A product update t' = t ⋅ a changes the phase to
l' = l + v·x + m, with x the d-block on the new factor and m
an arbitrary phase there. New mark x. Use the beam norm
estimate of `Hex.Count`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open Weight.Hex Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {d : ℕ} {S P T : Type}

def beam (v : S → Fin d → F) (l : S → F) (t : S → ℂ)
    (z : Fin d → F) (e : F) : ℂ :=
  ∑ᶠ s, t s * mask (e + z ⬝ᵥ v s + l s)

variable (v : S → Fin d → F) (l : S → F) (t : S → ℂ)

theorem beam_zero [Finite S] (z) : ∑ e, beam v l t z e = 0 := by
  let := Fintype.ofFinite S
  simp_rw [beam,finsum_eq_sum_of_fintype,add_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rw [← mul_sum,←Complex.ofReal_sum]
  have h := Equiv.sum_comp (Equiv.addRight (z ⬝ᵥ v s + l s)) mask
  simp [show ∑ e, mask (e+(z ⬝ᵥ v s + l s)) = 0 from h.trans mask_zero]

def slope (d : ℕ) (w : ℤ) (r : ℕ) : ℤ :=
  (d:ℤ) + 5 + (w+d)*r

/-- Energy estimate after r factors, for target weight w and cost M per factor.
The initial loss d+5 is unimportant as r → ∞. -/
def Temper (w : ℤ) (r : ℕ) (M : ℝ) : Prop :=
  energy (beam v l t) ≤ M ^ r * (Nat.card F : ℝ) ^ slope d w r

variable {v l t} {w : ℤ} {r : ℕ} {M : ℝ}

theorem Temper.discrepancy [Finite S] (h : Temper v l t w r M) (b : F) :
    ‖(∑ᶠ s, t s) - Nat.card F * (∑ᶠ s : {s // b + l s = 0}, t s)‖ ^ 2 ≤
      M ^ r * (Nat.card F : ℝ) ^ slope d w r := by
  apply le_trans _ ((sq_le_energy _ 0 b).trans h)
  apply le_of_eq
  congr 2
  let := Fintype.ofFinite S
  simp only [beam, finsum_eq_sum_of_fintype, mask, zero_dotProduct, add_zero,
    Complex.ofReal_sub, Complex.ofReal_one, apply_ite Complex.ofReal,
    Complex.ofReal_natCast, Complex.ofReal_zero, mul_sub, mul_one, sum_sub_distrib]
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,← sum_mul,Nat.card_eq_fintype_card,mul_comm,
    ← sum_subtype (univ.filter fun x => b + l x = 0) (by simp) t]

theorem Temper.start [Finite S] (ht : ∀ x, ‖t x‖ ≤ 1) (hc : Nat.card S ≤ Nat.card F) :
    Temper v l t w 0 M := by
  let := Fintype.ofFinite S
  let q : ℝ := Fintype.card F
  have hb (z e) : ‖beam v l t z e‖ ≤ q^2 := by
    rw [beam,finsum_eq_sum_of_fintype]
    refine (norm_sum_le ..).trans ?_
    apply le_trans (b := ∑ _s : S, q)
    · refine sum_le_sum fun s _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      nth_rw 1 [← one_mul q]
      apply mul_le_mul (ht s) _ (abs_nonneg _) zero_le_one
      rw [← sq_le_sq₀ (abs_nonneg _) (show 0 ≤ q by unfold q; positivity),sq_abs]
      exact le_trans (single_le_sum (f:=fun e => mask e ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)) mask_bound
    · rw [sum_const,card_univ,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (by simpa [q,Nat.card_eq_fintype_card] using hc)
        (by unfold q; positivity)
  unfold Temper energy
  refine le_trans (sum_le_sum (fun z _ => sum_le_sum fun e _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb z e) 2)) ?_
  apply le_of_eq
  simp [q,slope,Nat.card_eq_fintype_card]
  rw [show (d:ℤ)+5 = (↑(d+5 : ℕ)) by simp,zpow_natCast,pow_add]
  ring

variable {v' : P → Fin d → F} {l' : P → F} {t' : P → ℂ}

/-- Energy propagation. -/
theorem Temper.step [Finite S] [Finite T] (x : T → Fin d → F) (m : T → F) (a : T → ℂ)
    (e : P ≃ T × S) (hv : ∀ y, v' y = x (e y).1)
    (hl : ∀ y, l' y = l (e y).2 + v (e y).2 ⬝ᵥ x (e y).1 + m (e y).1)
    (ht : ∀ y, t' y = t (e y).2 * a (e y).1)
    (c : ℕ) (hx : ∀ z, Nat.card {y // x y = z} ≤ c)
    (D : ℝ) (hD : 0 ≤ D) (ha : ∀ y, ‖a y‖ ^ 2 ≤ D * (Nat.card F : ℝ) ^ w)
    (h : Temper v l t w r ((c:ℝ)^2 * D)) :
    Temper v' l' t' w (r+1) ((c:ℝ)^2 * D) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  let : Fintype P := Fintype.ofEquiv _ e.symm
  have hb : beam v' l' t' =
      fun z b => ∑ y, a y * beam v l t (x y) (b + z ⬝ᵥ x y + m y) := by
    funext z b
    rw [beam,finsum_eq_sum_of_fintype,← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [beam,finsum_eq_sum_of_fintype,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [ht,hv,hl,Equiv.apply_symm_apply]
    rw [dotProduct_comm (v s),
      show b + z ⬝ᵥ x y + (l s + x y ⬝ᵥ v s + m y) =
        b + z ⬝ᵥ x y + m y + x y ⬝ᵥ v s + l s by abel]
    ring
  rw [Temper,hb]
  refine le_trans (energy_step x c hx m a _ (Real.sqrt_nonneg _)
    (fun y => Real.le_sqrt_of_sq_le (ha y)) _ (beam_zero v l t)) ?_
  have hq : 0 < (Nat.card F : ℝ) := by exact_mod_cast (Nat.card_pos (α:=F))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity))
  apply le_of_eq
  rw [← Nat.card_eq_fintype_card,mul_pow (c:ℝ),Real.sq_sqrt (mul_nonneg hD (zpow_nonneg hq.le w)),
    show slope d w (r+1) = slope d w r + w + d by unfold slope; push_cast; ring,
    zpow_add₀ hq.ne',zpow_add₀ hq.ne',zpow_natCast,pow_succ]
  ring

/-- Remove a fixed initial loss by taking arbitrarily many factors. -/
theorem slope_limit {q a : ℝ} (hq : 0 < q)
    (h : ∀ r : ℕ, a ^ r ≤ q ^ slope d w r) :
    a ≤ q ^ (w+d) := by
  by_contra! e
  have hpos : 0 < q ^ (w+d) := zpow_pos hq _
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (q ^ ((d:ℤ)+5)) ((one_lt_div hpos).mpr e)
  rw [div_pow,lt_div_iff₀ (pow_pos hpos _),← zpow_natCast, ← zpow_mul,← zpow_add₀ hq.ne'] at hr
  exact (h r).not_gt hr

end BSD.Moon.Weights

end

/-!
# Shearing the chart

For traces (or any family of complex coefficients at finite-field
valued points), chart condition `Burn` at stage r. With a normalized
linear phase in chart coordinates, get the energy bound of `Temper`.
Has one marked block v.

* On a punctured line with unit coefficients we can start at r=0.
* To proceed to r+1 multiply by a chart (coordinates t) with a
  pointwise weight bound on the coefficients. Shear the pivot
  coordinate by v · t. The new mark is t.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace BSD.Moon.Weights

open Land
open scoped Classical

variable {I : Type} [Fintype I] {d : ℕ}
variable {X Y S P : Land}
variable {f : X ⟶ S} {g : Y ⟶ S} {a : P ⟶ X} {b : P ⟶ Y}
variable {s : I → X.Sec} {t : Fin d → Y.Sec}

private theorem shear [DecidableEq I] (hs : Frame f s) (i : I)
    (l r : Fin d → I) (hl : ∀ j, l j ≠ i) (hr : ∀ j, r j ≠ i) :
    Frame f (fun k =>
      s k + if k = i then ∑ j, s (l j) * s (r j) else 0) := by
  let x := spot I S
  let δ := ∑ j, x (l j) * x (r j)
  let u := coord (axis I S) (fun k => x k + if k = i then δ else 0)
  let v := coord (axis I S) (fun k => x k - if k = i then δ else 0)
  have : IsIso u := by
    refine ⟨v, affine_ext (by simp [u,v,Category.assoc]) (fun k => ?_),
      affine_ext (by simp [u,v,Category.assoc]) (fun k => ?_)⟩
    all_goals by_cases h : k = i <;> simp [u,v,x,δ,h,hl,hr]
  apply hs.change u (.of_iso _) (coord_axis ..)
  intro k
  by_cases h : k = i <;> simp [u,x,δ,h]

abbrev Signals (X : Land) :=
  ∀ {F : Type} [Field F] [Finite F], (spec F ⟶ X) → ℂ

def volume {F : Type} [Field F] [Finite F] (A : Signals X)
    (f : X ⟶ S) (u : spec F ⟶ S) : ℂ :=
  ∑ᶠ x : Samples f u, A x.1

def Burn (d : ℕ) (f : X ⟶ S) (i : I) (s : I → X.Sec)
    (A : Signals X) (w : ℤ) (r : ℕ) (M : ℝ) : Prop :=
  ∃ v : Fin d → X.Sec,
    (v = 0 ∨ ∃ j : Fin d → I, s ∘ j = v ∧ ∀ k, j k ≠ i) ∧
    ∀ {F : Type} [Field F] [Fintype F] (u : spec F ⟶ S) (c : I → F), c i = 1 →
      Temper (S := Samples f u) (readout v) (fun x => c ⬝ᵥ readout s x)
        (fun x => A x.1) w r M

variable {A : Signals X} {B : Signals Y} {C : Signals P}
variable {i : I} {w : ℤ} {r : ℕ} {M : ℝ}

theorem Burn.start (hs : Frame f s)
    (hcard : ∀ {F : Type} [Field F] [Finite F] (u : spec F ⟶ S),
      Nat.card (Samples f u) ≤ Nat.card F)
    (ha : ∀ {F : Type} [Field F] [Finite F] (x : spec F ⟶ X), ‖A x‖ ≤ 1) :
    Burn d f i s A w 0 M := by
  refine ⟨0,.inl rfl,?_⟩
  intro F _ _ u _ _
  have := hs.sm.ft.finite_samples u
  exact Temper.start (fun x => ha x.1) (hcard u)

theorem Burn.step {N : ℕ} {R : ℝ} (h : Burn d f i s A w r ((N:ℝ)^2 * R))
    (hs : Frame f s) (ht : Frame g t) (htc : Cost g t N)
    (hp : PB a b f g) (hR : 0 ≤ R)
    (hb : ∀ {F : Type} [Field F] [Finite F] (y : spec F ⟶ Y),
      ‖B y‖ ^ 2 ≤ R * (Nat.card F : ℝ)^w)
    (hc : ∀ {F : Type} [Field F] [Finite F] (z : spec F ⟶ P),
      C z = A (z ≫ a) * B (z ≫ b)) :
    ∃ s' : I ⊕ Fin d → P.Sec, Frame (a ≫ f) s' ∧
      Burn d (a ≫ f) (.inl i) s' C w (r+1) ((N:ℝ)^2 * R) := by
  obtain ⟨v,hv,h⟩ := h
  let τ (k) := b.res (t k)
  let σ := Sum.elim (fun j => a.res (s j)) τ
  let δ := ∑ k, a.res (v k) * τ k
  let s' (k) := σ k + if k = .inl i then δ else 0
  have hσ : Frame (a ≫ f) σ := hs.prod ht hp
  refine ⟨s', ?_, τ, .inr ⟨Sum.inr, ?_, by simp⟩, ?_⟩
  · rcases hv with rfl | ⟨j,rfl,hj⟩
    · rwa [show s' = σ from funext fun k => by simp [s',δ]]
    · exact shear hσ (.inl i) (fun k => .inl (j k)) .inr (by simp [hj]) (by simp)
  · funext k
    simp [s',σ]
  intro F _ _ u c ec
  have := hs.sm.ft.finite_samples u
  have := ht.sm.ft.finite_samples u
  refine Temper.step (readout t) (fun y => (c ∘ Sum.inr) ⬝ᵥ readout t y)
    (fun y => B y.1) (hp.productSamples u) ?_ ?_ (fun z => hc z.1)
    N (htc u) R hR (fun y => hb y.1) (h u (c ∘ Sum.inl) ec)
  · intro z
    funext k
    change _ = (z.1 ≫ b).eval (t k)
    rw [comp_eval]
    rfl
  · intro z
    have hx : (hp.productSamples u z).2.1 = z.1 ≫ a := rfl
    have hy : (hp.productSamples u z).1.1 = z.1 ≫ b := rfl
    simp [dotProduct,readout,Fintype.sum_sum_type,s',δ,τ,σ,apply_ite z.1.eval,mul_add,mul_ite,
      Finset.sum_add_distrib,hx,hy,ec]
    exact add_right_comm ..

variable {L : Type} [Field L] [Finite L]

/-- At any normalized slice over any finite extension,
discrepancy bound between the trace sum on the ambient
and q times the trace sum on the slice. -/
theorem Burn.bound (h : Burn d f i s A w r M) (hs : Frame f s)
    (e : spec L ⟶ S) (g : Y ⟶ spec L)
    (j : Y ⟶ X) (l : I → L) (m : L) (hl : l i = 1)
    (hcut : ∀ (D : Land) (u : D ⟶ spec L), Set.BijOn (· ≫ j)
      {y | y ≫ g = u}
      {x | x ≫ f = u ≫ e ∧ u.resSpec m + ∑ k, u.resSpec (l k) * x.res (s k) = 0})
    {F : Type} [Field F] [Finite F]
    (hb : ∀ (y : spec F ⟶ Y), B y = A (y ≫ j))
    (u : spec F ⟶ spec L) :
    ‖volume A f (u ≫ e) - Nat.card F * volume B g u‖ ^ 2 ≤
      M ^ r * (Nat.card F : ℝ) ^ slope d w r := by
  obtain ⟨v,-,h⟩ := h
  let := Fintype.ofFinite F
  let c : I → F := fun k => u.ring (l k)
  let b := u.ring m
  have := hs.sm.ft.finite_samples (u ≫ e)
  refine le_trans ?_ ((h (u ≫ e) c (by simp [c,hl])).discrepancy b)
  apply le_of_eq
  unfold volume
  congr 4
  have cv (x : Samples f (u ≫ e)) :
      u.resSpec m + ∑ k, u.resSpec (l k) * x.1.res (s k) = 0 ↔
        b + c ⬝ᵥ readout s x = 0 := by
    rw [← (specEquiv F).injective.eq_iff,map_add,map_sum,map_zero]
    simp_rw [map_mul]
    rfl
  have p := hcut _ u
  refine finsum_eq_of_bijective (fun y =>
    ⟨⟨y.1 ≫ j,(p.mapsTo y.2).1⟩,(cv _).mp (p.mapsTo y.2).2⟩) ?_
    (fun y => hb y.1)
  constructor
  · intro y z h
    exact Subtype.ext (p.injOn y.2 z.2 (congrArg (fun a => a.1.1) h))
  · intro x
    obtain ⟨y,hy,e⟩ := p.surjOn (show x.1.1 ∈ _ from ⟨x.1.2,(cv x.1).mpr x.2⟩)
    exact ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext e)⟩

end BSD.Moon.Weights

end
end OAI.NumberTheory.BirchSwinnertonDyer
