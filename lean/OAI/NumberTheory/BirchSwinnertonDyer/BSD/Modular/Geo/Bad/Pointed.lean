module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Scales

/-!
# Pointed sheet evaluations and norms

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open Sheet
open Polynomial hiding map_ne_zero

variable {q : Nat.Primes} {K : Type} [NormedField K] [IsUltrametricDist K] [NormedAlgebra (Cp q) K]

/-- Evaluation of sheet functions at a point of the open disk. -/
structure Pointed (α : Sheet q →+* K) : Prop where
  le : ∀ s, ‖α s‖ ≤ 1
  small : ‖α (w q)‖ < 1
  base : ∀ a, α (ground q a) = algebraMap (Cp q) K (algebraMap _ (Cp q) a)

namespace Pointed

variable {α : Sheet q →+* K} (h : Pointed α)
include h

lemma ext {β : Sheet q →+* K} (g : Pointed β) (hw : α (w q) = β (w q)) : α = β :=
  eval_ext h.le g.le h.small hw fun _ => by rw [h.base,g.base]

omit [IsUltrametricDist K] in
lemma lift (x : kq q) : α (Sheet.lift q x) = tl K x := by
  rw [lift_def,h.base,unteich_map,tl_teich]

omit [IsUltrametricDist K] in
lemma spot (x : kq q) : α (Sheet.spot x) = tl K x + α (w q) := by rw [Sheet.spot,map_add,h.lift]

lemma centered (s : Sheet q) :
    Red (α s) (algebraMap (kq q) (Res K) (center q s)) := by
  obtain ⟨a,b,rfl⟩ := base_step q s
  have hx := (Red.lt_iff.mpr h.small).mul (red_self (h.le b))
  rw [map_add,map_mul,h.base,map_add,map_mul,center_w,center_ground,map_add,zero_mul,map_zero]
  rw [zero_mul] at hx
  exact hx.add ((unred_eval a).map_alg K)

lemma norm {s : Sheet q} (hs : center q s ≠ 0) : ‖α s‖ = 1 :=
  (h.centered s).norm ((map_ne_zero _).mpr hs)

@[expose] def integral : Sheet q →+* LocalInt K :=
  α.codRestrict (localSubring K) h.le

lemma red_integral :
    (redHom K).comp h.integral = (algebraMap (kq q) (Res K)).comp (center q) :=
  RingHom.ext fun s => (red_int (h.integral s)).same (h.centered s)

lemma red_eval {y : K} {x} (hy : Red y x) (f : Polynomial (Sheet q)) :
    Red (f.eval₂ α y)
      (((f.map (center q)).map (algebraMap (kq q) (Res K))).eval x) := by
  rw [eval₂_eq_eval_map]
  apply hy.eval
  intro i
  rw [coeff_map,coeff_map,coeff_map]
  exact h.centered _

lemma unit_eval {y : K} (hy : ‖y‖ < 1) {f : Polynomial (Sheet q)}
    (hf : center q (f.coeff 0) ≠ 0) : ‖f.eval₂ α y‖ = 1 :=
  (h.red_eval (Red.lt_iff.mpr hy) f).norm (by
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_map]
    exact (map_ne_zero _).mpr hf)

lemma bound {f : Polynomial (Sheet q)} (hf : f.Monic) {y : K} (hy : f.eval₂ α y = 0) :
    ‖y‖ ≤ 1 := by
  have : IsIntegral (LocalInt K) y :=
    ⟨_,hf.map h.integral,by rw [eval₂_map]; exact hy⟩
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact x.property

lemma lt {f : Polynomial (Sheet q)} (hf : f.Monic) {n : ℕ} (he : f.map (center q) = X^n)
    {y : K} (hy : f.eval₂ α y = 0) : ‖y‖ < 1 := by
  have hy' := red_self (h.bound hf hy)
  have h0 := (h.red_eval hy' f).unique Red.zero hy
  rw [he,Polynomial.map_pow,map_X,eval_pow,eval_X] at h0
  exact hy'.lt.mpr (eq_zero_of_pow_eq_zero h0)

lemma ord (o : OrdForm q) {y : K} (hy : o.f.eval₂ α y = 0) : ‖y‖ < 1 :=
  h.lt o.monic (n := q.val) (by rw [o.shape]; simp [center_w]) hy

omit [IsUltrametricDist K] in
lemma map_inertia {W : Type} [NormedField W] [NormedAlgebra (Cp q) W]
    (i : K →+* W) (hi : ∀ x, ‖i x‖ = ‖x‖) {σ : Gq q} (hσ : σ ∈ Iq q)
    (hiσ : ∀ a : Cp q, i (algebraMap _ _ a) = algebraMap _ _ (σ • a)) :
    Pointed (i.comp α) where
  le s := by rw [RingHom.comp_apply,hi]; exact h.le s
  small := by rw [RingHom.comp_apply,hi]; exact h.small
  base a := by rw [RingHom.comp_apply,h.base,hiσ, ← UO.algebraMap_gq,UO.inertia hσ]

end Pointed

namespace LineForm

/-- A line root in K over a pointed sheet. -/
structure Near (o : LineForm q) (α : Sheet q →+* K) (y : K) : Prop where
  point : Pointed α
  root : o.f.eval₂ α y = 0

namespace Near

variable {o : LineForm q} {α : Sheet q →+* K} {y : K} (h : Near o α y)
include h

lemma small : ‖y‖ < 1 :=
  h.point.lt o.monic (n := q.val+1) (by rw [o.shape]; simp [center_w]) h.root

lemma norm_A : ‖o.A.eval₂ α y‖ = 1 := h.point.unit_eval h.small o.A_unit

lemma norm_b : ‖α o.b‖ = 1 := h.point.norm o.b_unit

omit [IsUltrametricDist K] in
lemma relation :
    (y^q.val + α (w q) * α o.b) * y = -(q.val * o.A.eval₂ α y) := by
  rw [← add_eq_zero_iff_eq_neg,add_mul]
  have := h.root
  rw [o.shape] at this
  simpa [eval₂_mul,pow_succ] using this

lemma norm_relation :
    ‖y^q.val + α (w q) * α o.b‖ * ‖y‖ = ‖(q.val : K)‖ := by
  rw [← norm_mul,h.relation,norm_neg,norm_mul,h.norm_A,mul_one]

lemma pos : 0 < ‖y‖ := by
  have hp := norm_pos_iff.mpr (q_ne q K)
  rw [← h.norm_relation] at hp
  exact pos_of_mul_pos_right hp (norm_nonneg _)

lemma ne : y ≠ 0 := norm_pos_iff.mp h.pos

lemma other_small : ‖q.val / y‖ < 1 := by
  rw [norm_div, ← h.norm_relation, mul_div_cancel_right₀ _ h.pos.ne']
  refine NA.add_lt ?_ ?_
  · rw [norm_pow]; exact pow_lt_one₀ h.pos.le h.small q.2.ne_zero
  · rw [norm_mul,h.norm_b,mul_one]
    exact h.point.small

lemma equation :
    y^q.val + α (w q) * α o.b + (q.val/y) * o.A.eval₂ α y = 0 := by
  apply mul_right_cancel₀ h.ne
  rw [add_mul,h.relation,mul_right_comm (q.val / y),div_mul_cancel₀ _ h.ne]
  simp

lemma inner :
    ‖α (w q)‖ ≤ ‖delta q K‖ ↔ ‖y‖ = ‖theta q K‖ ^ (q.val-1) := by
  let t := ‖theta q K‖ ^ (q.val-1)
  let b := ‖delta q K‖
  have et : b * t = ‖(q.val : K)‖ := by
    rw [← delta_mul q K,norm_mul,norm_pow]
  have eb : t^q.val = b := by
    simp only [t,b,delta,norm_pow, ← pow_mul,DL.d_eq]
  have bp : 0 < b := norm_pos_iff.mpr (delta_ne _ _)
  rw [← show ‖α (w q)*α o.b‖ = ‖α (w q)‖ by rw [norm_mul,h.norm_b,mul_one]]
  have ey : ‖y^q.val‖ ≤ b ↔ ‖y‖ ≤ t := by
    rw [norm_pow, ← eb, pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) q.2.ne_zero]
  have ey' : ‖y^q.val + α (w q)*α o.b‖ ≤ b ↔ t ≤ ‖y‖ := by
    rw [← mul_le_mul_iff_left₀ h.pos,h.norm_relation, ← et,mul_le_mul_iff_right₀ bp]
  constructor
  · intro hw
    have e : ‖y‖ ≤ t ↔ t ≤ ‖y‖ := by
      rw [← ey, ← ey']
      exact ⟨fun h => NA.add h hw, fun h => by simpa using NA.sub h hw⟩
    exact (le_total ‖y‖ t).elim (fun hy => le_antisymm hy (e.mp hy))
      (fun hy => le_antisymm (e.mpr hy) hy)
  · intro hy
    simpa using NA.sub (ey'.mpr hy.ge) (ey.mpr hy.le)

end Near
end LineForm

namespace Frame

variable {L : Type} [CommRing L] [Algebra ℂ L] {R : (L →+* L) → HQ q → Prop}
    {φ : L →+* K} {α : Sheet q →+* K} (f : Frame R φ α) (h : Pointed α)

include h

omit [IsUltrametricDist K] in
lemma near {r} (hr : r ≠ 0) : f.d.Near α ((f.z r)^(q.val-1)) :=
  ⟨h,f.root hr⟩

lemma small (r) : ‖f.z r‖ < 1 := by
  rcases eq_or_ne r 0 with rfl|hr
  · rw [f.zero,norm_zero]; exact one_pos
  by_contra! hl
  exact (f.near h hr).small.not_ge (by rw [norm_pow]; exact one_le_pow₀ hl)

lemma norm_theta_iff {r} (hr : r ≠ 0) :
    ‖f.z r‖ = ‖theta q K‖ ↔ ‖α (w q)‖ ≤ ‖delta q K‖ := by
  rw [(f.near h hr).inner,norm_pow,pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    (Nat.sub_pos_of_lt q.2.one_lt).ne']

open Finset

lemma product_norm :
    (∏ r ∈ univ.erase 0, ‖f.z r‖) = ‖(q.val : K)‖ := by
  have hp := Nat.sub_pos_of_lt q.2.one_lt
  have he := f.eval_prod 0
  rw [zero_pow hp.ne',f.d.shape] at he
  simp [eval₂_mul] at he
  simpa [norm_prod,h.norm f.d.A_unit] using congrArg norm he.symm

lemma outer_root (he : ‖delta q K‖ < ‖α (w q)‖) :
    ∃ r, r ≠ 0 ∧ ‖theta q K‖ < ‖f.z r‖ := by
  by_contra! hn
  have hh : (∏ r ∈ univ.erase 0, ‖f.z r‖) <
      ∏ _r ∈ univ.erase (0 : Row q), ‖theta q K‖ := by
    apply prod_lt_prod_of_nonempty₀
    · exact fun r hr => norm_pos_iff.mpr (by rw [← f.zero]; exact f.injective.ne (mem_erase.mp hr).1)
    · intro r hr
      have hr := (mem_erase.mp hr).1
      exact (hn r hr).lt_of_ne fun e => he.not_ge ((f.norm_theta_iff h hr).mp e)
    · exact ⟨lastRow, mem_erase.mpr ⟨last_ne_zero,mem_univ _⟩⟩
  rw [product_norm f h,prod_const,card_indices,mul_comm (q.val+1), ← DL.e_eq, ← norm_pow,
    theta_pow] at hh
  exact lt_irrefl _ hh

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
