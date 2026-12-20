module

public import OAI.NumberTheory.BSD.C03.Lit.Defs
public import OAI.NumberTheory.ShaFiniteness.Green.Asum
import OAI.NumberTheory.RankCircuits.Place.Basic

/-! # API for places and static divisors -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD

variable {Ω Ω' F E : Amb} {p q : Option Nat.Primes}

namespace Spot

theorem card_emb [NumberField F] :
    Nat.card (Emb F p) = Module.finrank ℚ F := by
  cases p <;> rw [Nat.card_eq_fintype_card] <;> exact NumberField.Embeddings.card ..

instance : Unique (Spot ⊥ p) := by
  refine ⟨⟨Classical.ofNonempty⟩, fun x => ?_⟩
  have : Subsingleton (Emb ⊥ p) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [card_emb, IntermediateField.finrank_bot])).1
  exact (Function.LeftInverse.injective mk_rep) (Subsingleton.elim ..)

theorem embPlace_injective :
    Function.Injective (embPlace : Emb F p → Place F) := by
  cases p
  · exact fun _ _ h => Place.arch.inj h
  · exact fun _ _ h => eq_of_heq (Sigma.mk.inj (Place.fin.inj h)).2

theorem exists_embPlace (u : Place F) :
    ∃ p, ∃ e : Emb F p, u = embPlace e := by
  rcases u with e | ⟨p,e⟩
  · exact ⟨none,e,rfl⟩
  · exact ⟨some p,e,rfl⟩

theorem nonarchimedean {r : Nat.Primes} (v : Spot F (some r)) :
    IsNonarchimedean v.abs := by
  rw [← mk_rep v]
  intro x y
  change ‖v.rep (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem nonarchimedean_extAbs [NumberField F] {r : Nat.Primes} (v : Spot F (some r)) :
    IsNonarchimedean v.extAbs := by
  unfold extAbs
  generalize hw : v.world = w
  cases w with
  | inf => have := base_world v; simp [hw] at this
  | fin σ =>
    intro x y
    change ‖σ (x+y)‖ ≤ _
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _

theorem abs_prime {r : Nat.Primes} (v : Spot F (some r)) :
    v.abs r.val = (r.val : ℝ)⁻¹ := by
  rw [← mk_rep v]
  change ‖v.rep (r.val : F)‖ = _
  rw [map_natCast, cp_norm_p]

theorem ind_nonneg (v : Spot F p) (w : World) : 0 ≤ v.ind w := by
  unfold ind; split <;> simp

theorem ind_le_one (v : Spot F p) (w : World) : v.ind w ≤ 1 := by
  unfold ind; split <;> simp

theorem ind_eq_one_iff {v : Spot F p} {w : World} :
    v.ind w = 1 ↔ ∀ x : F, v.abs x = w.v x := by
  unfold ind
  split_ifs with h
  · exact iff_of_true (by simp) h
  · exact iff_of_false (by simp) h

theorem ind_ne_zero_iff {v : Spot F p} {w : World} :
    v.ind w ≠ 0 ↔ ∀ x : F, v.abs x = w.v x := by
  unfold ind
  split_ifs with h
  · exact iff_of_true (by simp) h
  · exact iff_of_false (by simp) h

theorem ind_of_abs_eq (v v' : Spot F p) {w : World} (h : ∀ x : F, v'.abs x = w.v x) :
    v.ind w = if v = v' then 1 else 0 :=
  if_congr ⟨fun h' => ext (fun x => (h' x).trans (h x).symm), by rintro rfl; exact h⟩ rfl rfl

theorem ind_spot (w : World) (v : Spot F w.base) :
    v.ind w = if v = w.spot F then 1 else 0 :=
  v.ind_of_abs_eq _ (w.spot_abs _)

@[simp] theorem ind_spot_self (w : World) : (w.spot F).ind w = 1 := by
  rw [ind_spot, ite_eq_left rfl]

theorem eq_of_ind_ne_zero {v v' : Spot F p} {w : World}
    (h : v.ind w ≠ 0) (h' : v'.ind w ≠ 0) : v = v' :=
  ext (fun x => (ind_ne_zero_iff.mp h x).trans (ind_ne_zero_iff.mp h' x).symm)

theorem ind_restrict_of_ne_zero (v : Spot F p) (h : E ≤ F) {w : World} (hw : v.ind w ≠ 0) :
    (v.restrict h).ind w = 1 := by
  rw [ind_eq_one_iff]
  intro x
  rw [restrict_abs, ind_ne_zero_iff.mp hw]
  rfl

open Lit

theorem onField_ind (v : Spot F p) : OnField F v.ind :=
  fun _ _ hw => if_congr (forall_congr' (fun x => by rw [hw x])) rfl rfl

variable [NumberField F]

@[simp] theorem ind_world (v v' : Spot F p) :
    v.ind v'.world = if v = v' then 1 else 0 :=
  v.ind_of_abs_eq v' (fun x => (v'.world_abs x).symm)

theorem wFinite_ind (v : Spot F p) : WFinite v.ind :=
  (v.budget le_rfl).wFinite

theorem onField_budget (v : Spot F p) (h : F ≤ Ω) :
    OnField F (v.budget h) :=
  v.onField_ind

theorem weight_eq_card [Fintype (Emb F p)] (v : Spot F p) :
    v.weight = (Finset.univ.filter (fun e : Emb F p => mk e = v)).card /
      (Module.finrank ℚ F : ℝ) := by
  rw [weight, card_emb, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem inv_finrank_le_weight (v : Spot F p) :
    (Module.finrank ℚ F : ℝ)⁻¹ ≤ v.weight := by
  have : Nonempty {e : Emb F p // mk e = v} := ⟨⟨_,mk_rep v⟩⟩
  let := finite_emb (F := F) (p := p)
  rw [weight, card_emb, ← one_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (show 1 ≤ Nat.card {e : Emb F p // mk e = v} from Nat.card_pos))
    (by positivity)

theorem mk_abs_liftWorld (e : Emb F p) (x : F) :
    (mk e).abs x = (liftWorld (embPlace e)).v x := by
  rw [mk_abs, ← place_abs, place_liftWorld]

@[simp] theorem asum_ind (v : Spot F p) :
    asum v.ind = v.weight := by
  let := finite_emb (F := F) (p := p)
  let := Fintype.ofFinite (Emb F p)
  rw [asum_lift v.wFinite_ind v.onField_ind.over, psum,
    finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (embPlace (F:=F) (p:=p))),
    Finset.sum_image embPlace_injective.injOn, v.weight_eq_card, ← Finset.sum_boole]
  · congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [ind_of_abs_eq _ (mk e) (mk_abs_liftWorld e)]
    exact if_congr eq_comm rfl rfl
  · intro u hu
    obtain ⟨q,e,rfl⟩ := exists_embPlace u
    have h : p = q := (base_eq_of_matches (ind_ne_zero_iff.mp hu)).trans
      (base_eq_of_matches (mk_abs_liftWorld e)).symm
    subst q
    exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩

theorem sum_ind (w : World) :
    ∑ v : Spot F p, v.ind w = if w.base = p then 1 else 0 := by
  by_cases h : w.base = p
  · subst p
    simp [ind_spot]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun _ _ => ind_of_base_ne _ _ (Ne.symm h)

theorem sum_ind_restrict (h : E ≤ F) (u : Spot E p) (w : World) :
    ∑ v : Spot F p with v.restrict h = u, v.ind w = u.ind w := by
  by_cases hw : p = w.base
  · subst p
    simp [ind_spot, eq_comm]
  · rw [u.ind_of_base_ne _ hw]
    exact Finset.sum_eq_zero fun _ _ => ind_of_base_ne _ _ hw

end Spot

namespace Lit

namespace OnField
variable {α β γ : Type*} {f : World → α}

theorem const (x : α) : OnField F (fun _ => x) :=
  fun _ _ _ => rfl

theorem comp (hf : OnField F f) (g : α → β) :
    OnField F (fun w => g (f w)) :=
  fun _ _ hw => congrArg g (hf hw)

theorem comp₂ (hf : OnField F f) {g : World → β} (hg : OnField F g) (k : α → β → γ) :
    OnField F (fun w => k (f w) (g w)) :=
  fun _ _ hw => congrArg₂ k (hf hw) (hg hw)

theorem base : OnField F World.base :=
  fun w w' h => Spot.base_eq_of_matches (v := w.spot F) (w := w')
    (fun x => by rw [World.spot_abs]; exact h x)

theorem abs {x : ℂ} (hx : x ∈ F) : OnField F (fun w => w.v x) :=
  fun _ _ h => h ⟨x,hx⟩

theorem spot_world [NumberField F] (hf : OnField F f) (w : World) :
    f (w.spot F).world = f w :=
  hf (fun x => by rw [Spot.world_abs, World.spot_abs])

theorem eq_of_ind_ne_zero [NumberField F] (hf : OnField F f) {v : Spot F p} {w : World}
    (h : v.ind w ≠ 0) :
    f w = f v.world :=
  hf (fun x => by rw [Spot.world_abs, Spot.ind_ne_zero_iff.mp h])

end OnField

namespace Budget

variable {d e : Budget Ω}

instance : IsOrderedModule ℝ (Budget Ω) where
  smul_le_smul_of_nonneg_left _ hx _ _ h w := mul_le_mul_of_nonneg_left (h w) hx
  smul_le_smul_of_nonneg_right _ hd _ _ h w := mul_le_mul_of_nonneg_right h (hd w)

def eval (w : World) : Budget Ω →ₗ[ℝ] ℝ where
  toFun d := d w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def degreeLinear : Budget Ω →ₗ[ℝ] ℝ where
  toFun := degree
  map_add' d e := asum_add d e
  map_smul' r d := asum_const_mul r d

@[simp] theorem val_eq_coe (d : Budget Ω) : d.val = d := rfl

@[simp] theorem mk_apply (f : World → ℝ) (h hfin) (w) :
    (mk f h hfin : Budget Ω) w = f w := rfl

@[simp] theorem abs_apply (d : Budget Ω) (w) : |d| w = |d w| := rfl

@[simp] theorem nsmul_apply (n : ℕ) (d : Budget Ω) (w) : (n • d) w = n • d w := rfl

@[simp] theorem zsmul_apply (n : ℤ) (d : Budget Ω) (w) : (n • d) w = n • d w := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Budget Ω) (w) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := map_sum (eval w) ..

@[simp] theorem degree_zero : (0 : Budget Ω).degree = 0 := asum_zero

@[simp] theorem degree_add (d e : Budget Ω) : (d+e).degree = d.degree + e.degree :=
  asum_add d e

@[simp] theorem degree_sub (d e : Budget Ω) : (d-e).degree = d.degree - e.degree :=
  asum_sub d e

@[simp] theorem degree_neg (d : Budget Ω) : (-d).degree = -d.degree :=
  asum_neg d

@[simp] theorem degree_smul (r : ℝ) (d : Budget Ω) : (r • d).degree = r * d.degree :=
  asum_const_mul r d

@[simp] theorem degree_nsmul (n : ℕ) (d : Budget Ω) : (n • d).degree = n • d.degree :=
  map_nsmul degreeLinear ..

@[simp] theorem degree_zsmul (n : ℤ) (d : Budget Ω) : (n • d).degree = n • d.degree :=
  map_zsmul degreeLinear ..

@[simp] theorem degree_sum {ι : Type*} (s : Finset ι) (f : ι → Budget Ω) :
    (∑ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := map_sum degreeLinear ..

theorem degree_mono (h : d ≤ e) : d.degree ≤ e.degree :=
  asum_mono d.wFinite e.wFinite h

theorem degree_nonneg (hd : 0 ≤ d) : 0 ≤ d.degree :=
  asum_nonneg d.wFinite hd

theorem onField (d : Budget Ω) : OnField Ω d := by
  obtain ⟨F,hF,-,h⟩ := d.over_nf
  exact h.mono hF

theorem onField_rat : OnField F (rat p : Budget Ω) :=
  OnField.base.comp (fun r => if r = p then 1 else 0)

theorem rat_nonneg (p : Option Nat.Primes) : 0 ≤ (rat p : Budget Ω) := by
  rw [le_def]
  intro w
  simp only [zero_apply, rat_apply]
  split <;> simp

@[simp] theorem degree_rat (p : Option Nat.Primes) : (rat p : Budget Ω).degree = 1 := by
  unfold degree
  cases p with
  | none =>
    refine (asum_congr ?_).trans (asum_winf 1)
    rintro (_|_) <;> simp [winf, wbase]
  | some p =>
    trans asum (wbase 0 (fun q => if q = p then 1 else 0))
    · exact asum_congr (fun w => by cases w <;> simp [wbase])
    · rw [asum_wbase _ {p}] <;> simp

@[simp] theorem extend_zero (h : Ω ≤ Ω') : (0 : Budget Ω).extend h = 0 := rfl

@[simp] theorem extend_add (d e : Budget Ω) (h : Ω ≤ Ω') :
    (d+e).extend h = d.extend h + e.extend h := rfl

@[simp] theorem extend_neg (d : Budget Ω) (h : Ω ≤ Ω') :
    (-d).extend h = -d.extend h := rfl

@[simp] theorem extend_sub (d e : Budget Ω) (h : Ω ≤ Ω') :
    (d-e).extend h = d.extend h - e.extend h := rfl

@[simp] theorem extend_mul (d e : Budget Ω) (h : Ω ≤ Ω') :
    (d*e).extend h = d.extend h * e.extend h := rfl

@[simp] theorem extend_sup (d e : Budget Ω) (h : Ω ≤ Ω') :
    (d⊔e).extend h = d.extend h ⊔ e.extend h := rfl

@[simp] theorem extend_inf (d e : Budget Ω) (h : Ω ≤ Ω') :
    (d⊓e).extend h = d.extend h ⊓ e.extend h := rfl

@[simp] theorem extend_smul (r : ℝ) (d : Budget Ω) (h : Ω ≤ Ω') :
    (r • d).extend h = r • d.extend h := rfl

@[simp] theorem extend_rat (p : Option Nat.Primes) (h : Ω ≤ Ω') :
    (rat p).extend h = rat p := rfl

@[simp] theorem extend_le_extend (h : Ω ≤ Ω') :
    d.extend h ≤ e.extend h ↔ d ≤ e := Iff.rfl

@[simp] theorem degree_extend (d : Budget Ω) (h : Ω ≤ Ω') :
    (d.extend h).degree = d.degree := rfl

@[simp] theorem degree_restrict (d : Budget Ω) [NumberField F] (h : OnField F d) :
    (d.restrict h).degree = d.degree := rfl

@[simp] theorem extend_restrict (d : Budget Ω) [NumberField F] (h : OnField F d) (h' : F ≤ Ω) :
    (d.restrict h).extend h' = d := rfl

theorem exists_extend (d : Budget Ω) :
    ∃ (F : Amb) (h : F ≤ Ω), NumberField F ∧ ∃ e : Budget F, e.extend h = d := by
  obtain ⟨F,h,i,h'⟩ := d.over_nf
  exact ⟨F,h,i,d.restrict h',rfl⟩

theorem pair_over_nf (d e : Budget Ω) :
    ∃ F ≤ Ω, NumberField F ∧ OnField F d ∧ OnField F e := by
  obtain ⟨F,hF,iF,h⟩ := d.over_nf
  obtain ⟨E,hE,iE,h'⟩ := e.over_nf
  exact ⟨F⊔E,sup_le hF hE,inferInstance,h.mono le_sup_left,h'.mono le_sup_right⟩

end Budget

end Lit

namespace Spot

open Lit
variable [NumberField F]

@[simp] theorem degree_budget (v : Spot F p) (h : F ≤ Ω) :
    (v.budget h).degree = v.weight :=
  v.asum_ind

@[simp] theorem extend_budget (v : Spot F p) (h : F ≤ Ω) (h' : Ω ≤ Ω') :
    (v.budget h).extend h' = v.budget (h.trans h') := rfl

theorem budget_nonneg (v : Spot F p) (h : F ≤ Ω) :
    0 ≤ v.budget h :=
  v.ind_nonneg

theorem budget_inf_budget {v v' : Spot F p} (hne : v ≠ v') (h : F ≤ Ω) :
    v.budget h ⊓ v'.budget h = 0 := by
  ext w
  simp only [Budget.inf_apply, budget_apply, Budget.zero_apply]
  by_cases h : v.ind w = 0
  · rw [h, inf_eq_left.mpr (ind_nonneg _ _)]
  · rw [show v'.ind w = 0 from by_contra fun h' => hne (eq_of_ind_ne_zero h h'),
      inf_eq_right.mpr (ind_nonneg _ _)]

theorem budget_le_rat (v : Spot F p) (h : F ≤ Ω) :
    v.budget h ≤ Budget.rat p := by
  rw [Budget.le_def]
  intro w
  rw [Budget.rat_apply, budget_apply]
  split
  · exact ind_le_one ..
  · rename_i h
    rw [ind_of_base_ne _ _ (Ne.symm h)]

theorem budget_le_restrict [NumberField E] (v : Spot F p) (h : F ≤ Ω) (h' : E ≤ F) :
    v.budget h ≤ (v.restrict h').budget (h'.trans h) := by
  rw [Budget.le_def]
  intro w
  rw [budget_apply, budget_apply]
  by_cases hw : v.ind w = 0
  · rw [hw]; exact ind_nonneg ..
  · rw [ind_restrict_of_ne_zero _ _ hw]; exact ind_le_one ..

@[simp] theorem sum_budget (h : F ≤ Ω) :
    ∑ v : Spot F p, v.budget h = Budget.rat p := by
  ext w
  simp [sum_ind]

@[simp] theorem sum_budget_restrict [NumberField E] (u : Spot E p) (h : F ≤ Ω) (h' : E ≤ F) :
    ∑ v : Spot F p with v.restrict h' = u, v.budget h = u.budget (h'.trans h) := by
  ext w
  simp [sum_ind_restrict]

@[simp] theorem sum_weight :
    ∑ v : Spot F p, v.weight = 1 := by
  simpa only [Budget.degree_sum, degree_budget, Budget.degree_rat] using
    congrArg Budget.degree (sum_budget (F:=F) (p:=p) le_rfl)

@[simp] theorem sum_weight_restrict [NumberField E] (u : Spot E p) (h : E ≤ F) :
    ∑ v : Spot F p with v.restrict h = u, v.weight = u.weight := by
  simpa only [Budget.degree_sum, degree_budget] using
    congrArg Budget.degree (sum_budget_restrict u le_rfl h)

theorem weight_le_one (v : Spot F p) : v.weight ≤ 1 := by
  simpa using Budget.degree_mono (budget_le_rat v le_rfl)

theorem budget_bot (v : Spot ⊥ p) (h : ⊥ ≤ Ω) : v.budget h = Budget.rat p := by
  rw [← sum_budget h, Fintype.sum_subsingleton _ v]

@[simp] theorem weight_bot (v : Spot ⊥ p) : v.weight = 1 := by
  rw [← degree_budget v le_rfl, budget_bot, Budget.degree_rat]

theorem restrict_surjective [NumberField E] (h : E ≤ F) :
    Function.Surjective (fun v : Spot F p => v.restrict h) := by
  intro u
  by_contra! hn
  have H := sum_weight_restrict u h
  rw [Finset.sum_eq_zero (fun v hv => (hn v (Finset.mem_filter.mp hv).2).elim)] at H
  exact u.weight_pos.ne H

end Spot

namespace Lit

namespace OnField

variable [NumberField F] {f : World → ℝ}

theorem sum_mul_ind (hf : OnField F f) (w : World) :
    ∑ v : Spot F p, f v.world * v.ind w = if w.base = p then f w else 0 := by
  calc
    _ = ∑ v : Spot F p, f w * v.ind w := Finset.sum_congr rfl (fun v _ => by
      by_cases h : v.ind w = 0
      · simp [h]
      · rw [hf.eq_of_ind_ne_zero h])
    _ = _ := by rw [← Finset.mul_sum, Spot.sum_ind]; split <;> simp

theorem eq_sum (hf : OnField F f) (s : Finset (Option Nat.Primes))
    (hs : ∀ w : World, w.base ∉ s → f w = 0) (w) :
    f w = ∑ p ∈ s, ∑ v : Spot F p, f v.world * v.ind w := by
  simp_rw [hf.sum_mul_ind, Finset.sum_ite_eq]
  split
  · rfl
  · exact hs _ ‹_›

theorem asum_eq_sum (hf : OnField F f) (s : Finset (Option Nat.Primes))
    (hs : ∀ w : World, w.base ∉ s → f w = 0) :
    asum f = ∑ p ∈ s, ∑ v : Spot F p, v.weight * f v.world := by
  rw [asum_congr (hf.eq_sum s hs), asum_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [asum_sum]
  exact Finset.sum_congr rfl (fun v _ => by rw [asum_const_mul, Spot.asum_ind, mul_comm])

end OnField

/-- On a single place the lower bound of a nonnegative function contributes
at least its expected weight. Does not require the function itself to be
defined over the same field. -/
theorem single_le_asum [NumberField F] (v : Spot F p) {f : World → ℝ}
    (hf : WFinite f) (hn : ∀ w, 0 ≤ f w)
    {c : ℝ} (h : ∀ w : World, (∀ x : F, v.abs x = w.v x) → c ≤ f w) :
    v.weight * c ≤ asum f := by
  rw [← v.asum_ind, ← asum_mul_const]
  refine asum_mono (v.wFinite_ind.mul_const c) hf (fun w => ?_)
  by_cases hw : v.ind w = 0
  · simpa [hw] using hn w
  · have he := Spot.ind_ne_zero_iff.mp hw
    simpa [Spot.ind_eq_one_iff.mpr he] using h w he

theorem OnField.single_le_asum [NumberField F] {f : World → ℝ}
    (hf : OnField F f) (hf' : WFinite f) (hn : ∀ w, 0 ≤ f w) (v : Spot F p) :
    v.weight * f v.world ≤ asum f :=
  Lit.single_le_asum v hf' hn fun _ hw =>
    le_of_eq (hf fun x => by rw [Spot.world_abs, hw])

theorem OnField.le_finrank_mul_asum [NumberField F] {f : World → ℝ}
    (hf : OnField F f) (hf' : WFinite f) (hn : ∀ w, 0 ≤ f w) (w) :
    f w ≤ Module.finrank ℚ F * asum f := by
  rw [← hf.spot_world w, ← inv_mul_le_iff₀ (by exact_mod_cast Module.finrank_pos :
    0 < (Module.finrank ℚ F : ℝ))]
  exact (mul_le_mul_of_nonneg_right (Spot.inv_finrank_le_weight _) (hn _)).trans
    (hf.single_le_asum hf' hn (w.spot F))

namespace Budget
variable {d e : Budget Ω}

theorem degree_pos (hd : 0 < d) : 0 < d.degree := by
  obtain ⟨F,-,i,h⟩ := d.over_nf
  by_contra! h'
  refine hd.not_ge (le_def.mpr fun w => ?_)
  exact (h.le_finrank_mul_asum d.wFinite hd.le w).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h')

theorem degree_strictMono : StrictMono (degree (Ω := Ω)) := by
  intro d e h
  rw [← sub_pos, ← degree_sub]
  exact degree_pos (sub_pos.mpr h)

theorem finite_support (d : Budget Ω) :
    {p | ∃ w : World, w.base = p ∧ d w ≠ 0}.Finite := by
  apply (((eventually_cofinite.mp d.fin).image some).insert none).subset
  rintro _ ⟨(w|w),rfl,h⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_,(fun h' => h (h' w)),rfl⟩

def support (d : Budget Ω) : Finset (Option Nat.Primes) :=
  d.finite_support.toFinset

theorem mem_support :
    p ∈ d.support ↔ ∃ w : World, w.base = p ∧ d w ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem eq_zero_of_notMem_support (d : Budget Ω) (w) (h : w.base ∉ d.support) :
    d w = 0 :=
  by_contra fun h' => h (mem_support.mpr ⟨_,rfl,h'⟩)

theorem sum_repr (d : Budget Ω) [NumberField F] (h : F ≤ Ω) (hd : OnField F d) :
    d = ∑ p ∈ d.support, ∑ v : Spot F p, d v.world • v.budget h := by
  ext w
  simpa using hd.eq_sum _ d.eq_zero_of_notMem_support w

theorem degree_eq_sum (d : Budget Ω) [NumberField F] (hd : OnField F d) :
    d.degree = ∑ p ∈ d.support, ∑ v : Spot F p, v.weight * d v.world :=
  hd.asum_eq_sum _ d.eq_zero_of_notMem_support

theorem finite_range (d : Budget Ω) : (Set.range d).Finite := by
  obtain ⟨F,-,i,h'⟩ := d.over_nf
  apply (((Finset.sigma d.support (fun p => (Finset.univ : Finset (Spot F p)))).finite_toSet.image
    (fun v => d v.2.world)).insert 0).subset
  rintro _ ⟨w,rfl⟩
  by_cases hw : w.base ∈ d.support
  · right
    exact ⟨⟨_,w.spot F⟩,by simpa using hw,h'.spot_world _⟩
  · left; exact d.eq_zero_of_notMem_support _ hw

end Budget

theorem OnField.hasSum [NumberField F] {f : World → ℝ}
    (hf : OnField F f) (hf' : WFinite f) :
    HasSum (fun p => ∑ v : Spot F p, v.weight * f v.world) (asum f) := by
  let d : Budget F := Budget.of_av le_rfl f hf hf'.fin
  have hs : ∀ w : World, w.base ∉ d.support → f w = 0 := d.eq_zero_of_notMem_support
  rw [hf.asum_eq_sum _ hs]
  refine hasSum_sum_of_ne_finset_zero (fun p hp => Finset.sum_eq_zero (fun v _ => ?_))
  rw [hs _ (by simpa using hp), mul_zero]

theorem OnField.asum_eq_tsum [NumberField F] {f : World → ℝ}
    (hf : OnField F f) (hf' : WFinite f) :
    asum f = ∑' p, ∑ v : Spot F p, v.weight * f v.world :=
  (hf.hasSum hf').tsum_eq.symm

end Lit
end OAI.NumberTheory.BSD

end
end
