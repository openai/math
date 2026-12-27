module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Bend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open Classical

variable {K : Type} {P : K → Pencil} (v : AbsPlace)


namespace Aux

def arch (w : MMon P → ℝ) (s : Sec P) := ∑ m ∈ s.support, v.abs (s.coeff m) * w m

variable (w : MMon P → ℝ)

lemma arch_eq {s : Sec P} {t : Finset (MMon P)} (h : s.support ⊆ t) :
    arch v w s = ∑ m ∈ t, v.abs (s.coeff m) * w m :=
  Finset.sum_subset h (fun m _ hn => by simp [not_not.mp (mt (s.mem_support m).mpr hn)])

lemma arch_zero : arch v w 0 = 0 := by simp [arch]

lemma arch_add (hw : 0 ≤ w) (s t : Sec P) :
    arch v w (s+t) ≤ arch v w s + arch v w t := by
  rw [arch_eq v w (s:=s) (Finset.subset_union_left (s₂:=t.support)),
    arch_eq v w (s:=t) (Finset.subset_union_right (s₁:=s.support)), ← Finset.sum_add_distrib]
  have : (s+t).support ⊆ s.support ∪ t.support := by
    rw [Sec.support,Sec.coeff_add]; exact Finsupp.support_add
  rw [arch_eq v w this]
  refine Finset.sum_le_sum (fun m _ => ?_)
  rw [Sec.coeff_add,Finsupp.add_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (v.abs.add_le ..) (hw _)

lemma arch_smul (c : Qbar) (s : Sec P) :
    arch v w (c • s) = v.abs c * arch v w s := by
  have : (c • s).support ⊆ s.support := by
    intro m
    simp [Sec.mem_support]
  rw [arch_eq v w this,arch,Finset.mul_sum]
  simp [mul_assoc]

lemma arch_ofMon (m) : arch v w (Sec.ofMon P m) = w m := by simp [arch]

lemma arch_bounded (hw : 0 ≤ w) (s : Sec P) : ∃ C, ∀ v, arch v w s ≤ C := by
  choose r hr using fun m => (AbsPlace.finite_range_abs (s.coeff m)).bddAbove
  exact ⟨∑ m ∈ s.support, r m * w m, fun v => Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_right (hr m (Set.mem_range_self v)) (hw m)⟩

lemma arch_map (hw : 0 ≤ w) (f : Sec P →ₗ[Qbar] Sec P) {a b}
    (h : ∀ m, arch v w (f (Sec.ofMon P m)) ≤ a * b m) (s : Sec P) :
    arch v w (f s) ≤ a * arch v b s := by
  conv_lhs => rw [← s.sum_ofMon,map_sum]
  conv_rhs => rw [arch, Finset.mul_sum]
  induction s.support using Finset.induction_on with
  | empty => simp [arch_zero]
  | @insert m t hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm,map_smul]
    refine (arch_add v w hw _ _).trans (add_le_add ?_ ih)
    rw [arch_smul,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (h m) (v.abs.nonneg _)

section Unary
variable (Q : Pencil)

def mainTicket (c : ℝ) (g : Q.Gen) := if g = Q.unit then 1 else c
lemma main_bounds {c : ℝ} (hc : 1 ≤ c) (g) :
    mainTicket Q c g ∈ Set.Icc 1 c := by unfold mainTicket; split <;> constructor <;> first | exact hc | rfl

def productRow (g h : Q.Gen) := Q.times (Q.mGen g) (Q.mGen h)

lemma ticket_exists :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (v : AbsPlace) (g h),
      ∑ u ∈ (productRow Q g h).support, v.abs (productRow Q g h u) * mainTicket Q c u.gen ≤
        mainTicket Q c g * mainTicket Q c h := by
  have (p : Q.Gen × Q.Gen) :
      ∃ a : ℝ, ∀ v : AbsPlace, ∑ u ∈ (productRow Q p.1 p.2).support, v.abs (productRow Q p.1 p.2 u) ≤ a := by
    choose a ha using fun u => (AbsPlace.finite_range_abs (productRow Q p.1 p.2 u)).bddAbove
    exact ⟨_, fun v => Finset.sum_le_sum fun u _ => ha u (Set.mem_range_self v)⟩
  choose a ha using this
  obtain ⟨b,hb⟩ := (Set.finite_range a).bddAbove
  let c := max 1 b
  have hc : 1 ≤ c := le_max_left ..
  refine ⟨c,hc,fun v g h => ?_⟩
  have e : Q.mGen Q.unit = Q.mOne := rfl
  by_cases eq : g = Q.unit
  · rw [eq, productRow, e]
    simp [mainTicket]
    exact le_rfl
  by_cases eq' : h = Q.unit
  · rw [eq', productRow, e]
    simp [mainTicket]
    exact le_rfl
  rw [show mainTicket Q c g = c from _root_.ite_eq_right eq, show mainTicket Q c h = c from _root_.ite_eq_right eq']
  have hc' := (ha (g,h) v).trans ((hb (Set.mem_range_self _)).trans (le_max_right 1 b))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hc))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (main_bounds _ hc _).2 (v.abs.nonneg _)

def ticket := (ticket_exists Q).choose
lemma ticket_one : 1 ≤ ticket Q := (ticket_exists Q).choose_spec.1
def price := mainTicket Q (ticket Q)
lemma price_nn (g) : 0 ≤ price Q g := zero_le_one.trans (main_bounds Q (ticket_one Q) g).1

end Unary

def W [Finite K] (m : MMon P) := ∏ᶠ i, price (P i) (m i).gen

variable [Finite K]

lemma one_le_W (m : MMon P) : 1 ≤ W m :=
  one_le_finprod fun _ => (main_bounds _ (ticket_one _) _).1

lemma W_nonneg : 0 ≤ W (P:=P) := fun m => zero_le_one.trans (one_le_W m)

lemma W_unit (m : MMon P) (h : ∀ i, (m i).gen = (P i).unit) : W m = 1 := by
  simp [W,price,mainTicket,h]

lemma W_le (m : MMon P) : W m ≤ ∏ᶠ i, ticket (P i) := by
  let := Fintype.ofFinite K
  simp only [W, finprod_eq_prod_of_fintype]
  exact Finset.prod_le_prod₀ (fun _ _ => price_nn _ _) (fun _ _ => (main_bounds _ (ticket_one _) _).2)

def gen (m : MMon P) := fun i => (m i).gen
def short (P : K → Pencil) (g : ∀ i, (P i).Gen) : MMon P := fun i => (P i).mGen (g i)

lemma factor (m : MMon P) :
    Sec.ofMon P m = Sec.ofMon P (short P (gen m)) *
      Sec.XY P (fun i => (m i).x) (fun i => (m i).y) := by
  rw [Sec.ofMon_mul_XY]
  exact congrArg _ (funext fun i => PencilMon.ext rfl (by simp [MMon.shift,PencilMon.shift,short,PencilData.mGen])
    (by simp [MMon.shift,PencilMon.shift,short,PencilData.mGen]))

lemma arch_shift (s : Sec P) (x y) :
    arch v W (s * Sec.XY P x y) ≤ arch v W s := by
  rw [← one_mul (arch _ _ s)]
  refine arch_map v _ W_nonneg (LinearMap.mulRight Qbar (Sec.XY P x y)) ?_ _
  intro m
  rw [LinearMap.mulRight_apply,Sec.ofMon_mul_XY,arch_ofMon,one_mul]
  exact le_rfl


lemma short_le (m n) :
    arch v W (Sec.ofMon P (short P m) * Sec.ofMon P (short P n)) ≤
      W (short P m) * W (short P n) := by
  let := Fintype.ofFinite K
  rw [Sec.ofMon_mul_ofMon]
  let r i := productRow (P i) (m i) (n i)
  change arch v W (Sec.tensor P r) ≤ _
  simp only [arch, W, Sec.support_tensor, Sec.coeff_tensor, map_prod, finprod_eq_prod_of_fintype,
    ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum _ (fun i u => v.abs (r i u) * price (P i) u.gen)]
  refine Finset.prod_le_prod₀ ?_ (fun i _ => (ticket_exists (P i)).choose_spec.2 v (m i) (n i))
  exact fun i _ => Finset.sum_nonneg fun _ _ => mul_nonneg (v.abs.nonneg _) (price_nn _ _)

lemma arch_mul (s t : Sec P) :
    arch v W (s*t) ≤ arch v W s * arch v W t := by
  refine arch_map v _ W_nonneg (LinearMap.mulLeft Qbar s) (fun m => ?_) t
  rw [LinearMap.mulLeft_apply,mul_comm (arch _ _ _)]
  refine arch_map v _ W_nonneg (LinearMap.mulRight Qbar (Sec.ofMon P m)) (fun n => ?_) s
  rw [LinearMap.mulRight_apply, factor n, factor m, mul_mul_mul_comm,← Sec.XY_add]
  apply (arch_shift v ..).trans
  rw [mul_comm]
  exact short_le v _ _


end Aux

open Aux

def cap [Finite K] (P : K → Pencil) := ∏ᶠ i, ticket (P i)

variable [Finite K]

lemma one_le_cap (P : K → Pencil) : 1 ≤ cap P := one_le_finprod fun _ => ticket_one _
lemma cap_pos (P : K → Pencil) : 0 < cap P := zero_lt_one.trans_le (one_le_cap _)

def norm (s : Sec P) : ℝ :=
  if v.IsArch then arch v W s else ⨆ m, v.abs (s.coeff m)

variable {s : Sec P} {v}

lemma norm_arch (hv : v.IsArch) (s : Sec P) :
    norm v s = arch v W s := _root_.ite_eq_left hv

variable (v)

lemma coeff_le_norm (s : Sec P) (m) : v.abs (s.coeff m) ≤ norm v s := by
  unfold norm
  split
  · rw [arch_eq v _ (Finset.subset_insert m _)]
    refine (le_mul_of_one_le_right (v.abs.nonneg _) (one_le_W m)).trans ?_
    exact Finset.single_le_sum
      (fun i _ => mul_nonneg (v.abs.nonneg (s.coeff i)) (W_nonneg i))
      (Finset.mem_insert_self ..)
  · refine le_ciSup (f:=fun i => v.abs (s.coeff i)) ?_ m
    refine ((s.support.finite_toSet.image (fun i => v.abs (s.coeff i))).insert 0).bddAbove.mono ?_
    rintro _ ⟨i,rfl⟩
    by_cases hi : s.coeff i = 0
    · simp [hi]
    · exact Set.mem_insert_of_mem _ ⟨i,(s.mem_support _).mpr hi,rfl⟩

lemma norm_nonneg (s : Sec P) : 0 ≤ norm v s :=
  (v.abs.nonneg _).trans (coeff_le_norm v s (MMon.one _))

variable {v}

lemma norm_le_finite (hv : ¬ v.IsArch) {b} (h : ∀ m, v.abs (s.coeff m) ≤ b) :
    norm v s ≤ b := by rw [norm,_root_.ite_eq_right hv]; exact ciSup_le h

lemma norm_entire (hv : ¬ v.IsArch) (h : s.Entire) : norm v s ≤ 1 :=
  norm_le_finite hv fun m => AbsPlace.abs_le_one hv (h m)

lemma norm_max (hv : ¬ v.IsArch) (s t : Sec P) :
    norm v (s+t) ≤ max (norm v s) (norm v t) := by
  refine norm_le_finite hv (fun m => ?_)
  rw [Sec.coeff_add,Finsupp.add_apply]
  exact (AbsPlace.nonarch hv ..).trans (max_le_max (coeff_le_norm ..) (coeff_le_norm ..))

variable (v)

@[simp] lemma norm_zero : norm v (0 : Sec P) = 0 := by simp [norm,arch_zero]

lemma norm_add (s t : Sec P) : norm v (s+t) ≤ norm v s + norm v t := by
  by_cases hv : v.IsArch
  · simp_rw [norm_arch hv]
    exact arch_add _ _ W_nonneg _ _
  exact (norm_max hv s t).trans (max_le (le_add_of_nonneg_right (norm_nonneg ..))
    (le_add_of_nonneg_left (norm_nonneg ..)))

lemma norm_smul (c : Qbar) (s : Sec P) : norm v (c • s) ≤ v.abs c * norm v s := by
  by_cases hv : v.IsArch
  · rw [norm_arch hv,norm_arch hv,arch_smul]
  refine norm_le_finite hv (fun m => ?_)
  rw [Sec.coeff_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]
  exact mul_le_mul_of_nonneg_left (coeff_le_norm ..) (v.abs.nonneg _)

lemma norm_sub (s t : Sec P) : norm v (s-t) ≤ norm v s + norm v t := by
  rw [sub_eq_add_neg]
  exact (norm_add ..).trans (add_le_add le_rfl (by simpa using norm_smul v (-1) t))

lemma norm_sum {ι : Type*} (x : ι → Sec P) (s : Finset ι) :
    norm v (∑ i ∈ s, x i) ≤ ∑ i ∈ s, norm v (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (norm_add ..).trans (add_le_add le_rfl ih)

lemma norm_mul (s t : Sec P) : norm v (s * t) ≤ norm v s * norm v t := by
  by_cases hv : v.IsArch
  · simp_rw [norm_arch hv]; exact arch_mul ..
  refine norm_le_finite hv fun m => ?_
  conv_lhs =>
    rw [← s.sum_ofMon, ← t.sum_ofMon, Finset.sum_mul]
  rw [Sec.coeff_sum,Finsupp.finsetSum_apply]
  have nn := mul_nonneg (norm_nonneg v s) (norm_nonneg v t)
  refine AbsPlace.abs_sum_le_of_not_isArch hv nn (fun i _ => ?_)
  rw [Finset.mul_sum,Sec.coeff_sum,Finsupp.finsetSum_apply]
  refine AbsPlace.abs_sum_le_of_not_isArch hv nn (fun j _ => ?_)
  rw [smul_mul_smul_comm,Sec.coeff_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,map_mul]
  refine (mul_le_of_le_one_right (mul_nonneg (v.abs.nonneg _) (v.abs.nonneg _))
    (AbsPlace.abs_le_one hv (((Sec.entire_ofMon P i).mul (Sec.entire_ofMon P j)) m))).trans ?_
  exact mul_le_mul (coeff_le_norm ..) (coeff_le_norm ..) (v.abs.nonneg _) (norm_nonneg ..)

lemma norm_ofMon_W (m : MMon P) : norm v (Sec.ofMon P m) ≤ W m := by
  by_cases hv : v.IsArch
  · rw [norm_arch hv,arch_ofMon]
  exact (norm_entire hv (Sec.entire_ofMon P m)).trans (one_le_W m)

lemma norm_ofMon (m : MMon P) : norm v (Sec.ofMon P m) ≤ cap P :=
  (norm_ofMon_W v m).trans (W_le m)

lemma norm_XY (x y) : norm v (Sec.XY P x y) ≤ 1 :=
  (norm_ofMon_W ..).trans (by rw [W_unit]; intro; rfl)

lemma norm_one : norm v (1 : Sec P) ≤ 1 := norm_XY v 0 0

lemma norm_scalar (x : Qbar) : norm v (algebraMap Qbar (Sec P) x) = v.abs x := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact le_antisymm ((norm_smul ..).trans (mul_le_of_le_one_right (v.abs.nonneg _) (norm_one v)))
    (by simpa using coeff_le_norm v (x • (1 : Sec P)) (MMon.one P))

lemma norm_X (k) : norm v (Sec.X P k) ≤ 1 := by
  refine (norm_ofMon_W ..).trans ?_
  rw [W_unit]
  intro i
  by_cases e : i = k
  · subst i; simp; rfl
  · simp [e]; rfl

lemma norm_Y (k) : norm v (Sec.Y P k) ≤ 1 := by
  refine (norm_ofMon_W ..).trans ?_
  rw [W_unit]
  intro i
  by_cases e : i = k
  · subst i; simp; rfl
  · simp [e]; rfl

variable {v}

lemma sum_coeff_le (hv : v.IsArch) (s : Sec P) :
    (∑ m ∈ s.support, v.abs (s.coeff m)) ≤ norm v s := by
  rw [norm_arch hv]
  exact Finset.sum_le_sum fun _ _ => le_mul_of_one_le_right (v.abs.nonneg _) (one_le_W _)

lemma norm_le_count {S : Finset (MMon P)} {r : ℝ}
    (hs : s.support ⊆ S) (h : ∀ m, v.abs (s.coeff m) ≤ r) :
    norm v s ≤ S.card * (r * cap P) := by
  have h₀ : 0 ≤ r := (v.abs.nonneg _).trans (h (MMon.one P))
  conv_lhs => rw [← s.sum_ofMon]
  calc
    _ ≤ ∑ m ∈ s.support, (r * cap P) :=
      (norm_sum ..).trans (Finset.sum_le_sum fun m _ =>
        (norm_smul ..).trans (mul_le_mul (h m) (norm_ofMon ..) (norm_nonneg ..) h₀))
    _ ≤ ∑ m ∈ S, (r * cap P) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg h₀ (cap_pos _).le
    _ = _ := by simp

/-- Raw height before any additive overhead: log upper envelope
of archimedean norms (at least 0). -/
def mass (s : Sec P) := Real.log (sSup (insert (1 : ℝ) {r | ∃ v, v.IsArch ∧ norm v s = r}))

lemma mass_le_iff (s : Sec P) (t) : mass s ≤ t ↔
    0 ≤ t ∧ ∀ v : AbsPlace, v.IsArch → norm v s ≤ Real.exp t := by
  let Z := insert (1 : ℝ) {r | ∃ v : AbsPlace, v.IsArch ∧ norm v s = r}
  have hb : BddAbove Z := by
    obtain ⟨C,hC⟩ := arch_bounded _ W_nonneg s
    apply BddAbove.insert
    refine ⟨C, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [norm_arch hv]; exact hC v
  have h : 1 ∈ Z := Set.mem_insert _ _
  rw [mass, Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_csSup hb h)),
    csSup_le_iff hb ⟨_,h⟩]
  simp [Z]

lemma mass_nonneg (s : Sec P) : 0 ≤ mass s := ((mass_le_iff s _).mp le_rfl).1

lemma norm_le_mass (hv : v.IsArch) (s : Sec P) : norm v s ≤ Real.exp (mass s) :=
  ((mass_le_iff s _).mp le_rfl).2 v hv

lemma mass_mul (s t : Sec P) : mass (s*t) ≤ mass s + mass t :=
  (mass_le_iff _ _).mpr ⟨add_nonneg (mass_nonneg _) (mass_nonneg _),
    fun v hv => (norm_mul ..).trans (by
      rw [Real.exp_add]
      exact mul_le_mul (norm_le_mass hv _) (norm_le_mass hv _) (norm_nonneg ..)
        (Real.exp_nonneg _))⟩

lemma mass_add (s t : Sec P) : mass (s+t) ≤ lse (mass s) (mass t) := by
  refine (mass_le_iff _ _).mpr ⟨(mass_nonneg s).trans (left_le_lse ..), fun v hv => ?_⟩
  rw [exp_lse]
  exact (norm_add ..).trans (add_le_add (norm_le_mass hv s) (norm_le_mass hv t))

lemma mass_nat {n : ℕ} (hn : 0 < n) : mass (n : Sec P) ≤ Real.log n := by
  refine (mass_le_iff _ _).mpr ⟨Real.log_nonneg (by exact_mod_cast hn), fun v hv => ?_⟩
  rw [← map_natCast (algebraMap Qbar (Sec P)),norm_scalar,hv.abs_natCast]
  exact Real.le_exp_log _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
