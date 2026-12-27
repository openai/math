module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Screen
public import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.SpecificGroups.Cyclic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open Common Function
open CategoryTheory Limits

variable (p : Nat.Primes)

/-- Normalized length as read on a wire. -/
def wt (M : Type) : ℝ := Real.log (Nat.card M) / Real.log p.val

variable (M : Type) [AddCommGroup M]

/-- p-primary component. -/
abbrev body := AddCommGroup.primaryComponent M p.val

abbrev layer (j : ℕ) := ntors M (p.val ^ j)

/-- m is the multiset of exponents of elementary divisors in the
p-primary part. -/
def Elementary (m : Multiset ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
    (∀ i, 0 < e i) ∧
    Nonempty (body p M ≃+ (∀ i, ZMod (p.val ^ e i))) ∧
    m = Finset.univ.val.map e

lemma elementary_exists [Finite (body p M)] : ∃ m, Elementary p M m := by
  obtain ⟨ι, _, d, hd, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (body p M)
  let f := e.trans (DirectSum.addEquivProd _)
  obtain ⟨x, hx⟩ := f.surjective (fun _ => 1)
  obtain ⟨n, hn⟩ := x.prop
  have ht : p.val ^ n • f x = 0 := by
    rw [← map_nsmul, show p.val ^ n • x = 0 from Subtype.ext hn, map_zero]
  rw [hx] at ht
  have dvd (i) : d i ∣ p.val ^ n :=
    (ZMod.addOrderOf_one (d i)) ▸
      (addOrderOf_dvd_iff_nsmul_eq_zero (x := (1 : ZMod (d i)))).mpr (congrFun ht i)
  choose k _ hk using fun i => (Nat.dvd_prime_pow p.prop).mp (dvd i)
  refine ⟨_, ι, inferInstance, k, fun i => Nat.pos_of_ne_zero fun h => ?_, ?_, rfl⟩
  · have := hd i
    rw [hk, h, pow_zero] at this
    exact lt_irrefl _ this
  · have : Nonempty (body p M ≃+ (∀ i, ZMod (d i))) := ⟨f⟩
    rw [funext hk] at this
    exact this

lemma layer_le_body (j : ℕ) : layer p M j ≤ body p M := fun _ h => ⟨j, h⟩

def layerBody (j : ℕ) : layer p M j ≃+ layer p (body p M) j where
  toFun x := ⟨⟨x, layer_le_body p M j x.prop⟩, ntors.mem_iff.mpr (Subtype.ext x.prop)⟩
  map_add' _ _ := rfl
  invFun x := ⟨x.val.val, congrArg Subtype.val (ntors.smul_val x)⟩

lemma wt_congr {X Y : Type} (e : X ≃ Y) : wt p X = wt p Y := by
  unfold wt
  rw [Nat.card_congr e]

lemma wt_layer_body (j : ℕ) :
    wt p (layer p (body p M) j) = wt p (layer p M j) :=
  (wt_congr p (layerBody p M j).toEquiv).symm

variable {p M}

private def layerE {N : Type} [AddCommGroup N]
    (p : Nat.Primes) (e : M ≃+ N) (j : ℕ) :
    layer p M j ≃ layer p N j where
  toFun := ntors.map _ e.toAddMonoidHom
  invFun := ntors.map _ e.symm.toAddMonoidHom
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

private def layerPi (p : Nat.Primes) {ι : Type} (N : ι → Type)
    [∀ i, AddCommGroup (N i)] (j : ℕ) :
    layer p (∀ i, N i) j ≃ (∀ i, layer p (N i) j) where
  toFun x i := ⟨x.val i, congrFun (ntors.smul_val x) i⟩
  invFun x := ⟨fun i => x i, ntors.mem_iff.mpr (funext fun i => (x i).prop)⟩

private lemma wt_layers {ι : Type} [Fintype ι] (d : ι → ℕ)
    (e : body p M ≃+ (∀ i, ZMod (p.val ^ d i))) (j : ℕ) :
    wt p (layer p M j) = ↑(∑ i, min j (d i)) := by
  have c (i) : Nat.card (layer p (ZMod (p.val ^ d i)) j) = p.val ^ min j (d i) := by
    refine (IsAddCyclic.card_nsmulAddMonoidHom_ker _ _).trans ?_
    rw [Nat.card_zmod]
    rcases le_total j (d i) with h|h
    · rw [min_eq_left h, Nat.gcd_eq_right (pow_dvd_pow _ h)]
    · rw [min_eq_right h, Nat.gcd_eq_left (pow_dvd_pow _ h)]
  rw [← wt_layer_body, wt_congr p ((layerE p e j).trans (layerPi ..))]
  simp_rw [wt, Nat.card_pi, c, Finset.prod_pow_eq_pow_sum, Nat.cast_pow, Real.log_pow]
  exact mul_div_cancel_right₀ _ (Screen.logp_pos p).ne'

namespace Elementary

variable {m : Multiset ℕ}

lemma zero (h : Elementary p M m) : m.count 0 = 0 := by
  obtain ⟨ι, _, d, hd, -, rfl⟩ := h
  rw [Multiset.count_eq_zero]
  rintro hh
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hh
  exact (hd i).ne' hi

/-- Layer weights recover all elementary divisors. -/
lemma count (h : Elementary p M m) (j : ℕ) :
    ↑(m.count (j+1)) =
      2 * wt p (layer p M (j+1)) - wt p (layer p M j) - wt p (layer p M (j+2)) := by
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  obtain ⟨ι, _, d, -, ⟨e⟩, rfl⟩ := h
  simp only [wt_layers d e, Multiset.count_map]
  norm_cast
  rw [← Finset.filter_val, ← Finset.card_def, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> omega)

lemma unique {n : Multiset ℕ} (h : Elementary p M m) (g : Elementary p M n) :
    m = n := by
  ext j
  cases j with
  | zero => rw [h.zero, g.zero]
  | succ j => exact_mod_cast (h.count j).trans (g.count j).symm

end Elementary

variable (p M)

/-- Primary killed at level m. -/
def Early (m : ℕ) := body p M ≤ layer p M m

namespace Early

variable {p M} {m n : ℕ}

lemma eq (h : Early p M m) : body p M = layer p M m :=
  le_antisymm h (layer_le_body ..)

lemma mono (h : Early p M m) (mn : m ≤ n) : Early p M n :=
  le_trans h (mono_ntors M p mn)

lemma of_le (h : layer p M (m+1) ≤ layer p M m) : Early p M m := by
  rintro x ⟨j, hx⟩
  induction j generalizing x with
  | zero =>
    exact mono_ntors M p (Nat.zero_le _) hx
  | succ j ih =>
    rw [pow_succ, mul_smul] at hx
    exact h (ntors.mem_iff.mpr (by rw [pow_succ, mul_smul]; exact ih hx))

lemma of_wt_le [Finite (layer p M m)] [Finite (layer p M (m+1))]
    (h : wt p (layer p M (m+1)) ≤ wt p (layer p M m)) : Early p M m := by
  rw [wt, wt, div_le_div_iff_of_pos_right (Screen.logp_pos p),
    Real.log_le_log_iff (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos), Nat.cast_le] at h
  apply of_le
  refine le_of_eq ?_
  exact (AddSubgroup.eq_of_le_of_card_ge (mono_ntors M p (Nat.le_succ m)) h).symm

lemma finite (h : Early p M m) [Finite (layer p M m)] : Finite (body p M) :=
  h.eq.symm ▸ inferInstanceAs (Finite (layer p M m))

/-- Thus counts through m suffice. -/
lemma count_zero (h : Early p M m) {l : Multiset ℕ}
    (g : Elementary p M l) (hn : m < n) :
    l.count n = 0 := by
  obtain _ | j := n
  · exact g.zero
  have t := g.count j
  rw [← (h.mono (Nat.le_of_lt hn)).eq, ← (h.mono (Nat.lt_succ_iff.mp hn)).eq,
    ← (h.mono (by omega : m ≤ j+2)).eq] at t
  apply_fun (fun x : ℕ => (x : ℝ))
  · simp only [t, Nat.cast_zero]
    ring
  · exact Nat.cast_injective

end Early

lemma wt_layer_le (m : ℕ) [Finite (layer p M m)] [Finite (layer p M (m+1))] :
    wt p (layer p M m) ≤ wt p (layer p M (m+1)) :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (card_ntors_le ..)))
    (Screen.logp_pos p).le

lemma finite_body [Module.Finite ℤ M] : Finite (body p M) := by
  obtain ⟨m, hm⟩ := (stable_ntors M p).exists
  have : Finite (layer p M m) := finite_ntors M _ (pow_ne_zero _ p.prop.ne_zero)
  exact (Early.of_le hm.le).finite

lemma wt_mod [Module.Finite ℤ M] (j : ℕ) :
    wt p (ModPow p j M) = j * (Module.finrank ℤ M : ℝ) + wt p (layer p M j) := by
  have := finite_ntors M _ (pow_ne_zero j p.prop.ne_zero)
  rw [wt, wt, card_ModPow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)))
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    Real.log_pow, Real.log_pow, add_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (Screen.logp_pos p).ne', mul_comm]

lemma wt_layer_one [Module.Finite ℤ M] :
    wt p (layer p M 1) = torsDimension M p := by
  have h : wt p (ModPow p 1 M) = Module.finrank ℤ M + (torsDimension M p : ℝ) := by
    rw [wt, card_one, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ (Screen.logp_pos p).ne',
      Nat.cast_add]
  rw [wt_mod] at h
  simpa using h

/-- On the point side, ascent is multiplication by p-power. -/
def asc {i j : ℕ} (_ : i ≤ j) : ModPow p i M →+ ModPow p j M :=
  ModPow.lift p i (p.val ^ (j-i) • ModPow.mk p j) (fun _ => by
    rw [AddMonoidHom.smul_apply, ← mul_smul, ← pow_add,
      Nat.add_sub_of_le ‹i ≤ j›, ModPow.nsmul_eq_zero])

lemma asc_mk {i j : ℕ} (h : i ≤ j) (x : M) :
    asc p M h (ModPow.mk p i x) = ModPow.mk p j (p.val ^ (j-i) • x) := by
  rw [asc, ModPow.lift_mk, AddMonoidHom.smul_apply, map_nsmul]

lemma exact_asc_desc (j : ℕ) :
    Exact (asc p M (Nat.le_succ j))
      (ModPow.desc (Nat.succ_le_succ (Nat.zero_le j))).toAddMonoidHom := by
  intro x
  constructor
  · induction x with | _ x =>
    change ModPow.mk p 1 x = 0 → _
    rw [ModPow.mk_eq_zero]
    rintro ⟨y, rfl⟩
    exact ⟨ModPow.mk p j y, by rw [asc_mk, show j.succ - j = 1 by omega]⟩
  · rintro ⟨y, rfl⟩
    induction y with | _ y =>
    rw [asc_mk, show j.succ - j = 1 by omega]
    exact (ModPow.mk_eq_zero p 1 _).mpr ⟨y, rfl⟩

/-- On Sha, descent is multiplication by p-power. -/
def drop {i j : ℕ} (h : i ≤ j) : layer p M j →+ layer p M i :=
  (p.val ^ (j-i) • (layer p M j).subtype).codRestrict _ (fun x =>
    ntors.mem_iff.mpr (by
      rw [AddMonoidHom.smul_apply, ← mul_smul, ← pow_add, Nat.add_sub_of_le h]
      exact ntors.smul_val x))

lemma drop_val {i j : ℕ} (h : i ≤ j) (x : layer p M j) :
    (drop p M h x).val = p.val ^ (j-i) • x.val := rfl

lemma card_ker_drop (j : ℕ) :
    Nat.card (drop p M (Nat.le_succ j)).ker = Nat.card (layer p M 1) := by
  have iff (x : layer p M j.succ) :
      drop p M (Nat.le_succ j) x = 0 ↔ x.val ∈ layer p M 1 := by
    rw [Subtype.ext_iff, drop_val, show j.succ - j = 1 by omega]
    rfl
  exact Nat.card_congr {
    toFun := fun x => ⟨x.val.val, (iff _).mp x.prop⟩
    invFun := fun x => ⟨⟨x, mono_ntors M p (Nat.succ_le_succ (Nat.zero_le _)) x.prop⟩,
      (iff _).mpr x.prop⟩
  }

lemma wt_of_card {A B C : Type} [Finite B] [Nonempty B] [Finite C] [Nonempty C]
    (h : Nat.card A = Nat.card B * Nat.card C) :
    wt p A = wt p B + wt p C := by
  rw [wt, wt, wt, h, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), add_div]

lemma wt_of_ker [Finite M] {N : Type} [AddCommGroup N] (f : M →+ N) :
    wt p M = wt p f.range + wt p f.ker := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  apply wt_of_card
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  exact f.ker.card_eq_card_quotient_mul_card_addSubgroup

lemma wt_ker_asc [Module.Finite ℤ M] (j : ℕ) :
    wt p (asc p M (Nat.le_succ j)).ker =
      wt p (layer p M 1) + wt p (layer p M j) - wt p (layer p M (j+1)) := by
  have h := wt_of_card p (card_range _ _ (exact_asc_desc p M j) (ModPow.desc_surjective (by omega)))
  have k := wt_of_ker p _ (asc p M (Nat.le_succ j))
  rw [wt_mod, wt_mod] at h
  rw [wt_mod] at k
  push_cast at h
  linarith

lemma wt_coker_drop (j : ℕ) [Finite (layer p M j)] [Finite (layer p M j.succ)] :
    wt p (layer p M j ⧸ (drop p M (Nat.le_succ j)).range) =
      wt p (layer p M 1) + wt p (layer p M j) - wt p (layer p M j.succ) := by
  have h := wt_of_card p (drop p M (Nat.le_succ j)).range.card_eq_card_quotient_mul_card_addSubgroup
  have k := wt_of_ker p _ (drop p M (Nat.le_succ j))
  rw [show wt p (drop p M (Nat.le_succ j)).ker = wt p (layer p M 1) by
        rw [wt, wt, card_ker_drop]] at k
  linarith

/- At plateau -/

def bodyMk (j : ℕ) : body p M →+ ModPow p j M :=
  (ModPow.mk p j).comp (body p M).subtype

namespace Early

variable {p M} {m : ℕ}

lemma bodyMk_injective (h : Early p M m) : Injective (bodyMk p M m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := (ModPow.mk_eq_zero p m _).mp hx
  have mem : y ∈ body p M := ⟨m+m, by rw [pow_add, mul_smul, hy]; exact h x.prop⟩
  exact Subtype.ext (hy.symm.trans (ntors.mem_iff.mp (h mem)))

lemma bodyMk_bijective [Module.Finite ℤ M] (h : Early p M m)
    (r : Module.finrank ℤ M = 0) : Bijective (bodyMk p M m) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨h.bodyMk_injective, by rw [h.eq, card_ModPow, r, pow_zero, one_mul]⟩

lemma drop_zero (h : Early p M m) :
    drop p M (Nat.le_add_right m m) = 0 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  rw [drop_val, Nat.add_sub_cancel_left]
  exact h (layer_le_body _ _ _ x.prop)

lemma asc_zero [Module.Finite ℤ M] (h : Early p M m) (r : Module.finrank ℤ M = 0) :
    asc p M (Nat.le_add_right m m) = 0 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (h.bodyMk_bijective r).surjective x
  change asc _ _ _ (ModPow.mk p m y.val) = 0
  rw [asc_mk, Nat.add_sub_cancel_left, ntors.mem_iff.mp (h y.prop), map_zero]

end Early

variable {p}
variable {A T : Type} [AddCommGroup A] [AddCommGroup T]

abbrev gap {d : ℕ} (x : Fin d → A) := A ⧸ generated x

lemma finite_gap [Module.Finite ℤ A] {d : ℕ} (x : Fin d → A) :
    Module.Finite ℤ (gap x) := finite_quotient A _

namespace Screen

variable {s : Sequences p A T}
    {C : Type*} [Category* C] [Abelian C] (D : Screen s C)
    {d : ℕ} (x : Fin d → A)

variable [Module.Finite ℤ A]

lemma b_formula (j : ℕ) :
    D.b j x =
      j * (Module.finrank ℤ (gap x) : ℝ) + wt p (layer p (gap x) j) + wt p (layer p T j) := by
  have := finite_gap x
  have := s.finite_t j
  rw [b, D.norm _ (D.BIso j x)]
  change wt p (s.Q j x) = _
  rw [← wt_mod]
  exact wt_of_card p (s.card_Q j x)

structure Settled (p : Nat.Primes) (U T : Type) [AddCommGroup U] [AddCommGroup T]
    (m : ℕ) : Prop where
  rk : Module.finrank ℤ U = 0
  pt : Early p U m
  sha : Early p T m

theorem settled {m : ℕ} (h : D.b (m+1) x = D.b m x) : Settled p (gap x) T m := by
  have := finite_gap x
  have fg (j : ℕ) : Finite (layer p (gap x) j) :=
    finite_ntors _ _ (pow_ne_zero j p.prop.ne_zero)
  have := s.finite_t m
  have := s.finite_t (m+1)
  have r : Module.finrank ℤ (gap x) = 0 :=
    (spans_iff_quotient _).mp (D.spans_of_plateau m x h)
  rw [b_formula, b_formula, r, Nat.cast_zero, mul_zero, mul_zero] at h
  exact ⟨r, Early.of_wt_le (by linarith [wt_layer_le p T m]),
    Early.of_wt_le (by linarith [wt_layer_le p (gap x) m])⟩

lemma count_sum (j : ℕ) {l r : Multiset ℕ} (hl : Elementary p (gap x) l) (hr : Elementary p T r) :
    (l.count (j+1) : ℝ) + r.count (j+1) =
      2 * D.b (j+1) x - D.b j x - D.b (j+2) x := by
  rw [hl.count, hr.count, b_formula, b_formula, b_formula]
  push_cast
  ring

end Screen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
