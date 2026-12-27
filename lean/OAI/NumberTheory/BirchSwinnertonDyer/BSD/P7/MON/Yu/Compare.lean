module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Pieces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Pivot
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Matching components using two density tests
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open Classical

/-! Unique factorization of a product of linear forms, via a generic slice. -/

section
open Polynomial
variable {I : Type*} [Fintype I]

private lemma slice_match (f g : I → ℝ)
    (h : ∀ t, ∏ i, (t - f i) = ∏ i, (t - g i)) :
    ∃ σ : Equiv.Perm I, ∀ i, g (σ i) = f i := by
  let p (f : I → ℝ) := ∏ i, (X - C (f i))
  have eq : p f = p g := Polynomial.funext fun t => by simp [p, eval_prod, h]
  have card (f : I → ℝ) (x) : Fintype.card {i // f i = x} = (p f).roots.count x := by
    have r : (p f).roots = Finset.univ.val.map f := by
      simpa only [Multiset.map_map] using! roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
    rw [Fintype.card_subtype, r, Multiset.count_map]
    simp [Finset.card, eq_comm]
  exact ⟨_, Equiv.ofFiberEquiv_map fun x => Fintype.equivOfCardEq (by rw [card, card, eq])⟩

variable {D : Type*}

private lemma generic (f : I → D → ℝ) :
    ∃ l : Module.Dual ℝ (D → ℝ), ∀ i, f i ≠ 0 → l (f i) ≠ 0 := by
  obtain ⟨l, _, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists ⊤
    (fun i : {i // f i ≠ 0} => Module.Dual.eval ℝ _ (f i.val))
    (fun i => by
      have : ∃ x, f i.val x ≠ 0 := by
        by_contra! hx
        exact i.property (funext hx)
      obtain ⟨x, hx⟩ := this
      exact ⟨LinearMap.proj x, trivial, hx⟩)
  exact ⟨l, fun i n => h ⟨i, n⟩⟩

private lemma factor_match (f g : I → D → ℝ) (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    {c : ℝ} (hc : c ≠ 0)
    (h : ∀ l : Module.Dual ℝ (D → ℝ), ∏ i, l (f i) = c * ∏ i, l (g i)) :
    ∃ σ : Equiv.Perm I, ∀ i, ∃ b : ℝ, f i = b • g (σ i) := by
  obtain ⟨u, hu⟩ := generic (Sum.elim f g)
  have a (i) : u (f i) ≠ 0 := hu (.inl i) (hf i)
  have b (i) : u (g i) ≠ 0 := hu (.inr i) (hg i)
  obtain ⟨v, hv⟩ := generic (fun p : I × I => u (f p.1) • g p.2 - u (g p.2) • f p.1)
  let s (z) := v z / u z
  have prod (t : ℝ) (f : I → D → ℝ) (a : ∀ i, u (f i) ≠ 0) :
      (∏ i, (t - s (f i))) = (∏ i, (t • u - v) (f i)) / ∏ i, u (f i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [s, sub_div, a]
  obtain ⟨σ, e⟩ := slice_match (fun i => s (f i)) (fun i => s (g i))
    (fun t => by rw [prod t f a, prod t g b, h, h, mul_div_mul_left _ _ hc])
  refine ⟨σ, fun i => ⟨(u (g (σ i)))⁻¹ * u (f i), ?_⟩⟩
  have key : u (f i) • g (σ i) = u (g (σ i)) • f i := by
    by_contra n
    apply hv (i, σ i) (sub_ne_zero.mpr n)
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    linarith only [(div_eq_div_iff (b _) (a i)).mp (e i)]
  rw [mul_smul, key, inv_smul_smul₀ (b _)]

end

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {α β x : V} {A : Set (Finset V)}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V} {g : V ≃ₗᵢ[ℝ] V}

variable [Fintype Γ] {c : ℝ}

lemma pool_ne (s : Roots S) : pool Γ (density S) ≠ 0 := by
  obtain ⟨x, hx⟩ := s.positive
  have : 0 < pool Γ (density S) x := Finset.sum_pos' (fun _ _ => density_nonneg _ _)
    ⟨1, Finset.mem_univ _, by simpa⟩
  intro e
  simp [e] at this

variable [FiniteDimensional ℝ V]

/-- Match reduced components simultaneously. -/
lemma match_reduced (e : Ambient Γ R) (s : Full R S) (t : Full R T)
    (h : pool Γ (density S) = c • pool Γ (density T)) :
    ∃ g ∈ Γ, ∀ i : Piece R, Reduced i.val →
      Conj i.val (S ∩ i.val) (act g T ∩ i.val) := by
  have test (i : Piece R) : ∃ l : Module.Dual ℝ (V → ℝ),
      0 < l (density (S ∩ i.val)) ∧
      ∀ U, Full i.val U → 0 ≤ l (density U) ∧
        (l (density U) ≠ 0 → Reduced i.val → Conj i.val (S ∩ i.val) U) := by
    have a := s.piece_full e.roots i
    by_cases r : Reduced i.val
    · obtain ⟨l, hl⟩ := separator (i.roots e.roots) i.property.irred (S ∩ i.val) ∅
      refine ⟨l, by simp [hl _ a (.inl r), conj_refl], fun U u => ?_⟩
      rw [hl U u (.inl r)]
      split_ifs with a₁ <;> simp [a₁]
    · obtain ⟨x, hx⟩ := a.roots.positive
      exact ⟨LinearMap.proj x, hx, fun _ _ => ⟨density_nonneg _ _, fun _ z => (r z).elim⟩⟩
  choose l lp hl using test
  obtain ⟨L, p⟩ := tensor l
  have pos : 0 < L (pool Γ (density S)) := by
    rw [pool_density, map_sum]
    refine Finset.sum_pos' ?_ ⟨1, Finset.mem_univ _, ?_⟩
    · intro g _
      have a := e.full s g.property
      rw [p _ a.sub]
      exact Finset.prod_nonneg fun i _ => (hl i _ (a.piece_full e.roots i)).1
    · simpa [p _ s.sub] using Finset.prod_pos (s := Finset.univ) (fun i _ => lp i)
  rw [h, map_smul, smul_eq_mul, pool_density, map_sum] at pos
  obtain ⟨g, _, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul pos.ne')
  have a := e.full t g.property
  rw [p _ a.sub] at n
  exact ⟨g.val, g.property, fun i => (hl i _ (a.piece_full e.roots i)).2
    (Finset.prod_ne_zero_iff.mp n i (Finset.mem_univ _))⟩

/-- Symmetrize in all components and use unique factorization. -/
lemma match_factors (e : Ambient Γ R) (s : Full R S) (t : Full R T) (hc : c ≠ 0)
    (h : pool Γ (density S) = c • pool Γ (density T)) :
    ∃ σ : Equiv.Perm (Piece R), ∀ i, ∃ b : ℝ,
      pool Γ (density (S ∩ i.val)) = b • pool Γ (density (T ∩ (σ i).val)) := by
  refine factor_match _ _ (fun i => pool_ne (s.piece_full e.roots i).roots)
    (fun i => pool_ne (t.piece_full e.roots i).roots) hc (fun l => ?_)
  obtain ⟨L, p⟩ := tensor (fun _ : Piece R => l.comp (pool Γ))
  let f (U : Finset V) := ∏ i : Piece R, l (pool Γ (density (U ∩ i.val)))
  have fact (U) (u : Full R U) : L (pool Γ (density U)) = Fintype.card Γ * f U := by
    rw [pool_density, map_sum]
    refine (Finset.sum_congr rfl (g := fun _ => f U) ?_).trans (by simp)
    intro g _
    rw [p _ (e.full u g.property).sub]
    obtain ⟨σ, q⟩ := e.perm g.property
    symm
    refine Fintype.prod_equiv σ _ _ (fun i => ?_)
    rw [← q, ← act_inter, LinearMap.comp_apply, pool_act g.property]
  change f S = c * f T
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card Γ : ℝ) ≠ 0)
  rw [← fact S s, h, map_smul, fact T t, smul_eq_mul, mul_left_comm]

variable {i j : Piece R}

lemma component_match (e : Ambient Γ R) (s : Full i.val S) (t : Full j.val T)
    (h : pool Γ (density S) = c • pool Γ (density T)) :
    ∃ g ∈ Γ, act g j.val = i.val := by
  have ns := s.nonempty (i.roots e.roots) i.property.irred
  obtain ⟨x, hx⟩ := s.roots.positive
  have pos : 0 < pool Γ (density S) (i.proj x) := by
    rw [pool_density, Finset.sum_apply]
    refine Finset.sum_pos' (fun _ _ => density_nonneg _ _) ⟨1, Finset.mem_univ _, ?_⟩
    simpa [Piece.density_proj s.sub ns]
  rw [h, Pi.smul_apply, smul_eq_mul, pool_density, Finset.sum_apply] at pos
  obtain ⟨g, _, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul pos.ne')
  obtain ⟨σ, p⟩ := e.perm g.property
  have u : Full (σ j).val (act g.val T) := p j ▸ t.act_full _
  rw [Piece.density_proj u.sub (u.nonempty ((σ j).roots e.roots) (σ j).property.irred)] at n
  split_ifs at n with eq
  · exact ⟨_, g.property, by rw [p, eq]⟩
  · contradiction

lemma bc_match (e : Ambient Γ R) (s : Full i.val S) (t : Full i.val T)
    (h : pool Γ (density S) = c • pool Γ (density T)) (bc : ¬ Reduced i.val) :
    Conj i.val S T := by
  obtain ⟨w, b⟩ := bc_wheel (i.roots e.roots) i.property.irred bc
  obtain ⟨l, sep⟩ := separator (i.roots e.roots) i.property.irred S T
  let p : (V → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.pi (fun x => LinearMap.proj (i.proj x))
  let L := l.comp p
  have test (U) (u : Full i.val U) (either : U = S ∨ U = T) (g : Γ) :
      L (density (act g.val U)) =
        if act g.val i.val = i.val ∧ Conj i.val S U then 1 else 0 := by
    obtain ⟨σ, a⟩ := e.perm g.property
    let Z := act g.val U
    have z : Full (σ i).val Z := a i ▸ u.act_full _
    have n := z.nonempty ((σ i).roots e.roots) (σ i).property.irred
    change l (fun x => density Z (i.proj x)) = _
    simp only [Piece.density_proj z.sub n, a i, Subtype.val_inj]
    by_cases eq : σ i = i
    · have z' : Full i.val Z := eq ▸ z
      have st : act g.val i.val = i.val := by rw [a, eq]
      have c := w.both_conj b u z' rfl st
      have o : Conj i.val S Z ∨ Conj i.val T Z := by
        rcases either with rfl | rfl; exact .inl c; exact .inr c
      have iff : Conj i.val S Z ↔ Conj i.val S U := ⟨(·.trans c.symm), (·.trans c)⟩
      simpa [eq, iff] using sep Z z' (.inr o)
    · simp [eq]
      exact map_zero l
  have pos : 0 < L (pool Γ (density S)) := by
    rw [pool_density, map_sum]
    simp only [test S s (.inl rfl)]
    refine Finset.sum_pos' (fun _ _ => by split <;> norm_num) ⟨1, Finset.mem_univ _, ?_⟩
    simp [conj_refl]
  rw [h, map_smul, pool_density, map_sum] at pos
  by_contra n
  simp [test T t (.inr rfl), n] at pos

/-- Data for patching; Weyl on fixed pieces. -/
structure Patch (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) (R : Finset V) where
  σ : Equiv.Perm (Piece R)
  g : Piece R → (V ≃ₗᵢ[ℝ] V)
  mem : ∀ i, g i ∈ Γ
  move : ∀ i, act (g i) i.val = (σ i).val
  fix : ∀ i, Reduced i.val → σ i = i
  fixed : ∀ i, σ i = i → g i ∈ W i.val

lemma make_patch (e : Ambient Γ R) (s : Full R S) (t : Full R T) (hc : c ≠ 0)
    (h : pool Γ (density S) = c • pool Γ (density T))
    (m : ∀ i : Piece R, Reduced i.val → Conj i.val (S ∩ i.val) (T ∩ i.val)) :
    ∃ p : Patch Γ R, ∀ i, act (p.g i) (S ∩ i.val) = T ∩ (p.σ i).val := by
  obtain ⟨σ, hs⟩ := match_factors e s t hc h
  choose b law using hs
  have a := s.piece_full e.roots
  have d := t.piece_full e.roots
  choose g hg eq using (fun i => component_match e (a i) (d (σ i)) (law i))
  have red (i) (r : Reduced (σ i).val) : Reduced i.val := by rw [← eq]; exact r.act_red _
  let f (i : Piece R) := if Reduced i.val then i else σ i
  have inj : Function.Injective f := by
    intro i j h
    dsimp only [f] at h
    split_ifs at h with r r' r'
    · exact h
    · exact (r' (red j (h ▸ r))).elim
    · exact (r (red i (h.symm ▸ r'))).elim
    · exact σ.injective h
  have fix i (r : Reduced i.val) : f i = i := _root_.ite_eq_left r
  have pick i : ∃ w ∈ Γ, act w i.val = (f i).val ∧
      (f i = i → w ∈ W i.val) ∧ act w (S ∩ i.val) = T ∩ (f i).val := by
    have ir := i.roots e.roots
    by_cases k : f i = i
    · have : Conj i.val (S ∩ i.val) (T ∩ i.val) := by
        by_cases r : Reduced i.val
        · exact m i r
        have ki : σ i = i := by simpa [f, r] using k
        exact bc_match e (a i) (d i) (by simpa [ki] using law i) r
      obtain ⟨w, hw, q⟩ := this
      rw [k]
      exact ⟨w, i.weyl e hw, ir.stable hw, fun _ => hw, q⟩
    have bc : ¬ Reduced i.val := mt (fix i) k
    have z := (d (σ i)).act_full (g i)
    rw [eq] at z
    obtain ⟨w, hw, q⟩ := bc_match e (a i) z (by rw [pool_act (hg i)]; exact law i) bc
    refine ⟨_, Γ.mul_mem (Γ.inv_mem (hg i)) (i.weyl e hw), ?_, (k · |>.elim), ?_⟩
    · rw [mul_act, ir.stable hw, ← eq, inv_act_act, show f i = _ from _root_.ite_eq_right bc]
    · rw [mul_act, q, inv_act_act, show f i = _ from _root_.ite_eq_right bc]
  choose w hw move fixed q using pick
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), w, hw, move, fix, fixed⟩, q⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
