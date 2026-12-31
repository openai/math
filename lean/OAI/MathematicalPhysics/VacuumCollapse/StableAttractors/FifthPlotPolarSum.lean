module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum

/-!
# Multilinearity and diagonal of polarization; mixed coefficients for fields
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped FastAdditive

section
namespace Scale

variable {K : Scale} {ι : Type*} {s : Finset ι}
variable {V : ℋ (Type*)}
variable {D : (ℋ V) → Prop} {v : ℋ (ι → V)} {x : ℋ V}
variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]

/-! ## Hyperfinite additivity -/

variable {J : Type*}

section Sums

variable [∀ [Cur], AddCommMonoid V]

private lemma exists_telescope {A B : Type*} [AddCommMonoid A] [AddCommGroup B]
    (f : A → B) (v : J → A) (s : Finset J) :
    ∃ p : J → Finset J, (∀ i ∈ s, p i ⊆ s ∧ i ∉ p i) ∧
      f (∑ i ∈ s, v i) - f 0 = ∑ i ∈ s,
        (f (v i + ∑ j ∈ p i, v j) - f (∑ j ∈ p i, v j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, e⟩ := ih
    refine ⟨Function.update p i s, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hi]
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact ⟨(hp j hj).1.trans (Finset.subset_insert _ _), (hp j hj).2⟩
    · rw [Finset.sum_insert hi, Finset.sum_insert hi, Function.update_self, ← sub_add_sub_cancel
          _ (f (∑ j ∈ s, v j)), e]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

/-- Distribute over an internal sum of moderate cardinality by
checking additivity one summand at a time (modulo negligibility),
with `w` prescribing the contribution from each summand. -/
lemma map_hsum_of_add_on {f : ℋ (V → E)} {u : ℋ (J → V)}
    {w : ℋ (J → E)} {s : ℋ (Finset J)}
    (hs : K.Modt (s.card : ℋ ℝ)) (h0 : K.Negl (f 0))
    (h : ∀ r : ℋ (Finset J), Ev (r ⊆ s) → ∀ i : ℋ J, Ev (i ∈ s) → Ev (i ∉ r) →
      K.Negl (f (u i + ∑ j ∈ r, u j) - (w i + f (∑ j ∈ r, u j)))) :
    K.Negl (f (∑ i ∈ s, u i) - ∑ i ∈ s, w i) := by
  let p : ℋ (J → Finset J) := (exists_telescope f u s).choose
  have h1 : K.Negl (∑ i ∈ s,
      (f (u i + ∑ j ∈ p i, u j) - f (∑ j ∈ p i, u j) - w i)) := by
    refine Negl.hsum hs fun i hi => ?_
    have hp : Ev (p i ⊆ s ∧ i ∉ p i) :=
      hi.mono fun hi => (exists_telescope f u s).choose_spec.1 i hi
    apply (h _ (hp.mono fun h => h.1) i hi (hp.mono fun h => h.2)).congr
    evt []
    abel
  apply (h0.add h1).congr
  evt []
  rw [Finset.sum_sub_distrib]
  dsimp only [p]
  rw [← (exists_telescope f u s).choose_spec.2]
  abel

/-- A map additive modulo negligible on a domain distributes over hyperfinite sums there,
assuming all subsums also lie there. -/
lemma map_hsum_of_add {f : ℋ (V → E)} {u : ℋ (J → V)} {s : ℋ (Finset J)}
    (h : ∀ x y : ℋ V, D x → D y → K.Negl (f (x + y) - (f x + f y)))
    (hs : K.Modt (s.card : ℋ ℝ))
    (hu : ∀ r : ℋ (Finset J), Ev (r ⊆ s) → D (∑ i ∈ r, u i)) :
    K.Negl (f (∑ i ∈ s, u i) - ∑ i ∈ s, f (u i)) := by
  have hz : D 0 := by simpa using hu ∅ (Ev.all (by simp))
  have h0 : K.Negl (f 0) := by simpa using (h _ _ hz hz).neg
  refine map_hsum_of_add_on hs h0 fun r hr i hi _ => h _ _ ?_ (hu r hr)
  simpa using hu {i} (by simpa)

section

variable [Fintype ι] [DecidableEq ι] {β : ι → Type*}

private lemma split_sum_pi {A : Type*} [AddCommMonoid A] (f : (∀ i, β i) → A)
    (t : ∀ i, Finset (β i)) (i : ι) :
    ∑ j ∈ t i, ∑ a ∈ Fintype.piFinset (Function.update t i {j}), f a =
      ∑ a ∈ Fintype.piFinset t, f a := by
  classical
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := fun a => a i)
    (fun _ ha => Fintype.mem_piFinset.mp ha i) f)
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Fintype.piFinset_update_singleton_eq_filter_piFinset_eq _ _ hj]

/-- Expansion for a separately additive map modulo negligible. -/
lemma map_hsum_of_multiadd {f : ℋ ((ι → V) → E)}
    (h : ∀ (i : ι) (v : ℋ (ι → V)) (x y : ℋ V), (∀ k, D (v k)) → D x → D y →
      K.Negl (f (Function.update v i (x + y)) -
        (f (Function.update v i x) + f (Function.update v i y))))
    {t : ℋ (∀ i, Finset (β i))} (ht : ∀ i, K.Modt ((t i).card : ℋ ℝ))
    {u : ℋ (∀ i, β i → V)}
    (hu : ∀ i (r : ℋ (Finset (β i))), Ev (r ⊆ t i) → D (∑ j ∈ r, u i j)) :
    K.Negl (f (fun i => ∑ j ∈ t i, u i j) -
      ∑ a ∈ Fintype.piFinset t, f (fun i => u i (a i))) := by
  -- Induct on a set s containing all slots not yet split to singletons.
  suffices ∀ s : Finset ι, (∀ [Cur], ∀ i ∉ s, (t i).card = 1) →
      K.Negl (f (fun i => ∑ j ∈ t i, u i j) -
        ∑ a ∈ Fintype.piFinset t, f (fun i => u i (a i))) from this Finset.univ (by simp)
  intro s hs
  induction s using Finset.induction_on generalizing t with
  | empty =>
    apply Negl.zero.congr
    evt []
    choose a ha using fun i => Finset.card_eq_one.mp (hs i (by simp))
    rw [funext ha, Fintype.piFinset_singleton]
    simp
  | @insert i s hi ih =>
    let v : ℋ (ι → V) := fun k => ∑ j ∈ t k, u k j
    let T : ℋ (β i → ∀ k, Finset (β k)) := fun j => Function.update t i {j}
    -- Split the ith slot to a singleton by additivity; T j indexes one such choice.
    have h1 : K.Negl (∑ j ∈ t i,
        (f (Function.update v i (u i j)) -
          ∑ a ∈ Fintype.piFinset (T j), f (fun k => u k (a k)))) := by
      refine Negl.hsum (ht i) fun j hj => ?_
      apply (ih (t := T j) ?_ ?_ ?_).congr
      · evt []
        congr 2
        ext k
        by_cases hk : k = i
        · subst k; simp [T]
        simp [T, hk, v]
      · intro k
        by_cases hk : k = i
        · subst k; simpa [T] using (K.const_bd (1 : ℝ)).modt
        simpa [T, hk] using ht k
      · intro k r hr
        apply hu
        evt [hj, hr]
        apply hr.trans
        by_cases hk : k = i
        · subst k; simp [T, hj]
        simp [T, hk]
      · intro _ k hk
        by_cases he : k = i
        · subst k; simp [T]
        simpa [T, he] using hs k (by simp [he, hk])
    have h2 := map_hsum_of_add (f := fun x => f (Function.update v i x))
      (fun x y => h i v x y (fun k => hu k _ (Ev.all (by simp)))) (ht i) (hu i)
    apply (h2.add h1).congr
    evt []
    rw [Finset.sum_sub_distrib, sub_add_sub_cancel]
    dsimp only [T, v]
    rw [split_sum_pi, Function.update_eq_self]

end
end Sums

/-! ## Multilinearity -/

variable [∀ [Cur], AddCommGroup V] [∀ [Cur], Module ℝ V] [∀ [Cur], NormedSpace ℝ E]
variable {f : ℋ (V → E)}

section Update

variable [DecidableEq ι] {i : ι}

lemma polarAt_update {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] (K : Scale) [Cur] (f : A → B) (v : ι → A) (hi : i ∈ s) (w : A) :
    K.polarAt f (Function.update v i w) s = K.polarD w (K.polarAt f v (s.erase i)) := by
  rw [polarAt_erase _ _ _ hi, Function.update_self]
  congr 1
  exact K.polarAt_congr f fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _

lemma ArcMap.polarAt_update_add (hf : K.ArcMap D f) (hd : K.IsDisk D)
    (hi : i ∈ s) (hv : ∀ j ∈ s.erase i, D (v j))
    {u w : ℋ V} (hu : D u) (hw : D w) (hx : D x) :
    K.Negl (K.polarAt f (Function.update v i (u + w)) s x -
      (K.polarAt f (Function.update v i u) s x + K.polarAt f (Function.update v i w) s x)) := by
  simpa only [polarAt_update, hi] using (hf.polarAt hd hv).polarD_add hd hu hw hx

lemma ArcMap.polarAt_update_smul (hf : K.ArcMap D f) (hd : K.IsDisk D)
    (hi : i ∈ s) (hv : ∀ j ∈ s.erase i, D (v j))
    {t : ℋ ℝ} (ht : K.Bd 0 t) {u : ℋ V} (hu : D u) (hx : D x) :
    K.Negl (K.polarAt f (Function.update v i (t • u)) s x -
      t • K.polarAt f (Function.update v i u) s x) := by
  simpa only [polarAt_update, hi] using (hf.polarAt hd hv).polarD_smul ht hu hx

/-- Expansion of polarization on hyperfinite sums, assuming all subsums in the disk. -/
lemma ArcMap.polar_hsum [Fintype ι] {β : ι → Type*}
    (hf : K.ArcMap D f) (hd : K.IsDisk D)
    {t : ℋ (∀ i, Finset (β i))} (ht : ∀ i, K.Modt ((t i).card : ℋ ℝ))
    {u : ℋ (∀ i, β i → V)}
    (hu : ∀ i (r : ℋ (Finset (β i))), Ev (r ⊆ t i) → D (∑ j ∈ r, u i j)) :
    K.Negl (K.polar f (fun i => ∑ j ∈ t i, u i j) -
      ∑ a ∈ Fintype.piFinset t, K.polar f (fun i => u i (a i))) :=
  map_hsum_of_multiadd (f := K.polar f) (fun i _ _ _ hv hx hy =>
    hf.polarAt_update_add hd (Finset.mem_univ i) (fun j _ => hv j) hx hy hd.zero) ht hu

end Update

lemma ArcMap.polarAt_scale (hf : K.ArcMap D f) (hd : K.IsDisk D)
    (hv : ∀ i ∈ s, D (v i)) {t : ℋ (ι → ℝ)} (ht : ∀ i ∈ s, K.Bd 0 (t i))
    (hx : D x) :
    K.Negl (K.polarAt f (fun i => t i • v i) s x - (∏ i ∈ s, t i) • K.polarAt f v s x) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [Negl.zero]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at ht hv
    have h1 := polarAt_congr_negl hd
      (g := fun y => t i • K.polarD (v i) f y)
      (fun _ hy => hf.polarD_smul ht.1 hv.1 hy)
      (v := fun j => t j • v j) (s := s) (fun j hj => hd.smul (ht.2 j hj) (hv.2 j hj)) hx
    have h2 := ih (hf.polarD hd hv.1) hv.2 ht.2
    intro b
    apply ((h1 b).add ((ht.1.smul (h2 b)).mono (zero_add b).le)).congr
    evt []
    rw [polarAt_smul, smul_sub, sub_add_sub_cancel, Finset.prod_insert hi, mul_smul]
    rw [polarAt_insert' _ _ _ hi, polarAt_insert' _ _ _ hi]

/-! ## Diagonal polarization

This is one-dimensional. For a plot `g`, taking `D = polarD 1` differentiates
its coefficients in powers. We prove it via the Euler operator `t • Dg`.
-/

section One

variable {g : ℋ (ℝ → E)}

lemma Plot.arcMap (hg : K.Plot .arc g) : K.ArcMap (K.Bd 0) g := by
  intro x v hx hv
  refine hg.comp ((Plot.const hx.modt).add ((K.plot_id _).mul (Plot.const hv.modt))) ?_
  exact fun _ ht => hx.add (by simpa using ht.bd.mul hv)

lemma Plot.plot_polarD (hg : K.Plot .arc g) : K.Plot .arc (K.polarD 1 g) := by
  have h1 := K.const_bd (1 : ℝ)
  simpa using (hg.arcMap.polarD isDisk_bd h1) _ _ Bd.zero h1

private lemma through (j : ℤ) (g h : ℋ (ℝ → E))
    (e : ∀ t : ℋ ℝ, K.Bd 0 t → K.Negl (g t - h t)) :
    K.Negl (K.pcoeff .arc g j - K.pcoeff .arc h j) := by
  intro b
  simpa [pcoeff_sub] using pcoeff_bd (m := .arc) (f := fun t => g t - h t)
    (fun t ht => e t ht.bd b) j

private lemma shift (hg : K.Plot .arc g) (n : ℕ) :
    K.Negl (K.pcoeff .arc (fun t => t • g t) ((n : ℤ)+1) - K.pcoeff .arc g n) := by
  simpa [PlotKind.mono] using hg.pcoeff_mono_smul (PlotKind.adm_natCast _ 1) ((n : ℤ)+1)

private lemma binom (n : ℕ) (c : ℋ E) :
    Ev (K.pcoeff .arc (fun u => (u+1)^((n : ℤ)+1) • c) 1 = ((n : ℝ)+1) • c) := by
  evt [K.pcoeff_polynomial (Finset.range (n+1+1)) Nat.cast
    (fun i _ => PlotKind.adm_natCast .arc i)
    (fun i => ((n+1).choose i : ℝ) • c)] with h
  simp only [← Int.natCast_add_one, zpow_natCast, add_pow, one_pow, mul_one,
    Finset.sum_smul, mul_smul]
  simpa [PlotKind.mono] using h 1

/-- Differentiation on plot coefficients. -/
lemma Plot.pcoeff_polarD (hg : K.Plot .arc g) (n : ℕ) :
    K.Negl (K.pcoeff .arc (K.polarD 1 g) n -
      ((n : ℝ)+1) • K.pcoeff .arc g ((n : ℤ)+1)) := by
  let m : ℤ := (n : ℤ) + 1
  let c : ℋ E := K.pcoeff .arc g m
  -- Two ways to take [u¹ t^m] g ((u+1)*t).
  have a := through m (fun t => K.pcoeff .arc (fun u => g ((u+1)*t)) 1)
    (fun t => t • K.polarD 1 g t)
    (fun t ht => by
      simpa only [polarD, smul_eq_mul, mul_one, add_mul, one_mul, add_comm] using
        hg.arcMap.polarD_smul ht (K.const_bd 1) ht)
  have b := through 1 (fun u => K.pcoeff .arc (fun t => g ((u+1)*t)) m)
    (fun u => (u+1)^m • c)
    (fun _ hu => hg.pcoeff_comp_mul (hu.add (K.const_bd 1)) m)
  apply (b.sub (a.add (shift hg.plot_polarD n))).congr
  evt [K.binom n c] with hc
  rw [pcoeff_comm, hc, sub_add_sub_cancel, sub_sub_sub_cancel_left]

private lemma scale_negl (a : ℝ) {x : ℋ E} (hx : K.Negl x) : K.Negl (a • x) :=
  fun b => by simpa using (K.const_bd a).smul (hx b)

end One

lemma polarAt_diag {u : ℋ V} (h : K.Plot .arc (fun t => f (x + t • u))) (s : Finset ι) :
    K.Negl (K.polarAt f (fun _ => u) s x -
      (s.card.factorial : ℝ) • K.pcoeff .arc (fun t => f (x + t • u)) s.card) := by
  suffices e : ∀ g : ℋ (ℝ → E), K.Plot .arc g →
      K.Negl (K.polarAt g (fun _ => 1) s 0 -
        (s.card.factorial : ℝ) • K.pcoeff .arc g s.card) by
    apply (e _ h).congr
    evt []
    rw [polarAt_comp K f (fun _ => u), zero_smul, add_zero]
    intros
    simp [add_smul, add_assoc]
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    simpa using hg.pcoeff_zero.neg
  | @insert i s hi ih =>
    intro g hg
    apply ((ih _ hg.plot_polarD).add
      (scale_negl s.card.factorial (hg.pcoeff_polarD s.card))).congr
    evt []
    rw [polarAt_insert' _ _ _ hi, Finset.card_insert_of_notMem hi,
      Nat.factorial_succ, smul_sub, sub_add_sub_cancel, smul_smul, mul_comm]
    push_cast
    rfl

lemma polar_diag [Fintype ι] {u : ℋ V} (h : K.Plot .arc (fun t => f (t • u))) :
    K.Negl (K.polar f (fun _ : ι => u) -
      ((Fintype.card ι).factorial : ℝ) • K.pcoeff .arc (fun t => f (t • u)) (Fintype.card ι)) := by
  simpa [polar] using polarAt_diag (x := 0) (f := f) (u := u) (K := K)
    (by simpa) (Finset.univ (α := ι))

/-- Taylor coefficient along a hyperfinite sum, in polarized form. -/
lemma ArcMap.pcoeff_hsum (hf : K.ArcMap D f) (hd : K.IsDisk D)
    {s : ℋ (Finset J)} (hs : K.Modt (s.card : ℋ ℝ)) {u : ℋ (J → V)}
    (hu : ∀ r : ℋ (Finset J), Ev (r ⊆ s) → D (∑ j ∈ r, u j)) (n : ℕ) :
    K.Negl (K.pcoeff .arc (fun t => f (t • (∑ j ∈ s, u j))) n -
      (n.factorial : ℝ)⁻¹ • ∑ a ∈ Fintype.piFinset (fun _ : Fin n => s),
        K.polar f (fun i => u (a i))) := by
  have h : K.Plot .arc (fun t => f (t • (∑ j ∈ s, u j))) := by
    simpa using hf _ _ hd.zero (hu s (Ev.all (by simp)))
  apply (scale_negl (n.factorial : ℝ)⁻¹
    ((hf.polar_hsum hd (u := fun _ : Fin n => u) (fun _ => hs) (fun _ => hu)).sub
      (polar_diag (ι := Fin n) h))).congr
  evt []
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [sub_sub_sub_cancel_left, Fintype.card_fin, smul_sub, inv_smul_smul₀ hn]

end Scale
end

/-! ## Fields

Closure rules for taking mixed coefficients. -/

variable {K : Scale} {E F I : Type} {ι : Type*} [Fintype ι]

namespace Scale

lemma mix_dom {G : ℋ (Type*)}
    [∀ [Cur], SeminormedAddCommGroup G] [∀ [Cur], NormedSpace ℝ G]
    {f : ℋ ((ι → ℝ) → G)} {a : ℋ ℝ}
    (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → K.g.Dom (f r) a)
    (s : Finset ι) : K.g.Dom (K.mix f s) a :=
  K.mix_of_pcoeff (f := f) (fun y => K.g.Dom y a)
    (fun g h => pcoeff_dom (m := .arc) (f := g) h 1) hf s

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ ((ι → ℝ) → E → F)} {x : ℋ E} {k : ℕ∞}

lemma ucAt_mix (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → UCAt k (f r) x)
    (s : Finset ι) : UCAt k (K.mix f s) x :=
  K.mix_of_pcoeff (f := f) (fun y => UCAt k y x)
    (fun g h => ucAt_pcoeff (m := .arc) (f := g) h 1) hf s

variable [Axes E I]

lemma pds_mix (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → UCAt k (f r) x)
    (s : Finset ι) (w : List I) (hw : w.length ≤ k) :
    Ev (pds w (K.mix f s) x = K.mix (fun r => pds w (f r) x) s) := by
  let P (y : ℋ ((E → F) × F)) := UCAt k y.1 x ∧ Ev (pds w y.1 x = y.2)
  have h : P (K.mix (fun r => (f r, pds w (f r) x)) s) := by
    refine mix_of_pcoeff P ?_ (fun r hr => ⟨hf r hr, Ev.all rfl⟩) s
    intro g hg
    simp only [P, pcoeff_fst, pcoeff_snd]
    have h1 : ∀ t : ℋ ℝ, K.PlotDom .arc t → UCAt k (g t).1 x := fun t ht => (hg t ht.bd).1
    refine ⟨ucAt_pcoeff (f := fun t => (g t).1) h1 1, ?_⟩
    have h2 := pcoeff_congr (m := .arc) (K := K)
      (f := fun t => pds w (g t).1 x) (g := fun t => (g t).2)
      (fun t ht => (hg t ht.bd).2)
    evt [pds_pcoeff (f := fun t => (g t).1) h1 1 w hw, h2] with hp h2
    rw [hp, h2]
  simpa only [mix_fst, mix_snd] using h.2

lemma pd_mix (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → UCAt 1 (f r) x)
    (s : Finset ι) (i : I) : Ev (pd i (K.mix f s) x = K.mix (fun r => pd i (f r) x) s) :=
  pds_mix hf s [i] (by simp)

lemma sym_mix {c : ℋ (I → ℝ)} {a : ℋ ℝ} {p : Mask I}
    (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → K.g.Sym k (f r) x c a p)
    (s : Finset ι) : K.g.Sym k (K.mix f s) x c a p :=
  K.mix_of_pcoeff (f := f) (fun y => K.g.Sym k y x c a p)
    (fun g h => sym_pcoeff (m := .arc) (f := g) h 1) hf s

end Scale

namespace View

lemma Bd.mix [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {d : View K E} {a : ℝ} {f : ℋ ((ι → ℝ) → E → F)}
    (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → d.Bd a (f r))
    (s : Finset ι) : d.Bd a (K.mix f s) :=
  K.mix_of_pcoeff (f := f) (d.Bd a)
    (fun g h => Bd.pcoeff (m := .arc) (f := g) h 1) hf s

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : View K E} {f : ℋ ((ι → ℝ) → E → F)} {x b : ℝ} {n : ℕ}

lemma Low.mix (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → d.Low n b (f r))
    (s : Finset ι) : d.Low n b (K.mix f s) :=
  K.mix_of_pcoeff (f := f) (d.Low n b)
    (fun g h => Low.pcoeff (m := .arc) (f := g) h 1) hf s

lemma Band.mix (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → d.Band n x b (f r))
    (s : Finset ι) : d.Band n x b (K.mix f s) :=
  K.mix_of_pcoeff (f := f) (d.Band n x b)
    (fun g h => Band.pcoeff (m := .arc) (f := g) h 1) hf s

lemma Null.mix (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → d.Null (f r))
    (s : Finset ι) : d.Null (K.mix f s) :=
  K.mix_of_pcoeff (f := f) d.Null
    (fun g h => Null.pcoeff (m := .arc) (f := g) h 1) hf s

end View

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
