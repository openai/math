module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Sort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Semisimple.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Line

/-!
# Pure pairs; one-dimensional constituents give line companions

First we set up `Duo`, a pure pair; see `reduce` for reducing mixed systems to
sums of pairs pure up to twist (`Band`).

Then we apply the line theorem: any one-dimensional constituent
(on the left) gives a pure pair of lines after enlarging E.
See `track`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open BSD Filter Topology
open Abelian Function
open scoped RepNotation

section pairs

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- A pure pair: pure, semisimple, agreeing spectra cofinitely. -/
structure Duo (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ]
    (E : IntermediateField ℚ ℂ) (w : ℕ) (V W : Rho (Galois K)) : Prop where
  pure : IsPure (standard K) ℓ E w V
  pure' : IsPure (standard K) ℓ' E w W
  ss : V.Semisimple
  ss' : W.Semisimple
  agree : AgreeRoots (standard K) V W

/-- A pair that satisfies `Duo` over some finite E after some twist. -/
def Band (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ] (V W : Rho (Galois K)) : Prop :=
  ∃ E w, ∃ m : ℕ, Duo ℓ ℓ' E w (V.twist (cyclo K ℓ ^ m)) (W.twist (cyclo K ℓ' ^ m))

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {ℓ' : Nat.Primes} [Algebra ℚ_[ℓ'] ℂ]
variable {E : IntermediateField ℚ ℂ} {V W : Rho (Galois K)} {w : ℕ}
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

namespace Duo

lemma swap (h : Duo ℓ ℓ' E w V W) : Duo ℓ' ℓ E w W V :=
  ⟨h.pure', h.pure, h.ss', h.ss, h.agree.symm⟩

lemma mono (h : Duo ℓ ℓ' E w V W) {F : IntermediateField ℚ ℂ} (le : E ≤ F) [FiniteDimensional ℚ F] :
    Duo ℓ ℓ' F w V W :=
  ⟨h.pure.mono le, h.pure'.mono le, h.ss, h.ss', h.agree⟩

lemma triv : Duo ℓ ℓ' ⊥ 0 (.triv (Galois K)) (.triv _) :=
  ⟨.triv, .triv, Rho.semisimple_triv _, Rho.semisimple_triv _, .refl _⟩

lemma twist (h : Duo ℓ ℓ' E w V W) (m : ℕ) :
    Duo ℓ ℓ' E (w+2*m) (V.twist (cyclo K ℓ ^ m)) (W.twist (cyclo K ℓ' ^ m)) :=
  ⟨h.pure.twist m, h.pure'.twist m, h.ss.twist _, h.ss'.twist _, h.agree.twist ℓ ℓ' m⟩

lemma tprod (h : Duo ℓ ℓ' E w V W) {F : IntermediateField ℚ ℂ} {u : ℕ} {X Y : Rho (Galois K)}
    (k : Duo ℓ ℓ' F u X Y) :
    Duo ℓ ℓ' (E ⊔ F) (w+u) (V.tprod X) (W.tprod Y) :=
  ⟨h.pure.tprod_sup k.pure, h.pure'.tprod_sup k.pure',
   h.ss.tprod k.ss, h.ss'.tprod k.ss', h.agree.tprod k.agree⟩

lemma adj (h : Duo ℓ ℓ' E w V W) : Duo ℓ ℓ' E w (V.adj ℓ w) (W.adj ℓ' w) :=
  ⟨h.pure.adj, h.pure'.adj, h.ss.dual.twist _, h.ss'.dual.twist _, h.agree.adj ℓ ℓ' w⟩

lemma wedge (h : Duo ℓ ℓ' E w V W) (k : ℕ)
    (sv : (V.wedge k).Semisimple) (sw : (W.wedge k).Semisimple) :
    Duo ℓ ℓ' E (k*w) (V.wedge k) (W.wedge k) := by
  refine ⟨h.pure.wedge k, h.pure'.wedge k, sv, sw, ?_⟩
  filter_upwards [h.agree] with v hv
  rw [Rho.roots_wedge, Rho.roots_wedge, hv]

lemma restrict (h : Duo ℓ ℓ' E w V W) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    Duo ℓ ℓ' E w (V.restrict i) (W.restrict i) := by
  have hf : (GalAbs.restrict i).range.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff_finite_quotient]
    exact Subgroup.quotient_finite_of_isOpen _ (GalAbs.isOpen_range_restrict i)
  exact ⟨h.pure.restrict i, h.pure'.restrict i, h.ss.pull _ hf, h.ss'.pull _ hf,
    h.agree.restrict i h.pure.unram h.pure'.unram⟩

lemma band (h : Duo ℓ ℓ' E w V W) : Band ℓ ℓ' V W :=
  ⟨E, w+2*0, 0, h.twist 0⟩

private lemma pure_right (h : Duo ℓ ℓ' E w V W) {A B : Rho (Galois K)} (e : V.Iso (A.prod B))
    (ha : IsPure (standard K) ℓ E w A) : IsPure (standard K) ℓ E w B := by
  obtain ⟨f, hf⟩ := (prod_injections e).2
  refine ⟨h.pure.finite, ((h.ss.soft h.pure.weak).of_injective f hf).char,
    h.pure.unram.mono (fun _ hv => hv.trans (le_ker_inj f hf)), ?_⟩
  filter_upwards [h.pure.pureAt, ha.pureAt] with v hv hav
  rw [e.roots_eq, Rho.roots_prod] at hv
  exact hv.of_le le_add_self (Rational.right hv.moment hav.moment)

lemma right (h : Duo ℓ ℓ' E w V W) {A B X Y : Rho (Galois K)}
    (e : V.Iso (A.prod B)) (e' : W.Iso (X.prod Y))
    (k : Duo ℓ ℓ' E w A X) : Duo ℓ ℓ' E w B Y := by
  refine ⟨h.pure_right e k.pure, h.swap.pure_right e' k.pure',
    (h.ss.congr e).of_prod_right, (h.ss'.congr e').of_prod_right, ?_⟩
  filter_upwards [h.agree, k.agree] with v hv kv
  rw [e.roots_eq, e'.roots_eq, Rho.roots_prod, Rho.roots_prod, kv] at hv
  exact add_left_cancel hv

end Duo

namespace Band

lemma swap (h : Band ℓ ℓ' V W) : Band ℓ' ℓ W V :=
  let ⟨_, _, _, d⟩ := h
  ⟨_, _, _, d.swap⟩

lemma triv : Band ℓ ℓ' (.triv (Galois K)) (.triv _) :=
  Duo.triv.band

lemma dim (h : Band ℓ ℓ' V W) : V.dim = W.dim := by
  obtain ⟨_, _, _, d⟩ := h
  exact d.agree.dim_eq

lemma tprod (h : Band ℓ ℓ' V W) {X Y : Rho (Galois K)} (k : Band ℓ ℓ' X Y) :
    Band ℓ ℓ' (V.tprod X) (W.tprod Y) := by
  obtain ⟨E, w, m, d⟩ := h
  obtain ⟨F, u, n, f⟩ := k
  refine ⟨E ⊔ F, w+u, m+n, ?_⟩
  simpa only [Rho.tprod_twist, Rho.twist_tprod, Rho.twist_twist, ← pow_add] using d.tprod f

omit [Places K] [NumberField K] in
private lemma adj_twist (V : Rho (Galois K)) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (m w : ℕ) :
    ((V.twist (cyclo K ℓ ^ m)).adj ℓ w).twist (cyclo K ℓ ^ m) =
      V.dual.twist (cyclo K ℓ ^ w) := by
  rw [Rho.adj, Rho.dual_twist, Rho.twist_twist, mul_comm, ← Rho.twist_twist,
      Rho.twist_twist_cancel']

lemma dual (h : Band ℓ ℓ' V W) : Band ℓ ℓ' V.dual W.dual := by
  obtain ⟨E, w, m, d⟩ := h
  refine ⟨E, w+2*m, w, ?_⟩
  simpa only [adj_twist] using d.adj.twist m

lemma wedge (h : Band ℓ ℓ' V W) (k : ℕ)
    (sv : (V.wedge k).Semisimple) (sw : (W.wedge k).Semisimple) :
    Band ℓ ℓ' (V.wedge k) (W.wedge k) := by
  obtain ⟨E, w, m, d⟩ := h
  refine ⟨E, k*w, m*k, ?_⟩
  rw [pow_mul, pow_mul, ← Rho.wedge_twist, ← Rho.wedge_twist]
  exact d.wedge k (by rw [Rho.wedge_twist]; exact sv.twist _)
    (by rw [Rho.wedge_twist]; exact sw.twist _)

omit [Places K] [Places L] in
private lemma restrict_twist (V : Rho (Galois K)) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (m : ℕ)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (V.twist (cyclo K ℓ ^ m)).restrict i = (V.restrict i).twist (cyclo L ℓ ^ m) := by
  have e : (cyclo K ℓ ^ m).comp (GalAbs.restrict i).toMonoidHom = cyclo L ℓ ^ m :=
    MonoidHom.ext fun g => congrArg (· ^ m) (cyclo_restrict ℓ i g)
  exact (V.pull_twist _ _).trans (congrArg _ e)

lemma restrict (h : Band ℓ ℓ' V W) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    Band ℓ ℓ' (V.restrict i) (W.restrict i) := by
  obtain ⟨E, w, m, d⟩ := h
  exact ⟨E, w, m, by simpa only [restrict_twist] using d.restrict i⟩

end Band

/-- Reduction to the case of a pure pair (a Duo) after a common twist. -/
lemma reduce (h : Realization (standard K) ℓ E V)
    (k : Realization (standard K) ℓ' E W) (ha : AgreeRoots (standard K) V W)
    (P : Rho (Galois K) → Rho (Galois K) → Prop)
    (pure : ∀ {V W : Rho (Galois K)} {w m : ℕ}, Duo ℓ ℓ' E w
      (V.twist (cyclo K ℓ ^ m)) (W.twist (cyclo K ℓ' ^ m)) → P V W)
    (prod : ∀ {V W A B A' B' : Rho (Galois K)},
      V.Iso (A.prod B) → W.Iso (A'.prod B') → P A A' → P B B' → P V W) :
    P V W := by
  refine sort_induction h k ha P ?_ prod
  intro X Y hx hy a i tx ty
  obtain ⟨m, px, py⟩ := ((hx.large tx).and (hy.large ty)).exists
  exact pure ⟨px, py, hx.semisimple.twist _, hy.semisimple.twist _, a.twist ℓ ℓ' m⟩

end pairs

open BSD.P7.MON
open Polynomial

section

variable {E : IntermediateField ℚ ℂ}

open IntermediateField in
private lemma degree_tower {k M L : Type} [Field k] [Field M] [Field L]
    [Algebra k M] [Algebra k L] [Algebra M L] [IsScalarTower k M L]
    [FiniteDimensional k M] {x : L} (hi : IsIntegral M x) :
    (minpoly k x).natDegree ≤ Module.finrank k M * (minpoly M x).natDegree := by
  let := adjoin.finiteDimensional hi
  let : FiniteDimensional k ↥M⟮x⟯ := FiniteDimensional.trans k M _
  rw [← adjoin.finrank hi, Module.finrank_mul_finrank]
  let y : M⟮x⟯ := ⟨x, mem_adjoin_simple_self M x⟩
  have e : minpoly k x = minpoly k y :=
    minpoly.algHom_eq (M⟮x⟯.val.restrictScalars k) (RingHom.injective _) y
  rw [e]
  exact minpoly.natDegree_le y

lemma Rational.degree [FiniteDimensional ℚ E]
    {Λ : Multiset ℂ} (h : Rational E Λ) {x : ℂ} (hx : x ∈ Λ) (hi : IsIntegral ℤ x) :
    (minpoly ℚ x).natDegree ≤ Module.finrank ℚ E * Λ.card := by
  have hi' : IsIntegral E x := hi.tower_top
  refine le_trans (degree_tower hi') ?_
  apply Nat.mul_le_mul_left
  let p (s : Multiset ℂ) := (s.map fun x => X - C x).prod
  have hc (n : ℕ) : (p Λ).coeff n ∈ E := by
    refine (Common.mem_subfield ..).mpr fun σ hs => ?_
    have e : (p Λ).map σ.toRingHom = p (Λ.map σ) := by simp [p, Polynomial.map_multiset_prod]
    change σ.toRingHom _ = _
    rw [← coeff_map, e, moments_iff.mp h σ hs]
  obtain ⟨q, hq⟩ : ∃ q, Polynomial.map (algebraMap E ℂ) q = p Λ :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩)
  have r : (q.map (algebraMap E ℂ)).roots = Λ := by
    rw [hq]; exact roots_multiset_prod_X_sub_C Λ
  rw [← r] at hx ⊢
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  apply natDegree_le_of_dvd
  · exact minpoly.dvd E x (by rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hx)
  · rintro rfl; simp at hx

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    {V : Rho G} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

lemma weak_eval (h : Weak ℓ V.char) (x : ℂ) :
    Weak ℓ (fun g => (V.ρ g).charpoly.eval x) := by
  refine (Weak.sum (s := Finset.range (V.dim+1)) (fun j _ =>
    ((V.weak_char_wedge h j).mul_const (x ^ (V.dim-j))).const_mul ((-1)^j))).congr fun g => ?_
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _),
    ← Rho.roots, Multiset.prod_X_sub_X_eq_sum_esymm, Rho.card_roots]
  simp [eval_finsetSum, Rho.char_wedge]

lemma closed_root (h : Weak ℓ V.char) (x : ℂ) : IsClosed {g | x ∈ V.roots g} := by
  simp_rw [Rho.roots, mem_roots (LinearMap.charpoly_monic _).ne_zero]
  exact (weak_eval h x).isClosed_eq (Weak.const _)

lemma avoids_nontriv_near (h : Weak ℓ V.char) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x : ℂ, x ^ n = 1 → x ∈ V.roots g → x = 1 := by
  have hf : Set.Finite {x : ℂ | x ^ n = 1} := by
    simpa [IsRoot, sub_eq_zero] using
      _root_.Polynomial.finite_setOfPred_isRoot (monic_X_pow_sub_C (1 : ℂ) hn.ne').ne_zero
  refine hf.eventually_all.mpr fun x _ => ?_
  by_cases hx : x = 1
  · exact .of_forall fun _ _ => hx
  filter_upwards [(closed_root h x).isOpen_compl.mem_nhds
    (by simp [Rho.roots_one, Multiset.mem_replicate, hx])]
  exact fun _ ha hh => (ha hh).elim

end

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Agreement at all unramified places away from both primes
(unramified on either side suffices). -/
def Link (ℓ ℓ' : Nat.Primes) (V W : Rho (Galois K)) : Prop :=
  ∀ v : FPlace K, v.p ≠ ℓ → v.p ≠ ℓ' →
    (v.inertia ≤ V.ρ.ker ↔ v.inertia ≤ W.ρ.ker) ∧
    (v.inertia ≤ V.ρ.ker → V.roots v.arithFrob = W.roots v.arithFrob)

lemma Link.agree {ℓ ℓ' : Nat.Primes} {V W : Rho (Galois K)}
    (h : Link ℓ ℓ' V W) (h' : ∀ᶠ v : FPlace K in cofinite, v.inertia ≤ V.ρ.ker) :
    AgreeRoots (standard K) V W := by
  filter_upwards [away ℓ, away ℓ', h'] with v a b c
  exact (h v a b).2 c

variable {E : IntermediateField ℚ ℂ} {V W : Rho (Galois K)} {w : ℕ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {θ : Galois K →* ℂ}

section

variable (h : IsPure (standard K) ℓ E w V)
    (hm : ∀ g, θ g ∈ V.roots g)
include h hm

lemma height : Line.Height θ := by
  have := h.finite
  let c := max (Module.finrank ℚ E * V.dim) w
  refine ⟨c, h.pureAt.mono (fun v hv => ?_)⟩
  have hi := hv.integral _ (hm _)
  refine ⟨hi, (Rational.degree hv.moment (hm _) hi).trans ?_, fun σ => ?_⟩
  · rw [Rho.card_roots]; exact le_max_left _ _
  · have eq := hv.norm _ (hm _) σ.toRingEquiv.toRingHom
    apply eq.le.trans
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (FPlace.one_lt_q v).le)
    exact (half_le_self (by positivity)).trans (by exact_mod_cast (show w ≤ c from le_max_right _ _))

lemma collision : Line.Collision θ := by
  refine ⟨E, h.finite, fun n hn => ?_⟩
  have hw : Weak ℓ (V.tprod V.dual).char :=
    (h.weak.mul (h.weak.comp continuous_inv)).congr (by simp)
  refine ⟨_, avoids_nontriv_near hw hn, h.pureAt.mono (fun v hv hU σ hs => ?_)⟩
  let x := θ (FPlace.arithFrob v)
  have hx : x ≠ 0 := ((Group.isUnit _).map θ).ne_zero
  have hx' : σ x ∈ V.roots (FPlace.arithFrob v) := by
    have e := hv.map_eq σ.toRingEquiv.toRingHom
      (fun y hy => σ.commutes ⟨y, hy⟩)
    rw [← e]
    exact Multiset.mem_map_of_mem _ (hm _)
  refine (div_eq_one_iff_eq hx).mp (hU (σ x / x)
    (by rw [div_pow, hs, div_self]; exact pow_ne_zero _ hx) ?_)
  rw [Rho.roots_tprod, Rho.roots_dual, div_eq_mul_inv]
  exact Multiset.mem_bind.mpr ⟨_, hx', Multiset.mem_map_of_mem _
    (Multiset.mem_map_of_mem _ (hm _))⟩

end

lemma track (h : IsPure (standard K) ℓ E w V) (hs : V.Semisimple)
    (hl : (Rho.line θ).homDim V ≠ 0) (ℓ' : Nat.Primes) [Algebra ℚ_[ℓ'] ℂ] :
    ∃ (ψ : Galois K →* ℂ) (F : IntermediateField ℚ ℂ), E ≤ F ∧
      Duo ℓ ℓ' F w (.line θ) (.line ψ) ∧ Link ℓ ℓ' (.line θ) (.line ψ) := by
  obtain ⟨_, e⟩ := hs.split_irred (Rho.irred_line θ) hl
  obtain ⟨i, hi⟩ := (prod_injections e).1
  have hm (g) : θ g ∈ V.roots g := Multiset.mem_of_le (prod_roots_le e g) (by simp [Rho.roots_line])
  have hw := ((hs.soft h.weak).of_injective i hi).char
  have hwθ : Weak ℓ θ := hw.congr (Rho.char_line θ)
  have hu := h.unram.mono (fun _ hv => hv.trans (le_ker_inj i hi))
  have ht : Line.Thin θ := by rw [Rho.ker_line] at hu; exact hu
  obtain ⟨ψ, T, hψ, tψ, hT, a⟩ :=
    Line.companion ℓ hwθ ht (height h hm) (collision h hm) ℓ'
  have lk : Link ℓ ℓ' (.line θ) (.line ψ) := by
    intro v b b'
    obtain ⟨e1, e2⟩ := a v b b'
    rw [Rho.ker_line, Rho.ker_line, Rho.roots_line, Rho.roots_line]
    exact ⟨e1, fun hv => by rw [(e2 hv).1]⟩
  have ag := lk.agree hu
  have := h.finite
  have p : IsPure (standard K) ℓ (E ⊔ T) w (.line θ) := by
    refine ⟨inferInstance, hw, hu, ?_⟩
    filter_upwards [away ℓ, away ℓ', h.pureAt, ht] with v b b' hv ht'
    refine hv.of_le (prod_roots_le e _) fun n => ?_
    have hz := ((a v b b').2 ht').2
    rw [Rho.roots_line, Multiset.map_singleton, Multiset.sum_singleton]
    exact pow_mem ((show T ≤ E ⊔ T from le_sup_right) hz) n
  have p' : IsPure (standard K) ℓ' (E ⊔ T) w (.line ψ) := by
    refine ⟨p.finite, (soft_line _ _ hψ).char, by rw [Rho.ker_line]; exact tψ, ?_⟩
    filter_upwards [p.pureAt, ag] with v hv eq
    rwa [← eq]
  exact ⟨ψ, E ⊔ T, le_sup_left,
    ⟨p, p', Rho.semisimple_line _, Rho.semisimple_line _, ag⟩, lk⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
