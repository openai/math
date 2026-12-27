module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Flash
public import Mathlib.Tactic.LinearCombination

/-!
# Selecting two testing elements

See `Selection.select`. The nonvanishing test in [Flash](Flash.lean)
uses polarization. Conjugation scales the two cross terms by
distinct factors and hence separates them.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Module Function

variable {k G ι H : Type} [Field k] [Group G] [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module k H]

structure Selection (N : Subgroup G) (V W : RepMat G ι k) (c σ : G) (a b : k)
    (A : G → H →ₗ[k] (ι → k)) (β : G → ι → k) : Prop where
  card : Fintype.card ι ≤ 2
  recip : a * b = 1
  sweet : ((a - 1) * (b - 1)) ^ 2 ≠ 1
  trivV : ∀ g ∈ N, V g = 1
  trivW : ∀ g ∈ N, W g = 1
  span : Submodule.span k (Set.range V) = ⊤
  arch : V c ≠ 1
  central : ∀ g, g * σ * g⁻¹ * σ⁻¹ ∈ N
  scalarV : V σ = a • 1
  scalarW : W σ = b • 1
  distinct : a ≠ b
  first : a ≠ 1
  second : b ≠ 1
  dim : Fintype.card ι < finrank k H
  lawA : ∀ x, Law V (fun g => A g x)
  joint : ∀ x, (∀ g, A g x = 0) → x = 0
  zero : ∀ x, A c x = 0
  lawβ : Law W β
  nonpost : ∀ v : ι → k, β ≠ post W v

namespace Selection

open Flash

variable {N : Subgroup G} {V W : RepMat G ι k} {c σ : G} {a b : k}
    {A : G → H →ₗ[k] (ι → k)} {β : G → ι → k}
    (s : Selection N V W c σ a b A β)
include s

private lemma beta : ∃ g ∈ N, β g ≠ 0 := by
  by_contra! h
  apply s.nonpost ((b-1)⁻¹ • β σ)
  funext g
  have := commute_scalar s.lawβ s.scalarW s.central s.trivW h g
  unfold post at *
  rw [act_smul, ← smul_sub, this, inv_smul_smul₀ (sub_ne_zero.mpr s.second)]

private lemma flash : Flash N V c σ a A :=
  ⟨s.trivV, s.span, s.arch, s.central, s.scalarV, s.first, s.lawA, s.joint, s.zero⟩

variable [Module.Finite k H]

/-- Even imposing one linear constraint, some cocycle does not vanish on N. -/
private lemma constrained (ℓ : H →ₗ[k] k) :
    ∃ x, ℓ x = 0 ∧ ∃ g ∈ N, A g x ≠ 0 := by
  apply s.flash.nonzero (LinearMap.ker ℓ)
  have le := (LinearMap.range ℓ).finrank_le
  rw [finrank_self] at le
  have := s.dim
  have := ℓ.finrank_range_add_finrank_ker
  omega

variable [N.Normal]
omit [Module.Finite k H] in
private lemma pairing (x : H) (hx : ∃ g ∈ N, A g x ≠ 0) :
    ∃ g ∈ N, bill (β g) (A g x) ≠ 0 := by
  by_contra! h
  obtain ⟨g,hg,hg0⟩ := s.beta
  -- Polarize the identically-zero quadratic, then apply conjugation by σ
  -- to separate the two cross terms.
  have pol (u) (hu : u ∈ N) :
      bill (β g) (A u x) + bill (β u) (A g x) = 0 := by
    have hu' := h _ (N.mul_mem hg hu)
    have : A (g*u) x = _ := s.lawA x g u
    rwa [s.lawβ, this, s.trivV _ hg, s.trivW _ hg, one_act, one_act, add_bill, bill_add,
      bill_add, h _ hg, h _ hu, zero_add, add_zero] at hu'
  have hh : billL k (β g) = 0 := by
    refine s.flash.total x hx _ ?_
    intro u hu
    have h₁ := pol u hu
    have h₂ := pol _ (Subgroup.Normal.conj_mem inferInstance _ hu σ)
    have : A (σ * u * σ⁻¹) x = _ := conjugate (s.lawA x) σ u (s.trivV _ hu)
    rw [this, conjugate s.lawβ σ u (s.trivW _ hu), s.scalarV, s.scalarW,
      smul_act, smul_act, one_act, one_act, bill_smul, smul_bill, smul_eq_mul, smul_eq_mul] at h₂
    change bill _ _ = 0
    refine (mul_eq_zero.mp (show (a-b) * bill (β g) (A u x) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr s.distinct)
    linear_combination h₂ - b * h₁
  apply hg0
  ext i
  simpa [bill_single] using DFunLike.congr_fun hh (Pi.single i 1)

omit s [N.Normal] [Module.Finite k H] in
private lemma interpolate {t : k} (ht : t ≠ 0) (hs : t ^ 2 ≠ 1)
    (u v w d e : k) (hu : u ≠ 0) (he : w * e = 0)
    (h : ∀ n ∈ ({1, t, t^2} : Set k), (u + n*v + n^2*w) * (n * (d + n*e)) = 0) :
    d = 0 := by
  have hh (n) (hm : n ∈ ({1, t, t^2} : Set k)) (hn : n ≠ 0) : (u + n*v + n^2*w) * (d + n*e) = 0 := by
    have := h n hm
    rwa [mul_left_comm, mul_eq_zero, or_iff_right hn] at this
  have ht1 : t ≠ 1 := by rintro rfl; simp at hs
  have hz : (t - 1) * (t ^ 2 - 1) * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht1) (sub_ne_zero.mpr hs)) hu
  suffices (t - 1) * (t ^ 2 - 1) * u * d = 0 by exact (mul_eq_zero.mp this).resolve_left hz
  linear_combination
    t^3 * hh 1 (by simp) one_ne_zero - t * (t+1) * hh t (by simp) ht +
    hh (t^2) (by simp) (pow_ne_zero _ ht) - (t^3 - t^4 * (t+1) + t^6) * he

omit s [N.Normal] [Module.Finite k H] [DecidableEq ι] in
private lemma minor_zero (D : H →ₗ[k] (ι → k)) (p q : (ι → k) →ₗ[k] k) (x y : H)
    (hcard : Fintype.card ι ≤ 2) (h : ¬ Surjective D) :
    p (D x) * q (D y) - q (D x) * p (D y) = 0 := by
  by_cases hx : D x = 0
  · simp [hx]
  have hlt : finrank k (LinearMap.range D) < 2 := by
    apply lt_of_lt_of_le ((LinearMap.range D).finrank_lt ?_) (by simpa)
    exact mt LinearMap.range_eq_top.mp h
  have span : k ∙ D x = LinearMap.range D :=
    Submodule.eq_of_le_of_finrank_le
      (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact ⟨_,rfl⟩)
      (by rw [finrank_span_singleton hx]; omega)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show D y ∈ k ∙ D x by rw [span]; exact ⟨_,rfl⟩)
  rw [← hr, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private def dif (σ r : G) := σ * r * σ⁻¹ * r⁻¹

omit s [Module.Finite k H] in
private lemma dif_mem (σ : G) {r} (hr : r ∈ N) : dif σ r ∈ N :=
  N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ hr σ) (N.inv_mem hr)

omit s [Module.Finite k H] in
private lemma dif_val {z : G → ι → k} (law : Law V z) (sc : V σ = a • 1)
    (tv : ∀ g ∈ N, V g = 1) {r} (hr : r ∈ N) :
    z (dif σ r) = (a - 1) • z r := by
  rw [sub_smul,one_smul,eq_sub_iff_add_eq]
  have he := law (dif σ r) r
  rw [tv _ (dif_mem σ hr),one_act] at he
  rw [← he, dif, inv_mul_cancel_right, conjugate law σ r (tv _ hr), sc, smul_act, one_act]

omit s [Module.Finite k H] in
private lemma twice {z : G → ι → k} (law : Law V z) (sc : V σ = a • 1) (hab : a * b = 1)
    (tv : ∀ g ∈ N, V g = 1) {r} (hr : r ∈ N) :
    z (dif σ (dif σ⁻¹ r)) = ((a - 1) * (b - 1)) • z r := by
  have sc' : V σ⁻¹ = b • 1 := by
    have hh : V σ * (b • (1 : Matrix ι ι k)) = 1 := by
      rw [sc, smul_mul_assoc, one_mul, ← mul_smul, hab, one_smul]
    calc
      V σ⁻¹ = V σ⁻¹ * (V σ * (b • (1 : Matrix ι ι k))) := by rw [hh, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [dif_val law sc tv (dif_mem _ hr), dif_val law sc' tv hr, mul_smul]

omit [Module.Finite k H] in
private lemma line {g r} (hg : g ∈ N) (hr : r ∈ N) :
    let t := (a - 1) * (b - 1)
    ∀ n ∈ ({1,t,t^2} : Set k), ∃ u ∈ N,
      (∀ x, A u x = A g x + n • A r x) ∧ β u = β g + n • β r := by
  intro t n hn
  let P (n : k) := ∃ v ∈ N, (∀ x, A v x = n • A r x) ∧ β v = n • β r
  have step {n} : P n → P (t*n) := by
    rintro ⟨v,hv,av,bv⟩
    refine ⟨_, dif_mem σ (dif_mem σ⁻¹ hv), fun x => ?_, ?_⟩
    · rw [twice (s.lawA x) s.scalarV s.recip s.trivV hv, av, mul_smul t]
    · rw [twice s.lawβ s.scalarW ((mul_comm b a).trans s.recip) s.trivW hv, bv,
        mul_comm (b - 1), mul_smul t]
  have p : P 1 := ⟨r,hr,fun x => (one_smul ..).symm,(one_smul ..).symm⟩
  have q : P t := by simpa using step p
  have w : P (t^2) := by simpa [pow_two] using step q
  obtain ⟨v,hv,av,bv⟩ : P n := by rcases hn with (rfl|rfl|rfl) <;> assumption
  refine ⟨g*v, N.mul_mem hg hv, fun x => ?_, ?_⟩
  · refine (s.lawA x g v).trans ?_
    simp only [s.trivV _ hg, one_act, av]
  · rw [s.lawβ, s.trivW _ hg, one_act, bv]

private lemma full_pair (x : H) (hx : ∃ g ∈ N, A g x ≠ 0) :
    ∃ g ∈ N, bill (β g) (A g x) ≠ 0 ∧ Surjective (A g) := by
  obtain ⟨g,hg,hp⟩ := s.pairing x hx
  by_contra! h
  obtain ⟨q,hq0,hq⟩ : ∃ q : (ι → k) →ₗ[k] k, q ≠ 0 ∧ ∀ v, q (A g v) = 0 := by
    have hp' : LinearMap.range (A g) < ⊤ := lt_top_iff_ne_top.mpr
      (mt LinearMap.range_eq_top.mp (h g hg hp))
    obtain ⟨q,hq,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hp' inferInstance
    exact ⟨q,hq, fun v => hmap.le ⟨_,⟨v,rfl⟩,rfl⟩⟩
  let p := billL k (β g)
  obtain ⟨y,hy,hxy⟩ := s.constrained (p.comp (A g))
  change p (A g y) = 0 at hy
  have bad (r) (hr : r ∈ N) :
      bill (β r) (A r x) *
      (p (A r x) * q (A r y) - q (A r x) * p (A r y)) = 0 := by
    rw [mul_eq_zero]
    exact or_iff_not_imp_left.mpr fun hn => minor_zero _ p q _ _ s.card (h r hr hn)
  refine hq0 (s.flash.total y hxy q ?_)
  intro r hr
  suffices p (A g x) * q (A r y) = 0 by exact (mul_eq_zero.mp this).resolve_left hp
  -- Differentiate `bad` along r at g. The first factor at g is nonzero,
  -- the second factor is zero, so the second factor has zero derivative.
  -- `interpolate` verifies this with three evaluations on the projective line
  -- besides g and r themselves, using simultaneous scalings
  -- supplied by conjugation.
  have ht : (a - 1) * (b - 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr s.first) (sub_ne_zero.mpr s.second)
  refine interpolate ht s.sweet (bill (β g) (A g x))
    (bill (β g) (A r x) + bill (β r) (A g x)) _ _ _ hp (bad r hr) ?_
  intro n hn
  obtain ⟨u,hu,ax,bx⟩ := s.line hg hr n hn
  have first :
      bill (β u) (A u x) =
      bill (β g) (A g x) +
        n * (bill (β g) (A r x) + bill (β r) (A g x)) + n^2 * bill (β r) (A r x) := by
    rw [ax, bx]
    simp only [bill_add, add_bill, bill_smul, smul_bill, smul_eq_mul]
    ring
  have second :
      p (A u x) * q (A u y) - q (A u x) * p (A u y) =
      n * (p (A g x) * q (A r y) +
        n * (p (A r x) * q (A r y) - q (A r x) * p (A r y))) := by
    simp only [ax, map_add, map_smul, hq, hy, smul_eq_mul]
    ring
  rw [← first, ← second]
  exact bad _ hu

theorem select :
    ∃ g : Bool → G, (∀ i, g i ∈ N) ∧ (∀ i, Surjective (A (g i))) ∧
      Surjective (fun x i => β (g i) ⬝ᵥ A (g i) x) := by
  let ℓ (g) := (billL k (β g)).comp (A g)
  obtain ⟨x,_,hx⟩ := s.constrained 0
  obtain ⟨g,hg,hx0,hAg⟩ := s.full_pair x hx
  obtain ⟨y,hy,hyy⟩ := s.constrained (ℓ g)
  obtain ⟨r,hr,hy0,hAr⟩ := s.full_pair y hyy
  change ℓ g x ≠ 0 at hx0
  change ℓ r y ≠ 0 at hy0
  let gs : Bool → G := fun i => if i then r else g
  refine ⟨gs, ?_, ?_, ?_⟩
  · rintro (_|_) <;> [exact hg; exact hr]
  · rintro (_|_) <;> [exact hAg; exact hAr]
  intro d
  let z := (d false / ℓ g x) • x
  have hz : ℓ g z = d false := by simp [z, hx0]
  refine ⟨z + ((d true - ℓ r z) / ℓ r y) • y, ?_⟩
  funext i
  change ℓ (gs i) _ = _
  cases i
  · simp [gs, hz, hy]
  · simp [gs, hy0]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Selection
