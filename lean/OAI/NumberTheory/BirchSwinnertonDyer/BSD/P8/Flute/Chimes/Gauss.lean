module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Silent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Clean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Results

/-!
# Cusp detection at good principal level, on a single function field

Use the good-level geometric theorem from Modularity, which detects clean
Kummer classes on the tuple algebra by the various Gauss norms. For a
principal level this algebra has the level function field itself as one
of its factors; and there is only a single Gauss norm with support there.
So at deep enough auxiliary level prime to q we have detection at this one
norm. On taking smaller prime-to-q levels we still have detection up to a
fixed multiplier, harmless in the limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Flute.Chimes

open Modular Modular.Geo Modular.GF Modular.Auto
open Nat (Primes)

/-- Inclusion of level fields. -/
def into {N M : ℕ} (d : N ∣ M) : F.levelField N →ₐ[ℂ] F.levelField M :=
  IntermediateField.inclusion (fun _ h => F.Level.mono h d)

section
variable (q : Primes) (N : ℕ) [NeZero N]

private lemma bounded :
    ∃ i : F.levelField N →ₐ[ℂ] DiskFrac q, ∀ x,
      DiskFrac.complexLaur (i x) = F.qmap N x := by
  refine factor_through _ _ DiskFrac.complexLaur_injective (fun x => ?_)
  have h : x.val.Level N := x.property
  rw [F.qmap_apply]
  exact fraction_q q (h.hasQ (NeZero.pos N))

/-- Expand at the cusp ∞ to disk fractions, width N. -/
@[no_expose]
def expand : F.levelField N →ₐ[ℂ] DiskFrac q :=
  (bounded q N).choose

lemma hasQ_expand (x : F.levelField N) :
    x.val.mer.HasQ N (DiskFrac.complexLaur (expand q N x)) := by
  rw [expand, (bounded q N).choose_spec x, F.qmap_apply]
  exact F.Level.hasQ x.property (NeZero.pos N)

/-- Gauss norm of the expansion at ∞. -/
def gauss : Widget q (F.levelField N) :=
  Widget.of q (expand q N)

lemma gauss_formula (x : F.levelField N) {e : ℕ} {z : DiskFrac q}
    (h : x.val.mer.HasQ e (DiskFrac.complexLaur z)) :
    gauss q N x = ‖z‖ := by
  have : NeZero e := ⟨h.pos.ne'⟩
  rw [gauss, Widget.of_apply, ← DiskFrac.norm_dilate e, ← DiskFrac.norm_dilate N z]
  refine congrArg norm (DiskFrac.complexLaur_injective ?_)
  rw [DiskFrac.complexLaur_dilate, DiskFrac.complexLaur_dilate]
  exact expansions (hasQ_expand q N x) h

lemma gauss_into {M : ℕ} [NeZero M] (d : N ∣ M) (x : F.levelField N) :
    gauss q M (into d x) = gauss q N x :=
  gauss_formula _ _ _ (hasQ_expand q N x)

/-- Evaluation at tag one recovers the principal level function field. -/
def project : E (Level.principal N) →ₐ[ℂ] F.levelField N :=
  (E.eval (includeG 1)).codRestrict _ (fun f => E.eval_level le_rfl f 1)

lemma gauss_project (f : E (Level.principal N)) :
    gauss q N (project N f) = tag q (Level.principal N) 1 f := by
  let w := Width.principal (N := N) le_rfl 1
  rw [tag_apply w]
  exact gauss_formula _ _ _ (w.disk_q q f)

end

open scoped MatrixGroups

variable {N M : ℕ} [NeZero N] [NeZero M]

private theorem supported (x : F.levelField N) :
    ∃ f, project N f = x ∧
      ∀ k : Khat, E.eval (includeG k) f = 1 ∨
        ∃ γ : SL(2, ℤ), Khat.reduce N k = GF.red N γ := by
  classical
  let InClass (k : Khat) := ∃ γ : SL(2, ℤ), Khat.reduce N k = GF.red N γ
  let a (k : Khat) : F :=
    if h : InClass k then F.slash (GQ.int h.choose)⁻¹ x.val else 1
  have pos (k : Khat) (γ) (h : Khat.reduce N k = GF.red N γ) :
      a k = F.slash (GQ.int γ)⁻¹ x.val := by
    have hk : InClass k := ⟨_, h⟩
    unfold a
    rw [_root_.dite_eq_left hk, ← map_inv, ← map_inv]
    exact F.Level.same x.property (by rw [map_inv, map_inv, ← hk.choose_spec, h])
  have coh : E.Coherent (Level.principal N) a := by
    constructor
    · intro γ k
      by_cases h : InClass k
      · obtain ⟨δ, hδ⟩ := h
        rw [pos _ _ hδ, pos _ (γ*δ) (by rw [map_mul, E.red_int, hδ, map_mul])]
        rw [map_mul, mul_inv_rev, F.slash_mul]
      · have h' : ¬ InClass (Khat.int γ * k) := by
          rintro ⟨δ, hδ⟩
          rw [map_mul, E.red_int] at hδ
          exact h ⟨γ⁻¹*δ, by rw [map_mul, map_inv, ← hδ, inv_mul_cancel_left]⟩
        simp [a, h, h']
    · intro k u hu
      have hu' : Khat.reduce N (k*u) = Khat.reduce N k := by
        rw [map_mul, (Level.mem_principal _).mp hu, mul_one]
      by_cases h : InClass k
      · obtain ⟨γ, hγ⟩ := h
        rw [pos _ _ hγ, pos _ _ (hu'.trans hγ)]
      · have h' : ¬ InClass (k*u) := by simpa [InClass, hu'] using h
        simp [a, h, h']
  obtain ⟨f, hf⟩ := E.exists_extend coh
  refine ⟨f, Subtype.ext ?_, fun k => ?_⟩
  · change E.eval _ f = _
    rw [hf, pos _ 1 (by simp), map_one, inv_one, F.slash_one]
  rw [hf]
  by_cases h : InClass k
  · exact .inr h
  left
  simp [a, h]

lemma project_surjective : Function.Surjective (project N) := fun x => by
  obtain ⟨f, hf, -⟩ := supported x
  exact ⟨f, hf⟩

private theorem supported_unit (x : F.levelField N) (hx : IsUnit x) :
    ∃ f, project N f = x ∧ IsUnit f ∧
      ∀ g, project N g = 0 → (f-1)*g = 0 := by
  obtain ⟨f, rfl, h⟩ := supported x
  have trans {k : Khat} {γ : SL(2, ℤ)} (hk : Khat.reduce N k = GF.red N γ)
      (u : E (Level.principal N)) :
      E.eval (includeG k) u = F.slash (GQ.int γ)⁻¹ (project N u).val := by
    calc
      _ = E.eval (includeG (Khat.int γ * 1)) u :=
        E.eval_same_red le_rfl u (by rw [hk, mul_one, E.red_int])
      _ = _ := E.eval_int u γ 1
  refine ⟨f, rfl, E.isUnit_iff.mpr (fun k => ?_), fun g hg => E.ext fun k => ?_⟩
  · rcases h k with he|⟨γ, hk⟩
    · rw [he]; exact one_ne_zero
    rw [trans hk, map_ne_zero]
    exact (hx.map (F.levelField N).val).ne_zero
  rw [map_mul, map_zero, map_sub, map_one]
  rcases h k with he|⟨γ, hk⟩
  · rw [he, sub_self, zero_mul]
  rw [trans hk g, hg]
  simp

private lemma factor_ker {f : E (Level.principal N)}
    (hf : ∀ g, project N g = 0 → (f-1)*g = 0)
    {K : Type} [Field K] [Algebra ℂ K] (φ : E (Level.principal N) →ₐ[ℂ] K)
    (h : φ f ≠ 1) :
    RingHom.ker φ = RingHom.ker (project N) := by
  let ψ := AlgHom.liftOfSurjective _ project_surjective φ (by
    intro g hg
    have e := congrArg φ (hf g hg)
    rw [map_mul, map_sub, map_one, map_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h))
  have e (g) : ψ (project N g) = φ g := AlgHom.liftOfSurjective_apply ..
  ext g
  rw [RingHom.mem_ker, RingHom.mem_ker, ← e, map_eq_zero]

variable {q : Primes}

private theorem detectStage (s : Stage q) {m : ℕ} (hm : ¬ q.val ∣ m)
    {x : Kum m (F.levelField s.N)} (hx : x.Clean ℂ)
    (h : (gauss q s.N).Silent x) :
    x = 0 := by
  obtain ⟨a, ha⟩ := x.rep_exists
  obtain ⟨f, rfl, hf, hs⟩ := supported_unit a ha.isUnit
  let y := Kum.unit m hf.unit
  have hy : y.Rep f := Kum.rep_unit _ _
  obtain rfl := ha.unique (hy.map (project s.N)) rfl
  suffices y = 0 by rw [this, map_zero]
  have good : Bad.Good q (E.j (Level.principal s.N)) := s.good
  apply good.detect hm
  · intro φ
    by_cases hφ : φ f = 1
    · rw [(hy.map φ).unique .zero hφ, map_zero]
    let ψ := AlgHom.liftOfSurjective _ project_surjective φ (factor_ker hs φ hφ).ge
    rw [(hy.map φ).unique ((hy.map (project s.N)).map ψ) (AlgHom.liftOfSurjective_apply ..).symm]
    exact hx ψ
  · intro v hv
    by_cases hφ : v.pt f = 1
    · exact (hy.map v.pt).unique .zero hφ
    have he : v = tag q (Level.principal s.N) 1 := by
      refine good.unique hv (tag_gauss _ _ _) ((factor_ker hs v.pt hφ).trans ?_)
      ext g
      rw [Widget.mem_ker, RingHom.mem_ker, ← gauss_project, ← Widget.norm_pt,
          norm_eq_zero, map_eq_zero (gauss q s.N).pt]
    subst v
    rwa [← Widget.silent_map_iff (project s.N) (gauss_project q s.N)
      (by intro b ε hε; obtain ⟨g, rfl⟩ := project_surjective b; exact ⟨g, by simpa⟩)]

omit [NeZero N] in
lemma finite_into (d : N ∣ M) : (into d).Finite := by
  exact RingHom.Finite.of_comp_finite (f := algebraMap (RatFunc ℂ) (F.over N))
    (show (algebraMap (RatFunc ℂ) (F.over M)).Finite from
        RingHom.finite_algebraMap.mpr inferInstance)

/-- Scalar killing the Kummer kernel, independent of the exponent. -/
lemma killKernel {L R : Type} [Field L] [Field R]
    {i : L →+* R} (hi : i.Finite) :
    ∃ D : ℕ, 0 < D ∧ ∀ m (x : Kum m L), Kum.map i x = 0 → D • x = 0 := by
  let := i.toAlgebra
  have : FiniteDimensional L R := hi
  refine ⟨_, show 0 < Module.finrank L R from Module.finrank_pos, fun m x hx => ?_⟩
  obtain ⟨a, ha⟩ := x.rep_exists
  obtain ⟨r, hr⟩ := (ha.map i).zero_iff.mp hx
  change _ = algebraMap L R _ at hr
  exact (ha.pow _).zero_iff.mpr
    ⟨Algebra.norm L r, by rw [← map_pow, hr, Algebra.norm_algebraMap]⟩

private lemma finiteCompletion {L R : Type} [Field L] [Field R] [Algebra ℂ L] [Algebra ℂ R]
    {i : L →ₐ[ℂ] R} (hi : i.Finite) (v : Widget q L) (w : Widget q R)
    (h : ∀ a, w (i a) = v a) :
    ∃ f : v.K →+* w.K, f.Finite ∧ ∀ a, f (v.pt a) = w.pt (i a) := by
  obtain ⟨f, hf, hc⟩ := v.extend (w.pt.comp i).toRingHom (fun a => (w.norm_pt _).trans (h a))
  refine ⟨f, ?_, hc⟩
  let := valuedVia f hf
  let := i.toRingHom.toAlgebra
  have : FiniteDimensional L R := hi
  let b := Module.finBasis L R
  let S := Submodule.span v.K (Set.range fun j => w.pt (b j))
  have : FiniteDimensional v.K S := Module.Finite.span_of_finite _ (Set.finite_range _)
  have g (r : R) : w.pt r ∈ S := by
    rw [← b.sum_repr r, map_sum]
    refine S.sum_mem fun j _ => ?_
    have e (a : L) (t : R) : w.pt (a • t) = v.pt a • w.pt t := by
      change w.pt (i a * _) = f (v.pt a) * _
      rw [map_mul, hc]
      rfl
    rw [e]
    exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  have full (y : w.K) : y ∈ S :=
    closure_minimal (by rintro _ ⟨r, rfl⟩; exact g r) S.closed_of_finiteDimensional (w.dense y)
  change FiniteDimensional v.K w.K
  exact Module.Finite.of_surjective S.subtype (fun y => ⟨⟨_, full y⟩, rfl⟩)

theorem detect_aux (hN : ¬ q.val ∣ N) :
    ∃ D : ℕ, 0 < D ∧ ∀ m, ¬ q.val ∣ m →
      ∀ x : Kum m (F.levelField N), x.Clean ℂ → (gauss q N).Silent x → D • x = 0 := by
  obtain ⟨s, h⟩ := Stage.exists_dvd hN
  obtain ⟨D, hD, hk⟩ := killKernel (i := (into h).toRingHom) (finite_into h)
  exact ⟨D, hD, fun m hm x hx hs => hk m x
    (detectStage s hm (hx.map _) (hs.map _ (gauss_into q _ h)))⟩

/-- Detection in an auxiliary level, not necessarily prime to q. -/
theorem detect (hN : ¬ q.val ∣ N) (d : N ∣ M) :
    ∃ D : ℕ, 0 < D ∧ ∀ m, ¬ q.val ∣ m →
      ∀ x : Kum m (F.levelField N), x.Clean ℂ →
      (gauss q M).Silent (Kum.map (into d) x) → D • x = 0 := by
  obtain ⟨A, hA, g⟩ := detect_aux hN
  obtain ⟨f, hf, hc⟩ := finiteCompletion (finite_into d) _ _ (gauss_into q N d)
  obtain ⟨B, hB, k⟩ := killKernel hf
  refine ⟨A * B, Nat.mul_pos hA hB, fun m hm x hx hs => ?_⟩
  rw [mul_smul]
  apply g _ hm _ (hx.nsmul _)
  rw [Widget.Silent, map_nsmul]
  apply k
  exact (Kum.map_comm (gauss q N).pt f (into d) (gauss q M).pt hc x).trans hs

end BSD.P8.Flute.Chimes


/-!
## Frobenius congruences at ∞

Compute on Kummer classes by Gauss norms, using disk fractions. The level
of comparison may be higher than the level of the original form.

-/


namespace BSD.P8.Flute.Chimes

open Modular Modular.Geo Modular.GF Modular.Auto
open Nat (Primes)

variable (N : ℕ) [NeZero N] (q : Primes)

/-- Slash branches of T(q), landed at a common level M. -/
structure Lift (M : ℕ) where
  U (u : Fin q.val) : F.levelField N →ₐ[ℂ] F.levelField M
  V : F.levelField N →ₐ[ℂ] F.levelField M
  Us (u a) : (U u a).val = F.slash (low N q u) a.val
  Vs (a) : (V a).val = F.slash (high q) a.val

-- Conjugation calculation as in GF.Field (IsModular.slash).
private theorem higher (g : GQ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ a : F.levelField N, (F.slash g a.val).Level m := by
  obtain ⟨m, hm, k⟩ := CongruenceSubgroup.exists_Gamma_le_conj g.gl N
  refine ⟨m, hm, fun a γ hγ => ?_⟩
  obtain ⟨δ, hδ, e⟩ := k γ hγ
  have he : g * GQ.int γ = GQ.int δ * g := by
    rw [← mul_inv_eq_iff_eq_mul]
    apply GQ.toGL_injective
    rw [map_mul, map_mul, map_inv]
    exact e.symm
  have h : a.val.Level N := a.property
  rw [← F.slash_mul, he, F.slash_mul, h δ hδ]

lemma exists_lift : ∃ M, M ≠ 0 ∧ N ∣ M ∧ Nonempty (Lift N q M) := by
  obtain ⟨v, hv, f⟩ := higher N (high q)
  choose m hm g using fun u => higher N (low N q u)
  let M := N * v * ∏ u, m u
  have map (x : GQ) (p : ℕ) (h : ∀ a : F.levelField N, (F.slash x a.val).Level p)
      (d : p ∣ M) :
      ∃ i : F.levelField N →ₐ[ℂ] F.levelField M, ∀ a, (i a).val = F.slash x a.val :=
    ⟨((F.slash x).toAlgHom.comp (F.levelField N).val).codRestrict _
      (fun a => (h a).mono d), fun _ => rfl⟩
  obtain ⟨V, hV⟩ := map _ _ f (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  choose U hU using fun u => map _ _ (g u)
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ u)) _)
  refine ⟨M, ?_, dvd_mul_of_dvd_left (dvd_mul_right ..) _, ⟨⟨U, V, hU, hV⟩⟩⟩
  exact mul_ne_zero (mul_ne_zero (NeZero.ne _) hv)
    (Finset.prod_ne_zero_iff.mpr fun u _ => hm u)

def turn (σ : Gq q) : F.levelField N →+* F.levelField N :=
  ((F.gal (atGal q σ)).toRingHom.comp (F.levelField N).val.toRingHom).codRestrict _
    (fun a => F.Level.gal _ a.property)

lemma turn_const (σ : Gq q) :
    Above σ (turn N q σ) := fun c =>
  Subtype.ext (F.gal_const _ c)

lemma hasQ_turn (σ : Gq q) (a : F.levelField N) :
    (turn N q σ a).val.mer.HasQ N (DiskFrac.complexLaur (σ • expand q N a)) := by
  change (F.gal (atGal q σ) a.val).mer.HasQ _ _
  convert F.q_gal (atGal q σ) (hasQ_expand q N a) using 1
  rw [DiskFrac.complexLaur_gq]
  ext
  simp [laurMap_coeff, GF.coeffMap_coeff]

variable {N q} {m : ℕ}

private lemma nice (hm : ¬ q.val ∣ m) (x : Kum m (F.levelField N)) :
    ∃ a, x.Rep a ∧ gauss q N a = 1 := by
  obtain ⟨a, ha⟩ := x.rep_exists
  obtain ⟨c, hc⟩ := DiskFrac.level (expand q N a)
  obtain ⟨c, rfl⟩ := (atPlace q).surjective c
  change _ = gauss q N a at hc
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (prime_pos hm)
  let a' := (algebraMap ℂ (F.levelField N) b)^m * a
  have he : gauss q N a' = 1 := by
    rw [map_mul, ← map_pow, hb, Widget.scalar, map_inv₀, norm_inv, hc, inv_mul_cancel₀]
    exact ((gauss q N).pos_unit ha.isUnit).ne'
  have hu : IsUnit a' := by
    apply isUnit_iff_ne_zero.mpr
    contrapose! he
    rw [he, map_zero]; exact zero_ne_one
  exact ⟨a', ⟨hu, ((Kum.rep_unit ..).eq_iff ha).mpr ⟨_, rfl⟩⟩, he⟩

private def Reads (a : F.levelField N) (e : ℕ) (z : DiskFrac q) : Prop :=
  a.val.mer.HasQ e (DiskFrac.complexLaur z)

omit [NeZero N] in
private lemma Reads.pow {a : F.levelField N} {e : ℕ} {z : DiskFrac q} (h : Reads a e z)
    (n : ℕ) : Reads (a^n) e (z^n) := by
  change (a.val^n).mer.HasQ _ _
  rw [map_pow, map_pow]; exact Mer.HasQ.pow h n

private lemma same (hm : ¬ q.val ∣ m) {x y : Kum m (F.levelField N)} {a b}
    (ha : x.Rep a) (hb : y.Rep b) {e : ℕ} {z z' : DiskFrac q}
    (h : Reads a e z) (g : Reads b e z') {r} (hz : Red z r) (hz' : Red z' r)
    (hr : r ≠ 0) :
    Kum.map (gauss q N).pt x = Kum.map (gauss q N).pt y := by
  have sub : Reads (a-b) e (z-z') := by
    change (a.val-b.val).mer.HasQ _ _
    rw [map_sub, map_sub]; exact Mer.HasQ.sub h g
  apply Widget.eq_of_close hm ha hb
  rw [gauss_formula _ _ _ sub, gauss_formula _ _ _ g, hz'.norm hr]
  exact (hz.close hz').mpr rfl

lemma inertia (hm : ¬ q.val ∣ m) {σ : Gq q} (h : σ ∈ Iq q) (x : Kum m (F.levelField N)) :
    Kum.map (gauss q N).pt (Kum.map (turn N q σ) x) = Kum.map (gauss q N).pt x := by
  obtain ⟨a, ha, hz⟩ := nice hm x
  have d := red_self hz.le
  exact same hm (ha.map _) ha (hasQ_turn N q σ a) (hasQ_expand q N a)
    (DiskFrac.red_inertia d h) d (d.norm_iff.mp hz)

namespace Lift
variable {M : ℕ} [NeZero M] (l : Lift N q M)

lemma high_eq (hm : ¬ q.val ∣ m) (d : N ∣ M) (x : Kum m (F.levelField N)) :
    Kum.map (gauss q M).pt (Kum.map l.V (Kum.map (turn N q (Fq q)) x)) =
      q.val • Kum.map (gauss q M).pt (Kum.map (into d) x) := by
  obtain ⟨a, ha, hz⟩ := nice hm x
  have r := red_self hz.le
  rw [← map_nsmul]
  refine same hm ((ha.map _).map _) ((ha.map (into d)).pow q.val)
    ?_ (Reads.pow (a := into d a) (hasQ_expand q N a) _)
    (DiskFrac.red_dilate_frob r) (r.pow _) (pow_ne_zero _ (r.norm_iff.mp hz))
  rw [Reads, l.Vs, F.mer_slash, DiskFrac.complexLaur_dilate]
  exact (hasQ_turn N q (Fq q) a).diag _ _ _ (NeZero.pos _) _ (by simp)

lemma low_eq (hm : ¬ q.val ∣ m) (d : N ∣ M)
    (u) (x : Kum m (F.levelField N)) :
    q.val • Kum.map (gauss q M).pt (Kum.map (l.U u) x) =
      Kum.map (gauss q M).pt (Kum.map (into d) (Kum.map (turn N q (Fq q)) x)) := by
  have hp := q.prop.pos
  have hN := NeZero.pos N
  let ζ := Units.mk0 (qp (N*q.val) ((N * (u.val : ℚ) : ℚ) : ℂ)) (qp_ne _)
  have root : (ζ : ℂ)^q.val = 1 := by
    dsimp [ζ, qp, Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_nat_mul_two_pi_mul_I u.val]
    congr 1
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hp' : (q.val : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast
    field_simp
  obtain ⟨a, ha, hz⟩ := nice hm x
  have r := red_self hz.le
  have red := qzeta_red root
  rw [← map_nsmul]
  refine same hm ((ha.map _).pow _) ((ha.map _).map _)
    (e := N*q.val) (Reads.pow ?_ _) ?_
    ((DiskFrac.red_rotate r ζ red).pow _) (DiskFrac.red_dilate_frob r)
    (pow_ne_zero _ (r.norm_iff.mp hz))
  · rw [Reads, l.Us, low, F.slash_mul, F.mer_slash, F.mer_slash, DiskFrac.complexLaur_rotate]
    have id (s) : GF.dilate 1 s = s := by ext; simp [GF.dilate_coeff]
    have rd := (hasQ_expand q N a).diag 1 q.val (by simpa using q.prop.pos)
      (NeZero.pos (N*q.val)) 1 (by push_cast; field_simp)
    rw [id] at rd
    exact rd.upper (N * (u.val : ℚ))
  · rw [Reads, DiskFrac.complexLaur_dilate]
    exact (hasQ_turn N q (Fq q) a).dilate q.val

/-- A Hecke equation implies the Frobenius relation at the Gauss point.
Later, on Jacobian dual torsion, `x` comes from `F y`,
`b` from its Hecke translate and `z` from the diamond translate of `y`. -/
theorem relation (hm : ¬ q.val ∣ m) {d : N ∣ M} {x b z : Kum m (F.levelField N)}
    (he : Kum.map (into d) b =
      ∑ u, Kum.map (l.U u) x + Kum.map l.V (Kum.map (turn N q (Fq q)) z)) :
    (gauss q M).Silent
      (Kum.map (into d) (b - (Kum.map (turn N q (Fq q)) x + q.val • z))) := by
  apply Widget.Silent.coprime (q.prop.coprime_iff_not_dvd.mpr hm)
  rw [Widget.Silent, map_nsmul, map_sub, map_add, map_nsmul, he]
  rw [map_sub, map_add, map_add, map_nsmul, map_sum, l.high_eq hm d]
  rw [smul_sub, smul_add, smul_add, Finset.smul_sum]
  simp_rw [l.low_eq hm d]
  simp

end Lift
end BSD.P8.Flute.Chimes

end OAI.NumberTheory.BirchSwinnertonDyer
