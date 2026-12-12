module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.LineSection
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock
import all OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof

/-!
Using Curves Taylor bounds along through-origin curves.
Builds on Curves and PuiseuxBounds throughout (including adaptation).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open HodgeBounds.PuiseuxBounds LaurentSeries Curves Real Arith

private lemma diskArch {L : Line ℂ} (Y : Curves.Cover L) (r : ℝ)
    (hd : ∀ x : ℂ, ‖x‖ < exp (-r) → L.d.eval₂ (.id ℂ) x ≠ 0)
    (y : Y.Fiber (.id ℂ) 0) (a : Y) :
    Floats (ladle (Y.taylor y.1 a)) r := by
  obtain ⟨s,e,_,g⟩ := Cover.diskBranch (exp_pos (-r)) (by simpa)
    (Metric.mem_ball_self (x := 0) (exp_pos _)) y.1 y.2
  rw [← e, ← (g a).2]
  intro x hx
  apply reads_right hx.1
  simpa [coeff_ladle] using
    (hasSum_taylorSeries (g a).1 (show x ∈ Metric.ball 0 (exp (-r)) by simpa using hx.2)).summable.norm

private lemma diskCommon {v : Option Nat.Primes} {L : Line (completedAt v)} (Y : Curves.Cover L)
    (r t : ℝ) (g : ℕ) (hg : Y.SplittingBudget g)
    (hd : ∀ x, ‖x‖ < exp (-r) → L.d.eval₂ (.id _) x ≠ 0)
    (rt : r ≤ t) (cost : v ≠ none → exp (-t) ≤ exp (-r) * ‖(g : completedAt v)‖ ^ 2)
    (y : Y.Fiber (.id _) 0) (a : Y) :
    Floats (ladle (Y.taylor y.1 a)) t := by
  by_cases hv : v = none
  · subst v
    exact (diskArch Y r hd y a).mono rt
  have := completedAt.isUltrametricDist hv
  replace hd : ∀ x, ‖x - 0‖ < exp (-r) → L.d.eval₂ (.id _) x ≠ 0 := by simpa
  obtain ⟨M,hM,bound⟩ := Cover.exists_bound_ultra (exp_pos _) hd a
  have h := (Y.ultraDiskBounds _ hg (exp_pos _) hd).cauchy hM bound y
  intro x hx
  apply reads_of_bound (C := M) _ hx.1 (hx.2.trans_le (cost hv))
  intro n
  rw [coeff_ladle]
  exact h n

section

variable {R S : Type} [CommRing R] [CommRing S]
  {σ : E →+* R} {x y : R}

structure On (σ : E →+* R) (x y : R) (φ : p.T d F →+* R) : Prop where
  k (z) : φ (algebraMap _ _ (p.k d z)) = σ z
  s : φ (algebraMap _ _ (p.s d)) = x
  u : φ (algebraMap _ _ (p.u d)) = y

lemma On.map {φ : p.T d F →+* R} (h : On σ x y φ) (g : R →+* S) :
    On (g.comp σ) (g x) (g y) (g.comp φ) :=
  ⟨fun z => congrArg g (h.k z),congrArg g h.s,congrArg g h.u⟩

lemma Cap.flow (c : p.Cap d F) (f : c.J →+* R)
    (k : ∀ z, f (c.a (p.k d z)) = σ z)
    (s : f (c.a (p.s d)) = x) (u : f (c.a (p.u d)) = y)
    (unit : p.cusp → IsUnit y) :
    ∃ φ : p.T d F →+* R, On σ x y φ ∧ ∀ z, φ (c.j z) = f z := by
  have key : IsUnit (f (c.a (p.key d))) := by
    unfold key; split
    · rw [u]; exact unit ‹_›
    simp
  exact ⟨c.extend f key, ⟨fun z => by rw [c.extend_a,k], by rw [c.extend_a,s],
    by rw [c.extend_a,u]⟩, c.extend_j f key⟩

lemma reach_k (a) :
    p.take d F (algebraMap _ _ (P.k a)) = algebraMap _ _ (p.k d a) := by
  rw [take_map,α_k,← IsScalarTower.algebraMap_apply]
lemma reach_s :
    p.take d F (algebraMap _ _ P.s) = algebraMap _ _ (p.s d) := by
  rw [take_map,α_s,← IsScalarTower.algebraMap_apply]
lemma reach_w :
    p.take d F (algebraMap _ _ P.w) = algebraMap _ _ (p.c + p.u d ^ (d:ℕ)) := by
  rw [take_map,α_w,← IsScalarTower.algebraMap_apply]

lemma On.same {d' : ℕ+} {y' : R} {H : Type} [Group H] {L : Torsor P.A H}
    {φ : p.T d F →+* R} {ψ : p.T d' L →+* R}
    (h : On σ x y φ) (g : On σ x y' ψ) (e : y ^ (d:ℕ) = y' ^ (d':ℕ)) :
    (φ.comp (p.take d F)).comp (algebraMap P.A F) =
      (ψ.comp (p.take d' L)).comp (algebraMap P.A L) := by
  refine P.ext (fun a => ?_) ?_ ?_ <;>
  simp only [RingHom.comp_apply,reach_k,reach_s,reach_w,h.k,h.s,h.u,g.k,g.s,g.u,
    p.map_c,map_add,map_pow,e]

end
open HahnSeries

variable {K : Type} [NormedField K]

def rootX : K⸨X⸩ := single 1 1
abbrev Row (σ : E →+* K) (h : K) (φ : p.T d F →+* K⸨X⸩) :=
  On (C.comp σ) (C h * rootX ^ (d:ℕ)) rootX φ

def waterX (K : Type) [NormedField K] (t : ℝ) : water K t :=
  ⟨rootX, floats_single ..⟩

lemma waterX_unit (t) : IsUnit (waterX K t) :=
  isUnit_iff_exists_inv.mpr ⟨⟨single (-1) 1, floats_single ..⟩,
    Subtype.ext (show rootX * single (-1) 1 = (1 : K⸨X⸩) by simp [rootX,single_mul_single])⟩

lemma floats_row {σ : E →+* K} {h : K} {φ : p.T d F →+* K⸨X⸩}
    (j : Row σ h φ) {t} (fl : FloatsAll (φ.comp (p.take d F)) t) : FloatsAll φ t :=
  p.contain d F φ (water K t) fl (waterX K t) j.u.symm
    (by split; exact waterX_unit t; exact isUnit_one)

variable [FiniteDimensional ℚ E]

lemma floats_all {σ : E →+* K} {h : K} {φ ψ : p.T d F →+* K⸨X⸩}
    (j : Row σ h φ) (j' : Row σ h ψ) {t} (fl : FloatsAll φ t) : FloatsAll ψ t := by
  refine floats_row j' ?_
  have := plainCountable P
  obtain ⟨g,e⟩ := (F.unique_push _ _ (j.same j' rfl)).exists
  rw [←e]
  exact fun _ => fl _

variable [Finite G]

lemma Cap.raft (c : p.Cap d F) (v : Town) (σ : E →+* completedAt v.base)
    (h : completedAt v.base) (r : ℝ)
    (hd : ∀ x, ‖x‖ < exp (-r) →
      p.A.value σ (h * x ^ (d:ℕ)) (p.c + x ^ (d:ℕ)) ≠ 0) :
    ∃ φ : p.T d F →+* _, Row σ h φ ∧ FloatsAll φ (r + 2 * levy v (Nat.card G).factorial) := by
  obtain ⟨Y,g,deg,k,s,u⟩ := c.cut σ h
  obtain ⟨y⟩ := cut_origin σ h Y (by rw [deg]; exact Nat.card_pos)
  let θ := ladle.comp (Y.taylor y.1).toRingHom
  have θk (z) : θ (algebraMap (completedAt v.base) Y z) = C z := by
    change ladle ((Y.taylor y.1) _) = _
    rw [Sol.commutes]
    exact ladle_C z
  have θt : θ Y.t = rootX := by
    change ladle ((Y.taylor y.1) _) = _
    rw [Y.taylor_t, y.2,map_zero,zero_add,ladle_X]
    rfl
  let n := (Nat.card G).factorial
  let t := r + 2 * levy v n
  have fl : FloatsAll θ t := by
    intro a
    refine diskCommon Y r t n (.inr (by rw [deg])) (fun x hx => ?_)
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (levy_nn ..))) ?_ y a
    · change (p.cutPoly ..).eval₂ .. ≠ _
      rw [cutEval]; exact hd x hx

    · intro vfin
      have np : 0 < n := Nat.factorial_pos _
      dsimp only [t]
      rw [levy_fin np vfin, ← Emb.norm_cHom, map_natCast, neg_add', mul_neg, sub_neg_eq_add,
        exp_add, show (2:ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← log_pow, exp_log]
      exact pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr np.ne')) _
  let W := water (completedAt v.base) t
  let C' : (completedAt v.base) →+* W := C.codRestrict _ fun x => (fun _ _ => reads_C x)
  have wk (x) : fl.wrap (algebraMap (completedAt v.base) Y x) = C' x := Subtype.ext (θk x)
  have wt : fl.wrap Y.t = waterX (completedAt v.base) t := Subtype.ext θt
  obtain ⟨φ,hφ,-⟩ := c.flow (σ := C'.comp σ) (x := C' h * (waterX (completedAt v.base) t) ^ (d:ℕ))
    (fl.wrap.comp g) (fun z => by rw [RingHom.comp_apply,k,wk]; rfl)
    (by rw [RingHom.comp_apply,s,map_mul,wk,map_pow,wt])
    (by rw [RingHom.comp_apply,u]; exact wt) (fun _ => waterX_unit t)
  refine ⟨W.subtype.comp φ, ?_, fun z => (φ z).property⟩
  have hh := hφ.map W.subtype
  rw [map_mul,map_pow] at hh
  exact hh

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
