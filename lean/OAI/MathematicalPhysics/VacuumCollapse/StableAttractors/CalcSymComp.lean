module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Composition of symbols

Main tools: `Sym.comp` transports symbol bounds through a map that
`Fits` the given costs. Also with compatible masks (`Sym.comp_mask`),
and likewise for `Drift`, `Fits`. For a smooth postcomposition at
a `Safe` point, `Sym.smooth`. Concrete examples include inversion,
exponentials, etc.; see also `Drift.phase`.

Shared ingredient with `Drift.comp_tail` (bound after removing the
top-derivative term): `term_bound` estimates a single term of the
recursive chain rule `pds_comp_snoc`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι κ γ : Type}

@[instance_reducible]
def Axes.ofBasis [FiniteDimensional ℝ E] (b : Module.Basis ι ℝ E) : Axes E ι where
  vec := b
  coord i := LinearMap.toContinuousLinearMap (b.coord i)
  ext := b.ext_elem
  self i := by change b.repr (b i) i = 1; simp
  ne {i j} h := by change b.repr (b j) i = 0; simp [h]

variable [Axes E ι]

theorem Axes.finiteDimensional [Fintype ι] : FiniteDimensional ℝ E :=
  Module.Finite.equiv (repr E).symm.toLinearEquiv

namespace Gauge

variable [Axes F κ]

/-- `Fits` from cost `c` into cost `d`: for each target coordinate `j`,
that component scaled by `d j` has unit-size `Drift` at costs `c` (and
we ask regularity of the whole unscaled map). Robust to zero costs. -/
structure Fits (P : Gauge) (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (d : ℋ (κ → ℝ)) (m : Mask ι := ⊤) : Prop where
  uc : UCAt k f x
  bound (w : List ι) (j : κ) (_ : w ≠ []) (_ : w.length ≤ k)
      (_ : w ∈ m := by exact True.intro) :
    P.Dom (d j * Axes.coord j (pds w f x)) (w.map c).prod

variable {P : Gauge} {k l : ℕ∞} {n : ℕ} {f : ℋ (E → F)} {x : ℋ E}
  {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {m m' : Mask ι} {s : ℋ ℝ}

namespace Fits

theorem lower (hf : P.Fits k f x c d m) (h : l ≤ k) : P.Fits l f x c d m :=
  ⟨hf.uc.lower h, fun w j hn hw hm => hf.bound w j hn (hw.trans h) hm⟩

theorem mask (hf : P.Fits k f x c d m) (h : m' ≤ m) : P.Fits k f x c d m' :=
  ⟨hf.uc, fun w j hn hw hm => hf.bound w j hn hw (h hm)⟩

private theorem scaled_pd (hf : UCAt k f x) (j : κ) (w : List ι) (hw : w.length ≤ k) :
    Ev (pds w (fun y => d j * Axes.coord j (f y)) x = d j * Axes.coord j (pds w f x)) :=
  (hf _ hw).mono fun h => pds_clm (d j • Axes.coord j) w h

theorem scaled (hf : P.Fits k f x c d m) (j : κ) :
    P.Drift k (fun y => d j * Axes.coord j (f y)) x c 1 m := by
  refine ⟨hf.uc.clm (d j • Axes.coord j), fun w hn hw hm => ?_⟩
  simp_rw [one_mul]
  exact (hf.bound w j hn hw hm).congr ((scaled_pd hf.uc j w hw).mono fun h => h.symm)

theorem of_scaled (hf : UCAt k f x)
    (h : ∀ j : κ, P.Drift k (fun y => d j * Axes.coord j (f y)) x c 1 m) :
    P.Fits k f x c d m := by
  refine ⟨hf, fun w j hn hw hm => ?_⟩
  simpa only [one_mul] using ((h j).bound w hn hw hm).congr (scaled_pd hf j w hw)

theorem of_coord [Fintype κ]
    (hf : ∀ j : κ, ∃ t : ℋ ℝ, P.Drift k (fun y => Axes.coord j (f y)) x c t m ∧
      P.Dom (d j * t) 1) :
    P.Fits k f x c d m := by
  have hu : UCAt k (fun y => Axes.repr F (f y)) x :=
    UCAt.pi fun j => by obtain ⟨_, hj, _⟩ := hf j; exact hj.uc
  have hu' : UCAt k f x := by simpa using hu.clm (Axes.repr F).symm.toContinuousLinearMap
  refine ⟨hu', fun w j hn hw hm => ?_⟩
  obtain ⟨t, hj, ht⟩ := hf j
  have hb := (hj.bound w hn hw hm).congr ((hu' _ hw).mono fun h => pds_clm _ w h)
  apply (hb.mul_left _).trans
  simpa only [← mul_assoc, one_mul] using ht.mul_right (w.map c).prod

theorem of_inv [Fintype κ]
    (hf : ∀ j : κ, P.Drift k (fun y => Axes.coord j (f y)) x c (d j)⁻¹ m) :
    P.Fits k f x c d m := by
  refine of_coord fun j => ⟨_, hf j, Dom.of_le (Ev.all ?_)⟩
  intro
  by_cases hz : d j = 0
  · simp [hz]
  · rw [mul_inv_cancel₀ hz]; exact le_rfl

theorem prodMk {J : Type} [Axes G J] {g : ℋ (E → G)} {e : ℋ (J → ℝ)}
    (hf : P.Fits k f x c d m) (hg : P.Fits k g x c e m) :
    P.Fits k (fun y => (f y, g y)) x c (Sum.elim d e) m := by
  refine of_scaled (hf.uc.prod hg.uc) ?_
  rintro (j|j)
  · exact hf.scaled j
  · exact hg.scaled j

theorem const (a : ℋ F) : P.Fits k (fun _ => a) x c d m :=
  of_scaled (UCAt.const a) fun _ => Drift.const _

theorem of_linear (L : ℋ (E →L[ℝ] F))
    (h : ∀ (i : ι) (j : κ), P.Dom (d j * Axes.coord j (L (axis E i))) (c i)) :
    P.Fits k (fun y => L y) x c d m :=
  of_scaled (UCAt.of_ev (Ev.all L.contDiff.contDiffAt)) fun j =>
    Drift.of_linear ((d j • Axes.coord j).comp L) <| fun i =>
      (h i j).congr_right (Ev.all (one_mul _).symm)

theorem id : P.Fits k (fun y => y) x c c m := by
  classical
  refine of_linear (.id ℝ E) fun i j => ?_
  by_cases e : j = i
  · subst j; simpa using Dom.refl
  · simpa [e] using Dom.zero

end Fits

theorem Drift.fits (hf : P.Drift k f x c s m) (hs : ∀ j, P.Dom (d j * s) 1) :
    P.Fits k f x c d m := by
  refine ⟨hf.uc, fun w j hn hw hm => ?_⟩
  apply (((hf.bound w hn hw hm).clm (Axes.coord j)).mul_left _).trans
  simpa only [← mul_assoc, one_mul] using (hs j).mul_right (w.map c).prod

theorem Drift.fits_one (hf : P.Drift k f x c 1 m) : P.Fits k f x c (fun _ => 1) m :=
  hf.fits fun _ => by simpa using Dom.refl

variable {g : ℋ (F → G)} {a : ι → Option γ} {b : κ → Option γ} {p : Mask γ}

/-- Tagged dependencies to transport a derivative mask `p` via tags:
each tagged target coordinate depends, to first order on a neighborhood,
only on inputs of the same tag. -/
def Tied (a : ι → Option γ) (b : κ → Option γ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  ∀ i j, b j ≠ none → a i ≠ b j → Ev (∀ᶠ y in 𝓝 x, Axes.coord j (pd i f y) = 0)

private theorem mismatch (hf : UCAt k f x) (ht : Tied a b f x)
    (u : List ι) (i : ι) (j : κ) (hu : (u ++ [i]).length ≤ k)
    (h₁ : b j ≠ none) (h₂ : a i ≠ b j) :
    Ev (Axes.coord j (pds (u ++ [i]) f x) = 0) := by
  evt [hf _ hu, ht i j h₁ h₂] with hf he
  change (fun y => Axes.coord j (pd i f y)) =ᶠ[𝓝 x] (fun _ => 0) at he
  rw [pds_snoc, ← pds_clm _ _ (hf.pd i (by simp)), pds_congr _ he]
  simp

private theorem term_bound (hg : P.Drift (n + 1) g (f x) d s (p.via b))
    (hf : P.Fits l f x c d (p.via a)) (hl : n ≤ l) (ht : Tied a b f x)
    (ih : ∀ {q : Mask γ} {g : ℋ (F → G)} {s : ℋ ℝ},
      P.Drift n g (f x) d s (q.via b) → P.Fits n f x c d (q.via a) →
      P.Drift n (g ∘ f) x c s (q.via a))
    {w u v : List ι} {i : ι} (j : κ) (hp : (u ++ v).Perm w)
    (hm : w ++ [i] ∈ p.via a) (hw : w.length ≤ n) (hu : (u ++ [i]).length ≤ l) :
    P.Dom (Axes.coord j (pds (u ++ [i]) f x) • pds v (pd j g ∘ f) x)
      (s * ((w ++ [i]).map c).prod) := by
  -- Either the term is zero, or the mask allows us to apply the
  -- induction hypothesis to the second factor.
  by_cases bad : b j ≠ none ∧ a i ≠ b j
  · apply Dom.zero.congr
    evt [mismatch hf.uc ht u i j hu bad.1 bad.2] with h
    rw [h, zero_smul]
  have hm' := (p.via a).perm (hp.symm.append_right _) hm
  have mv := (p.via a).sub ((List.sublist_append_right _ _).append (.refl _)) hm'
  have mi : [i].filterMap a ∈ p :=
    (p.via a).sub (List.sublist_append_right _ _) mv
  -- new mask: we've spent an i-derivative, paying for a j-derivative
  let q := p.after _ mi
  have mv' : v ∈ q.via a := by
    rw [Mask.mem_via, List.filterMap_append] at mv
    exact mv
  have hg' : P.Sym n (pd j g) (f x) d (s * d j) (q.via b) := by
    refine hg.pd_mask j le_rfl fun z hz => ?_
    rw [Mask.mem_via, List.filterMap_append]
    apply p.sub _ (show _ ++ _ ∈ p from hz)
    refine (List.Sublist.refl _).append ?_
    cases e : b j with
    | none => simp [e]
    | some tag =>
      have h : a i = b j := by
        by_contra h
        exact bad ⟨by simp [e], h⟩
      simp [h, e]
  have hf' : P.Fits n f x c d (q.via a) :=
    (hf.lower hl).mask fun _ h => p.after_le mi h
  rw [← hp.length_eq, List.length_append] at hw
  have hv : (v.length : ℕ∞) ≤ n := Nat.cast_le.mpr (by omega)
  have B := ((ih hg'.drift hf').sym hg'.val).bound v hv mv'
  have mu := (p.via a).sub ((List.sublist_append_left _ _).append (.refl _)) hm'
  have A := hf.bound _ j (by simp) hu mu
  -- Target cost d j transfers from B to A
  apply (Dom.refl.smul B).trans
  refine ((A.mul_left (s * (v.map c).prod)).congr (Ev.all ?_)).congr_right (Ev.all ?_)
  · intro; rw [← mul_assoc, mul_comm _ (Axes.coord _ _), mul_right_comm s]
  · intro
    rw [List.map_append, List.prod_append, List.map_append, List.prod_append,
      ← (hp.map c).prod_eq, List.map_append, List.prod_append]
    rw [mul_assoc, mul_left_comm (List.prod _), mul_assoc]

section Composition
variable [Fintype κ]

private theorem drift_comp_fin (ht : Tied a b f x)
    (hg : P.Drift n g (f x) d s (p.via b)) (hf : P.Fits n f x c d (p.via a)) :
    P.Drift n (g ∘ f) x c s (p.via a) := by
  induction n generalizing p g s with
  | zero =>
    refine ⟨hg.uc.comp hf.uc, fun w hn hw => ?_⟩
    simp [hn] at hw
  | succ n ih =>
    rw [Nat.cast_succ] at *
    refine ⟨hg.uc.comp hf.uc, fun w hn hw hm => ?_⟩
    induction w using List.reverseRecOn with
    | nil => contradiction
    | append_singleton w i _ =>
      refine Dom.congr ?_ (((hg.uc _ hw).and (hf.uc _ hw)).mono fun h =>
        (pds_comp_snoc w i h.1 h.2).symm)
      have hw' : w.length ≤ n := by
        rw [← Nat.cast_succ, Nat.cast_le] at hw
        simpa using hw
      refine Dom.sum _ fun j _ => Dom.list_sum _ fun z hz => ?_
      refine term_bound hg hf (by simp) ht (fun hg hf => ih hg hf) j
        (splits_perm hz) hm hw' ?_
      rw [← (splits_perm hz).length_eq, List.length_append] at hw'
      rw [← Nat.cast_succ, Nat.cast_le, List.length_append]
      exact Nat.succ_le_succ ((Nat.le_add_right ..).trans hw')

theorem Drift.comp_tail_mask
    (hg : P.Drift (n + 1) g (f x) d s (p.via b))
    (hu : UCAt (n + 1) f x) (hf : P.Fits n f x c d (p.via a)) (ht : Tied a b f x)
    (w : List ι) (hw : w.length = n + 1) (hm : w ∈ p.via a) :
    P.Dom (pds w (g ∘ f) x - fderiv ℝ g (f x) (pds w f x)) (s * (w.map c).prod) := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w i _ =>
    have hw' : ((w ++ [i]).length : ℕ∞) ≤ n + 1 := by rw [hw, Nat.cast_add, Nat.cast_one]
    refine Dom.congr ?_ (((hg.uc _ hw').and (hu _ hw')).mono fun h =>
      (pds_comp_tail w i h.1 h.2).symm)
    have hw : w.length = n := by simpa using hw
    refine Dom.sum _ fun j _ => Dom.list_sum _ fun z hz => ?_
    obtain ⟨hp, hn⟩ := splits_tail hz
    refine term_bound hg hf le_rfl ht (fun hg hf => drift_comp_fin ht hg hf)
      j hp hm hw.le ?_
    rw [Nat.cast_le, List.length_append, ← hw, ← hp.length_eq, List.length_append]
    exact Nat.add_le_add_left (List.length_pos_iff.mpr hn) _

theorem Drift.comp_mask (hg : P.Drift k g (f x) d s (p.via b))
    (hf : P.Fits k f x c d (p.via a)) (ht : Tied a b f x) :
    P.Drift k (g ∘ f) x c s (p.via a) :=
  of_fin fun _ hn => drift_comp_fin ht (hg.lower hn) (hf.lower hn)

theorem Sym.comp_mask (hg : P.Sym k g (f x) d s (p.via b))
    (hf : P.Fits k f x c d (p.via a)) (ht : Tied a b f x) :
    P.Sym k (g ∘ f) x c s (p.via a) :=
  (hg.drift.comp_mask hf ht).sym hg.val

theorem Fits.comp_mask {J : Type} [Axes G J] {e : ℋ (J → ℝ)}
    (hg : P.Fits k g (f x) d e (p.via b))
    (hf : P.Fits k f x c d (p.via a)) (ht : Tied a b f x) :
    P.Fits k (g ∘ f) x c e (p.via a) :=
  of_scaled (hg.uc.comp hf.uc) fun j => (hg.scaled j).comp_mask hf ht

private theorem via_id : m.via some = m := by
  ext; simp [Mask.mem_via]

theorem Drift.comp (hg : P.Drift k g (f x) d s)
    (hf : P.Fits k f x c d m) : P.Drift k (g ∘ f) x c s m := by
  rw [← via_id (m := m)] at hf ⊢
  exact (hg.mask le_top).comp_mask (b := fun _ => none) hf
    (fun _ _ h => (h rfl).elim)

theorem Sym.comp (hg : P.Sym k g (f x) d s)
    (hf : P.Fits k f x c d m) : P.Sym k (g ∘ f) x c s m :=
  (hg.drift.comp hf).sym hg.val

theorem Fits.comp {J : Type} [Axes G J] {e : ℋ (J → ℝ)} (hg : P.Fits k g (f x) d e)
    (hf : P.Fits k f x c d m) : P.Fits k (g ∘ f) x c e m :=
  of_scaled (hg.uc.comp hf.uc) fun j => (hg.scaled j).comp hf

theorem Drift.comp_tail (hg : P.Drift (n + 1) g (f x) d s)
    (hu : UCAt (n + 1) f x) (hf : P.Fits n f x c d m)
    (w : List ι) (hw : w.length = n + 1) (hm : w ∈ m := by exact True.intro) :
    P.Dom (pds w (g ∘ f) x - fderiv ℝ g (f x) (pds w f x)) (s * (w.map c).prod) := by
  rw [← via_id (m := m)] at hf hm
  exact (hg.mask le_top).comp_tail_mask (b := fun _ => none) hu hf
    (fun _ _ h => (h rfl).elim) w hw hm

end Composition

omit [Axes F κ] in
theorem Safe.sym {S : Set E} (hx : P.Safe S x) {f : E → F} (hf : COn k f S) :
    P.Sym k f x (fun _ => 1) 1 := by
  refine ⟨UCAt.of_ev (hx.mem.mono fun hi => hf _ hi), fun w hw _ => ?_⟩
  simpa using hx.dom_of_continuousOn (hf.pds (l := 0) w (by simpa)).continuousOn

omit [Axes F κ] in
theorem Drift.smooth [FiniteDimensional ℝ F] (hf : P.Drift k f x c 1 m)
    {g : F → G} {S : Set F} (hg : COn k g S) (hs : P.Safe S (f x)) :
    P.Sym k (fun y => g (f y)) x c 1 m := by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  exact (hs.sym hg).comp hf.fits_one

omit [Axes F κ] in
theorem Sym.smooth [FiniteDimensional ℝ F] (hf : P.Sym k f x c 1 m)
    {g : F → G} {S : Set F} (hg : COn k g S) (hs : P.Safe S (f x)) :
    P.Sym k (fun y => g (f y)) x c 1 m :=
  hf.drift.smooth hg hs

omit [Axes F κ] in
theorem Drift.smooth_at [FiniteDimensional ℝ F] (hf : P.Drift k f x c 1 m)
    {g : F → G} {a : F} (hg : CAt k g a) (ha : Ev (f x = a)) :
    P.Sym k (fun y => g (f y)) x c 1 m :=
  hf.smooth (S := {a}) (by rintro _ rfl; exact hg)
    (Safe.of_compact isCompact_singleton ha)

omit [Axes F κ] in
theorem Drift.center (hf : P.Drift k f x c s m) :
    P.Sym k (fun y => f y - f x) x c s m :=
  (hf.sub (Drift.const (f x))).sym (by simpa using Dom.zero)

section Field
variable {A : Type} [NormedField A] [NormedAlgebra ℝ A] {f : ℋ (E → A)}

theorem Drift.ratio (hf : P.Drift k f x c s m) (h : P.Dom s ‖f x‖)
    (hn : Ev (f x ≠ 0)) :
    P.Sym k (fun y => f y / f x) x c 1 m := by
  have hs := (hf.mono h).sym Dom.self_norm
  have hi : P.Dom (f x)⁻¹ ‖f x‖⁻¹ := by simpa using Dom.self_norm (x := (f x)⁻¹)
  simp_rw [div_eq_mul_inv]
  exact (hs.mul (Sym.const hi)).mono <| Dom.refl.congr_right <|
    hn.mono fun h => mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)

variable [FiniteDimensional ℝ A]

theorem Sym.inv (hf : P.Sym k f x c s m) (h : P.Dom s ‖f x‖)
    (hn : Ev (f x ≠ 0)) :
    P.Sym k (fun y => (f y)⁻¹) x c s⁻¹ m := by
  have hr := (hf.drift.ratio h hn).drift.smooth_at
    (contDiffAt_inv ℝ (one_ne_zero (α := A))) (hn.mono fun h => div_self h)
  have hs : Ev (s ≠ 0) := hf.val.norm.ne_of_ne (hn.mono fun h => norm_ne_zero_iff.mpr h)
  have hi : P.Dom (f x)⁻¹ s⁻¹ := Dom.of_norm (by simpa using h.inv_real hs)
  have hh := hr.mul (Sym.const hi)
  simp only [one_mul] at hh
  apply hh.congr
  exact hn.mono fun h => Eventually.of_forall fun y => by
    change _ = (_ / _)⁻¹ * _
    rw [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem Sym.div {g : ℋ (E → A)} {t : ℋ ℝ} (hf : P.Sym k f x c s m)
    (hg : P.Sym k g x c t m) (h : P.Dom t ‖g x‖) (hn : Ev (g x ≠ 0)) :
    P.Sym k (fun y => f y / g y) x c (s / t) m := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h hn)
end Field

theorem Drift.exp {f : ℋ (E → ℝ)} (hf : P.Drift k f x c 1 m)
    (h : P.Dom (Real.exp (f x)) s) :
    P.Sym k (fun y => Real.exp (f y)) x c s m := by
  have he := hf.center.drift.smooth_at contDiffAt_id.exp (Ev.all (sub_self _))
  simpa [← Real.exp_add] using he.mul (Sym.const h)

theorem Drift.cexp {f : ℋ (E → ℂ)} (hf : P.Drift k f x c 1 m)
    (h : P.Dom (Complex.exp (f x)) s) :
    P.Sym k (fun y => Complex.exp (f y)) x c s m := by
  have := Complex.basisOneI.finiteDimensional_of_finite
  have he := hf.center.drift.smooth_at contDiffAt_id.cexp (Ev.all (sub_self _))
  simpa [← Complex.exp_add] using he.mul (Sym.const h)

variable {f : ℋ (E → ℝ)}

theorem Drift.phase (hf : P.Drift k f x c 1 m) :
    P.Sym k (fun y => Complex.exp (f y * Complex.I)) x c 1 m :=
  (hf.clm ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I |>.comp Complex.ofRealCLM)).cexp
    (Dom.self_norm.congr_right (Ev.all (Complex.norm_exp_ofReal_mul_I _)))

theorem Drift.log (hf : P.Drift k f x c s m) (h : P.Dom s (f x))
    (hn : Ev (f x ≠ 0)) :
    P.Drift k (fun y => Real.log (f y)) x c 1 m := by
  have u := (hf.ratio h.abs_right hn).drift.smooth_at
    (Real.contDiffAt_log.mpr one_ne_zero) (hn.mono fun h => div_self h)
  refine (u.drift.add (.const (Real.log (f x)))).congr ?_
  evt [hn, hf.uc.continuous] with h hc
  filter_upwards [hc.eventually_ne h] with y hy
  rw [Real.log_div hy h, sub_add_cancel]

theorem Drift.rpow (hf : P.Drift k f x c s m) (h : P.Dom s (f x))
    (hp : Ev (0 < f x)) (r : ℝ) :
    P.Sym k (fun y => f y ^ r) x c (f x ^ r) m := by
  have g := (hf.log h (hp.mono fun h => h.ne')).clm ((ContinuousLinearMap.mul ℝ ℝ).flip r)
  refine (g.exp (Dom.refl.congr_right ?_)).congr ?_
  · exact hp.mono fun h => (Real.rpow_def_of_pos h r).symm
  evt [hp, hf.uc.continuous] with hp hc
  exact (hc.eventually (lt_mem_nhds hp)).mono fun _ hy => Real.rpow_def_of_pos hy r

theorem Drift.sqrt (hf : P.Drift k f x c s m) (h : P.Dom s (f x))
    (hp : Ev (0 < f x)) :
    P.Sym k (fun y => Real.sqrt (f y)) x c (Real.sqrt (f x)) m := by
  simpa only [Real.sqrt_eq_rpow] using hf.rpow h hp (1/2)

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
