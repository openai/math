module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Local calculus of layers

For oscillatory profiles and equation errors of the PRS focus construction.
Work locally in a normalized position variable x, uniformly in a fast angle θ.
Use two simultaneous meanings of expansion in the auxiliary variable b:

* genuine power-log expansion, to every standard order, in the limit as b → 0,
* accuracy **at** the inverse frequency scale a (including all x and θ jets).

The leading coefficients read by `cf` are well-behaved in x (and θ), without
taking a single x derivative under that limit. A weight `wt` permits relative
estimates, e.g., including decay of waves or accuracy when comparing histories.

Operations: finite shifts, products, smooth substitution. Substitution requires
leading input static (b- and θ-independent), with all variations starting at
positive order; this keeps the log and angle dependence polynomial. We prove it
via closure at each depth of expansion, gaining one order in residuals via a
chord. Thus, no high-order Taylor combinatorics.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open scoped Ultra.Grow

open Ultra Stab.Laser Filter
open scoped Topology FastInstances FastInstances.Normed

variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Regular coefficient, arguments: log-parameter then pair (position, angle). -/
public structure Flake (ω : Scale) (y : Hy X) (wt : Hy ℝ) (p : Hy (ℝ → X × ℝ → E)) : Prop where
  poly : ∃ d, Ev (∀ᶠ x in 𝓝 y, ∀ θ, P1 d (fun l => p l (x, θ)))
  trig : ∃ d, Ev (∀ᶠ x in 𝓝 y, ∀ l, Trig d (fun θ => p l (x, θ)))
  sj {l : Hy ℝ} (hl : l ≲[ω.sub] 1) (θ : Hy ℝ) :
    SmoothJetAt ω.sub wt (p l) (y, θ)

/-- Order estimate in both senses. -/
structure Dust (ω : Scale) (y : Hy X) (wt : Hy ℝ) (m : ℕ) (f : Hy (ℝ → X × ℝ → E)) : Prop where
  weak : Ev (∀ᶠ x in 𝓝 y, ∀ θ, Weak m (fun b => f b (x, θ)))
  eval (θ : Hy ℝ) : SmoothJetAt ω.sub (wt * ω.a ^ m) (f ω.a) (y, θ)

/-- Expansion to one depth. Error order m + d. -/
inductive Batch (ω : Scale) (y : Hy X) (wt : Hy ℝ) (m d : ℕ) :
    Hy (ℝ → X × ℝ → E) → Prop
  | single {p : Hy (ℝ → X × ℝ → E)} {i : ℕ} (hi : m ≤ i) (hp : Flake ω y wt p) :
      Batch ω (@y) (@wt) m d (fun b x => b ^ i • p (Real.log b) x)
  | err {f : Hy (ℝ → X × ℝ → E)} (he : Dust ω y wt (m + d) f) : Batch ω (@y) (@wt) m d f
  | add {f g : Hy (ℝ → X × ℝ → E)} (hf : Batch ω (@y) (@wt) m d f) (hg : Batch ω (@y) (@wt) m d g) :
      Batch ω (@y) (@wt) m d (fun b x => f b x + g b x)

/-- Weighted power-log expansion, starting at order m. -/
public def Layers (ω : Scale) (y : Hy X) (wt : Hy ℝ) (m : ℕ) (f : Hy (ℝ → X × ℝ → E)) : Prop :=
  ∀ d, Batch ω (@y) (@wt) m d f

/-- Leading static term plus positive-order expansion. -/
public structure Stem (ω : Scale) (y : Hy X) (z : Hy (X → E)) (f : Hy (ℝ → X × ℝ → E)) : Prop where
  static : SmoothJetAt ω.sub 1 z y
  residual : Layers ω y 1 1 (fun b x => f b x - z x.1)

variable {ω : Scale} {y : Hy X} {wt v : Hy ℝ} {m n d : ℕ}
  {f g : Hy (ℝ → X × ℝ → E)} {h : Hy (ℝ → X × ℝ → F)}

/-! ## Coefficient rules -/

namespace Flake

public lemma zero : Flake ω y wt (fun _ _ => (0 : E)) where
  poly := ⟨0, .of_forall (.of_forall fun _ _ => .zero)⟩
  trig := ⟨0, .of_forall (.of_forall fun _ _ => .zero)⟩
  sj _ _ := .zero

public lemma congr (hf : Flake ω y wt f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ l, f l (x, θ) = g l (x, θ))) :
    Flake ω y wt g where
  poly := hf.poly.imp fun _ hp => (hp.and he).mono fun ⟨h, e⟩ =>
    (h.and e).mono fun _ ⟨h, e⟩ θ => (h θ).congr (e θ)
  trig := hf.trig.imp fun _ hp => (hp.and he).mono fun ⟨h, e⟩ =>
    (h.and e).mono fun _ ⟨h, e⟩ l => (h l).congr fun θ => e θ l
  sj {l} hl θ := (hf.sj hl θ).congr (he.mono fun e =>
    (continuousAt_fst.eventually e).mono fun x h => (h x.2 l).symm)

public lemma add (hf : Flake ω y wt f) (hg : Flake ω y wt g) :
    Flake ω y wt (fun l x => f l x + g l x) where
  poly := by
    obtain ⟨d, hd⟩ := hf.poly
    obtain ⟨e, he⟩ := hg.poly
    exact ⟨max d e, (hd.and he).mono fun ⟨h, g⟩ =>
      (h.and g).mono fun _ ⟨h, g⟩ θ =>
        ((h θ).mono (le_max_left ..)).add ((g θ).mono (le_max_right ..))⟩
  trig := by
    obtain ⟨d, hd⟩ := hf.trig
    obtain ⟨e, he⟩ := hg.trig
    exact ⟨max d e, (hd.and he).mono fun ⟨h, g⟩ =>
      (h.and g).mono fun _ ⟨h, g⟩ l =>
        ((h l).mono (le_max_left ..)).add ((g l).mono (le_max_right ..))⟩
  sj hl θ := (hf.sj hl θ).add (hg.sj hl θ)

public lemma grow (hf : Flake ω y wt f) (hv : wt ≲[ω.sub] v) :
    Flake ω y v f :=
  {hf with sj := fun hl θ => (hf.sj hl θ).mono hv}

public lemma bilinear (hf : Flake ω y wt f) (hh : Flake ω y v h)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Flake ω y (wt * v) (fun l x => L (f l x) (h l x)) where
  poly := by
    obtain ⟨d, hd⟩ := hf.poly
    obtain ⟨e, he⟩ := hh.poly
    exact ⟨d + e, (hd.and he).mono fun ⟨a, b⟩ =>
      (a.and b).mono fun _ ⟨a, b⟩ θ => (a θ).bilinear (b θ)
        ((ContinuousLinearMap.coeLM ℝ).comp L.toLinearMap)⟩
  trig := by
    obtain ⟨d, hd⟩ := hf.trig
    obtain ⟨e, he⟩ := hh.trig
    exact ⟨d + e, (hd.and he).mono fun ⟨a, b⟩ =>
      (a.and b).mono fun _ ⟨a, b⟩ l => (a l).map₂ (b l)
        ((ContinuousLinearMap.coeLM ℝ).comp L.toLinearMap)⟩
  sj hl θ := (hf.sj hl θ).bilinear L (hh.sj hl θ)

public lemma basic {a : Hy (X × ℝ → E)}
    (ht : ∃ d, Ev (∀ᶠ x in 𝓝 y, Trig d (fun θ => a (x, θ))))
    (hs : ∀ θ : Hy ℝ, SmoothJetAt ω.sub wt a (y, θ)) :
    Flake ω y wt (fun _ => a) where
  poly := ⟨0, .of_forall (.of_forall fun _ _ => .const _)⟩
  trig := ht.imp fun _ h => h.mono fun h => h.mono fun _ e _ => e
  sj _ θ := hs θ

public lemma of_poly {p : ℝ → ℝ} (hp : P1 d p) :
    Flake ω y 1 (fun l _ => p l) where
  poly := ⟨d, .of_forall (.of_forall fun _ _ => hp)⟩
  trig := ⟨0, .of_forall (.of_forall fun _ _ => .const _)⟩
  sj hl θ := by
    obtain ⟨c, hc⟩ := hp
    simp only [hc]
    exact .sum (f := fun i _ => _ ^ i • c i) fun i _ =>
      .const (by simp only [smul_eq_mul]; ugrow [hl, hl.pow i])

end Flake

public lemma costLog (ω : Scale) : Real.log ω.a ≲[ω.sub] 1 := by
  have h : Ev (Real.log ω.a = (-1/4) * Real.log ω.K) :=
    ω.K_pos.mono fun hp => Real.log_rpow hp _
  ugrow [h, ω.log_slim.1.mono ω.slim_le]

namespace Dust
open scoped Ultra.JGrow

lemma single (hf : Flake ω y wt f) :
    Dust ω y wt m (fun b x => b ^ m • f (Real.log b) x) where
  weak := by
    obtain ⟨d, hd⟩ := hf.poly
    exact hd.mono fun h => h.mono fun _ hx θ => (Trace.monomial m (hx θ)).weak
  eval θ := by jgrow [hf.sj (costLog ω) θ]

lemma mono (hf : Dust ω y wt m f) (hn : n ≤ m) (hv : wt ≲[ω.sub] v) :
    Dust ω y v n f where
  weak := hf.weak.mono fun h => h.mono fun _ hx θ => (hx θ).mono hn
  eval θ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    have ha : ω.a ≲[ω.sub] 1 := by ugrow [ω.a_sub]
    have hr : ω.a ^ r ≲[ω.sub] 1 := by simpa only [one_pow] using ha.pow r
    exact (hf.eval θ).mono (by simp only [pow_add]; ugrow [hv, hr])

lemma add (hf : Dust ω y wt m f) (hg : Dust ω y wt m g) :
    Dust ω y wt m (fun b x => f b x + g b x) where
  weak := (hf.weak.and hg.weak).mono fun ⟨a, b⟩ =>
    (a.and b).mono fun _ ⟨a, b⟩ θ => (a θ).add (b θ)
  eval θ := (hf.eval θ).add (hg.eval θ)

lemma bilinear (hf : Dust ω y wt m f) (hh : Dust ω y v n h)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Dust ω y (wt * v) (m + n) (fun b x => L (f b x) (h b x)) where
  weak := (hf.weak.and hh.weak).mono fun ⟨a, b⟩ =>
    (a.and b).mono fun _ ⟨a, b⟩ θ => (a θ).bilinear (b θ) L
  eval θ := by
    exact ((hf.eval θ).bilinear L (hh.eval θ)).mono (by simp only [pow_add]; ugrow [])

end Dust

/-! ## Series rules -/

namespace Batch

lemma mono_depth (hf : Batch ω y wt m d (@f)) {k : ℕ} (hn : n ≤ m)
    (hk : n + k ≤ m + d) (hv : wt ≲[ω.sub] v) : Batch ω y v n k f := by
  induction hf with
  | single hi hp => exact .single (hn.trans hi) (hp.grow hv)
  | err he => exact .err (he.mono hk hv)
  | add _ _ i j => exact i.add j

lemma dust (hf : Batch ω y wt m d (@f)) : Dust ω y wt m f := by
  induction hf with
  | single hi hp => exact (Dust.single hp).mono hi .rfl
  | err he => exact he.mono (Nat.le_add_right ..) .rfl
  | add _ _ i j => exact i.add j

lemma zero : Batch ω y wt m d (fun _ _ => (0 : E)) :=
  .err ⟨.of_forall (.of_forall fun _ _ => .zero), fun _ => .zero⟩

lemma replace (hf : Batch ω y wt m d f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ, (fun b => f b (x, θ)) =ᶠ[𝓝[≠] 0] fun b => g b (x, θ)))
    (ha : ∀ θ : Hy ℝ, Ev (f ω.a =ᶠ[𝓝 (y, θ)] g ω.a)) :
    Batch ω y wt m d g := by
  have hz : Batch ω y wt m d (fun b x => g b x - f b x) := by
    refine .err ⟨he.mono fun h => h.mono fun _ h θ => ?_, fun θ => ?_⟩
    · exact Weak.zero.congr ((h θ).mono fun _ e => (sub_eq_zero.mpr e.symm).symm)
    · exact JAt.zero.congr ((ha θ).mono fun h => h.mono fun _ e => sub_eq_zero.mpr e.symm)
  simpa only [sub_add_cancel] using hz.add hf

lemma congr (hf : Batch ω y wt m d f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ b, f b (x, θ) = g b (x, θ))) :
    Batch ω y wt m d g :=
  hf.replace (he.mono fun h => h.mono fun _ h θ => .of_forall (h θ))
    (fun _ => he.mono fun h => (continuousAt_fst.eventually h).mono fun x e => e x.2 _)

lemma bilinear (hf : Batch ω y wt m d (@f)) (hh : Batch ω y v n d (@h))
    (L : E →L[ℝ] F →L[ℝ] G) :
    Batch ω y (wt * v) (m + n) d (fun b x => L (f b x) (h b x)) := by
  induction hf with
  | add _ _ i j =>
    simp only [map_add, add_apply]
    exact i.add j
  | err he =>
    apply err
    rw [add_right_comm]
    exact he.bilinear hh.dust L
  | single hi hp =>
    induction hh with
    | add _ _ i j => simp only [map_add]; exact i.add j
    | err he =>
      apply err
      rw [add_assoc]
      exact ((Dust.single hp).mono hi .rfl).bilinear he L
    | single hj hq =>
      refine (single (Nat.add_le_add hi hj) (hp.bilinear hq L)).congr ?_
      refine .of_forall (.of_forall fun x θ b => ?_)
      rw [map_smul L, smul_apply, map_smul, smul_smul, pow_add]

/-! ## Reading off coefficients -/

variable [FiniteDimensional ℝ E]

lemma flake (hf : Batch ω y wt m d (@f)) (hn : n < m + d) :
    Flake ω y wt (fun l x => cf n (fun b => f b x) l) := by
  induction hf with
  | add _ _ i j => simp only [cf_add]; exact i.add j
  | err he =>
    exact Flake.zero.congr (he.weak.mono fun h => h.mono fun _ h θ l =>
      congrFun (cf_weak ((h θ).mono hn)).symm l)
  | @single p i _ hp =>
    obtain ⟨_, h⟩ := hp.poly
    by_cases hi : i = n
    · subst i
      exact hp.congr (h.mono fun h => h.mono fun _ h θ l =>
        congrFun (cf_monomial n (h θ)).symm l)
    · exact Flake.zero.congr (h.mono fun h => h.mono fun _ h θ l =>
        congrFun (cf_monomial_zero hi (h θ)).symm l)

lemma rem (hf : Batch ω y wt m d (@f)) {k : ℕ} (hn : n + k ≤ m + d) :
    Batch ω y wt n k (fun b x => f b x -
      ∑ i ∈ Finset.range n, b ^ i • cf i (fun b => f b x) (Real.log b)) := by
  induction hf with
  | add _ _ i j =>
    simpa only [cf_add, smul_add, Finset.sum_add_distrib, add_sub_add_comm] using i.add j
  | err he =>
    refine (.err (he.mono hn .rfl) : Batch _ _ _ _ _ _).congr ?_
    refine he.weak.mono fun h => h.mono fun _ h θ b => (sub_eq_self.mpr ?_).symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [cf_weak ((h θ).mono (by omega)), Pi.zero_apply, smul_zero]
  | @single p i _ hp =>
    obtain ⟨_, h⟩ := hp.poly
    rcases lt_or_ge i n with hi|hi
    · refine zero.congr (h.mono fun h => h.mono fun _ h θ b => ?_)
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi), cf_monomial i (h θ), sub_self]
      intro j _ hj
      rw [cf_monomial_zero hj.symm (h θ), Pi.zero_apply, smul_zero]
    · refine (single hi hp).congr (h.mono fun h => h.mono fun _ h θ b => (sub_eq_self.mpr ?_).symm)
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : i ≠ j := ((Finset.mem_range.mp hj).trans_le hi).ne'
      rw [cf_monomial_zero hne (h θ), Pi.zero_apply, smul_zero]

end Batch

/-! ## Layers API -/

public section

lemma sj_offset {b : Budget} (x : Hy E) :
    SmoothJetAt b 1 (fun y => y - x) x := by
  simp only [← neg_add_eq_sub]
  exact .comp_add_left _ (.id (by simp only [neg_add_cancel, norm_zero]; ugrow []))

namespace Layers

lemma weak (hf : Layers ω y wt m f) :
    Ev (∀ᶠ x in 𝓝 y, ∀ θ, Weak m (fun b => f b (x, θ))) :=
  (hf 0).dust.weak

lemma eval (hf : Layers ω y wt m f) (θ : Hy ℝ) :
    SmoothJetAt ω.sub (wt * ω.a ^ m) (f ω.a) (y, θ) :=
  (hf 0).dust.eval θ

lemma grow (hf : Layers ω y wt m f) (hv : wt ≲[ω.sub] v) :
    Layers ω y v m f :=
  fun d => (hf d).mono_depth le_rfl le_rfl hv

lemma mono (hf : Layers ω y wt m f) (hn : n ≤ m) :
    Layers ω y wt n f :=
  fun d => (hf d).mono_depth hn (by omega) .rfl

lemma replace (hf : Layers ω y wt m f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ, (fun b => f b (x, θ)) =ᶠ[𝓝[≠] 0] fun b => g b (x, θ)))
    (ha : ∀ θ : Hy ℝ, Ev (f ω.a =ᶠ[𝓝 (y, θ)] g ω.a)) :
    Layers ω y wt m g :=
  fun d => (hf d).replace he ha

lemma congr (hf : Layers ω y wt m f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ b, f b (x, θ) = g b (x, θ))) :
    Layers ω y wt m g :=
  fun d => (hf d).congr he

/-! ### Reading and cancellation -/

section
variable [FiniteDimensional ℝ E]

lemma flake (hf : Layers ω y wt m f) (n : ℕ) :
    Flake ω y wt (fun l x => cf n (fun b => f b x) l) :=
  (hf (n+1)).flake (by omega)

/-- Both expansion as b → 0 (apply `Layers.weak`) and
smooth-jet accuracy at a (apply `Layers.eval`). -/
lemma rem (hf : Layers ω y wt m f) (n : ℕ) :
    Layers ω y wt n (fun b x => f b x -
      ∑ i ∈ Finset.range n, b ^ i • cf i (fun b => f b x) (Real.log b)) :=
  fun d => (hf (n+d)).rem (by omega)

lemma bump (hf : Layers ω y wt m f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ i, i < n → cf i (fun b => f b (x, θ)) = 0)) :
    Layers ω y wt n f := by
  refine (hf.rem n).congr (he.mono fun h => h.mono fun _ h θ b => ?_)
  refine sub_eq_self.mpr (Finset.sum_eq_zero fun i hi => ?_)
  rw [h θ i (Finset.mem_range.mp hi), Pi.zero_apply, smul_zero]

lemma trace_at (hf : Layers ω y wt m f) (n : ℕ) :
    Ev (∀ᶠ x in 𝓝 y, ∀ θ,
      (∀ i < n, cf i (fun b => f b (x, θ)) = 0) →
      Trace n (fun b => f b (x, θ)) (cf n (fun b => f b (x, θ)))) := by
  obtain ⟨_, hp⟩ := (hf.flake n).poly
  filter_upwards [hp, (hf.rem (n+1)).weak] with i hp hw
  filter_upwards [hp, hw] with x hp hw
  intro θ he
  refine ⟨⟨_, hp θ⟩, (hw θ).congr' fun b => ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [he i (Finset.mem_range.mp hi), Pi.zero_apply, smul_zero]

lemma trace (hf : Layers ω y wt m f) :
    Ev (∀ᶠ x in 𝓝 y, ∀ θ, Trace m (fun b => f b (x, θ)) (cf m (fun b => f b (x, θ)))) :=
  ((hf.trace_at m).and hf.weak).mono fun ⟨t, w⟩ =>
    (t.and w).mono fun _ ⟨t, w⟩ θ => t θ fun _ hi => cf_weak ((w θ).mono hi)

end

/-! ### Building blocks -/

lemma zero : Layers ω y wt m (fun _ _ => (0 : E)) :=
  fun _ => .zero

lemma single (hf : Flake ω y wt f) :
    Layers ω y wt m (fun b x => b ^ m • f (Real.log b) x) :=
  fun _ => .single le_rfl hf

lemma monomial {p : ℝ → ℝ} {a : Hy (X × ℝ → E)} (hp : P1 d p)
    (ht : ∃ d, Ev (∀ᶠ x in 𝓝 y, Trig d (fun θ => a (x, θ))))
    (hs : ∀ θ : Hy ℝ, SmoothJetAt ω.sub wt a (y, θ)) :
    Layers ω y wt m (fun b x => b ^ m • p (Real.log b) • a x) :=
  single (by
    simpa only [one_mul] using (Flake.of_poly hp).bilinear (.basic ht hs)
      (ContinuousLinearMap.lsmul ℝ ℝ))

lemma basic {a : Hy (X × ℝ → E)}
    (ht : ∃ d, Ev (∀ᶠ x in 𝓝 y, Trig d (fun θ => a (x, θ))))
    (hs : ∀ θ : Hy ℝ, SmoothJetAt ω.sub wt a (y, θ)) :
    Layers ω y wt 0 (fun _ => a) := by
  simpa only [pow_zero, one_smul] using single (m := 0) (.basic ht hs)

lemma static {z : Hy (X → E)} (hz : SmoothJetAt ω.sub wt z y) :
    Layers ω y wt 0 (fun _ x => z x.1) :=
  basic ⟨0, .of_forall (.of_forall fun x => .const (z x))⟩
    (fun θ => JAt.comp_centered (f := Prod.fst) hz (sj_offset (y, θ)).fst)

lemma const {a : Hy E} (ha : ‖a‖ ≲[ω.sub] wt) :
    Layers ω y wt 0 (fun _ _ => a) :=
  static (.const ha)

/-! ### Algebra -/

lemma add (hf : Layers ω y wt m f) (hg : Layers ω y wt m g) :
    Layers ω y wt m (fun b x => f b x + g b x) :=
  fun d => (hf d).add (hg d)

lemma bilinear (hf : Layers ω y wt m f) (hh : Layers ω y v n h)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Layers ω y (wt * v) (m + n) (fun b x => L (f b x) (h b x)) :=
  fun d => (hf d).bilinear (hh d) L

lemma smul {f : Hy (ℝ → X × ℝ → ℝ)}
    (hf : Layers ω y wt m f) (hh : Layers ω y v n h) :
    Layers ω y (wt * v) (m + n) (fun b x => f b x • h b x) :=
  hf.bilinear hh (ContinuousLinearMap.lsmul ℝ ℝ)

lemma clm_apply {p : Hy (ℝ → X × ℝ → E →L[ℝ] F)}
    (hp : Layers ω y wt m p) (hf : Layers ω y v n f) :
    Layers ω y (wt * v) (m + n) (fun b x => p b x (f b x)) :=
  hp.bilinear hf (.id ℝ _)

lemma clm (hf : Layers ω y wt m f) (L : E →L[ℝ] F) :
    Layers ω y wt m (fun b x => L (f b x)) := by
  simpa only [one_mul, zero_add] using (const (a := L) (.const _)).clm_apply hf

lemma neg (hf : Layers ω y wt m f) :
    Layers ω y wt m (fun b x => -f b x) :=
  hf.clm (-ContinuousLinearMap.id ℝ _)

lemma sub (hf : Layers ω y wt m f) (hg : Layers ω y wt m g) :
    Layers ω y wt m (fun b x => f b x - g b x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma prodMk (hf : Layers ω y wt m f) (hh : Layers ω y wt m h) :
    Layers ω y wt m (fun b x => (f b x, h b x)) := by
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using
      (hf.clm (.inl ℝ E F)).add (hh.clm (.inr ℝ E F))

lemma sum {ι : Type*} {s : Finset ι} {p : Hy (ι → ℝ → X × ℝ → E)}
    (hp : ∀ i ∈ s, Layers ω y wt m (p i)) :
    Layers ω y wt m (fun b x => ∑ i ∈ s, p i b x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i (Finset.mem_insert_self ..)).add (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

lemma pi {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {p : Hy (ℝ → X × ℝ → ∀ i, V i)}
    (hp : ∀ i, Layers ω y wt m (fun b x => p b x i)) : Layers ω y wt m p := by
  classical
  have h : Layers ω y wt m (fun b x => ∑ i, (Pi.single i (p b x i) : ∀ i, V i)) :=
    sum (p := fun i b x => Pi.single i (p b x i)) fun i _ => (hp i).clm (.single ℝ _ i)
  simpa only [Finset.univ_sum_single] using h

end Layers

namespace Stem

variable {z z' : Hy (X → E)} {w : Hy (X → F)}

lemma layers (hf : Stem ω y z f) : Layers ω y 1 0 f := by
  simpa only [sub_add_cancel] using (hf.residual.mono (Nat.zero_le 1)).add (.static hf.static)

lemma of_static (hz : SmoothJetAt ω.sub 1 z y) : Stem ω y z (fun _ x => z x.1) :=
  ⟨hz, by simp only [sub_self]; exact .zero⟩

lemma of_layers (hf : Layers ω y 1 1 f) : Stem ω y (fun _ => 0) f :=
  ⟨.zero, by simpa only [sub_zero] using hf⟩

lemma prodMk (hf : Stem ω y z f) (hh : Stem ω y w h) :
    Stem ω y (fun x => (z x, w x)) (fun b x => (f b x, h b x)) :=
  ⟨hf.static.prodMk hh.static, hf.residual.prodMk hh.residual⟩

lemma clm (hf : Stem ω y z f) (L : E →L[ℝ] F) :
    Stem ω y (fun x => L (z x)) (fun b x => L (f b x)) :=
  ⟨hf.static.map L, by simpa only [map_sub] using hf.residual.clm L⟩

lemma add (hf : Stem ω y z f) (hg : Stem ω y z' g) :
    Stem ω y (fun x => z x + z' x) (fun b x => f b x + g b x) :=
  ⟨hf.static.add hg.static, by
    simp only [add_sub_add_comm]
    exact hf.residual.add hg.residual⟩

lemma congr (hf : Stem ω y z f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ b, f b (x, θ) = g b (x, θ)))
    (hz : Ev (z =ᶠ[𝓝 y] z')) :
    Stem ω y z' g where
  static := hf.static.congr (hz.mono fun h => h.symm)
  residual := hf.residual.congr ((he.and hz).mono fun ⟨h, z⟩ =>
    (h.and z).mono fun _ ⟨h, z⟩ θ b => congrArg₂ _ (h θ b) z)

lemma limit (hf : Stem ω y z f) :
    Ev (∀ᶠ x in 𝓝 y, ∀ θ, Tendsto (fun b => f b (x, θ)) (𝓝[≠] 0) (𝓝 (z x))) :=
  hf.residual.weak.mono fun h => h.mono fun _ h θ => (h θ).tendsto_of_sub

lemma eval (hf : Stem ω y z f) (θ : Hy ℝ) :
    SmoothJetAt ω.sub 1 (f ω.a) (y, θ) := by
  simpa using hf.layers.eval θ

lemma near (hf : Stem ω y z f) (θ : Hy ℝ) :
    ‖f ω.a (y, θ) - z y‖ ≲[ω.sub] ω.a := by
  simpa using (hf.residual.eval θ).val

end Stem
end

/-! ## Smooth substitution -/

section
variable {p q r c : Hy E}

omit [NormedSpace ℝ E] in
public lemma prox_refl : ‖p - p‖ ≲[ω.sub] ω.a := by
  simp only [sub_self, norm_zero]
  ugrow []

omit [NormedSpace ℝ E] in
public lemma prox_trans (h : ‖p - q‖ ≲[ω.sub] ω.a) (g : ‖q - c‖ ≲[ω.sub] ω.a) :
    ‖p - c‖ ≲[ω.sub] ω.a := by
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (h.add g)
  simp only [← dist_eq_norm]
  exact .of_forall (dist_triangle ..)

public lemma prox_segment (hp : ‖p - c‖ ≲[ω.sub] ω.a) (hq : ‖q - c‖ ≲[ω.sub] ω.a)
    (hr : Ev (r ∈ segment ℝ p q)) :
    ‖r - c‖ ≲[ω.sub] ω.a := by
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (hp.max hq)
  refine hr.mono fun h => ?_
  simp only [← dist_eq_norm, ← Metric.mem_closedBall]
  exact (convex_closedBall _ _).segment_subset
    (Metric.mem_closedBall.mpr (le_max_left ..)) (Metric.mem_closedBall.mpr (le_max_right ..)) h

/-- The smooth input for composition, throughout a halo. -/
@[expose] public def LayerHalo (ω : Scale) (c : Hy E) (wt : Hy ℝ) (u : Hy (E → F)) : Prop :=
  ∀ p : Hy E, ‖p - c‖ ≲[ω.sub] ω.a → SmoothJetAt ω.sub wt u p

namespace LayerHalo

variable {u : Hy (E → F)}

public lemma center (hu : LayerHalo ω c wt u) : SmoothJetAt ω.sub wt u c :=
  hu c prox_refl

public lemma deriv (hu : LayerHalo ω c wt u) : LayerHalo ω c wt (fderiv ℝ u) :=
  fun _ hp => (hu _ hp).fderiv

lemma smSeg (hu : LayerHalo ω c wt u)
    (hp : ‖p - c‖ ≲[ω.sub] ω.a) (hq : ‖q - c‖ ≲[ω.sub] ω.a) :
    Ev (∀ r ∈ segment ℝ p q, ContDiffAt ℝ (↑(⊤ : ℕ∞)) u r) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hr => (hu _ (prox_segment hp hq hr)).sm

public lemma bridge (hu : LayerHalo ω c wt u)
    (hp : ‖p - c‖ ≲[ω.sub] ω.a) (hq : ‖q - c‖ ≲[ω.sub] ω.a) :
    LayerHalo ω (p, q) wt (chord u) := by
  intro z hz
  have h₁ : ‖z.1 - c‖ ≲[ω.sub] ω.a := by
    refine prox_trans ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hz) hp
    exact .of_forall (by intro; rw [Prod.norm_def]; exact le_max_left ..)
  have h₂ : ‖z.2 - c‖ ≲[ω.sub] ω.a := by
    refine prox_trans ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hz) hq
    exact .of_forall (by intro; rw [Prod.norm_def]; exact le_max_right ..)
  exact {
    jet := AllJetAt.chord (x := z.1) (y := z.2) fun _ hr => (hu _ (prox_segment h₁ h₂ hr)).jet
    sm_if := fun _ => (hu.smSeg h₁ h₂).mono fun h =>
      contDiffAt_chord (x := z.1) (y := z.2) (by simpa using h) (by simp) }

lemma identity [CompleteSpace F] (hu : LayerHalo ω c wt u)
    (hp : ‖p - c‖ ≲[ω.sub] ω.a) (hq : ‖q - c‖ ≲[ω.sub] ω.a) :
    Ev (∀ᶠ z in 𝓝 (p, q), chord u z (z.1 - z.2) = u z.1 - u z.2) :=
  (hu.smSeg hp hq).mono fun h =>
    eventually_chord_apply_sub fun _ hr => (h _ hr).of_le (by simp)

end LayerHalo
end

namespace Stem

variable {z z' : Hy (X → E)} {u : Hy (E → F)}

lemma chain_zero (hf : Stem ω y z f) (hu : LayerHalo ω (z y) wt u) :
    Batch ω y wt 0 0 (fun b x => u (f b x)) := by
  apply Batch.err
  constructor
  · filter_upwards [hf.limit, hf.static.sm, hu.center.sm] with i hf hz hu
    have hd := (hu.of_le (show 1 ≤ _ by simp)).eventually (by simp)
    filter_upwards [hf, hz.continuousAt.eventually hd] with x hf hu
    exact fun θ => Weak.of_tendsto (hu.continuousAt.tendsto.comp (hf θ))
  · intro θ
    simpa using (hf.eval θ).comp_left (hu _ (hf.near θ))

lemma chain_step [CompleteSpace F] (hf : Stem ω y z f) (hg : Stem ω y z' g)
    (hu : LayerHalo ω (z y) wt u) (hz : ‖z' y - z y‖ ≲[ω.sub] ω.a)
    (hch : Batch ω y wt 0 d (fun b x => chord u (f b x, g b x)))
    (hfg : Batch ω y v m d (fun b x => f b x - g b x)) :
    Batch ω y (wt * v) m d (fun b x => u (f b x) - u (g b x)) := by
  have hp := hch.bilinear hfg (.id ℝ _)
  rw [zero_add] at hp
  apply hp.replace
  · filter_upwards [hf.limit, hg.limit, hf.static.sm, hg.static.sm,
      hu.identity prox_refl hz] with i hf hg cf cg he
    filter_upwards [hf, hg, (cf.continuousAt.prodMk_nhds cg.continuousAt).eventually
      (eventually_eventually_nhds.mpr he)] with x hf hg he
    exact fun θ => ((hf θ).prodMk_nhds (hg θ)).eventually he
  · intro θ
    filter_upwards [(hf.eval θ).sm, (hg.eval θ).sm,
      hu.identity (hf.near θ) (prox_trans (hg.near θ) hz)] with i hf hg he
    exact (hf.continuousAt.prodMk_nhds hg.continuousAt).eventually he

lemma chain [CompleteSpace F] (hf : Stem ω y z f) (hu : LayerHalo ω (z y) wt u) :
    Batch ω y wt 0 d (fun b x => u (f b x)) := by
  induction d generalizing E F with
  | zero => exact hf.chain_zero hu
  | succ d ih =>
    have hz := of_static hf.static
    have hch := ih (hf.prodMk hz) (hu.bridge prox_refl prox_refl)
    -- Factor the residual by the chord and gain one order.
    have hres := chain_step hf hz hu prox_refl hch (hf.residual d)
    simp only [mul_one] at hres
    have hbase := Layers.static (hf.static.comp_left hu.center)
    simpa only [sub_add_cancel] using
      (hres.mono_depth (Nat.zero_le 1) (by omega) .rfl).add (hbase (d+1))

variable [CompleteSpace F]

public lemma post (hf : Stem ω y z f) (hu : LayerHalo ω (z y) wt u) :
    Layers ω y wt 0 (fun b x => u (f b x)) :=
  fun _ => hf.chain hu

public lemma post_sub (hf : Stem ω y z f) (hg : Stem ω y z' g)
    (hz : ‖z' y - z y‖ ≲[ω.sub] ω.a) (hu : LayerHalo ω (z y) wt u)
    (hfg : Layers ω y v m (fun b x => f b x - g b x)) :
    Layers ω y (wt * v) m (fun b x => u (f b x) - u (g b x)) :=
  fun d => hf.chain_step hg hu hz ((hf.prodMk hg).chain (hu.bridge prox_refl hz)) (hfg d)

/-- Smooth substitution (unit cost): preserves the order and weight of differences. -/
public lemma comp_sub (hf : Stem ω y z f) (hg : Stem ω y z' g)
    (hz : ‖z' y - z y‖ ≲[ω.sub] ω.a) (hu : LayerHalo ω (z y) 1 u)
    (hfg : Layers ω y wt m (fun b x => f b x - g b x)) :
    Layers ω y wt m (fun b x => u (f b x) - u (g b x)) := by
  simpa only [one_mul] using hf.post_sub hg hz hu hfg

/-- Smooth substitution (unit cost). -/
public theorem comp (hf : Stem ω y z f) (hu : LayerHalo ω (z y) 1 u) :
    Stem ω y (fun x => u (z x)) (fun b x => u (f b x)) :=
  ⟨hf.static.comp_left hu.center, hf.comp_sub (.of_static hf.static) prox_refl hu hf.residual⟩

end Stem

/-! ## Changes of variables -/

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v₀ : Hy Y}

lemma Batch.pre (hf : Batch ω y wt m d (@f)) (p : Hy (Y → X)) (q : Hy (ℝ → ℝ))
    (he : Ev (p v₀ = y))
    (hp : SmoothJetAt ω.sub 1 (fun x => p x - p v₀) v₀)
    (hq : ∀ θ : Hy ℝ, SmoothJetAt ω.sub 1 (fun t => q t - q θ) θ)
    (ht : Ev (∀ d (a : ℝ → E), Trig d a → Trig d (fun t => a (q t)))) :
    Batch ω v₀ wt m d (fun b x => f b (p x.1, q x.2)) := by
  have hc : Ev (Tendsto p (𝓝 v₀) (𝓝 y)) := by
    filter_upwards [hp.sm, he] with i h e
    rw [← e]
    exact (by simpa using h.continuousAt.add_const (p v₀) : ContinuousAt p v₀)
  have hj {a : Hy (X × ℝ → E)} {u : Hy ℝ} (θ : Hy ℝ)
      (ha : SmoothJetAt ω.sub u a (y, q θ)) :
      SmoothJetAt ω.sub u (fun x => a (p x.1, q x.2)) (v₀, θ) := by
    have h := sj_offset (b := ω.sub) (v₀, θ)
    refine JAt.comp_centered (f := fun x : Y × ℝ => (p x.1, q x.2)) (g := a) ?_ ?_
    · exact ha.congr_point (he.mono fun e => Prod.ext e.symm rfl)
    · exact (hp.comp_centered (f := Prod.fst) h.fst).prodMk
        ((hq θ).comp_centered (f := Prod.snd) h.snd)
  induction hf with
  | add _ _ i j => exact i.add j
  | err h =>
    exact .err ⟨(h.weak.and hc).mono fun ⟨h, c⟩ =>
      (c.eventually h).mono fun _ e t => e (q t), fun θ => hj θ (h.eval _)⟩
  | @single a i hi h =>
    refine .single (p := fun l x => a l (p x.1, q x.2)) hi ?_
    constructor
    · exact h.poly.imp fun _ h => (h.and hc).mono fun ⟨h, c⟩ =>
        (c.eventually h).mono fun _ e t => e (q t)
    · exact h.trig.imp fun _ h => (h.and (hc.and ht)).mono fun ⟨h, c, t⟩ =>
        (c.eventually h).mono fun _ e l => t _ _ (e l)
    · exact fun hl θ => hj θ (h.sj hl _)

public section

lemma Layers.pre (hf : Layers ω y wt m f) (p : Hy (Y → X))
    (he : Ev (p v₀ = y)) (hp : SmoothJetAt ω.sub 1 (fun x => p x - p v₀) v₀) :
    Layers ω v₀ wt m (fun b x => f b (p x.1, x.2)) :=
  fun d => (hf d).pre p (fun t => t) he hp (fun _ => sj_offset _)
    (.of_forall fun _ _ h => h)

lemma Layers.slide (hf : Layers ω y wt m f) (s : Hy ℝ) :
    Layers ω y wt m (fun b x => f b (x.1, x.2 + s)) := by
  refine fun d => (hf d).pre (fun x => x) (fun t => t + s) (.of_forall rfl) (sj_offset _) ?_
    (.of_forall fun _ _ h => h.shift _)
  intro θ
  simp only [add_sub_add_right_eq_sub]
  exact sj_offset _

lemma Layers.freeze (hf : Layers ω y wt m f) (s : Hy ℝ) :
    Layers ω y wt m (fun b x => f b (x.1, s)) := by
  refine fun d => (hf d).pre (fun x => x) (fun _ => s) (.of_forall rfl) (sj_offset _) ?_
    (.of_forall fun _ _ _ => .const _)
  intro θ
  simp only [sub_self]
  exact .zero

variable {z : Hy (X → E)}

lemma Stem.pre (hf : Stem ω y z f) (p : Hy (Y → X))
    (he : Ev (p v₀ = y)) (hp : SmoothJetAt ω.sub 1 (fun x => p x - p v₀) v₀) :
    Stem ω v₀ (fun x => z (p x)) (fun b x => f b (p x.1, x.2)) :=
  ⟨(hf.static.congr_point (he.mono fun h => h.symm)).comp_centered (f := p) hp,
    hf.residual.pre p he hp⟩

lemma Stem.slide (hf : Stem ω y z f) (s : Hy ℝ) :
    Stem ω y z (fun b x => f b (x.1, x.2 + s)) :=
  ⟨hf.static, hf.residual.slide s⟩

lemma Stem.freeze (hf : Stem ω y z f) (s : Hy ℝ) :
    Stem ω y z (fun b x => f b (x.1, s)) :=
  ⟨hf.static, hf.residual.freeze s⟩

/-- Trig propagation into derivatives (e.g., for the monomial inputs).
Differentiate reconstruction of all angle translates. -/
lemma trig_fderiv {x : X} {f : X × ℝ → E}
    (ht : ∀ᶠ y in 𝓝 x, Trig d (fun θ => f (y, θ)))
    (hd : ∀ θ, DifferentiableAt ℝ f (x, θ)) :
    Trig d (fun θ => fderiv ℝ f (x, θ)) := by
  have D (s) : HasFDerivAt (fun z : X × ℝ => f (z.1, s + z.2))
      (fderiv ℝ f (x, s)) (x, 0) := by
    rw [show (fun z : X × ℝ => f (z.1, s + z.2)) =
      f ∘ (fun z => (0, s) + z) by ext ⟨_, _⟩; simp]
    simpa using (show HasFDerivAt f _ ((0, s) + (x, 0)) by
      simpa using (hd s).hasFDerivAt).comp (x, 0) ((hasFDerivAt_id _).const_add (0, s))
  refine Trig.of_reconstruct fun θ => ?_
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (D (Trig.node (n := d) i)).const_smul (Trig.wt i θ)
  refine (h.congr_of_eventuallyEq ?_).unique (D θ)
  filter_upwards [continuousAt_fst.eventually ht] with z hz
  exact ((hz.shift z.2).reconstruct θ).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
