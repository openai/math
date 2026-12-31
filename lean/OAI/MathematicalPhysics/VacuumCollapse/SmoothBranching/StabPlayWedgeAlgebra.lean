module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector

/-!
# Algebra of wedge fields

Closure properties of the four field predicates, including differentiation,
bilinear operations, restriction and changing weights.

The properties are given first for `WSmooth`, then `WBand`, then `WPure`,
then `WField`, with similar names. Exponents may be negative; note that
`WField` includes an arbitrary smooth part even for positive exponents.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace Wedge
open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {B B' : Budget} {S S' : Hy Sector} {D D' : Hy (Set (V 4))}
variable {A A' : Hy (ℝ → ℝ)} {b b' : Hy ℝ}
variable {f f' : Hy (V 4 → E)} {g : Hy (V 4 → F)}

variable {ι : Type} [Fintype ι] {W : ι → Type}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {p : Hy (V 4 → ∀ i, W i)}

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

namespace WValid

lemma isOpen_domain (hs : WValid S) : Ev (IsOpen S.domain) :=
  hs.valid.mono fun h => h.isOpen_domain

lemma isOpen_lower (hs : WValid S) : Ev (IsOpen S.lower) :=
  hs.valid.mono fun h => h.isOpen_lower

lemma speed_bound (hs : WValid S) (i : Fin 3) : S.r.speed i ≲ 1 := by
  obtain ⟨_, hr⟩ := hs.exists_ref
  have hc := Frame.Rates.contDiff_speed (k := 0)
  have hc' := (continuous_pi_iff.mp hc.continuous) i
  exact .of_big ((hr.r.map hc'.continuousAt).tendsto.isBigO_one _)

end WValid

/-! ## Smooth fields -/

namespace WSmooth

lemma mono_budget (hf : WSmooth B D A f) (h : B ≤ B') : WSmooth B' D A f :=
  fun x hx => (hf x hx).mono_budget h

lemma mono (hf : WSmooth B D A f)
    (h : ∀ x : Hy (V 4), Ev (x ∈ D) → A (x 0) ≲[B] A' (x 0)) :
    WSmooth B D A' f :=
  fun x hx => (hf x hx).mono (h x hx)

lemma congr (hf : WSmooth B D A f) (hd : Ev (IsOpen D)) (he : Ev (EqOn f' f D)) :
    WSmooth B D A f' := by
  intro x hx
  apply (hf x hx).congr
  filter_upwards [he, hd, hx] with _ h hd hx using h.eventuallyEq_of_mem (hd.mem_nhds hx)

lemma restrict (hf : WSmooth B D A f) (h : Ev (D' ⊆ D)) : WSmooth B D' A f :=
  fun x hx => hf x ((h.and hx).mono fun h => h.1 h.2)

lemma val (hf : WSmooth B D A f) (x : Hy (V 4)) (hx : Ev (x ∈ D)) :
    ‖f x‖ ≲[B] A (x 0) :=
  (hf x hx).val

lemma cd (hf : WSmooth B D A f) (k : ℕ) (x : Hy (V 4)) (hx : Ev (x ∈ D)) :
    Ev (ContDiffAt ℝ k f x) :=
  (hf x hx k).cd

lemma zero : WSmooth B D A (E := E) 0 :=
  fun _ _ => .zero

lemma add (hf : WSmooth B D A f) (hf' : WSmooth B D A f') :
    WSmooth B D A (f + f') :=
  fun x hx => (hf x hx).add (hf' x hx)

lemma neg (hf : WSmooth B D A f) : WSmooth B D A (-f) :=
  fun x hx => (hf x hx).neg

lemma sub (hf : WSmooth B D A f) (hf' : WSmooth B D A f') :
    WSmooth B D A (f - f') :=
  fun x hx => (hf x hx).sub (hf' x hx)

lemma sum_apply {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WSmooth B D A (f i)) :
    WSmooth B D A (fun x => ∑ i ∈ s, f i x) :=
  fun x hx => AllJetAt.sum (f := f) fun i hi => hf i hi x hx

lemma sum {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WSmooth B D A (f i)) :
    WSmooth B D A (∑ i ∈ s, f i) := by
  simpa only [← Finset.sum_apply] using sum_apply hf

lemma clm_comp {L : Hy (E →L[ℝ] F)} {c : Hy ℝ}
    (hf : WSmooth B D A f) (hL : ‖L‖ ≲[B] c) :
    WSmooth B D (fun t => c * A t) (fun x => L (f x)) :=
  fun x hx => (hf x hx).clm_comp hL

lemma map_bound {L : Hy (E →L[ℝ] F)} (hf : WSmooth B D A f) (hL : ‖L‖ ≲[B] 1) :
    WSmooth B D A (fun x => L (f x)) := by
  simpa only [one_mul] using hf.clm_comp hL

lemma map (L : E →L[ℝ] F) (hf : WSmooth B D A f) :
    WSmooth B D A (fun x => L (f x)) :=
  hf.map_bound (.const _)

lemma prodMk (hf : WSmooth B D A f) (hg : WSmooth B D A g) :
    WSmooth B D A (fun x => (f x, g x)) :=
  fun x hx => (hf x hx).prodMk (hg x hx)

lemma fst {f : Hy (V 4 → E × F)} (hf : WSmooth B D A f) :
    WSmooth B D A (fun x => (f x).1) :=
  hf.map (.fst ℝ E F)

lemma snd {f : Hy (V 4 → E × F)} (hf : WSmooth B D A f) :
    WSmooth B D A (fun x => (f x).2) :=
  hf.map (.snd ℝ E F)

lemma apply (hp : WSmooth B D A p) (i : ι) :
    WSmooth B D A (fun x => p x i) :=
  hp.map (.proj (φ := W) i)

lemma pi (hp : ∀ i, WSmooth B D A (fun x => p x i)) : WSmooth B D A p :=
  fun x hx => .pi fun i => hp i x hx

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) (hf : WSmooth B D A f) (hg : WSmooth B D A' g) :
    WSmooth B D (A * A') (fun x => L (f x) (g x)) :=
  fun x hx => (hf x hx).bilinear L (hg x hx)

lemma clm_apply {f : Hy (V 4 → F →L[ℝ] E)}
    (hf : WSmooth B D A f) (hg : WSmooth B D A' g) :
    WSmooth B D (A * A') (fun x => f x (g x)) :=
  hf.bilinear (.id ℝ _) hg

lemma smul {f : Hy (V 4 → ℝ)}
    (hf : WSmooth B D A f) (hg : WSmooth B D A' g) :
    WSmooth B D (A * A') (fun x => f x • g x) :=
  hf.bilinear (.lsmul ℝ ℝ) hg

lemma mul {f g : Hy (V 4 → R)}
    (hf : WSmooth B D A f) (hg : WSmooth B D A' g) :
    WSmooth B D (A * A') (f * g) :=
  hf.bilinear (.mul ℝ R) hg

protected lemma pd (i : Hy (Fin 4)) (hf : WSmooth B D A f) :
    WSmooth B D A (pd i f) :=
  fun x hx => (hf x hx).pd i

protected lemma pds (l : List (Fin 4)) (hf : WSmooth B D A f) :
    WSmooth B D A (pds l f) :=
  fun x hx => (hf x hx).pds l

lemma const {c : Hy E} (hc : ‖c‖ ≲[B] 1) : WSmooth B D 1 (fun _ => c) :=
  fun _ _ => .const hc

lemma time {c : Hy (ℝ → E)}
    (h : ∀ x : Hy (V 4), Ev (x ∈ D) → AllJetAt B (A (x 0)) c (x 0)) :
    WSmooth B D A (fun x => c (x 0)) := by
  let L : V 4 →L[ℝ] ℝ := .proj 0
  intro x hx
  refine (h x hx).comp_centered (f := fun x : V 4 => x 0) (x := x) ?_
  intro k
  refine (JetAt.of_hasFDerivAt (k := k)
    (JetAt.const (c := L) (.const _)) ?_ ?_).of_le (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]
    exact .zero
  · exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt.sub_const _)

end WSmooth

/-! ## Band estimates -/

variable {x : Hy (V 4)}

lemma WValid.jet_zoom (hs : WValid S) (hx : Ev (x ∈ S.band))
    {a : Hy ℝ} (hf : AllJetAt B a f x) :
    AllJetAt B a (f ∘ S.zoom x) 0 := by
  let L : Hy (V 4 →L[ℝ] V 4) := S.r.scaleL (S.ρ (sp x))
  have hL : ‖L‖ ≲[B] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hs.valid, hx] with _ hs hx
    exact (hs.weights.norm_scaleL (hs.ρ_pos hx)).trans
      (max_le (hs.ρ_lt_one_band hx).le le_rfl)
  have hi : AllJetAt B 1 (fun y => L y) 0 := by
    refine .of_clm hL ?_
    simp only [map_zero, norm_zero]; exact .zero
  refine hi.comp_left (g := fun y => f (x + y)) (.comp_add_left _ ?_)
  simpa only [map_zero, add_zero]

lemma WSmooth.band (hf : WSmooth B S.domain A f) (hs : WValid S) :
    WBand B S A 0 f := by
  intro x hx
  simpa only [Real.rpow_zero, mul_one] using hs.jet_zoom hx (hf x (hx.mono fun h => h.1))

namespace WBand

lemma mono_budget (hf : WBand B S A b f) (h : B ≤ B') : WBand B' S A b f :=
  fun x hx => (hf x hx).mono_budget h

lemma mono (hf : WBand B S A b f)
    (h : ∀ t : Hy ℝ, Ev (t ∈ S.time) → A t ≲[B] A' t) :
    WBand B S A' b f :=
  fun x hx => (hf x hx).mono ((h (x 0) (hx.mono fun h => h.1.1)).mul .rfl)

lemma mono_b (hf : WBand B S A b f) (hs : WValid S) (h : Ev (b' ≤ b)) :
    WBand B S A b' f := by
  intro x hx
  apply (hf x hx).mono
  refine .mul .rfl (.of_abs_le ?_)
  filter_upwards [hs.valid, hx, h] with _ hs hx h
  exact (abs_of_pos (Real.rpow_pos_of_pos (hs.ρ_pos hx) _)).trans_le
    ((Real.rpow_le_rpow_of_exponent_ge (hs.ρ_pos hx) (hs.ρ_lt_one_band hx).le h).trans
      (le_abs_self _))

lemma congr (hf : WBand B S A b f) (hs : WValid S) (he : Ev (EqOn f' f S.domain)) :
    WBand B S A b f' := by
  intro x hx
  apply (hf x hx).congr
  filter_upwards [he, hs.valid, hx] with _ he hs hx
  exact (he.eventuallyEq_of_mem (hs.isOpen_domain.mem_nhds hx.1)).comp_tendsto (S.tendsto_zoom x)

lemma val (hf : WBand B S A b f) (x : Hy (V 4)) (hx : Ev (x ∈ S.band)) :
    ‖f x‖ ≲[B] A (x 0) * S.ρ (sp x) ^ b := by
  simpa only [Function.comp_apply, Sector.zoom_zero] using (hf x hx).val

lemma cd (hf : WBand B S A b f) (hs : WValid S) (k : ℕ)
    (x : Hy (V 4)) (hx : Ev (x ∈ S.band)) :
    Ev (ContDiffAt ℝ k f x) := by
  filter_upwards [hs.valid, hx, (hf x hx k).cd] with _ hs hx hc
  have hi : ContDiffAt ℝ k (f ∘ S.zoom x) (S.unzoom x x) := by
    simpa only [Sector.unzoom_self] using hc
  simpa only [Function.comp_def, hs.zoom_unzoom hx] using
    hi.comp x (S.contDiff_unzoom x).contDiffAt

private lemma change_sector (h : AllJetAt B (A (x 0) * S.ρ (sp x) ^ b) (f ∘ S.zoom x) 0)
    (hr : Ev (S'.r = S.r)) :
    AllJetAt B (A (x 0) * S'.ρ (sp x) ^ b) (f ∘ S'.zoom x) 0 := by
  unfold Sector.zoom Sector.ρ at *
  apply (h.congr ?_).mono
  · exact .of_abs_le (hr.mono fun he => by rw [he])
  · filter_upwards [hr] with _ he
    unfold Function.comp
    simp only [he]
    exact EventuallyEq.rfl

lemma restrict (hf : WBand B S A b f) (hr : Ev (S'.r = S.r))
    (h : Ev (S'.band ⊆ S.band)) :
    WBand B S' A b f :=
  fun x hx => change_sector (hf x ((h.and hx).mono fun h => h.1 h.2)) hr

lemma zero : WBand B S A b (E := E) 0 :=
  fun _ _ => .zero

lemma add (hf : WBand B S A b f) (hf' : WBand B S A b f') :
    WBand B S A b (f + f') :=
  fun x hx => (hf x hx).add (hf' x hx)

lemma neg (hf : WBand B S A b f) : WBand B S A b (-f) :=
  fun x hx => (hf x hx).neg

lemma sub (hf : WBand B S A b f) (hf' : WBand B S A b f') :
    WBand B S A b (f - f') :=
  fun x hx => (hf x hx).sub (hf' x hx)

lemma sum_apply {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WBand B S A b (f i)) :
    WBand B S A b (fun x => ∑ i ∈ s, f i x) :=
  fun x hx => AllJetAt.sum (f := fun i => f i ∘ S.zoom x) fun i hi => hf i hi x hx

lemma sum {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WBand B S A b (f i)) :
    WBand B S A b (∑ i ∈ s, f i) := by
  simpa only [← Finset.sum_apply] using sum_apply hf

lemma clm_comp {L : Hy (E →L[ℝ] F)} {c : Hy ℝ}
    (hf : WBand B S A b f) (hL : ‖L‖ ≲[B] c) :
    WBand B S (fun t => c * A t) b (fun x => L (f x)) := by
  intro x hx
  simpa only [mul_assoc] using! (hf x hx).clm_comp hL

lemma map_bound {L : Hy (E →L[ℝ] F)} (hf : WBand B S A b f) (hL : ‖L‖ ≲[B] 1) :
    WBand B S A b (fun x => L (f x)) := by
  simpa only [one_mul] using hf.clm_comp hL

lemma map (L : E →L[ℝ] F) (hf : WBand B S A b f) :
    WBand B S A b (fun x => L (f x)) :=
  hf.map_bound (.const _)

lemma prodMk (hf : WBand B S A b f) (hg : WBand B S A b g) :
    WBand B S A b (fun x => (f x, g x)) :=
  fun x hx => (hf x hx).prodMk (hg x hx)

lemma fst {f : Hy (V 4 → E × F)} (hf : WBand B S A b f) :
    WBand B S A b (fun x => (f x).1) :=
  hf.map (.fst ℝ E F)

lemma snd {f : Hy (V 4 → E × F)} (hf : WBand B S A b f) :
    WBand B S A b (fun x => (f x).2) :=
  hf.map (.snd ℝ E F)

lemma apply (hp : WBand B S A b p) (i : ι) :
    WBand B S A b (fun x => p x i) :=
  hp.map (.proj (φ := W) i)

lemma pi (hp : ∀ i, WBand B S A b (fun x => p x i)) : WBand B S A b p :=
  fun x hx => .pi fun i => hp i x hx

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (hf : WBand B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WBand B S (A * A') (b + b') (fun x => L (f x) (g x)) := by
  intro x hx
  refine ((hf x hx).bilinear L (hg x hx)).mono (.of_abs_le ?_)
  filter_upwards [hs.valid, hx] with _ hs hx
  rw [Pi.mul_apply, Real.rpow_add (hs.ρ_pos hx), mul_mul_mul_comm]

lemma clm_apply {f : Hy (V 4 → F →L[ℝ] E)}
    (hf : WBand B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WBand B S (A * A') (b + b') (fun x => f x (g x)) :=
  hf.bilinear (.id ℝ _) hg hs

lemma smul {f : Hy (V 4 → ℝ)}
    (hf : WBand B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WBand B S (A * A') (b + b') (fun x => f x • g x) :=
  hf.bilinear (.lsmul ℝ ℝ) hg hs

lemma mul {f g : Hy (V 4 → R)}
    (hf : WBand B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WBand B S (A * A') (b + b') (f * g) :=
  hf.bilinear (.mul ℝ R) hg hs

end WBand

@[simp] lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates.weight4_one (r : Frame.Rates) : r.weight4 1 = 1 := rfl

lemma Sector.pd_zoom {S : Sector} (i : Fin 4) {x y : V 4} {f : V 4 → E}
    (hf : DifferentiableAt ℝ f (S.zoom x y)) :
    pd i (f ∘ S.zoom x) y = S.ρ (sp x) ^ S.r.weight4 i • pd i f (S.zoom x y) := by
  rw [pd, (hf.hasFDerivAt.comp y (S.hasFDerivAt_zoom x y)).fderiv,
    ContinuousLinearMap.comp_apply, pd, ← map_smul]
  congr 1
  funext j
  rw [Frame.Rates.scaleL_apply, Pi.mul_apply, Pi.smul_apply, Frame.Rates.scale4_apply,
    smul_eq_mul]
  by_cases h : j = i
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

namespace WBand

/-- A derivative costs its coordinate weight. -/
protected lemma pd (i : Hy (Fin 4)) (hf : WBand B S A b f) (hs : WValid S) :
    WBand B S A (b - S.r.weight4 i) (pd i f) := by
  intro x hx
  let c : Hy ℝ := (S.ρ (sp x) ^ S.r.weight4 i)⁻¹
  have hi := ((hf x hx).pd i).const_smul (c := c) .rfl
  refine (hi.mono (.of_abs_le ?_)).congr ?_
  · filter_upwards [hs.valid, hx] with _ hs hx
    rw [Real.rpow_sub (hs.ρ_pos hx), div_eq_mul_inv, mul_comm c, mul_assoc]
  · filter_upwards [hs.valid, hx, hf.cd hs 1 x hx] with _ hs hx hc
    filter_upwards [(S.tendsto_zoom x).eventually (hc.eventually (by simp))] with y hy
    rw [Function.comp_apply, Sector.pd_zoom i (hy.differentiableAt (by simp)),
      inv_smul_smul₀ (Real.rpow_pos_of_pos (hs.ρ_pos hx) _).ne']

protected lemma pds (l : List (Fin 4)) (hf : WBand B S A b f) (hs : WValid S) :
    WBand B S A (b - S.r.weights4 l) (pds l f) := by
  induction l with
  | nil => simpa only [Frame.Rates.weights4_nil, sub_zero, pds_nil] using hf
  | cons i l ih =>
    simpa only [Frame.Rates.weights4_cons, sub_add_eq_sub_sub_swap, pds_cons] using ih.pd i hs

/-- Spatial coordinate functions have their natural weights. -/
lemma coord (hs : WValid S) (i : Hy (Fin 3)) :
    WBand B S 1 (S.r.weight i) (fun x => sp x i) := by
  intro x hx
  simp only [Pi.one_apply, one_mul]
  change AllJetAt B (S.r.scale (S.ρ (sp x)) i)
    (fun y => sp x i + S.r.scale (S.ρ (sp x)) i * sp y i) 0
  refine .add (.const ?_) ?_
  · simp only [Real.norm_eq_abs]
    exact .abs (B.of_bound (hs.coord hx i))
  · have hproj : AllJetAt B 1 (fun y => sp y i) 0 := by
      -- i can vary
      let L : Hy (V 4 →L[ℝ] ℝ) := .proj i.succ
      refine .of_clm (L := L) (.of_le (.of_forall (norm_nonneg _)) ?_) ?_
      · exact .of_forall (L.opNorm_le_bound zero_le_one fun y => by
          simpa only [one_mul] using! norm_le_pi_norm y i.succ)
      · simp only [map_zero, norm_zero]; exact .zero
    simpa only [mul_one, smul_eq_mul] using hproj.const_smul
      (c := S.r.scale (S.ρ (sp x)) i) .rfl

end WBand

lemma WBand.of_time (hs : WValid S) {c : Hy (ℝ → E)}
    (hc : ∀ t : Hy ℝ, Ev (t ∈ S.time) → AllJetAt B 1 c t) :
    WBand B S 1 0 (fun x => c (x 0)) :=
  (WSmooth.time (fun x hx => hc (x 0) (hx.mono fun h => h.1))).band hs

lemma WBand.const (hs : WValid S) {c : Hy E} (hc : ‖c‖ ≲[B] 1) :
    WBand B S 1 0 (fun _ => c) :=
  (WSmooth.const hc).band hs

/-! ## Pure fields -/

lemma domain_cases (hx : Ev (x ∈ S.domain)) :
    Ev (x ∈ S.lower) ∨ Ev (x ∈ S.band) :=
  ev_or.mp (hx.mono fun h => or_iff_not_imp_left.mpr fun hn => ⟨h, hn⟩)

namespace WPure
open SmoothBranching.Extensions

lemma mono_budget (hf : WPure B S A b f) (h : B ≤ B') : WPure B' S A b f :=
  ⟨hf.band.mono_budget h, hf.lower⟩

lemma mono (hf : WPure B S A b f)
    (h : ∀ t : Hy ℝ, Ev (t ∈ S.time) → A t ≲[B] A' t) :
    WPure B S A' b f :=
  ⟨hf.band.mono h, hf.lower⟩

lemma mono_b (hf : WPure B S A b f) (hs : WValid S) (h : Ev (b' ≤ b)) :
    WPure B S A b' f :=
  ⟨hf.band.mono_b hs h, hf.lower⟩

lemma congr (hf : WPure B S A b f) (hs : WValid S) (he : Ev (EqOn f' f S.domain)) :
    WPure B S A b f' := by
  refine ⟨hf.band.congr hs he, ?_⟩
  filter_upwards [hf.lower, hs.valid, he] with _ h hs he using
    (he.mono hs.lower_subset).trans h

lemma lower_germ (hf : WPure B S A b f) (hs : WValid S) (hx : Ev (x ∈ S.lower)) :
    Ev (f =ᶠ[𝓝 x] 0) := by
  filter_upwards [hf.lower, hs.valid, hx] with _ h hs hx using
    h.eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hx)

lemma scaled (hf : WPure B S A b f) (hs : WValid S)
    (x : Hy (V 4)) (hx : Ev (x ∈ S.domain)) :
    AllJetAt B (A (x 0) * S.ρ (sp x) ^ b) (f ∘ S.zoom x) 0 := by
  rcases domain_cases hx with h | h
  · exact AllJetAt.zero.congr ((hf.lower_germ hs h).mono fun he =>
      he.comp_tendsto (S.tendsto_zoom x))
  · exact hf.band x h

lemma val (hf : WPure B S A b f) (hs : WValid S)
    (x : Hy (V 4)) (hx : Ev (x ∈ S.domain)) :
    ‖f x‖ ≲[B] A (x 0) * S.ρ (sp x) ^ b := by
  simpa only [Function.comp_apply, Sector.zoom_zero] using (hf.scaled hs x hx).val

lemma cd (hf : WPure B S A b f) (hs : WValid S) (k : ℕ)
    (x : Hy (V 4)) (hx : Ev (x ∈ S.domain)) :
    Ev (ContDiffAt ℝ k f x) := by
  rcases domain_cases hx with h | h
  · exact (hf.lower_germ hs h).mono fun he => contDiffAt_const.congr_of_eventuallyEq he
  · exact hf.band.cd hs k x h

lemma restrict (hf : WPure B S A b f) (hs : WValid S) (hr : Ev (S'.r = S.r))
    (hd : Ev (S'.domain ⊆ S.domain)) (hl : Ev (S'.lower ⊆ S.lower)) :
    WPure B S' A b f :=
  ⟨fun x hx => WBand.change_sector
    (hf.scaled hs x ((hd.and hx).mono fun h => h.1 h.2.1)) hr,
    (hf.lower.and hl).mono fun h => h.1.mono h.2⟩

lemma zero : WPure B S A b (E := E) 0 :=
  ⟨.zero, .of_forall (fun _ => rfl)⟩

lemma add (hf : WPure B S A b f) (hf' : WPure B S A b f') :
    WPure B S A b (f + f') := by
  refine ⟨hf.band.add hf'.band, ?_⟩
  filter_upwards [hf.lower, hf'.lower] with _ h h' x hx
  simp only [Pi.add_apply, h hx, h' hx, Pi.zero_apply, add_zero]

lemma clm_comp {L : Hy (E →L[ℝ] F)} {c : Hy ℝ}
    (hf : WPure B S A b f) (hL : ‖L‖ ≲[B] c) :
    WPure B S (fun t => c * A t) b (fun x => L (f x)) := by
  refine ⟨hf.band.clm_comp hL, ?_⟩
  filter_upwards [hf.lower] with _ h x hx
  simp only [h hx, Pi.zero_apply, map_zero]

lemma map_bound {L : Hy (E →L[ℝ] F)} (hf : WPure B S A b f) (hL : ‖L‖ ≲[B] 1) :
    WPure B S A b (fun x => L (f x)) := by
  simpa only [one_mul] using hf.clm_comp hL

lemma map (L : E →L[ℝ] F) (hf : WPure B S A b f) :
    WPure B S A b (fun x => L (f x)) :=
  hf.map_bound (.const _)

lemma neg (hf : WPure B S A b f) : WPure B S A b (-f) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

lemma sub (hf : WPure B S A b f) (hf' : WPure B S A b f') :
    WPure B S A b (f - f') := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

lemma sum {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WPure B S A b (f i)) :
    WPure B S A b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sum_apply {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WPure B S A b (f i)) :
    WPure B S A b (fun x => ∑ i ∈ s, f i x) := by
  simpa only [← Finset.sum_apply] using sum hf

lemma prodMk (hf : WPure B S A b f) (hg : WPure B S A b g) :
    WPure B S A b (fun x => (f x, g x)) := by
  convert (hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F)) using 1
  funext _ x
  simp

lemma fst {f : Hy (V 4 → E × F)} (hf : WPure B S A b f) :
    WPure B S A b (fun x => (f x).1) :=
  hf.map (.fst ℝ E F)

lemma snd {f : Hy (V 4 → E × F)} (hf : WPure B S A b f) :
    WPure B S A b (fun x => (f x).2) :=
  hf.map (.snd ℝ E F)

lemma apply (hp : WPure B S A b p) (i : ι) :
    WPure B S A b (fun x => p x i) :=
  hp.map (.proj (φ := W) i)

lemma pi (hp : ∀ i, WPure B S A b (fun x => p x i)) : WPure B S A b p := by
  classical
  have h : WPure B S A b (fun x => ∑ i, Pi.single i (p x i)) :=
    sum_apply (f := fun i x => Pi.single i (p x i)) fun i _ => (hp i).map (.single ℝ W i)
  simpa only [Finset.univ_sum_single] using h

lemma bilinear_band (L : E →L[ℝ] F →L[ℝ] G)
    (hf : WPure B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => L (f x) (g x)) := by
  refine ⟨hf.band.bilinear L hg hs, ?_⟩
  filter_upwards [hf.lower] with _ h x hx
  simp only [h hx, Pi.zero_apply, map_zero, zero_apply]

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (hf : WPure B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => L (f x) (g x)) :=
  hf.bilinear_band L hg.band hs

lemma clm_apply {f : Hy (V 4 → F →L[ℝ] E)}
    (hf : WPure B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => f x (g x)) :=
  hf.bilinear (.id ℝ _) hg hs

lemma smul {f : Hy (V 4 → ℝ)}
    (hf : WPure B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => f x • g x) :=
  hf.bilinear (.lsmul ℝ ℝ) hg hs

lemma mul {f g : Hy (V 4 → R)}
    (hf : WPure B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (f * g) :=
  hf.bilinear (.mul ℝ R) hg hs

lemma clm_apply_band {f : Hy (V 4 → F →L[ℝ] E)}
    (hf : WPure B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => f x (g x)) :=
  hf.bilinear_band (.id ℝ _) hg hs

lemma smul_band {f : Hy (V 4 → ℝ)}
    (hf : WPure B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => f x • g x) :=
  hf.bilinear_band (.lsmul ℝ ℝ) hg hs

lemma mul_band {f g : Hy (V 4 → R)}
    (hf : WPure B S A b f) (hg : WBand B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (f * g) :=
  hf.bilinear_band (.mul ℝ R) hg hs

protected lemma pd (i : Hy (Fin 4)) (hf : WPure B S A b f) (hs : WValid S) :
    WPure B S A (b - S.r.weight4 i) (pd i f) := by
  refine ⟨hf.band.pd i hs, ?_⟩
  filter_upwards [hf.lower, hs.valid] with _ h hs x hx
  rw [(h.eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hx)).pd_eq]
  simp [pd]

protected lemma pds (l : List (Fin 4)) (hf : WPure B S A b f) (hs : WValid S) :
    WPure B S A (b - S.r.weights4 l) (pds l f) := by
  induction l with
  | nil => simpa only [Frame.Rates.weights4_nil, sub_zero, pds_nil] using hf
  | cons i l ih =>
    simpa only [Frame.Rates.weights4_cons, sub_add_eq_sub_sub_swap, pds_cons] using ih.pd i hs

end WPure

namespace WBand

lemma bilinear_pure (L : E →L[ℝ] F →L[ℝ] G)
    (hf : WBand B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => L (f x) (g x)) := by
  refine ⟨hf.bilinear L hg.band hs, ?_⟩
  filter_upwards [hg.lower] with _ h x hx
  simp only [h hx, Pi.zero_apply, map_zero]

lemma clm_apply_pure {f : Hy (V 4 → F →L[ℝ] E)}
    (hf : WBand B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => f x (g x)) :=
  hf.bilinear_pure (.id ℝ _) hg hs

lemma smul_pure {f : Hy (V 4 → ℝ)}
    (hf : WBand B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (fun x => f x • g x) :=
  hf.bilinear_pure (.lsmul ℝ ℝ) hg hs

lemma mul_pure {f g : Hy (V 4 → R)}
    (hf : WBand B S A b f) (hg : WPure B S A' b' g) (hs : WValid S) :
    WPure B S (A * A') (b + b') (f * g) :=
  hf.bilinear_pure (.mul ℝ R) hg hs

end WBand

lemma WBand.smul_pure' {f : Hy (V 4 → ℝ)}
    (hf : WBand B S 1 0 f) (hg : WPure B S A b g) (hs : WValid S) :
    WPure B S A b (fun x => f x • g x) := by
  simpa only [one_mul, zero_add] using hf.smul_pure hg hs

/-! ## General fields -/

lemma WSmooth.field (hf : WSmooth B S.domain A f) :
    WField B S A b f :=
  ⟨f, hf, by simp only [sub_self]; exact .zero⟩

lemma WPure.field (hf : WPure B S A b f) :
    WField B S A b f :=
  ⟨0, .zero, by simpa only [sub_zero] using hf⟩

namespace WField

lemma mono_budget (hf : WField B S A b f) (h : B ≤ B') : WField B' S A b f := by
  obtain ⟨g, hg, hp⟩ := hf
  exact ⟨g, hg.mono_budget h, hp.mono_budget h⟩

lemma mono (hf : WField B S A b f)
    (h : ∀ t : Hy ℝ, Ev (t ∈ S.time) → A t ≲[B] A' t) :
    WField B S A' b f := by
  obtain ⟨g, hg, hp⟩ := hf
  exact ⟨g, hg.mono (fun x hx => h _ (hx.mono fun h => h.1)), hp.mono h⟩

lemma mono_b (hf : WField B S A b f) (hs : WValid S) (h : Ev (b' ≤ b)) :
    WField B S A b' f := by
  obtain ⟨g, hg, hp⟩ := hf
  exact ⟨g, hg, hp.mono_b hs h⟩

lemma congr (hf : WField B S A b f) (hs : WValid S) (he : Ev (EqOn f' f S.domain)) :
    WField B S A b f' := by
  obtain ⟨g, hg, hp⟩ := hf
  refine ⟨g, hg, hp.congr hs ?_⟩
  filter_upwards [he] with _ he x hx
  rw [Pi.sub_apply, Pi.sub_apply, he hx]

lemma restrict (hf : WField B S A b f) (hs : WValid S) (hr : Ev (S'.r = S.r))
    (hd : Ev (S'.domain ⊆ S.domain)) (hl : Ev (S'.lower ⊆ S.lower)) :
    WField B S' A b f := by
  obtain ⟨g, hg, hp⟩ := hf
  exact ⟨g, hg.restrict hd, hp.restrict hs hr hd hl⟩

lemma cd (hf : WField B S A b f) (hs : WValid S) (k : ℕ)
    (x : Hy (V 4)) (hx : Ev (x ∈ S.domain)) :
    Ev (ContDiffAt ℝ k f x) := by
  obtain ⟨g, hg, hp⟩ := hf
  filter_upwards [hg.cd k x hx, hp.cd hs k x hx] with _ hg hp
  simpa only [Pi.sub_apply, sub_add_cancel] using hp.add hg

lemma lower (hf : WField B S A b f) (hs : WValid S) :
    WSmooth B S.lower A f := by
  obtain ⟨g, hg, hp⟩ := hf
  refine (hg.restrict (hs.valid.mono fun h => h.lower_subset)).congr hs.isOpen_lower ?_
  filter_upwards [hp.lower] with _ h x hx using sub_eq_zero.mp (h hx)

lemma band (hf : WField B S A b f) (hs : WValid S) (hb : Ev (0 ≤ b)) :
    WBand B S A 0 f := by
  obtain ⟨g, hg, hp⟩ := hf
  simpa only [sub_add_cancel] using (hp.band.mono_b hs hb).add (hg.band hs)

lemma val (hf : WField B S A b f) (hs : WValid S) (hb : Ev (0 ≤ b))
    (x : Hy (V 4)) (hx : Ev (x ∈ S.domain)) :
    ‖f x‖ ≲[B] A (x 0) := by
  rcases domain_cases hx with h | h
  · exact (hf.lower hs).val x h
  · simpa only [Real.rpow_zero, mul_one] using (hf.band hs hb).val x h

lemma zero : WField B S A b (E := E) 0 := WPure.zero.field

lemma add (hf : WField B S A b f) (hf' : WField B S A b f') :
    WField B S A b (f + f') := by
  obtain ⟨g, hg, hp⟩ := hf
  obtain ⟨g', hg', hp'⟩ := hf'
  refine ⟨g + g', hg.add hg', ?_⟩
  simpa only [add_sub_add_comm] using hp.add hp'

lemma clm_comp {L : Hy (E →L[ℝ] F)} {c : Hy ℝ}
    (hf : WField B S A b f) (hL : ‖L‖ ≲[B] c) :
    WField B S (fun t => c * A t) b (fun x => L (f x)) := by
  obtain ⟨g, hg, hp⟩ := hf
  refine ⟨_, hg.clm_comp hL, ?_⟩
  simpa only [Pi.sub_apply, map_sub] using! hp.clm_comp hL

lemma map_bound {L : Hy (E →L[ℝ] F)} (hf : WField B S A b f) (hL : ‖L‖ ≲[B] 1) :
    WField B S A b (fun x => L (f x)) := by
  simpa only [one_mul] using hf.clm_comp hL

lemma map (L : E →L[ℝ] F) (hf : WField B S A b f) :
    WField B S A b (fun x => L (f x)) :=
  hf.map_bound (.const _)

lemma neg (hf : WField B S A b f) : WField B S A b (-f) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

lemma sub (hf : WField B S A b f) (hf' : WField B S A b f') :
    WField B S A b (f - f') := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

lemma sum {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WField B S A b (f i)) :
    WField B S A b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sum_apply {α : Type*} {s : Finset α} {f : Hy (α → V 4 → E)}
    (hf : ∀ i ∈ s, WField B S A b (f i)) :
    WField B S A b (fun x => ∑ i ∈ s, f i x) := by
  simpa only [← Finset.sum_apply] using sum hf

lemma prodMk (hf : WField B S A b f) (hg : WField B S A b g) :
    WField B S A b (fun x => (f x, g x)) := by
  convert (hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F)) using 1
  funext _ x
  simp

lemma fst {f : Hy (V 4 → E × F)} (hf : WField B S A b f) :
    WField B S A b (fun x => (f x).1) :=
  hf.map (.fst ℝ E F)

lemma snd {f : Hy (V 4 → E × F)} (hf : WField B S A b f) :
    WField B S A b (fun x => (f x).2) :=
  hf.map (.snd ℝ E F)

lemma apply (hp : WField B S A b p) (i : ι) :
    WField B S A b (fun x => p x i) :=
  hp.map (.proj (φ := W) i)

lemma pi (hp : ∀ i, WField B S A b (fun x => p x i)) : WField B S A b p := by
  classical
  have h : WField B S A b (fun x => ∑ i, Pi.single i (p x i)) :=
    sum_apply (f := fun i x => Pi.single i (p x i)) fun i _ => (hp i).map (.single ℝ W i)
  simpa only [Finset.univ_sum_single] using h

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (hf : WField B S A b f) (hg : WField B S A' b g)
    (hs : WValid S) (hb : Ev (0 ≤ b)) :
    WField B S (A * A') b (fun x => L (f x) (g x)) := by
  have hg0 := hg.band hs hb
  obtain ⟨f', hf', hf⟩ := hf
  obtain ⟨g', hg', hg⟩ := hg
  refine ⟨_, hf'.bilinear L hg', ?_⟩
  have h1 := hf.bilinear_band L hg0 hs
  have h2 := (hf'.band hs).bilinear_pure L hg hs
  simp only [add_zero, zero_add] at h1 h2
  refine (h1.add h2).congr hs ?_
  apply Ev.of_forall
  intro _ x _
  simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply, sub_add_sub_cancel]

lemma clm_apply {f : Hy (V 4 → F →L[ℝ] E)}
    (hf : WField B S A b f) (hg : WField B S A' b g) (hs : WValid S) (hb : Ev (0 ≤ b)) :
    WField B S (A * A') b (fun x => f x (g x)) :=
  hf.bilinear (.id ℝ _) hg hs hb

lemma smul {f : Hy (V 4 → ℝ)}
    (hf : WField B S A b f) (hg : WField B S A' b g) (hs : WValid S) (hb : Ev (0 ≤ b)) :
    WField B S (A * A') b (fun x => f x • g x) :=
  hf.bilinear (.lsmul ℝ ℝ) hg hs hb

lemma mul {f g : Hy (V 4 → R)}
    (hf : WField B S A b f) (hg : WField B S A' b g) (hs : WValid S) (hb : Ev (0 ≤ b)) :
    WField B S (A * A') b (f * g) :=
  hf.bilinear (.mul ℝ R) hg hs hb

protected lemma pd (i : Hy (Fin 4)) (hf : WField B S A b f) (hs : WValid S) :
    WField B S A (b - S.r.weight4 i) (pd i f) := by
  obtain ⟨g, hg, hp⟩ := hf
  refine ⟨_, hg.pd i, (hp.pd i hs).congr hs ?_⟩
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hf : WField B S A b f := ⟨g, hg, hp⟩
  filter_upwards [hg.cd 1 x hx, hf.cd hs 1 x hx] with _ hg hf
  exact (pd_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))).symm

protected lemma pds (l : List (Fin 4)) (hf : WField B S A b f) (hs : WValid S) :
    WField B S A (b - S.r.weights4 l) (pds l f) := by
  induction l with
  | nil => simpa only [Frame.Rates.weights4_nil, sub_zero, pds_nil] using hf
  | cons i l ih =>
    simpa only [Frame.Rates.weights4_cons, sub_add_eq_sub_sub_swap, pds_cons] using ih.pd i hs

end WField

/-! ## Uniform bounds and ordinary smoothness -/

lemma WSmooth.uniform (hf : WSmooth B D A f) (k : ℕ) :
    ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (0 < C) ∧ Ev (∀ x ∈ D,
      ContDiffAt ℝ k f x ∧ jnorm k f x ≤ C * |A (x 0)|) :=
  jetAt_uniform B (· ∈ D) (fun _ => k) (fun x => A (x 0))
    (fun _ => f) (fun x => x) fun x hx => hf x hx k

lemma WBand.uniform (hf : WBand B S A b f) (k : ℕ) :
    ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (0 < C) ∧ Ev (∀ x ∈ S.band,
      ContDiffAt ℝ k (f ∘ S.zoom x) 0 ∧
      jnorm k (f ∘ S.zoom x) 0 ≤ C * |A (x 0) * S.ρ (sp x) ^ b|) :=
  jetAt_uniform B (· ∈ S.band) (fun _ => k) (fun x => A (x 0) * S.ρ (sp x) ^ b)
    (fun x => f ∘ S.zoom x) (fun _ => 0) fun x hx => hf x hx k

lemma WSmooth.cd_on (hf : WSmooth B D A f) (k : ℕ) :
    Ev (∀ x ∈ D, ContDiffAt ℝ k f x) :=
  ev_forall.mpr fun x => ev_imp.mpr (hf.cd k x)

lemma WBand.cd_on (hf : WBand B S A b f) (hs : WValid S) (k : ℕ) :
    Ev (∀ x ∈ S.band, ContDiffAt ℝ k f x) :=
  ev_forall.mpr fun x => ev_imp.mpr (hf.cd hs k x)

lemma WPure.cd_on (hf : WPure B S A b f) (hs : WValid S) (k : ℕ) :
    Ev (∀ x ∈ S.domain, ContDiffAt ℝ k f x) :=
  ev_forall.mpr fun x => ev_imp.mpr (hf.cd hs k x)

lemma WField.cd_on (hf : WField B S A b f) (hs : WValid S) (k : ℕ) :
    Ev (∀ x ∈ S.domain, ContDiffAt ℝ k f x) :=
  ev_forall.mpr fun x => ev_imp.mpr (hf.cd hs k x)

section

variable {S : Sector} {A : ℝ → ℝ} {b : ℝ} {D : Set (V 4)} {f : V 4 → E} {x : V 4}

lemma WSmooth.Std.contDiffAt (hf : WSmooth.Std D A f)
    (hx : x ∈ D) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => ev_const.mp (hf.cd k x (.of_forall hx))

lemma WBand.Std.contDiffAt (hf : WBand.Std S A b f) (hs : S.Valid)
    (hx : x ∈ S.band) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => ev_const.mp (hf.cd hs.wvalid k x (.of_forall hx))

lemma WPure.Std.contDiffAt (hf : WPure.Std S A b f) (hs : S.Valid)
    (hx : x ∈ S.domain) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => ev_const.mp (hf.cd hs.wvalid k x (.of_forall hx))

lemma WField.Std.contDiffAt (hf : WField.Std S A b f) (hs : S.Valid)
    (hx : x ∈ S.domain) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => ev_const.mp (hf.cd hs.wvalid k x (.of_forall hx))

lemma WPure.Std.eq_zero (hf : WPure.Std S A b f) (hx : x ∈ S.lower) : f x = 0 :=
  (ev_const.mp hf.lower) hx

end

/-! ## Time translation -/

namespace Sector

def shift (S : Sector) (δ : ℝ) : Sector :=
  { S with time := {t | δ + t ∈ S.time} }

variable {S : Sector} (δ : ℝ) (x : V 4)

lemma Valid.shift (h : S.Valid) : (S.shift δ).Valid :=
  { h with time := h.time.preimage (continuous_const.add continuous_id') }

private lemma shift_sp : sp (tx δ 0 + x) = sp x := zero_add (sp x)

lemma shift_domain : x ∈ (S.shift δ).domain ↔ tx δ 0 + x ∈ S.domain := by
  simp only [domain, mem_ofPred, shift_sp]
  rfl

lemma shift_lower : x ∈ (S.shift δ).lower ↔ tx δ 0 + x ∈ S.lower := by
  simp only [lower, mem_ofPred, shift_sp]
  rfl

lemma shift_band : x ∈ (S.shift δ).band ↔ tx δ 0 + x ∈ S.band :=
  and_congr (shift_domain δ x) (not_congr (shift_lower δ x))

end Sector

lemma WValid.shift (hs : WValid S) (δ : Hy ℝ) : WValid (S.shift δ) :=
  ⟨hs.valid.mono (fun h => h.shift δ), hs.near⟩

lemma WSmooth.translate (hf : WSmooth B D A f) (z : Hy (V 4))
    (h : Ev (MapsTo (z + ·) D' D)) :
    WSmooth B D' (fun t => A (z 0 + t)) (fun x => f (z + x)) :=
  fun x hx => (hf (z + x) ((h.and hx).mono fun h => h.1 h.2)).comp_add_left z

lemma WSmooth.shift (hf : WSmooth B S.domain A f) (δ : Hy ℝ) :
    WSmooth B (S.shift δ).domain (fun t => A (δ + t)) (fun x => f (tx δ 0 + x)) :=
  hf.translate (tx δ 0) (.of_forall fun h => (Sector.shift_domain δ _).mp h)

lemma WBand.shift (hf : WBand B S A b f) (δ : Hy ℝ) :
    WBand B (S.shift δ) (fun t => A (δ + t)) b (fun x => f (tx δ 0 + x)) := by
  intro x hx
  simpa only [Function.comp_def, Sector.zoom, Sector.shift_sp, add_assoc] using!
    hf (tx δ 0 + x) (hx.mono fun h => (Sector.shift_band δ x).mp h)

lemma WPure.shift (hf : WPure B S A b f) (δ : Hy ℝ) :
    WPure B (S.shift δ) (fun t => A (δ + t)) b (fun x => f (tx δ 0 + x)) := by
  refine ⟨hf.band.shift δ, ?_⟩
  filter_upwards [hf.lower] with _ h x hx using h ((Sector.shift_lower δ x).mp hx)

lemma WField.shift (hf : WField B S A b f) (δ : Hy ℝ) :
    WField B (S.shift δ) (fun t => A (δ + t)) b (fun x => f (tx δ 0 + x)) := by
  obtain ⟨g, hg, hp⟩ := hf
  exact ⟨_, hg.shift δ, hp.shift δ⟩

end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
