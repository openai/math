module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Local regularity bootstrap

First some estimates for `RgOn` (mixed finite differences) and `IsoOn` (isotropic)
under pointwise smooth operations. Then a triangular bootstrap for the (true)
wave equation in this scale, both linear and nonlinear.
No periodicity, extension, damping, or paraproducts are involved here.

For estimates with a single field instead of a family on a box, one can use
`GBound.const_box` and `GBound.of_const_box`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching

open Set Branching.Ground SmoothBranching.Ground SmoothBranching.Gauge Branching.Ultra SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ Branching.Micro SmoothBranching.Micro

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open scoped FastGround

attribute [local irreducible] GBound Gauge.box

variable {b : Budget} {R R₁ R₂ : Hy ℝ → Hy ℝ → Prop} {D : Hy Box}
  {A B : Hy ℝ} {T : Hy (Set ℝ)} {X : Hy (Set (V 3))} {k j d : ℕ}

/-! ## Pointwise operations on cubes -/

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : E → F} {S : Set E} {x : HC E} {y : HC F}
  {u : HC (Ground E)} {v : HC (Ground F)}

private theorem box_osc_budget (hx : x ≲g[b, ofNorm.box D] 1)
    (hD : Ev (D.dim ≤ d)) : D.osc x ≲[b] 1 :=
  .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (.of_forall (Box.osc_le_N ..)))
    (hx.box_N ((Budget.PowClosed.const d).of_le hD))

private theorem box_compact_budget (hx : x ≲g[b, ofNorm.box D] 1)
    (hD : Ev (D.dim ≤ d)) (hS : IsCompact S)
    (hs : Ev (D.At (x ∈ S))) (h : ∀ z ∈ S, ContDiffAt ℝ d H z) :
    H x ≲g[b, ofNorm.box D] 1 :=
  gbound_box_of_N (cube_of_contDiffAt hS h hD hs (hx.box_osc_budget hD))

private theorem box_germ_budget (hx : x ≲g[b, ofNorm.box D] 1)
    (hD : Ev (D.dim ≤ d)) (h : GermGrowth b H S) (hs : Ev (D.At (x ∈ S))) :
    H x ≲g[b, ofNorm.box D] 1 := by
  obtain ⟨L,hL,h⟩ := h
  suffices L x ≲g[b, ofNorm.box D] 1 from
    this.box_congr (filter_all _i => fun _ ha => (h _ ((¡hs) ha)).self_of_nhds)
  refine gbound_box_of_N (cube_of_jet_near (fun a ha z hz => hL.jet z ?_ d)
    (.const d) hD (hx.box_osc_budget hD))
  have ha' := gbound_ofNorm_iff.mp (hx.vertex ha)
  have e : Ev (‖z‖ ≤ ‖z - Ultra.vertex a x‖ + ‖Ultra.vertex a x‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  exact .trans (.of_le (.of_forall (norm_nonneg _)) e) (hz.bound.add ha')

/-- Mixed regularity under composition, from estimates on a flattened box. -/
theorem box_rgOn_of_comp
    (hu : u ≲g[b, (RgOn k j T X).box D] 1)
    (hD : Ev (D.dim ≤ d)) (hs : Ev (D.At (∀ t ∈ T, ∀ x ∈ X, u t x ∈ S)))
    (h : ∀ (C : Hy Box) (y : HC E), Ev (C.dim ≤ d+(k+j)) → Ev (C.At (y ∈ S)) →
      y ≲g[b, ofNorm.box C] 1 → H y ≲g[b, ofNorm.box C] 1) :
    (fun t x => H (u t x)) ≲g[b, (RgOn k j T X).box D] 1 := by
  refine (ofNorm_valid.evValid.cube ..).flatten_iff.mpr fun c hc hj t ha ht => ?_
  have hu' := hu.flatten (ofNorm_valid.evValid.cube ..) hc hj ha ht
  have hs' : Ev ((D.merge c).At (∀ x ∈ X, D.crop u (c.crop t) x ∈ S)) :=
    filter_all _i => fun _ _ => Box.crop_at ¡hs _ (Box.crop_at ¡ht)
  refine ofNorm_valid.evValid.flatten_iff.mpr fun _ hd hk _ ha hx =>
    h _ _ ?_ (filter_all _i => fun _ _ => Box.crop_at ¡hs' _ (Box.crop_at ¡hx))
      (hu'.flatten ofNorm_valid.evValid hd hk ha hx)
  filter_upwards [hc,hd,hD,hj,hk] with _ hc hd hD hj hk
  rw [Box.dim_merge hd, Box.dim_merge hc]
  omega

theorem box_rgOn_comp (hu : u ≲g[b, (RgOn k j T X).box D] 1)
    (hD : Ev (D.dim ≤ d)) (hS : IsCompact S)
    (hs : Ev (D.At (∀ t ∈ T, ∀ x ∈ X, u t x ∈ S)))
    (h : ∀ z ∈ S, ContDiffAt ℝ (d+(k+j) : ℕ) H z) :
    (fun t x => H (u t x)) ≲g[b, (RgOn k j T X).box D] 1 :=
  hu.box_rgOn_of_comp hD hs fun _ _ hd hs hy => hy.box_compact_budget hd hS hs h

theorem box_rgOn_comp_germ (hu : u ≲g[b, (RgOn k j T X).box D] 1)
    (hD : Ev (D.dim ≤ d)) (h : GermGrowth b H S)
    (hs : Ev (D.At (∀ t ∈ T, ∀ x ∈ X, u t x ∈ S))) :
    (fun t x => H (u t x)) ≲g[b, (RgOn k j T X).box D] 1 :=
  hu.box_rgOn_of_comp hD hs fun _ _ hd hs hy => hy.box_germ_budget hd h hs

theorem box_isoOn_comp (hu : u ≲g[b, (IsoOn k T X).box D] 1)
    (hD : Ev (D.dim ≤ d)) (hS : IsCompact S)
    (hs : Ev (D.At (∀ t ∈ T, ∀ x ∈ X, u t x ∈ S)))
    (h : ∀ z ∈ S, ContDiffAt ℝ (d+k : ℕ) H z) :
    (fun t x => H (u t x)) ≲g[b, (IsoOn k T X).box D] 1 :=
  box_isoOn_of_rg fun _ _ he =>
    (hu.box_isoOn_rg he.le).box_rgOn_comp hD hS hs (he.symm ▸ h)

theorem box_isoOn_comp_germ (hu : u ≲g[b, (IsoOn k T X).box D] 1)
    (hD : Ev (D.dim ≤ d)) (h : GermGrowth b H S)
    (hs : Ev (D.At (∀ t ∈ T, ∀ x ∈ X, u t x ∈ S))) :
    (fun t x => H (u t x)) ≲g[b, (IsoOn k T X).box D] 1 :=
  box_isoOn_of_rg fun _ _ he =>
    (hu.box_isoOn_rg he.le).box_rgOn_comp_germ hD h hs

theorem box_iso_comp (hu : u ≲g[b, (Iso k T).box D] 1)
    (hD : Ev (D.dim ≤ d)) (hS : IsCompact S)
    (hs : Ev (D.At (∀ t ∈ T, ∀ x, u t x ∈ S)))
    (h : ∀ z ∈ S, ContDiffAt ℝ (d+k : ℕ) H z) :
    (fun t x => H (u t x)) ≲g[b, (Iso k T).box D] 1 := by
  simp only [← IsoOn_univ] at hu ⊢
  exact hu.box_isoOn_comp hD hS
    (filter_all _i => fun _ ha _ ht _ _ => (¡hs) ha _ ht _) h

theorem box_iso_comp_germ (hu : u ≲g[b, (Iso k T).box D] 1)
    (hD : Ev (D.dim ≤ d)) (h : GermGrowth b H S)
    (hs : Ev (D.At (∀ t ∈ T, ∀ x, u t x ∈ S))) :
    (fun t x => H (u t x)) ≲g[b, (Iso k T).box D] 1 := by
  simp only [← IsoOn_univ] at hu ⊢
  exact hu.box_isoOn_comp_germ hD h
    (filter_all _i => fun _ ha _ ht _ _ => (¡hs) ha _ ht _)

private theorem box_bilin_budget (hx : x ≲g[b, ofNorm.box D] A)
    (hy : y ≲g[b, ofNorm.box D] B)
    (L : E →L[ℝ] F →L[ℝ] G) (hD : b.PowClosed D.dim) :
    L x y ≲g[b, ofNorm.box D] A*B := by
  have h : ‖L‖ ≲[b] 1 := b.of_bound (.const _)
  refine gbound_box_of_N (.trans (.of_le (.of_forall (Box.N_nonneg ..))
    (.of_forall (Box.N_bilinear_le (f := fun x y => L x y) _ ?_ (norm_nonneg L) ?_ x y))) ?_)
  · constructor <;> simp
  · intro x y; rw [← mul_assoc]; exact L.le_opNorm₂ x y
  simpa only [one_mul] using h.mul ((hx.box_N hD).mul (hy.box_N hD))

variable [rel : GRel R b]
include rel

theorem box_rgOn_bilin (hu : GBound R₁ ((RgOn k j T X).box D) u A)
    (hv : GBound R₂ ((RgOn k j T X).box D) v B)
    (L : E →L[ℝ] F →L[ℝ] G) (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((RgOn k j T X).box D) (fun t x => L (u t x) (v t x)) (A*B) := by
  refine hu.fuse hv hr fun {_ _} hu hv =>
    (ofNorm_valid.evValid.cube ..).flatten_iff.mpr fun _ hc hj _ ha ht =>
    ofNorm_valid.evValid.flatten_iff.mpr fun _ hd hk _ he hx => ?_
  have hu' := hu.flatten (ofNorm_valid.evValid.cube ..) hc hj ha ht
  have hv' := hv.flatten (ofNorm_valid.evValid.cube ..) hc hj ha ht
  exact (hu'.flatten ofNorm_valid.evValid hd hk he hx).box_bilin_budget
    (hv'.flatten ofNorm_valid.evValid hd hk he hx) L ((hD.merge_box hj).merge_box hk)

theorem box_isoOn_bilin (hu : GBound R₁ ((IsoOn k T X).box D) u A)
    (hv : GBound R₂ ((IsoOn k T X).box D) v B)
    (L : E →L[ℝ] F →L[ℝ] G) (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((IsoOn k T X).box D) (fun t x => L (u t x) (v t x)) (A*B) :=
  box_isoOn_of_rg fun _ _ he =>
    (hu.box_isoOn_rg he.le).box_rgOn_bilin (hv.box_isoOn_rg he.le) L hD hr

theorem box_iso_bilin (hu : GBound R₁ ((Iso k T).box D) u A)
    (hv : GBound R₂ ((Iso k T).box D) v B)
    (L : E →L[ℝ] F →L[ℝ] G) (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((Iso k T).box D) (fun t x => L (u t x) (v t x)) (A*B) := by
  simp only [← IsoOn_univ] at hu hv ⊢
  exact hu.box_isoOn_bilin hv L hD hr

end Ultra.GBound

/-! ## Triangular bootstrap -/

namespace Ground

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inputs for local boot: spatial estimates to levels (n+2,n+1), classical
two derivatives on the domain. No collar of prescribed size needed. -/
structure LocalSeed (R : Hy ℝ → Hy ℝ → Prop) (D : Hy Box) (n : ℕ)
    (T : Hy (Set ℝ)) (X : Hy (Set (V 3))) (u : HC (Ground E)) (A : Hy ℝ) : Prop where
  span : Ev (Span T)
  space : Ev (IsOpen X)
  cd : Ev (D.At (u.ClassOn 2 T X))
  val : GBound R ((RgOn (n+2) 0 T X).box D) u A
  dt : GBound R ((RgOn (n+1) 0 T X).box D) u.dt A

namespace LocalSeed

variable [RegAPI] {n : ℕ}

/-- If acceleration can be estimated at the next level, one can bootstrap
through a full isotropic level. -/
theorem boot [FiniteDimensional ℝ E] [GRel R b] {u : HC (Ground E)}
    (h : LocalSeed R D n T X u A)
    (ha : ∀ k j, k+j = n →
      GBound R ((RgOn (k+2) j T X).box D) u A →
      GBound R ((RgOn (k+1) j T X).box D) u.dt A →
      GBound R ((RgOn k j T X).box D) u.dt.dt A) :
    GBound R ((IsoOn (n+2) T X).box D) u A := by
  have hc : Ev (D.At (u.ClassOn 1 T X)) :=
    h.cd.mono fun h _ ha => (h ha).of_le (by decide)
  have hc' : Ev (D.At (u.dt.ClassOn 1 T X)) :=
    h.cd.mono fun h _ ha => (h ha).dt
  have pair (k j) (hk : k+j = n+1) :
      GBound R ((RgOn (k+1) j T X).box D) u A ∧
      GBound R ((RgOn k j T X).box D) u.dt A := by
    induction j generalizing k with
    | zero =>
      rw [Nat.add_zero] at hk
      subst k
      exact ⟨h.val,h.dt⟩
    | succ j ih =>
      obtain ⟨hu,ht⟩ := ih (k+1) (by omega)
      exact ⟨(h.val.box_rgOn_of_le (by omega) le_rfl).box_rgOn_of_dt ht hc h.span,
        (h.dt.box_rgOn_of_le (by omega) le_rfl).box_rgOn_of_dt
          (ha k j (by omega) hu ht) hc' h.span⟩
  refine GBound.box_isoOn_of_rg fun k j hk => ?_
  cases j with
  | zero => rw [Nat.add_zero] at hk; exact hk.symm ▸ h.val
  | succ j =>
    exact (h.val.box_rgOn_of_le (by omega) le_rfl).box_rgOn_of_dt
      (pair k j (by omega)).2 hc h.span

variable {I : Type} [Fintype I]

open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice

/-- Local boot for the linear equation, at any scale. -/
theorem boot_actual [GRel R b] {K : Type} [NormedRing K]
    [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    {u : HC (Ground (I → K))} (h : LocalSeed R D n T X u A)
    {l : HC (Ground (LC I K))}
    (hn : Ev (D.At (∀ t ∈ T, ∀ x ∈ X, (l t x).a 0 0 = -1)))
    (hD : b.PowClosed D.dim)
    (hl : l ≲g[b, (IsoOn n T X).box D] 1)
    (he : GBound R ((IsoOn n T X).box D) (actual.op l u) A) :
    GBound R ((IsoOn (n+2) T X).box D) u A := by
  refine h.boot fun k j hk hu ht => ?_
  have h₁ := (hl.box_isoOn_rg hk.le).box_rgOn_bilin
    (hu.box_rgOn_j2x ht h.cd h.space) (LC.residL I K) hD .right
  simp only [one_mul] at h₁
  refine ((RgOn_evValid.box D).sub (he.box_isoOn_rg hk.le) h₁).box_rgOn_congr ?_
  filter_upwards [hn, h.cd] with _ hn hc _ a t ht x hx
  change actual.op l u t x - (l t x).resid (noTT (u.j2 t x)) = _
  rw [op_actual, LC.resid_noTT, hn a t ht x hx, neg_one_smul, (hc a).hess ht hx,
    ← sub_eq_add_neg, sub_sub_cancel]
  rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : Form P I} {p : HC (Ground P)} {u : HC (Ground (I → ℝ))}

/-- Local boot for the nonlinear equation. -/
theorem boot_form (h : LocalSeed b.Bound D n T X u 1)
    (hf : F.Regular) (hD : Ev (D.dim ≤ d))
    (hc : BoxCompactOn D T X (fun t x => (p t x, u t x)))
    (hp : p ≲g[b, (IsoOn n T X).box D] 1)
    (he : F.eval p u ≲g[b, (IsoOn n T X).box D] 1) :
    u ≲g[b, (IsoOn (n+2) T X).box D] 1 := by
  refine h.boot fun k j hk hu ht => ?_
  obtain ⟨_,hK,hc⟩ := hc
  have hz : Form.stateX p u ≲g[b, (RgOn k j T X).box D] 1 :=
    (hp.box_isoOn_rg hk.le).box_rgOn_prod (hu.box_rgOn_j2x ht h.cd h.space)
  have h₁ := hz.box_rgOn_comp_germ hD (hf.germ_resid hK) hc
  refine ((RgOn_evValid.box D).sub (he.box_isoOn_rg hk.le) h₁).box_rgOn_congr ?_
  filter_upwards [h.cd] with _ hc _ a t ht x hx
  change F.eval p u t x - F.resid _ = _
  rw [hf.eval_x, add_sub_cancel_left, (hc a).hess ht hx]
  rfl

end LocalSeed
end Ground

theorem Ultra.GBound.box_isoOn_clm_apply_right [GRel R b] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : HC (Ground (E →L[ℝ] F))} {u : HC (Ground E)}
    (hl : L ≲g[b, (IsoOn k T X).box D] 1)
    (hu : GBound R ((IsoOn k T X).box D) u A)
    (hD : b.PowClosed D.dim) :
    GBound R ((IsoOn k T X).box D) (fun t x => L t x (u t x)) A := by
  have h := hl.box_isoOn_bilin hu (ContinuousLinearMap.id ℝ _) hD .right
  simp only [one_mul] at h
  exact h

namespace WJ.Form
open SmoothBranching.WJ.Form

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]

local notation "U" => (I → ℝ)
local notation "Z" => (P × Jet2 U)

/-- Local isotropic version of `WSData`, with full jet. -/
structure IsoData (F : Form P I) (b : Budget) (D : Hy Box) (k : ℕ)
    (T : Hy (Set ℝ)) (X : Hy (Set (V 3)))
    (p : HC (Ground P)) (u : HC (Ground U)) : Prop where
  regular : F.Regular
  dim : ∃ d, Ev (D.dim ≤ d)
  env : p ≲g[b, (IsoOn k T X).box D] 1
  jet : u.j2 ≲g[b, (IsoOn k T X).box D] 1
  compact : BoxCompactOn D T X (fun t x => (p t x, u t x))

namespace IsoData

variable {F : Form P I} {p dp : HC (Ground P)} {u du : HC (Ground (I → ℝ))}
    (h : F.IsoData b D k T X p u)
include h

theorem powClosed : b.PowClosed D.dim :=
  let ⟨_,hd⟩ := h.dim; (.of_le (.const _) hd)

theorem state : Form.state p u ≲g[b, (IsoOn k T X).box D] 1 :=
  h.env.box_isoOn_prod h.jet

theorem comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Z → E}
    (hg : ∀ {K : Set (P × U)}, IsCompact K → GermGrowth b g {z | (z.1,z.2.1.1) ∈ K}) :
    (fun t => g ∘ Form.state p u t) ≲g[b, (IsoOn k T X).box D] 1 :=
  let ⟨_,hd⟩ := h.dim
  let ⟨_,hK,hc⟩ := h.compact
  h.state.box_isoOn_comp_germ hd (hg hK) hc

variable [FiniteDimensional ℝ P]

theorem eval : F.eval p u ≲g[b, (IsoOn k T X).box D] 1 :=
  h.comp h.regular.germ_resid

theorem coeff : F.coeff p u ≲g[b, (IsoOn k T X).box D] 1 :=
  h.comp h.regular.germ_lin

theorem jac : F.jac p u ≲g[b, (IsoOn k T X).box D] 1 :=
  h.comp fun hK => (h.regular.germ_resid hK).fderiv

theorem recv : F.recv p u ≲g[b, (IsoOn k T X).box D] 1 :=
  h.jac.box_isoOn_clm ((ContinuousLinearMap.compL ℝ P Z U).flip (.inl ..))

variable [GRel R b]

theorem deval (hdp : GBound R ((IsoOn k T X).box D) dp A)
    (hz : GBound R ((IsoOn k T X).box D) du.j2 A) :
    GBound R ((IsoOn k T X).box D) (F.deval p u dp du) A :=
  h.jac.box_isoOn_clm_apply_right (hdp.box_isoOn_prod hz) h.powClosed

theorem dcoeff (hdp : GBound R ((IsoOn k T X).box D) dp A)
    (hz : GBound R ((IsoOn k T X).box D) du.j2 A) :
    GBound R ((IsoOn k T X).box D) (F.dcoeff p u dp du) A :=
  (h.comp fun hK => (h.regular.germ_lin hK).fderiv).box_isoOn_clm_apply_right
    (hdp.box_isoOn_prod hz) h.powClosed

/-- Local boot for a variation. -/
theorem boot_variation [RegAPI]
    (hd : LocalSeed R D k T X du A)
    (hdp : GBound R ((IsoOn k T X).box D) dp A)
    (he : GBound R ((IsoOn k T X).box D) (F.deval p u dp du) A) :
    GBound R ((IsoOn (k+2) T X).box D) du A := by
  refine hd.boot_actual (.of_forall fun _ _ _ _ _ => h.regular.coeff_tt ..)
    h.powClosed h.coeff ?_
  refine ((IsoOn_evValid.box D).sub he
    (h.recv.box_isoOn_clm_apply_right hdp h.powClosed)).box_congr (.of_forall fun _ => ?_)
  dsimp only [Pi.sub_apply]
  rw [h.regular.deval_split, add_sub_cancel_right]

end IsoData
end WJ.Form

/-! ## Single fields -/

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem localSeed {u : Hy (Ground E)} (hu : GBound R (RgOn (k+2) 0 T X) u A)
    (ht : GBound R (RgOn (k+1) 0 T X) u.dt A)
    (hc : Ev (u.ClassOn 2 T X)) (hT : Ev (Span T)) (hX : Ev (IsOpen X)) :
    LocalSeed R (Box.unit ∅) k T X u A :=
  ⟨hT,hX,filter_all _i => fun _ _ => ¡hc,hu.const_box RgOn_evValid _,ht.const_box RgOn_evValid _⟩

variable [RegAPI] {I : Type} [Fintype I]

theorem local_boot_actual [GRel R b] {K : Type} [NormedRing K]
    [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    {u : Hy (Ground (I → K))} (hu : GBound R (RgOn (k+2) 0 T X) u A)
    (ht : GBound R (RgOn (k+1) 0 T X) u.dt A)
    (hc : Ev (u.ClassOn 2 T X)) (hT : Ev (Span T)) (hX : Ev (IsOpen X))
    {l : Hy (Ground (LC I K))}
    (hn : Ev (∀ t ∈ T, ∀ x ∈ X, (l t x).a 0 0 = -1))
    (hl : l ≲g[b, IsoOn k T X] 1)
    (he : GBound R (IsoOn k T X) (WaveChoice.actual.op l u) A) :
    GBound R (IsoOn (k+2) T X) u A :=
  ((hu.localSeed ht hc hT hX).boot_actual (filter_all _i => fun _ _ => ¡hn) (.const _)
    (hl.const_box IsoOn_evValid _) (he.const_box IsoOn_evValid _)).of_const_box

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : Form P I} {p : Hy (Ground P)} {u : Hy (Ground (I → ℝ))}

theorem local_boot_form (hu : u ≲g[b, RgOn (k+2) 0 T X] 1)
    (ht : u.dt ≲g[b, RgOn (k+1) 0 T X] 1)
    (hc : Ev (u.ClassOn 2 T X)) (hT : Ev (Span T)) (hX : Ev (IsOpen X))
    (hf : F.Regular) {S : Set (P × (I → ℝ))} (hS : IsCompact S)
    (hs : Ev (∀ t ∈ T, ∀ x ∈ X, (p t x, u t x) ∈ S))
    (hp : p ≲g[b, IsoOn k T X] 1)
    (he : F.eval p u ≲g[b, IsoOn k T X] 1) :
    u ≲g[b, IsoOn (k+2) T X] 1 :=
  ((hu.localSeed ht hc hT hX).boot_form hf (.of_forall le_rfl)
    ⟨_, hS, filter_all _i => fun _ _ => ¡hs⟩
    (hp.const_box IsoOn_evValid _) (he.const_box IsoOn_evValid _)).of_const_box

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
