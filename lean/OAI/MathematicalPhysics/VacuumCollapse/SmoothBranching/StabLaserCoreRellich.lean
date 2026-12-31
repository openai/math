module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserCoreHodge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Work of the rough coefficients

Rellich-type tests for the perturbation of a wave operator. At energy
level, one derivative of the wave is bounded, so we need a cancellation
in pairing the leading perturbation with the tested derivative. The Hodge
file set up an algebraic way to do this even with nonlocal multipliers:
it suffices to check the error terms from a single integration by parts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

namespace Stab.Laser.Core
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open _root_.Set _root_.Filter MeasureTheory WJ Gauge Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X4" => V 4

/-- We use a basic integration identity on the torus. -/
def CellFTC : Prop :=
  ∀ (u : V 3 → ℝ), ContDiff ℝ 1 u → TPer u → ∀ i : Fin 3, ∫ x, pd i u x ∂tvol = 0

/-! ## An additive integral modulo infinitesimals

We use an extension simply to make additivity unconditional and to
allow outer L¹ estimates as elsewhere.
-/

namespace Ledger

variable {α : Type} [MeasurableSpace α]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Valid.hahn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (h : p.Valid) (F : E →ₗ.[ℝ] ℝ)
    (m : ∀ f : F.domain, p.mem f ∧ F f ≤ p.norm f) :
    ∃ L : E →ₗ[ℝ] ℝ, (∀ f : F.domain, L f = F f) ∧ ∀ f r, p f r → |L f| ≤ r := by
  obtain ⟨π,eq⟩ := (LinearMap.id : h.dom →ₗ[ℝ] h.dom).exists_extend
  let N f := p.norm (π f)
  have s f (hf : p.mem f) : N f = p.norm f := by
    have e : π f = ⟨f,hf⟩ := LinearMap.congr_fun eq ⟨f,hf⟩
    unfold N; rw [e]
  have hom c (hc : 0 < c) (f) : N (c • f) = c * N f := by
    unfold N
    rw [map_smul]
    exact (h.norm_smul c (π f).property).trans (by rw [abs_of_pos hc])
  have add f g : N (f+g) ≤ N f + N g := by
    unfold N
    rw [map_add]
    exact h.norm_add_le (π f).property (π g).property
  obtain ⟨L,d,g⟩ := exists_extension_of_le_sublinear F N hom add
    (fun f => (m f).2.trans_eq (s f (m f).1).symm)
  have b f r (hf : p f r) := ((g f).trans_eq (s f ⟨_,hf⟩)).trans (h.norm_le hf)
  exact ⟨L,d,fun f r hf => abs_le'.mpr ⟨b f r hf,by simpa using b _ _ (h.neg hf)⟩⟩

theorem extension (μ : Measure α) :
    ∃ L : (α → ℝ) →ₗ[ℝ] ℝ,
      (∀ f, Integrable f μ → L f = ∫ x, f x ∂μ) ∧
      ∀ f r, L1 μ f r → |L f| ≤ r := by
  let A : Submodule ℝ (α → ℝ) := {
    carrier := {f | Integrable f μ}
    zero_mem' := integrable_zero _ _ _
    add_mem' := fun hf hg => Integrable.add hf hg
    smul_mem' := fun c _ hf => Integrable.smul c hf }
  let F : (α → ℝ) →ₗ.[ℝ] ℝ := ⟨A,{
    toFun := fun f => ∫ x, f.val x ∂μ
    map_add' := fun f g => integral_add f.property g.property
    map_smul' := fun c f => integral_smul c _ }⟩
  let p := L1 (E := ℝ) μ
  have h : p.Valid := L_valid
  have m (f : F.domain) : p.mem f.val ∧ F f ≤ p.norm f := by
    have t : p.mem f.val := ⟨_,ball.lof_integrable (Integrable.norm f.property)⟩
    exact ⟨t,(le_abs_self _).trans (ball.lintegral (h.self t))⟩
  obtain ⟨L,d,g⟩ := h.hahn F m
  exact ⟨L,fun f hf => d ⟨f,hf⟩,g⟩

def tiny : AddSubgroup (UIdx → ℝ) where
  carrier := {x | x ‹UIdx› ≺ 1}
  zero_mem' := by change 0 ≺ 1; ugrow []
  add_mem' := by
    intro x y hx hy
    change x ‹UIdx› ≺ 1 at hx
    change y ‹UIdx› ≺ 1 at hy
    change x ‹UIdx› + y ‹UIdx› ≺ 1
    ugrow [hx,hy]
  neg_mem' := by
    intro x hx
    change x ‹UIdx› ≺ 1 at hx
    change -(x ‹UIdx›) ≺ 1
    ugrow [hx]

abbrev Value := (UIdx → ℝ) ⧸ tiny

def residue (x : Hy ℝ) : Value := QuotientAddGroup.mk' tiny @x

theorem residue_zero (x : Hy ℝ) : residue x = 0 ↔ x ≺ 1 :=
  QuotientAddGroup.eq_zero_iff _

theorem twice {x : Value} (h : x+x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective tiny x
  rw [← map_add] at h
  have d := (residue_zero (fun [i : UIdx] => y i + y i)).mp h
  exact (residue_zero (fun [i : UIdx] => y i)).mpr (by ugrow [d])

def extInt (μ : Measure α) := (extension μ).choose

def total (μ : Hy (Measure α)) (f : Hy (α → ℝ)) :=
  residue (extInt μ f)

variable {μ : Hy (Measure α)} {f g : Hy (α → ℝ)}

theorem add :
    total μ (fun x => f x + g x) = total μ f + total μ g := by
  unfold total residue
  rw [← map_add]
  exact congrArg _ (funext fun _ => map_add (extInt μ) f g)

theorem sum {J : Type} {v : Hy (J → α → ℝ)} {s : Finset J} :
    total μ (fun x => ∑ j ∈ s, v j x) = ∑ j ∈ s, total μ (v j) := by
  unfold total residue
  rw [← map_sum]
  refine congrArg _ (funext fun i => ?_)
  rw [Finset.sum_apply, ← map_sum]
  exact congrArg _ (funext fun _ => (Finset.sum_apply ..).symm)

theorem small (h : f ≺₀g[L1 μ] 1) : total μ f = 0 := by
  obtain ⟨r,a,b⟩ := h
  have t : Ev (|extInt μ f| ≤ r) :=
    a.mono fun h => (extension μ).choose_spec.2 _ _ h
  exact (residue_zero _).mpr (by ugrow [t,b])

theorem congr (e : Ev (∀ᵐ x ∂μ, f x = g x)) : total μ f = total μ g := by
  have v : (fun x => f x - g x) ≺₀g[L1 μ] 1 :=
    GBound.lzero.lcongr (e.mono fun h => h.mono fun _ hx => (sub_eq_zero.mpr hx).symm)
  have a := add (μ := μ) (f := fun x => f x - g x) (g := g)
  rw [small v,zero_add] at a
  simpa only [sub_add_cancel] using a

theorem total_zero (h : Ev (Integrable f μ)) :
    total μ f = 0 ↔ (∫ x, f x ∂μ) ≺ 1 := by
  have e : Ev (extInt μ f = ∫ x, f x ∂μ) :=
    h.mono fun h => (extension μ).choose_spec.1 _ h
  rw [total,residue_zero]
  constructor <;> intro t <;> ugrow [e,t]

theorem integral (h : total μ f = 0) : (∫ x, f x ∂μ) ≺ 1 := by
  by_cases hi : Ev (Integrable f μ)
  · exact (total_zero hi).mp h
  · have e : Ev (∫ x, f x ∂μ = 0) :=
      (ev_not.mpr hi).mono fun hi => integral_undef hi
    ugrow [e]

end Ledger

structure Sampler (α : Type) [MeasurableSpace α] where
  μ : Hy (Measure α)
  atPt : Hy (α → X4)

variable {α : Type} [MeasurableSpace α]
  {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  {T : ℝ} {P₀ : X4 → LC I ℝ} {P : Hy (X4 → LC I ℝ)}

def bulkRead (T : ℝ) : Sampler X4 := ⟨cyl 0 T,id⟩

def readAt (t : Hy ℝ) : Sampler (V 3) := ⟨tvol,tx t⟩

namespace Sampler

def read (S : Sampler α) (f : Hy (X4 → ℝ)) : Ledger.Value :=
  Ledger.total S.μ (fun y => f (S.atPt y))

def InCell (T : ℝ) (S : Sampler α) : Prop :=
  Ev (∀ᵐ y ∂S.μ, S.atPt y ∈ cell T)

variable {S : Sampler α}

theorem InCell.congr (h : S.InCell T) {f g : Hy (X4 → ℝ)}
    (e : Ev (∀ x ∈ slab T, f x = g x)) : S.read f = S.read g := by
  apply Ledger.congr
  filter_upwards [h,e] with _ a e
  exact a.mono fun _ d => e _ d.1

theorem read_add (S : Sampler α) (f g : Hy (X4 → ℝ)) :
    S.read (fun x => f x + g x) = S.read f + S.read g := Ledger.add

theorem read_sum (S : Sampler α) {J : Type} (w : Hy (J → X4 → ℝ)) (l : Finset J) :
    S.read (fun x => ∑ j ∈ l, w j x) = ∑ j ∈ l, S.read (w j) :=
  Ledger.sum (v := fun j y => w j (S.atPt y))

structure IBP (T : ℝ) (S : Sampler α) (i : Fin 4) : Prop where
  cell : S.InCell T
  vanishes : ∀ {u : Hy (X4 → ℝ)}, Ev (TField 1 0 T u) →
    (∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → slice u t ≺₀g[L1 tvol] 1) →
    S.read (pd i u) = 0

end Sampler

/-! ## Integration on the slab -/

theorem TField.slice_int {n} {u : X4 → E} (h : TField n 0 T u)
    {t} (ht : t ∈ Icc 0 T) :
    Integrable (slice u t) tvol :=
  (h.slice_cd ht).continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem TField.bulk_int {n} {u : X4 → E} (h : TField n 0 T u) :
    Integrable u (cyl 0 T) := by
  rw [cyl_eq]
  exact ContinuousOn.integrableOn_compact cell_compact (fun x hx =>
    (h.cd x hx.1).continuousAt.continuousWithinAt)

theorem cyl_integral {u : X4 → ℝ} (h : Integrable u (cyl 0 T)) :
    (∫ x, u x ∂(cyl 0 T)) = ∫ t in Icc 0 T, ∫ y, slice u t y ∂tvol := by
  rw [cyl_eq] at *
  exact integral_txProd h

namespace TField

variable {u : X4 → ℝ} (h : TField 1 0 T u)
include h

theorem ftc_x (g : CellFTC) {t} (ht : t ∈ Icc 0 T) (j : Fin 3) :
    ∫ y, slice (pd j.succ u) t y ∂tvol = 0 := by
  rw [← g _ (h.slice_cd ht) (h.per t ht) j]
  exact integral_congr_ae (.of_forall fun y =>
    (pd_tx_right ((h.cd _ (by simpa)).differentiableAt (by decide)) j).symm)

theorem ftc_t (p : 0 < T) :
    (∫ x, pd 0 u x ∂(cyl 0 T)) = (∫ y, slice u T y ∂tvol) - ∫ y, slice u 0 y ∂tvol := by
  have : SFinite (tvol (n := 3)) := by unfold tvol; infer_instance
  have d := h.partial' p (m := 0) (by decide) 0
  rw [cyl_integral d.bulk_int,integral_integral_swap,
    ← integral_sub (h.slice_int ⟨p.le,le_rfl⟩) (h.slice_int ⟨le_rfl,p.le⟩)]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp [slice]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le p.le]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u (tx t y))
    · rw [uIcc_of_le p.le]
      exact fun t ht =>
        hasDerivAt_tx_left ((h.cd _ (by simpa)).differentiableAt (by decide))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le p.le]
      exact fun t ht => ((d.cd _ (by simpa)).continuousAt.comp
        (f := fun t => tx t y) (continuous_id.tx continuous_const).continuousAt).continuousWithinAt
  · exact (cyl_MP ..).integrable_comp_of_integrable d.bulk_int

end TField

theorem bulk_ibp (p : 0 < T) (g : CellFTC) (i : Fin 4) :
    (bulkRead T).IBP T i := by
  refine ⟨cell_ae,?_⟩
  intro u h w
  have d := h.mono fun h => (h.partial' p (m := 0) (by decide) i).bulk_int
  apply (Ledger.total_zero d).mpr
  cases i using Fin.cases with
  | zero =>
    ugrow [h.mono fun h => h.ftc_t p, (w 0 (.of_forall ⟨le_rfl,p.le⟩)).lintegral_real,
      (w T (.of_forall ⟨p.le,le_rfl⟩)).lintegral_real]
  | succ j =>
    have e : Ev (∫ x, pd j.succ u x ∂(cyl 0 T) = 0) := by
      filter_upwards [h,d] with _ h d
      rw [cyl_integral d]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => h.ftc_x g ht j
    ugrow [e]

theorem time_cell {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) : (readAt t).InCell T :=
  ht.mono fun ht => (ae_restrict_mem measurableSet_Icc).mono fun y hy =>
    show tx t y ∈ cell T from ⟨by simpa,by simpa⟩

theorem time_ibp (p : 0 < T) (g : CellFTC) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T))
    (j : Fin 3) : (readAt t).IBP T j.succ := by
  refine ⟨time_cell ht,?_⟩
  intro u h _
  have d : Ev (Integrable (slice (pd j.succ u) t) tvol) :=
    filter_all _ => ((¡h).partial' p (m := 0) (by decide) _).slice_int ¡ht
  have e : Ev (∫ y, slice (pd j.succ u) t y ∂tvol = 0) := filter_all _ => (¡h).ftc_x g ¡ht j
  exact (Ledger.total_zero d).mpr (by ugrow [e])

namespace Work

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

structure Test (T : ℝ) (b : X4 → Form E) : Prop where
  field : TField 1 0 T b
  symm : ∀ x ∈ slab T, ∀ v w, b x v w = b x w v

theorem limited {b : X4 → E} (h : TField 1 0 T b) {x : Hy X4} (hx : Ev (x ∈ cell T)) :
    ‖b x‖ ≲ 1 ∧ ∀ i, ‖pd i b x‖ ≲ 1 := by
  obtain ⟨p,m,t⟩ := cell_compact.exists_near hx
  have c := h.cd p m.1
  exact ⟨limited_of_near (t.map_nhds c.continuousAt),fun i => limited_of_near
    (t.map_nhds (c.pd i (m := 0) (by decide)).continuousAt)⟩

structure Subtle (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ))
    (b : Hy (X4 → E)) : Prop where
  field : Ev (TField 1 0 T b)
  small : ∀ x : Hy X4, Ev (x ∈ cell T) → ‖b x‖ ≺ 1
  diff : ∀ x : Hy X4, Ev (x ∈ cell T) → ∀ i, ‖pd i b x‖ ≲ defect P₀ P x

/-- The test form times one entry of the principal perturbation. -/
structure Faint (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ))
    (b : Hy (X4 → Form E)) : Prop extends Subtle T P₀ P b where
  test : Ev (Test T b)

variable {b : Hy (X4 → Form E)}
  {f g : Hy (X4 → E)}

def contract (b : X4 → Form E) (f g : X4 → E) (x : X4) := b x (f x) (g x)

theorem contract_field {b : X4 → Form E} {f g : X4 → E}
    (h : Test T b) (u : TField 1 0 T f) (v : TField 1 0 T g) :
    TField 1 0 T (contract b f g) :=
  ⟨fun x hx => ((h.field.cd x hx).clm_apply (u.cd x hx)).clm_apply (v.cd x hx),
    fun t ht => ((h.field.per t ht).map₂ (u.per t ht) (· <| ·)).map₂ (v.per t ht) _⟩

theorem deriv {b : X4 → Form E} {f g : X4 → E}
    (h : Test T b) (u : TField 1 0 T f) (v : TField 1 0 T g) (i : Fin 4)
    (x : X4) (hx : x ∈ slab T) :
    pd i (contract b f g) x =
      contract b (pd i f) g x + contract b (pd i g) f x + contract (pd i b) f g x := by
  have a := (h.field.cd x hx).differentiableAt (by decide)
  have c := (u.cd x hx).differentiableAt (by decide)
  unfold contract
  rw [pd_clm_apply (a.clm_apply c) ((v.cd x hx).differentiableAt (by decide)),
    pd_clm_apply a c,add_apply,h.symm x hx (f x) (pd i g x)]
  abel

theorem Faint.slice (h : Faint T P₀ P b) {t : Hy ℝ}
    (ht : Ev (t ∈ Icc 0 T))
    (u : slice f t ≲g[L2 tvol] 1) (v : slice g t ≲g[L2 tvol] 1) :
    slice (contract b f g) t ≺₀g[L1 tvol] 1 := by
  apply (u.lprod_one v).ltiny (fun y => tx t y ∈ cell T) (time_cell ht)

  intro y hy
  simp only [Core.slice,contract,Real.norm_eq_abs]
  vgrow [h.small _ hy]

def Cross {F : Type} [NormedAddCommGroup F]
    (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ))
    (S : Sampler α) (f : Hy (X4 → F)) (g : Hy (X4 → E)) : Prop :=
  (fun y => defect P₀ P (S.atPt y) * ‖f (S.atPt y)‖ * ‖g (S.atPt y)‖)
    ≺₀g[L1 S.μ] 1

theorem Faint.flip [Nonempty α] (h : Faint T P₀ P b)
    {S : Sampler α} {i : Fin 4} (r : S.IBP T i)
    (u : Signal T f) (v : Signal T g) (w : Cross P₀ P S f g) :
    S.read (contract b (pd i f) g) = -S.read (contract b (pd i g) f) := by
  have z : S.read (pd i (contract b f g)) = 0 := r.vanishes
    (filter_all _ => contract_field ¡h.test ¡u.field ¡v.field)
    (fun t ht => h.slice ht (u.bound t ht) (v.bound t ht))
  have d : S.read (contract (pd i b) f g) = 0 := by
    apply Ledger.small
    apply GBound.ldomOn w _ r.cell
    intro y hy
    simp only [contract,Real.norm_eq_abs]
    vgrow [h.diff _ hy i]

  apply eq_neg_of_add_eq_zero_left
  rw [← z, ← add_zero (_ + _), ← d, ← S.read_add, ← S.read_add]
  exact (r.cell.congr (filter_all _ => deriv ¡h.test ¡u.field ¡v.field i)).symm

open Hodge

theorem Faint.drop (h : Faint T P₀ P b)
    (c : Calm T P₀ P) (ftc : CellFTC) {u : Address → Hy (X4 → E)}
    (t : Tower T u) (q : ∀ x, Quiet T P₀ P (u x))
    (k : Fin 3) (w : Word) (i j : Fin 4) :
    (bulkRead T).read (contract b (pd k.succ (u (0,i))) (u (w,j))) = 0 := by
  let S := bulkRead T
  let B (k : Fin 4) (x y : Address) :=
    S.read (contract b (pd k (u x)) (u y))
  suffices rule : Rule B from Ledger.twice (rule.cancel k w i j)
  have r k : S.IBP T k := bulk_ibp c.positive ftc k
  have a {k l x z} (e : Ev (∀ p ∈ slab T, pd k (u x) p = pd l (u z) p)) (y) :
      B k x y = B l z y :=
    (r k).cell.congr (e.mono fun e p hp => by unfold contract; rw [e p hp])
  refine ⟨fun k x y => h.flip (r k) (t.sig x) (t.sig y) (c.cross (q x) (q y)),
    fun w k l => a (t.grad w k l),
    fun x r i j => a ((t.curl x).mono fun d p hp => (d p hp).left i j r),
    fun x r i j => a ((t.curl x).mono fun d p hp => (d p hp).right i r j),
    ?_⟩
  intro l x y
  unfold B
  rw [← S.read_sum]
  apply (r l).cell.congr
  filter_upwards [t.trace y] with _ e p hp
  unfold contract
  rw [← map_sum, ← e p hp]
  rfl

theorem weigh {b : X4 → E} (h : TField 1 0 T b)
    (c : Calm T P₀ P) (L : Mat 4 4 →L[ℝ] ℝ) :
    Subtle T P₀ P (fun x => L (principal P x - principal P₀ x) • b x) := by
  constructor
  · filter_upwards [c.actual'] with _ r
    have t : TField 1 0 T (fun x => principal P x - principal P₀ x) :=
      ⟨fun x hx => (r.principal_cd hx).sub (c.limit.principal_cd hx),
        fun t ht => (r.per t ht).map₂ (c.limit.per t ht) (fun a b => a.a - b.a)⟩
    exact ⟨fun x hx => ((t.comp L).cd x hx).smul (h.cd x hx),
      fun k hk => ((t.comp L).per k hk).map₂ (h.per k hk) _⟩
  · intro x hx
    vgrow [c.small (hx.mono fun d => d.1) (compact_bound cell_compact hx), (limited h hx).1]
  · intro x hx i
    have e : Ev (pd i (fun x => L (principal P x - principal P₀ x) • b x) x =
        L (pd i (principal P) x - pd i (principal P₀) x) • b x +
          L (principal P x - principal P₀ x) • pd i b x) := by
      filter_upwards [c.actual',hx] with _ r d
      have a := (r.principal_cd d.1).differentiableAt (by decide)
      have v := (c.limit.principal_cd d.1).differentiableAt (by decide)
      have w : DifferentiableAt ℝ (fun y => principal P y - principal P₀ y) x := a.sub v
      have w' : DifferentiableAt ℝ (fun y => L (principal P y - principal P₀ y)) x :=
        L.differentiableAt.comp x w
      rw [pd_fun_smul w' ((h.cd x d.1).differentiableAt (by decide)),
        pd_clm_comp L w,pd_fun_sub a v]
    have u : Ev (‖principal P x - principal P₀ x‖ ≤ ‖P x - P₀ x‖) :=
      .of_forall (le_max_left ..)
    have w : Ev (‖pd i (principal P) x - pd i (principal P₀) x‖ ≤
        ‖grad (principal P) x - grad (principal P₀) x‖) :=
      .of_forall (norm_le_pi_norm (grad (principal P) x - grad (principal P₀) x) i)
    unfold defect
    vgrow [e,u,w,(limited h hx).1,(limited h hx).2 i]

theorem Test.subtle {b : X4 → Form E} (h : Test T b)
    (c : Calm T P₀ P) (L : Mat 4 4 →L[ℝ] ℝ) :
    Faint T P₀ P (fun x => L (principal P x - principal P₀ x) • b x) :=
  let g := weigh h.field c L
  ⟨g,g.field.mono fun f => ⟨f,fun x hx v w =>
    congrArg (L (principal P x - principal P₀ x) * ·) (h.symm x hx v w)⟩⟩

structure Trial (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ))
    (u F : Hy (X4 → E)) : Prop where
  calm : Calm T P₀ P
  field : Ev (TField 2 0 T u)
  jet : Quiet T P₀ P (j1 u)
  err : ∀ x : Hy X4, Ev (x ∈ cell T) →
    ‖F x - wavePrincipal (principal P x - principal P₀ x) u x‖ ≲
      defect P₀ P x * ‖j1 u x‖

variable {u F : Hy (X4 → E)}
variable (t : Trial T P₀ P u F)
include t

theorem Trial.pd_quiet (i : Fin 4) : Quiet T P₀ P (pd i u) :=
  t.jet.comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..))

omit t in
def part (P₀ P : X4 → LC I ℝ) (b : X4 → Form E) (i j : Fin 4) (x : X4) :=
  (principal P x - principal P₀ x) i j • b x

theorem Trial.read [Nonempty α] {B : X4 → Form E} (h : Test T B)
    {S : Sampler α} (m : S.InCell T) (w : Cross P₀ P S (j1 u) g)
    (ok : ∀ a : Hy (X4 → Form E), Faint T P₀ P a → ∀ (i : Fin 3) (j : Fin 4),
      S.read (contract a (pd i.succ (pd j u)) g) = 0) :
    S.read (contract B F g) = 0 := by
  let W : Hy (X4 → E) := fun x => wavePrincipal (principal P x - principal P₀ x) u x
  have z : S.read (contract B (F - W) g) = 0 := by
    apply Ledger.small
    apply GBound.ldomOn w _ m
    intro y hy
    simp only [contract,W,Pi.sub_apply,Real.norm_eq_abs]
    vgrow [t.err _ hy,(limited h.field hy).1]
  have e : S.read (contract B F g) =
      S.read (contract B (F-W) g) +
        ∑ i, ∑ j, S.read (contract (part P₀ P B i j) (pd i (pd j u)) g) := by
    simp_rw [← S.read_sum, ← S.read_add]
    apply m.congr
    apply Ev.of_forall
    intro _ x hx
    simp only [contract,part,W,Pi.sub_apply,wavePrincipal,map_sub,map_sum,map_smul]

    simp
  rw [e,z,zero_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have a : Faint T P₀ P (part P₀ P B i j) :=
    h.subtle t.calm (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  cases i using Fin.cases with
  | succ i => exact ok _ a i j
  | zero =>
    cases j using Fin.cases with
    | succ j =>
      rw [← ok _ a j 0]
      exact m.congr (t.field.mono fun h x hx => by unfold contract; rw [pd_comm (h.cd x hx)])
    | zero =>
      apply Ledger.small
      apply GBound.lzero.lcongr
      filter_upwards [m,t.calm.actual'] with _ m r
      filter_upwards [m] with y hy
      have h0 : (principal P (S.atPt y) - principal P₀ (S.atPt y)) 0 0 = 0 :=
        sub_eq_zero.mpr ((r.good _ hy.1).2.trans (t.calm.limit.good _ hy.1).2.symm)
      simp [contract,part,h0]

end Work

theorem TField.pd_eq {u v : X4 → E}
    (a : TField 1 0 T u) (b : TField 1 0 T v)
    (p : 0 < T) (e : ∀ x ∈ slab T, u x = v x)
    (i : Fin 4) (x : X4) (hx : x ∈ slab T) :
    pd i u x = pd i v x := by
  have d := ((a.cd x hx).differentiableAt (by decide)).hasFDerivAt
  have d' := ((b.cd x hx).differentiableAt (by decide)).hasFDerivAt
  have w := (uniqueDiff_slab p x hx).eq d.hasFDerivWithinAt
    (d'.hasFDerivWithinAt.congr e (e x hx))
  unfold pd
  rw [w]

theorem Quiet.congr {f g : Hy (X4 → E)} (q : Quiet T P₀ P f) (r : Signal T g)
    (e : Ev (∀ x ∈ slab T, f x = g x)) :
    Quiet T P₀ P g := by
  refine ⟨r,fun n k d => GBound.lcongr (q.weight n k d) ?_⟩
  filter_upwards [e,bulk_ae 0 T] with _ e h
  apply ae_restrict_of_ae
  filter_upwards [h] with x hx
  rw [e x hx]

namespace Work

open Hodge

variable {u F : Hy (X4 → E)}

theorem Trial.work [FiniteDimensional ℝ E]
    (t : Trial T P₀ P u F) (ftc : CellFTC)
    {B : X4 → Form E} (h : Test T B)
    {v : Address → Hy (X4 → E)} (tower : Tower T v)
    (base : ∀ i, Ev (∀ x ∈ slab T, pd i u x = v (0,i) x))
    (a : Address) :
    (∫ x, B x (F x) (v a x) ∂(cyl 0 T)) ≺ 1 := by
  have q := tower.quiet t.calm.positive fun i =>
    (t.pd_quiet i).congr (tower.sig _) (base i)
  have m : (bulkRead T).InCell T := cell_ae
  suffices (bulkRead T).read (contract B F (v a)) = 0 from Ledger.integral this
  apply t.read h m (t.calm.cross t.jet (q a))
  intro b hb i j
  rw [← hb.drop t.calm ftc tower q i a.1 j a.2]
  apply m.congr
  filter_upwards [(t.pd_quiet j).field, (tower.sig (0,j)).field,base j] with _ g z e x hx
  unfold contract
  rw [g.pd_eq z t.calm.positive e _ x hx]

end Work

/-! ## Negative norm at each time -/

structure OneSlice (v : Hy (V 3 → E)) : Prop where
  cd : Ev (ContDiff ℝ 1 v)
  per : Ev (TPer v)
  bound : v ≲g[L2 tvol] 1
  deriv : grad v ≲g[L2 tvol] 1

variable {v : Hy (V 3 → E)} {t : Hy ℝ}

theorem OneSlice.signal (h : OneSlice v) (T : ℝ) : Signal T (v ∘ sp) := by
  constructor
  · filter_upwards [h.cd,h.per] with _ c p
    have d := c.comp (spCLM 3).contDiff
    exact ⟨fun _ _ => d.contDiffAt, fun t _ => by simpa [slice]⟩
  · intro t _
    unfold slice
    simpa using h.bound

theorem OneSlice.spatial (h : OneSlice v) (t : Hy ℝ) (j : Fin 3) :
    slice (pd j.succ (v ∘ sp)) t ≲g[L2 tvol] 1 := by
  apply h.deriv.lle
  filter_upwards [h.cd] with _ c y
  have d : DifferentiableAt ℝ (v ∘ sp) (tx t y) :=
    (c.comp (spCLM 3).contDiff).differentiable (by decide) _
  unfold slice
  rw [← pd_tx_right d]
  simp only [Function.comp_apply,sp_tx]
  exact norm_le_pi_norm (grad v y) j

theorem Calm.defect_slice [FiniteDimensional ℝ E]
    (c : Calm T P₀ P) (ht : Ev (t ∈ Icc 0 T)) (h : OneSlice v) :
    (fun y => defect P₀ P (tx t y) * ‖v y‖) ≺₀g[L2 tvol] 1 := by
  have m {K : Set X4} (k : IsCompact K) :=
    show Ev (MeasurableSet (tx t ⁻¹' K)) from .of_forall (k.measurableSet.preimage (meas_tx t))
  have d (y : Hy (V 3)) : Ev (tx t y ∈ slab T) := ht.mono fun _ => by simpa [slab]
  apply GBound.lcompact cell_compact (tx t) (time_cell ht)
  intro p hp
  obtain ⟨K,k,a | ⟨s,f,δ,ε,a⟩⟩ := c.zones p hp.1
  · refine ⟨K,k,m a.compact,h.bound.lrestrict.ltiny _
      ((m a.compact).mono fun m => ae_restrict_mem m) ?_⟩
    intro y hy
    simp only [Real.norm_eq_abs]
    ugrow [(a.point _ (d y) hy).1]
  · refine ⟨K,k,m a.compact,?_⟩
    have hd : (fun y => (radius s f.z (tx t y))⁻¹ • v y) ≲g[L2 tvol] 1 := by
      simp only [radius,ShockData.r,sp_tx,tx_zero]
      exact hardy_local h.cd h.per h.bound h.deriv (f.z t)
        (s.K_pos.mono fun p => inv_pos.mpr p) isCompact_Icc
    apply hd.lrestrict.ltiny _ ((m a.compact).mono fun m => ae_restrict_mem m)
    intro y hy
    obtain ⟨g,e,_⟩ := a.point _ (d y) hy
    simp only [norm_smul,Real.norm_eq_abs]
    ugrow [e,a.small,a.tiny,g.frame.r_limited s,Mild.compare g.frame s,radius_pos s f.z (tx t y)]

open Work

theorem Calm.cross_at [FiniteDimensional ℝ E] (c : Calm T P₀ P)
    (ht : Ev (t ∈ Icc 0 T)) (h : OneSlice v)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Hy (X4 → G)} (a : Signal T g) :
    Cross P₀ P (readAt t) g (v ∘ sp) := by
  apply (((c.defect_slice ht h).lprod (a.bound t ht)).trans_base (by ugrow [])).ldom
  intro y
  simp only [readAt,slice,Function.comp_apply,sp_tx,Real.norm_eq_abs]
  ugrow []

theorem Work.Trial.dual [FiniteDimensional ℝ E] {u F : Hy (X4 → E)}
    (a : Trial T P₀ P u F) (ftc : CellFTC)
    (ht : Ev (t ∈ Icc 0 T)) (h : OneSlice v)
    {B : X4 → Form E} (b : Test T B) :
    (∫ y, B (tx t y) (slice F t y) (v y) ∂tvol) ≺ 1 := by
  suffices (readAt t).read (contract B F (v ∘ sp)) = 0 by
    simpa [readAt,contract,slice] using Ledger.integral this
  apply a.read b (time_cell ht) (a.calm.cross_at ht h a.jet.toSignal)
  intro z hz i j
  have q := (a.pd_quiet j).toSignal
  rw [hz.flip (time_ibp a.calm.positive ftc ht i) q (h.signal T) (a.calm.cross_at ht h q),
    neg_eq_zero]
  exact Ledger.small (hz.slice ht (h.spatial t i) (q.bound t ht))

theorem Calm.defect_L2 (c : Calm T P₀ P) (ht : Ev (t ∈ Icc 0 T)) :
    slice (defect P₀ P) t ≺₀g[L2 tvol] 1 := by
  have m : IsFiniteMeasure (tvol (n := 3)) :=
    ⟨by simpa [tvol] using (isCompact_Icc (a := (0:V 3)) (b := 1)).measure_lt_top (μ := volume)⟩
  have h : OneSlice (fun _ => (1:ℝ)) :=
    ⟨.of_forall contDiff_const,.of_forall fun _ _ => rfl,
      (GBound.lunit (.of_forall m)).trans_base (.const _),
      GBound.lzero.lcongr (.of_forall (.of_forall fun _ => by ext; simp [grad,pd_const]))⟩
  unfold slice
  simpa only [norm_one,mul_one] using c.defect_slice ht h

/-! ## Application to solutions in the actual medium -/

def complexL (I : Type) [Fintype I] : LC I ℝ →L[ℝ] LC I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' := by
      intro a b
      refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) ?_)
      all_goals exact Matrix.ext fun _ _ => Complex.ofReal_add ..
    map_smul' := by
      intro r a
      refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) ?_)
      all_goals exact Matrix.ext fun _ _ => Complex.ofReal_mul ..
  }

def residual (P : X4 → LC I ℝ) (u : X4 → I → ℂ) :=
  wc (complexL I ∘ P) u

theorem residual_sub (P Q : X4 → LC I ℝ) (u : X4 → I → ℂ) (x : X4) :
    residual P u x - residual Q u x = residual (P-Q) u x := by
  simp only [residual,wc, ← LC.residL_apply, Function.comp_apply,Pi.sub_apply,map_sub]
  rfl

theorem residual_est (P : Hy (X4 → LC I ℝ)) (u : Hy (X4 → I → ℂ)) (x : Hy X4) :
    ‖residual P u x‖ ≲ ‖P x‖ * ‖j2 u x‖ := by
  simp only [residual,wc, ← LC.residL_apply,Function.comp_apply]
  vgrow []

theorem residual_low (P : Hy (X4 → LC I ℝ)) (u : Hy (X4 → I → ℂ)) (x : Hy X4) :
    ‖residual P u x + wavePrincipal (principal P x) u x‖ ≲
      ‖P x‖ * ‖j1 u x‖ := by
  let L : Hy (LC I ℂ) := complexL I (P x)
  have e : Ev (residual P u x + wavePrincipal (principal P x) u x = -L.lower (j1 u x)) :=
    .of_forall (by
      intro; change -(boxJet L.a (j2 u x).2 + L.lower (j1 u x)) + boxJet L.a (j2 u x).2 = _
      rw [neg_add_rev,add_assoc, neg_add_cancel,add_zero])
  have d : ‖L‖ ≲ ‖P x‖ := by unfold L; vgrow []
  have v : Ev (‖L.b‖ ≤ ‖L‖ ∧ ‖L.c‖ ≤ ‖L‖) :=
    .of_forall ⟨(le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  vgrow [e,d,v,lower_est L (j1 u x)]

variable {u : Hy (X4 → I → ℂ)}

theorem Calm.trial (c : Calm T P₀ P)
    (h : Ev (TField 2 0 T u))
    (sol : Ev (∀ x ∈ slab T, residual P u x = 0))
    (b : Slices 0 T u 1) :
    Trial T P₀ P u (residual P₀ u) := by
  have f : Forced 0 T P u 0 := by
    refine ⟨h,.of_forall fun _ _ _ _ => rfl,?_⟩
    intro x hx _
    have z := residual_low P u x
    have e : Ev (residual P u x + wavePrincipal (principal P x) u x =
        wavePrincipal (principal P x) u x) :=
      filter_all _ => by rw [(¡sol) x ¡hx,zero_add]
    have m : Ev (‖P x‖ ≤ roughness P x) := .of_forall (rough_ineq ..).2.1
    vgrow [e,z,m]
  have q : Mild.Pulse T P₀ P 0 T u 0 1 := ⟨c,.full c.positive,f,b⟩
  refine ⟨c,h,q.quiet GBound.lzero,?_⟩
  intro x hx
  have e : Ev (residual P₀ u x - wavePrincipal (principal P x - principal P₀ x) u x =
      -(residual (P-P₀) u x + wavePrincipal (principal (P-P₀) x) u x)) := by
    filter_upwards [sol,hx] with _ s d
    rw [← residual_sub,s x d.1,zero_sub,neg_add,neg_neg]
    rfl
  have z := residual_low (P-P₀) u x
  simp only [Pi.sub_apply] at z
  unfold defect
  vgrow [e,z]

theorem Calm.fixed (c : Calm T P₀ P)
    {u₀ : X4 → I → ℂ} (h : TField 2 0 T u₀)
    (sol : ∀ x ∈ slab T, residual P₀ u₀ x = 0)
    (ht : Ev (t ∈ Icc 0 T)) :
    slice (residual P u₀) t ≺₀g[L2 tvol] 1 := by
  apply (c.defect_L2 ht).ldomOn _ (time_cell ht)
  intro y hy
  let x : Hy X4 := tx t y
  obtain ⟨p,m,n⟩ := cell_compact.exists_near (x := x) hy
  have d : ContDiffAt ℝ 0 (j2 u₀) p := j2_cd (h.cd p m.1) (by decide)
  have z := residual_est (P-P₀) u₀ x
  simp only [Pi.sub_apply] at z
  have e : Ev (residual P u₀ x = residual (P-P₀) u₀ x) :=
    hy.mono fun h => by rw [← residual_sub,sol x h.1,sub_zero]
  change ‖residual P u₀ x‖ ≲[_] |defect P₀ P x|
  unfold defect
  vgrow [e,z,limited_of_near (n.map_nhds d.continuousAt)]

end Stab.Laser.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
