module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Asymptotic estimates for inward operators

Convenience API for smoothers, extension, and inward paraproduct.
We assume fixed stencil, varying scales and domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll

open Ultra Micro
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {n : ℕ} {r s t σ : ℝ} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {A B : Hy ℝ}

/-! ## Gauge transport -/

namespace Ultra

variable [rel : GRel R b]

theorem GBound.map_factor
    {E F : Hy (Type*)} {p : [UIdx] → Gauge E} {q : [UIdx] → Gauge F}
    {x : [UIdx] → E} {y : [UIdx] → F} {C : Hy ℝ}
    (h : GBound R p x A) (hc : C ≲[b] B)
    (g : Ev (∀ ⦃s⦄, p x s → q y (C * s))) :
    GBound R q y (B*A) :=
  let ⟨a, h, ha⟩ := h
  ⟨C*a, filter_all _i => (¡g) ¡h, GRel.mul_right hc ha⟩

include rel

theorem GBound.map_budget
    {E F : Hy (Type*)} {p : [UIdx] → Gauge E} {q : [UIdx] → Gauge F}
    {x : [UIdx] → E} {y : [UIdx] → F} {C : Hy ℝ}
    (h : GBound R p x A) (hc : C ≲[b] 1)
    (g : Ev (∀ ⦃s⦄, p x s → q y (C * s))) :
    GBound R q y A := by
  simpa only [one_mul] using h.map_factor hc g

theorem GBound.map_constant
    {E F : Hy (Type*)} {p : [UIdx] → Gauge E} {q : [UIdx] → Gauge F}
    {x : [UIdx] → E} {y : [UIdx] → F}
    (h : GBound R p x A) (C : ℝ)
    (g : Ev (∀ ⦃s⦄, p x s → q y (C * s))) :
    GBound R q y A :=
  h.map_budget (b.of_bound (.const C)) g

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {p : Hy (Gauge E)} {q : Hy (Gauge F)} {u : Hy (Gauge G)}
  {d : Hy Box} {x : HC E} {y : HC F} {C : Hy ℝ}

theorem EvValid.box_map₂_coeff (hu : EvValid u) (hd : b.PowClosed d.dim)
    (L : Hy (E →ₗ[ℝ] F →ₗ[ℝ] G))
    (h : ∀ s t : Hy (Finset ℕ), Ev (s ⊆ d.axes) → Ev (t ⊆ d.axes) → Ev (Disjoint s t) →
      ∀ m n : Hy (Finset ℕ), Ev (m ⊆ d.axes) → Ev (n ⊆ d.axes) →
        GBound R u (L (d.coeff s (cshift m x)) (d.coeff t (cshift n y))) C) :
    GBound R (u.box d) (L x y) C := by
  refine hu.box_bilinear_coeff (L := fun v w => L v w) hd ?_ ?_ h
  · exact .of_forall (by intro; constructor <;> simp)
  · exact .of_forall (by simp [smul_smul, mul_comm])

theorem GBound.box_map₂ {S T : Hy ℝ → Hy ℝ → Prop}
    (hx : GBound S (p.box d) x A) (hy : GBound T (q.box d) y B)
    (hp : EvValid p) (hq : EvValid q) (hu : EvValid u)
    (hd : b.PowClosed d.dim) (L : Hy (E →ₗ[ℝ] F →ₗ[ℝ] G))
    (h : ∀ (v : Hy E) (w : Hy F), GBound S p v A → GBound T q w B →
      GBound R u (L v w) C) :
    GBound R (u.box d) (L x y) C :=
  hu.box_map₂_coeff hd L fun _ _ hs ht _ _ _ hm hn =>
    h _ _ ((hx.box_shift hp hm).coeff hs) ((hy.box_shift hq hn).coeff ht)

theorem GBound.box_sub_map {q : Hy (Gauge E)} (hx : GBound R (p.box d) x A)
    (hq : EvValid q) (L : Hy (E →ₗ[ℝ] E))
    (h : ∀ v : Hy E, GBound R p v A → GBound R q (v - L v) B) :
    GBound R (q.box d) (x - L x) B :=
  (hx.box_map hq (LinearMap.id - L) fun z hz =>
    (h z hz).congr (.of_forall rfl)).congr (.of_forall rfl)

theorem GBound.box_sub_map₂ {S T : Hy ℝ → Hy ℝ → Prop}
    (hx : GBound S (p.box d) x A) (hy : GBound T (q.box d) y B)
    (hp : EvValid p) (hq : EvValid q) (hu : EvValid u)
    (hd : b.PowClosed d.dim) (L M : Hy (E →ₗ[ℝ] F →ₗ[ℝ] G))
    (h : ∀ (v : Hy E) (w : Hy F), GBound S p v A → GBound T q w B →
      GBound R u (L v w - M v w) C) :
    GBound R (u.box d) (L x y - M x y) C :=
  (hx.box_map₂ hy hp hq hu hd (L - M) fun z w hz hw =>
    (h z w hz hw).congr (.of_forall rfl)).congr (.of_forall rfl)

end Ultra

namespace Micro

namespace ParaCfg

def FixedStencil (c : Hy (ParaCfg n)) : Prop :=
  ∃ st : Stencil n, Ev (c.stencil = st)

def SmallCfg (b : Budget) (c : Hy (ParaCfg n)) : Prop :=
  FixedStencil c ∧ c.scale ≲[b] 1

theorem small_const (c : ParaCfg n) (b : Budget) : SmallCfg b c :=
  ⟨⟨c.stencil, .of_forall rfl⟩, b.of_bound (.const _)⟩

variable {c d : Hy (ParaCfg n)}

theorem SmallCfg.rpow (hc : SmallCfg b c) (s : ℝ) :
    c.scale ^ s ≲[b] 1 := by
  have h : c.scale ^ s ≲ c.scale ^ ⌈s⌉₊ :=
    .of_le (.of_forall (Real.rpow_nonneg c.scale_pos.le _)) (.of_forall (by
      intro
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le c.one_le_scale (Nat.le_ceil _)))
  simpa only [one_pow] using (b.of_bound h).trans (hc.2.pow _)

theorem SmallCfg.add_pow (hc : SmallCfg b c) (hd : SmallCfg b d) (p : ℕ) :
    (c.scale + d.scale)^p ≲[b] 1 := by
  simpa only [one_pow] using (hc.2.add hd.2).pow p

end ParaCfg

/-! ## Fourier -/

namespace Stencil

variable [ParaAPI] (st : Stencil n)

theorem ob_smooth (b : Budget) (h : s ≤ t) (I : Hy Type) (k : Hy ℕ) :
    OBd b (vsob s) (vsob t) (st.smooth (I := I) k) (dyad k ^ (t-s)) :=
  let ⟨_, _, g⟩ := st.bd_smooth h
  ⟨_, .of_forall (g I k), b.of_bound (.const_mul _ .rfl)⟩

theorem ob_sub_smooth (b : Budget) (h : t ≤ s) (I : Hy Type) (k : Hy ℕ) :
    OBd b (vsob s) (vsob t) (LinearMap.id - st.smooth (I := I) k) (dyad k ^ (t-s)) :=
  let ⟨_, _, g⟩ := st.bd_sub_smooth h
  ⟨_, .of_forall (g I k), b.of_bound (.const_mul _ .rfl)⟩

theorem ob_avgSmooth (b : Budget) (h : s ≤ t) (I : Hy Type) (k : Hy ℕ)
    {l : Hy ℕ} (hl : Ev (0 < l)) :
    OBd b (vsob s) (vsob t) (st.avgSmooth (I := I) k l) (dyad (k+l) ^ (t-s)) :=
  let ⟨_, _, g⟩ := st.bd_avgSmooth h
  ⟨_, filter_all _i => g I k ¡hl, b.of_bound (.const_mul _ .rfl)⟩

theorem ob_sub_avgSmooth (b : Budget) (h : t ≤ s) (I : Hy Type) (k : Hy ℕ)
    {l : Hy ℕ} (hl : Ev (0 < l)) :
    OBd b (vsob s) (vsob t) (LinearMap.id - st.avgSmooth (I := I) k l) (dyad k ^ (t-s)) :=
  let ⟨_, _, g⟩ := st.bd_sub_avgSmooth h
  ⟨_, filter_all _i => g I k ¡hl, b.of_bound (.const_mul _ .rfl)⟩

theorem ob_extend (b : Budget) (s : ℝ) (I : Hy Type)
    {O : Hy (Set (V n))} (h : Ev (IsOpen O)) :
    OBd b (vsob s) (vsob s) (st.extend (I := I) O) 1 :=
  let ⟨_, _, g⟩ := st.bd_extend s
  ⟨_, filter_all _i => g I _ ¡h, b.of_bound (.const _)⟩

end Stencil

end Micro

open Micro.ParaCfg

variable {c d : Hy (ParaCfg n)} {D : Hy Box}

namespace Ultra.GBound

section

variable {I J : Type} [Fintype I] [Fintype J] {f : Hy (V n → Matrix J I ℂ)}
  [rel : GRel R b] [ParaAPI]
include rel

theorem pmul_scale (hf : GBound R (torGauge (sob r)) f A) (hr : n + 3 ≤ r)
    (hc : FixedStencil c) (s : ℝ) :
    RBd R (vsob s) (vsob s) (c.pmul f) (c.scale ^ |s| * A) :=
  let ⟨st, h⟩ := hc
  let ⟨C, _, g⟩ := st.bd_pmul hr s I J
  hf.map_factor (b.of_bound (.const_mul C .rfl))
    (filter_all _i => fun _ h' => g c ¡h h')

theorem pmul (hf : GBound R (torGauge (sob r)) f A) (hr : n + 3 ≤ r)
    (hc : SmallCfg b c) (s : ℝ) :
    RBd R (vsob s) (vsob s) (c.pmul f) A :=
  (hf.pmul_scale hr hc.1 s).trans ((hc.rpow _).mul_left .rfl)

theorem tail_pmul (hf : GBound R (torGauge (sob r)) f A) (hr : n + 3 ≤ r)
    (hc : FixedStencil c) (ht : Ev (c.coarse = false)) (s : ℝ) :
    RBd R (vsob s) (vsob (s-1)) (c.pmul f) (c.scale⁻¹ * A) :=
  let ⟨st, h⟩ := hc
  let ⟨C, _, g⟩ := st.bd_tail_pmul hr s I J
  hf.map_factor (b.of_bound (.const_mul C .rfl))
    (filter_all _i => fun _ h' => g c ¡h ¡ht h')

theorem sub_pmul (hf : GBound R (torGauge (sob r)) f A) (hg : ParaGain n r s t σ)
    (hc : FixedStencil c) (ht : Ev (c.coarse = true)) :
    RBd R (vsob s) (vsob t) (vmulOp f - c.pmul f) (c.scale ^ (-σ) * A) :=
  let ⟨st, h⟩ := hc
  let ⟨C, _, g⟩ := st.bd_sub_pmul hg I J
  hf.map_factor (b.of_bound (.const_mul C .rfl))
    (filter_all _i => fun _ h' => g c ¡h ¡ht h')

theorem change_pmul (hf : GBound R (torGauge (sob r)) f A) (hr : n + 3 ≤ r)
    (hc : SmallCfg b c) (hd : SmallCfg b d) (hcd : Ev (c.stencil = d.stencil))
    (s t : ℝ) :
    RBd R (vsob s) (vsob t) (c.pmul f - d.pmul f) A :=
  let ⟨st, h⟩ := hc.1
  let ⟨C, _, p, g⟩ := st.bd_change_pmul hr s t I J
  hf.map_budget ((b.of_bound (.const C)).mul_left (hc.add_pow hd p))
    (filter_all _i => fun _ h' => g c d ¡h ((¡hcd).symm.trans ¡h) h')

theorem small_sub_pmul (hf : GBound R (torGauge (sob r)) f A) (hg : ParaGain n r s t σ)
    (hc : SmallCfg b c) :
    RBd R (vsob s) (vsob t) (vmulOp f - c.pmul f) A := by
  let c' : Hy (ParaCfg n) := fun [UIdx] => { (c : ParaCfg n) with coarse := true }
  have hc' : SmallCfg b c' := hc
  refine (((hf.sub_pmul hg hc'.1 (.of_forall rfl)).trans
    ((hc'.rpow _).mul_left .rfl)).add
    (hf.change_pmul hg.1 hc' hc (.of_forall rfl) s t)).congr ?_
  exact .of_forall (sub_add_sub_cancel ..)

end

/-! ## Physical estimates -/

end Ultra.GBound

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace Ultra.GBound

section

variable {u : Hy (V n → E)} {v : HC (V n → E)} [rel : GRel R b] [ParaPhysAPI]
include rel

theorem extendPhys (hu : GBound R (torGauge (sob s)) u A)
    (st : Stencil n) (hs : n + 2 ≤ s) {O : Hy (Set (V n))} (h : Ev (IsOpen O)) :
    GBound R (torGauge (sob s)) (st.extendPhys O u) A :=
  let ⟨C, _, g⟩ := st.bd_extendPhys (E := E) hs
  hu.map_constant C (filter_all _i => fun _ => g ¡h)

theorem box_extendPhys (hv : GBound R ((torGauge (sob s)).box D) v A)
    (st : Stencil n) (hs : n + 2 ≤ s) {O : Hy (Set (V n))} (h : Ev (IsOpen O)) :
    GBound R ((torGauge (sob s)).box D) (st.extendPhys O v) A :=
  hv.box_map (torGauge_evValid _) (st.extendPhys O) fun _ hu => hu.extendPhys st hs h

theorem smoothPhys (hu : GBound R (torGauge (sob s)) u A)
    (st : Stencil n) (hl : n + 2 ≤ t) (h : s ≤ t) (k : Hy ℕ) :
    GBound R (torGauge (sob t)) (st.smoothPhys k u)
      (dyad k ^ (t-s) * A) :=
  let ⟨C, _, g⟩ := st.bd_smoothPhys (E := E) hl h
  hu.map_factor (b.of_bound (.const_mul C .rfl))
    (.of_forall (fun hx => g k hx))

theorem box_smoothPhys (hv : GBound R ((torGauge (sob s)).box D) v A)
    (st : Stencil n) (hl : n + 2 ≤ t) (h : s ≤ t) (k : Hy ℕ) :
    GBound R ((torGauge (sob t)).box D) (st.smoothPhys k v)
      (dyad k ^ (t-s) * A) :=
  hv.box_map (torGauge_evValid _) (st.smoothPhys k)
    fun _ hu => hu.smoothPhys st hl h k

theorem sub_smoothPhys (hu : GBound R (torGauge (sob s)) u A)
    (st : Stencil n) (hl : n + 2 ≤ s) (h : t ≤ s) (k : Hy ℕ) :
    GBound R (torGauge (sob t)) (u - st.smoothPhys k u)
      (dyad k ^ (t-s) * A) :=
  let ⟨C, _, g⟩ := st.bd_sub_smoothPhys (E := E) hl h
  hu.map_factor (b.of_bound (.const_mul C .rfl))
    (.of_forall (fun hx => g k hx))

theorem box_sub_smoothPhys (hv : GBound R ((torGauge (sob s)).box D) v A)
    (st : Stencil n) (hl : n + 2 ≤ s) (h : t ≤ s) (k : Hy ℕ) :
    GBound R ((torGauge (sob t)).box D) (v - st.smoothPhys k v)
      (dyad k ^ (t-s) * A) :=
  hv.box_sub_map (torGauge_evValid _) (st.smoothPhys k)
    fun _ hu => hu.sub_smoothPhys st hl h k

theorem avgSmoothPhys (hu : GBound R (torGauge (sob s)) u A)
    (st : Stencil n) (hl : n + 2 ≤ t) (h : s ≤ t) (k : Hy ℕ)
    {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R (torGauge (sob t)) (st.avgSmoothPhys k l u)
      (dyad (k+l) ^ (t-s) * A) :=
  let ⟨C, _, g⟩ := st.bd_avgSmoothPhys (E := E) hl h
  hu.map_factor (b.of_bound (.const_mul C .rfl))
    (filter_all _i => fun _ => g k ¡h0)

theorem box_avgSmoothPhys (hv : GBound R ((torGauge (sob s)).box D) v A)
    (st : Stencil n) (hl : n + 2 ≤ t) (h : s ≤ t) (k : Hy ℕ)
    {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R ((torGauge (sob t)).box D) (st.avgSmoothPhys k l v)
      (dyad (k+l) ^ (t-s) * A) :=
  hv.box_map (torGauge_evValid _) (st.avgSmoothPhys k l)
    fun _ hu => hu.avgSmoothPhys st hl h k h0

theorem sub_avgSmoothPhys (hu : GBound R (torGauge (sob s)) u A)
    (st : Stencil n) (hl : n + 2 ≤ s) (h : t ≤ s) (k : Hy ℕ)
    {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R (torGauge (sob t)) (u - st.avgSmoothPhys k l u)
      (dyad k ^ (t-s) * A) :=
  let ⟨C, _, g⟩ := st.bd_sub_avgSmoothPhys (E := E) hl h
  hu.map_factor (b.of_bound (.const_mul C .rfl))
    (filter_all _i => fun _ => g k ¡h0)

theorem box_sub_avgSmoothPhys (hv : GBound R ((torGauge (sob s)).box D) v A)
    (st : Stencil n) (hl : n + 2 ≤ s) (h : t ≤ s) (k : Hy ℕ)
    {l : Hy ℕ} (h0 : Ev (0 < l)) :
    GBound R ((torGauge (sob t)).box D) (v - st.avgSmoothPhys k l v)
      (dyad k ^ (t-s) * A) :=
  hv.box_sub_map (torGauge_evValid _) (st.avgSmoothPhys k l)
    fun _ hu => hu.sub_avgSmoothPhys st hl h k h0

end

variable [ParaPhysAPI]

private def applyMap : (V n → E →L[ℝ] F) →ₗ[ℝ] (V n → E) →ₗ[ℝ] (V n → F) where
  toFun a := {
    toFun := fun u x => a x (u x)
    map_add' := fun u v => funext fun x => map_add (a x) (u x) (v x)
    map_smul' := fun t u => funext fun x => map_smul (a x) t (u x) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section

variable {a : Hy (V n → E →L[ℝ] F)} {u : Hy (V n → E)}

theorem phys_scale (ha : a ≲g[b, torGauge (sob r)] A) (hu : u ≲g[b, torGauge (sob s)] B)
    (hr : n + 3 ≤ r) (hs : n + 2 ≤ s) (hc : FixedStencil c) :
    c.phys a u ≲g[b, torGauge (sob s)] c.scale ^ s * A * B :=
  let ⟨st,h⟩ := hc
  let ⟨C,_,g⟩ := st.bd_phys (E := E) (F := F) hr hs
  let ⟨_,ha,hA⟩ := ha; let ⟨_,hu,hB⟩ := hu
  ⟨_, filter_all _i => g _ ¡h ¡ha ¡hu,
    ((b.of_bound (.const_mul C .rfl)).mul hA).mul hB⟩

theorem phys (ha : a ≲g[b, torGauge (sob r)] A) (hu : u ≲g[b, torGauge (sob s)] B)
    (hr : n + 3 ≤ r) (hs : n + 2 ≤ s) (hc : SmallCfg b c) :
    c.phys a u ≲g[b, torGauge (sob s)] A * B :=
  (ha.phys_scale hu hr hs hc.1).trans (((hc.rpow _).mul_left .rfl).mul .rfl)

theorem sub_phys (ha : a ≲g[b, torGauge (sob r)] A) (hu : u ≲g[b, torGauge (sob s)] B)
    (hg : ParaGain n r s t σ) (hs : n + 2 ≤ s)
    (hc : FixedStencil c) (ht : Ev (c.coarse = true)) :
    (fun x => a x (u x)) - c.phys a u ≲g[b, torGauge (sob t)] c.scale ^ (-σ) * A * B :=
  let ⟨st,h⟩ := hc
  let ⟨C,_,g⟩ := st.bd_sub_phys (E := E) (F := F) hg hs
  let ⟨_,ha,hA⟩ := ha; let ⟨_,hu,hB⟩ := hu
  ⟨_, filter_all _i => g _ ¡h ¡ht ¡ha ¡hu,
    ((b.of_bound (.const_mul C .rfl)).mul hA).mul hB⟩

theorem change_phys (ha : a ≲g[b, torGauge (sob r)] A) (hu : u ≲g[b, torGauge (sob s)] B)
    (hr : n + 3 ≤ r) (hs : n + 2 ≤ s)
    (hc : SmallCfg b c) (hd : SmallCfg b d) (hcd : Ev (c.stencil = d.stencil)) (t : ℝ) :
    c.phys a u - d.phys a u ≲g[b, torGauge (sob t)] A * B :=
  let ⟨st,h⟩ := hc.1
  let ⟨C,_,p,g⟩ := st.bd_change_phys (E := E) (F := F) hr hs t
  let ⟨_,ha,hA⟩ := ha; let ⟨_,hu,hB⟩ := hu
  ⟨_, filter_all _i => g _ _ ¡h ((¡hcd).symm.trans ¡h) ¡ha ¡hu,
    (((b.of_bound (.const C)).mul_left (hc.add_pow hd p)).mul_left hA).mul hB⟩

theorem small_sub_phys (ha : a ≲g[b, torGauge (sob r)] A) (hu : u ≲g[b, torGauge (sob s)] B)
    (hg : ParaGain n r s t σ) (hs : n + 2 ≤ s) (hc : SmallCfg b c) :
    (fun x => a x (u x)) - c.phys a u ≲g[b, torGauge (sob t)] A * B := by
  let c' : Hy (ParaCfg n) := fun [UIdx] => { (c : ParaCfg n) with coarse := true }
  have hc' : SmallCfg b c' := hc
  refine ((torGauge_evValid _).add
    ((ha.sub_phys hu hg hs hc'.1 (.of_forall rfl)).trans
      (((hc'.rpow _).mul_left .rfl).mul .rfl))
    (ha.change_phys hu hg.1 hs hc' hc (.of_forall rfl) t)).congr ?_
  exact .of_forall (sub_add_sub_cancel ..)

end

variable {a : HC (V n → E →L[ℝ] F)} {u : HC (V n → E)}

theorem box_phys_scale (ha : a ≲g[b, (torGauge (sob r)).box D] A)
    (hu : u ≲g[b, (torGauge (sob s)).box D] B)
    (hD : b.PowClosed D.dim)
    (hr : n + 3 ≤ r) (hs : n + 2 ≤ s) (hc : FixedStencil c) :
    c.phys a u ≲g[b, (torGauge (sob s)).box D] c.scale ^ s * A * B :=
  ha.box_map₂ hu (torGauge_evValid _) (torGauge_evValid _)
    (torGauge_evValid _) hD c.phys
    fun _ _ ha hu => ha.phys_scale hu hr hs hc

theorem box_phys (ha : a ≲g[b, (torGauge (sob r)).box D] A)
    (hu : u ≲g[b, (torGauge (sob s)).box D] B)
    (hD : b.PowClosed D.dim)
    (hr : n + 3 ≤ r) (hs : n + 2 ≤ s) (hc : SmallCfg b c) :
    c.phys a u ≲g[b, (torGauge (sob s)).box D] A * B :=
  ha.box_map₂ hu (torGauge_evValid _) (torGauge_evValid _)
    (torGauge_evValid _) hD c.phys
    fun _ _ ha hu => ha.phys hu hr hs hc

theorem box_sub_phys (ha : a ≲g[b, (torGauge (sob r)).box D] A)
    (hu : u ≲g[b, (torGauge (sob s)).box D] B)
    (hD : b.PowClosed D.dim)
    (hg : ParaGain n r s t σ) (hs : n + 2 ≤ s)
    (hc : FixedStencil c) (ht : Ev (c.coarse = true)) :
    (fun x => a x (u x)) - c.phys a u ≲g[b, (torGauge (sob t)).box D] c.scale ^ (-σ) * A * B :=
  (ha.box_sub_map₂ hu (torGauge_evValid _) (torGauge_evValid _)
    (torGauge_evValid _) hD applyMap c.phys
    fun _ _ ha hu => (ha.sub_phys hu hg hs hc ht).congr
      (.of_forall rfl)).congr (.of_forall rfl)

theorem box_change_phys (ha : a ≲g[b, (torGauge (sob r)).box D] A)
    (hu : u ≲g[b, (torGauge (sob s)).box D] B)
    (hD : b.PowClosed D.dim)
    (hr : n + 3 ≤ r) (hs : n + 2 ≤ s)
    (hc : SmallCfg b c) (hd : SmallCfg b d) (hcd : Ev (c.stencil = d.stencil)) (t : ℝ) :
    c.phys a u - d.phys a u ≲g[b, (torGauge (sob t)).box D] A * B :=
  ha.box_sub_map₂ hu (torGauge_evValid _) (torGauge_evValid _)
    (torGauge_evValid _) hD c.phys d.phys
    fun _ _ ha hu => ha.change_phys hu hr hs hc hd hcd t

theorem box_small_sub_phys (ha : a ≲g[b, (torGauge (sob r)).box D] A)
    (hu : u ≲g[b, (torGauge (sob s)).box D] B)
    (hD : b.PowClosed D.dim)
    (hg : ParaGain n r s t σ) (hs : n + 2 ≤ s) (hc : SmallCfg b c) :
    (fun x => a x (u x)) - c.phys a u ≲g[b, (torGauge (sob t)).box D] A * B :=
  (ha.box_sub_map₂ hu (torGauge_evValid _) (torGauge_evValid _)
    (torGauge_evValid _) hD applyMap c.phys
    fun _ _ ha hu => (ha.small_sub_phys hu hg hs hc).congr
      (.of_forall rfl)).congr (.of_forall rfl)

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
