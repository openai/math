module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Cap.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Divergence and relief

Final file of the angular relief mechanism (see `Canvas` for
motivation and ansatz). We verify the divergence formula and
install the stress through a valve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

namespace Cap
open scoped KArith

open Filter Matrix Cal Ell EE.Spot

variable [Zoom] {x : KV 4} {f g : KV 4 → K}

theorem stationary [AxK.Theory] (hf : AxK.StationaryAt f x) : D 0 f x = 0 := by
  rw [D_zoom]
  refine HasDifZ.difZ ?_
  refine (HasDifZ.const (x := (0 : K)) (v := 1) (f x)).congr_line ?_
  exact Eventually.of_forall (fun t => by rw [← AxK.dt_eq,← AxK.shiftT_eq_add_smul,hf t])

/-! ### Angular differentiation -/

/-- Horizontal derivative lifted tangent to the sphere (scaled by z). -/
private def H (i : Fin 4) (f : KV 4 → K) (x : KV 4) : K :=
  x 3 * D i f x - x i * D 3 f x

variable [Cal.ZoomTheory]

private theorem H_congr (hf : nice f x) (e : f =ᶠ[hood x] g) (i) :
    H i f x = H i g x := by rw [H,H,D_congr hf e,D_congr hf e]

private theorem H_add (hf : nice f x) (hg : nice g x) (i) :
    H i (fun y => f y + g y) x = H i f x + H i g x := by
  simp only [H,D_add hf hg]
  karith

private theorem H_sub (hf : nice f x) (hg : nice g x) (i) :
    H i (fun y => f y - g y) x = H i f x - H i g x := by
  simp only [H,D_sub hf hg]
  karith

private theorem H_coord (hf : nice f x) (i j) (hj : j ≠ 3) :
    H i (fun y => y j * f y) x =
      x 3 * (if i = j then 1 else 0) * f x + x j * H i f x := by
  simp only [H,D_mul (nice_proj j) hf,D_proj,ite_eq_right (Ne.symm hj)]
  karith

private theorem H_radial (hx : Inside x) (hf : nice f x) :
    x 1 * H 1 f x + x 2 * H 2 f x = x 3 * difZ f x (velocity x) := by
  rw [difZ_eq_sum_D hf,Fin.sum_univ_four]
  change _ = x 3 * (0 * _ + x 1 * _ + x 2 * _ + -(lat x / x 3) * _)
  have e := div_mul_cancel₀ (lat x) hx.zn
  unfold lat at e
  unfold H lat
  karith [e * (D 3 f x)]

private theorem H_theta (hf : nice f x) :
    x 1 * H 2 f x - x 2 * H 1 f x = x 3 * difZ f x (AxK.axis x) := by
  rw [difZ_eq_sum_D hf,Fin.sum_univ_four]
  change _ = x 3 * (0 * _ + -x 2 * _ + x 1 * _ + 0 * _)
  unfold H
  karith

private theorem H_pair (hx : Inside x) (hf : nice f x) :
    H 1 (fun y => y 1 * f y) x + H 2 (fun y => y 2 * f y) x =
      x 3 * (2 * f x + difZ f x (velocity x)) := by
  rw [H_coord hf 1 1 (by decide),H_coord hf 2 2 (by decide),ite_eq_left rfl,ite_eq_left rfl]
  karith [H_radial hx hf]

private theorem H_cross (hf : nice f x) :
    H 2 (fun y => y 1 * f y) x - H 1 (fun y => y 2 * f y) x =
      x 3 * difZ f x (AxK.axis x) := by
  rw [H_coord hf 2 1 (by decide),H_coord hf 1 2 (by decide),
    ite_eq_right (by decide),ite_eq_right (by decide)]
  karith [H_theta hf]

private theorem nice_ρ (hx : Inside x) : nice ρ x :=
  (nice_proj 3).abs hx.zn

private theorem D_ρ (hx : Inside x) (i) :
    x 3 * D i ρ x = ρ x * (if i = 3 then 1 else 0) := by
  unfold ρ
  rw [D_abs (nice_proj 3) hx.zn,D_proj,mul_comm,div_mul_cancel₀ _ hx.zn]

private theorem tangent {Y : KFieldV} (hy : niceV Y x)
    (h : ∀ᶠ y in hood x, n y ⬝ᵥ Y y = 0) :
    x 1 * D 3 (fun y => Y y 1) x + x 2 * D 3 (fun y => Y y 2) x +
      (Y x 3 + x 3 * D 3 (fun y => Y y 3) x) = 0 := by
  have f (i) : nice (fun y => y i * Y y i) x := (nice_proj i).mul (hy i)
  have e : (fun y => y 1 * Y y 1 + y 2 * Y y 2 + y 3 * Y y 3) =ᶠ[hood x] fun _ => 0 :=
    h.mono fun y hy => by simpa [n,dotProduct,Fin.sum_univ_four] using hy
  have d := D_congr (((f 1).add (f 2)).add (f 3)) e 3
  rw [D_add ((f 1).add (f 2)) (f 3),D_add (f 1) (f 2)] at d
  simpa [D_mul (nice_proj 1) (hy 1), D_mul (nice_proj 2) (hy 2),
    D_mul (nice_proj 3) (hy 3), D_proj, D_const] using d

private theorem div_horiz [AxK.Theory] (hx : Inside x)
    {Y : KFieldV} (hy : niceV Y x)
    (ht : AxK.StationaryAt Y x) (h : ∀ᶠ y in hood x, n y ⬝ᵥ Y y = 0) :
    x 3 * div (fun y => ρ y • Y y) x =
      ρ x * (H 1 (fun y => Y y 1) x + H 2 (fun y => Y y 2) x) := by
  have d (i) : x 3 * dv (fun y => ρ y • Y y) x i i =
      ρ x * (if i = 3 then 1 else 0) * Y x i + x 3 * ρ x * D i (fun y => Y y i) x := by
    change x 3 * D i (fun y => ρ y * Y y i) x = _
    rw [D_mul (nice_ρ hx) (hy i),mul_add,← mul_assoc,D_ρ hx,mul_assoc _ (ρ x)]
  have dz : D 0 (fun y => Y y 0) x = 0 := stationary fun t => congrFun (ht t) _
  rw [div, Finset.mul_sum, Fin.sum_univ_four, d,d,d,d,dz]
  simp only [show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 3 by decide,
    show (2:Fin 4) ≠ 3 by decide, ite_true, ite_false, H]
  karith [(tangent hy h) * (ρ x)]

/-! ### Splitting the divergence -/

private def partials (B : KFieldM) (x : KV 4) : KV 4 :=
  fun i => ∑ a, dm B x a a i

omit [Cal.ZoomTheory] in
private theorem decompose (g B : KFieldM) (x) :
    divDen g B x = partials B x + Γ g x (B x) := rfl

private theorem nice_n : niceV n x := by
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact nice_const 0
  · exact nice_proj 1
  · exact nice_proj 2
  · exact nice_proj 3

private theorem dv_n (x : KV 4) (i) :
    dv n x i = if i = 0 then 0 else axis i := by
  funext j
  split
  · subst i
    rcases four j with rfl|rfl|rfl|rfl <;> simp [dv,n,D_proj,D_const]
  · rename_i hi
    rcases four j with rfl|rfl|rfl|rfl <;>
      simp [dv,n,D_proj,D_const,axis,Pi.single_apply,Ne.symm hi] <;>
      simp [eq_comm]

private theorem partials_radial {B : KFieldM} (hb : niceM B x)
    (e : ∀ᶠ y in hood x, B y *ᵥ n y = 0) :
    partials B x ⬝ᵥ n x = -((B x).trace - B x 0 0) := by
  have d (i) : (dm B x i *ᵥ n x) i = -((B x) *ᵥ dv n x i) i := by
    have hd := dv_congr (hb.mulVec nice_n) (g := fun _ => 0) e
    have hj := dv_mulVec hb nice_n i
    rw [hd,dv_const] at hj
    exact eq_neg_of_add_eq_zero_left (congrFun hj.symm i)
  calc
    _ = ∑ i, (dm B x i *ᵥ n x) i := by
      simp only [dotProduct,partials,Finset.sum_mul]
      rw [Finset.sum_comm]; rfl
    _ = _ := by
      simp only [d,dv_n,trace,Fin.sum_univ_four]
      simp [axis]
      karith

omit [Cal.ZoomTheory] in
private theorem normal {B : KMat 4 4} (hs : B.IsSymm) (h : B *ᵥ n x = 0) :
    n x ᵥ* B = 0 := by
  rw [← mulVec_transpose,hs.eq,h]

private theorem partials_cut {B : KFieldM} (hb : niceM B x) (hs : (B x).IsSymm)
    (h : (B x) *ᵥ n x = 0) (hf : nice f x)
    (hr : ∃ z, ∀ i, D i f x = z * n x i) :
    partials (fun y => f y • B y) x = f x • partials B x := by
  obtain ⟨z,hz⟩ := hr
  funext i
  simp only [partials,dm_smul hf hb,hz,Matrix.add_apply,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  change z * (n x ᵥ* B x) i + _ = _
  rw [normal hs h,Pi.zero_apply,mul_zero,zero_add]

private theorem divDen_cut {B : KFieldM} (g : KFieldM)
    (hb : niceM B x) (hs : (B x).IsSymm)
    (h : (B x) *ᵥ n x = 0) (hf : nice f x)
    (hr : ∃ z, ∀ i, D i f x = z * n x i) :
    divDen g (fun y => f y • B y) x = f x • divDen g B x := by
  rw [decompose,decompose,partials_cut hb hs h hf hr,(Canvas.linearΓ _ _).smul,smul_add]

omit [Cal.ZoomTheory] in
private theorem vector_unique (hx : Inside x) {k a b : KV 4} (hk : k 0 ≠ 0)
    (hh : ∀ i, Canvas.Horiz i → a i = b i)
    (hr : a ⬝ᵥ n x = b ⬝ᵥ n x)
    (ht : a ⬝ᵥ k = b ⬝ᵥ k) : a = b := by
  have h₁ := hh _ (.inl rfl)
  have h₂ := hh _ (.inr rfl)
  have h₃ : a 3 = b 3 := by
    apply mul_right_cancel₀ hx.zn
    simpa [dotProduct,Fin.sum_univ_four,n,h₁,h₂] using hr
  have h₀ : a 0 = b 0 := by
    apply mul_right_cancel₀ hk
    simpa [dotProduct,Fin.sum_univ_four,h₁,h₂,h₃] using ht
  funext i
  rcases four i with rfl|rfl|rfl|rfl <;> assumption

variable [AxK.Theory]

private theorem conserved [EE.Theory] {g B : KFieldM}
    (hg : IsMetricAt g x) (ht : AxK.StationaryAt g x) (hb : IsSymmAt B x) :
    divDen g B x ⬝ᵥ (g x *ᵥ T) = div (fun y => B y *ᵥ (g y *ᵥ T)) x := by
  have d (i j) : dm g x 0 i j = 0 := stationary
    (f := fun y => g y i j) (fun t => by simp only [ht t])
  have e : lieCov (fun _ => T) g x = 0 := by
    rw [lieCov,dv_const]
    ext i j
    simp [EE.lieCov,T,axis,Pi.single_apply,d]
  have v := hg.pair_lieCov hb (.const T)
  rw [e] at v
  have z : EE.pair (B x) 0 = 0 := by simp [EE.pair]
  rw [z] at v
  karith [v]

/-! ### Axial differentiation and spin -/

variable [ArcTheory]

omit [Cal.ZoomTheory] in
private theorem rot_deriv (x) : HasDifZ (fun t => AxK.rot t x) 0 1 (AxK.axis x) := by
  have h : HolAt (fun t => AxK.rot t x) 0 :=
    HolAt.comp (f := fun t => (t,x))
      ((AxK.hol_rot 0).atZ ((NearZ.disc 0 0).prod .univ))
      (.pair .id (.const x))
  have d := h.hasDifZ 1
  rw [AxK.difZ_rot,AxK.rot_zero] at d
  exact d

omit [Cal.ZoomTheory] in
private theorem axial {v : KFieldV} (hv : HolAt v x)
    (h : ∀ t, v (AxK.rot t x) = AxK.rot t (v x)) :
    difZ v x (AxK.axis x) = AxK.axis (v x) := by
  have d := (rot_deriv x).comp (g := v) (by rw [AxK.rot_zero]; exact hv)
  simp only [h,AxK.rot_zero] at d
  exact d.difZ.symm.trans (rot_deriv _).difZ

set_option backward.isDefEq.respectTransparency.types false in
private theorem spin_horiz (hx : Inside x) {v : KFieldV} (hv : HolAt v x)
    (hr : ∀ t, v (AxK.rot t x) = AxK.rot t (v x))
    (i) (hi : Canvas.Horiz i) :
    H 1 (fun y => spin (u y) (v y) 1 i) x +
      H 2 (fun y => spin (u y) (v y) 2 i) x =
      x 3 * (3 * v x i + difZ v x (velocity x) i) := by
  have N := niceV_zoom.mpr hv
  have p (j) := H_pair hx (N j)
  have q (j) := H_cross (N j)
  have d (j z) := ((hv.hasDifZ z).apply j).difZ
  simp only [d,axial hv hr] at p q
  have q₁ := q 1
  have q₂ := q 2
  rw [show AxK.axis (v x) 1 = -v x 2 from rfl] at q₁
  rw [show AxK.axis (v x) 2 = v x 1 from rfl] at q₂
  have k (j i) := (nice_proj j).mul (N i)
  have e₁ (y) : spin (u y) (v y) 1 1 = y 1 * v y 1 - y 2 * v y 2 := by
    simp [spin,u,dotProduct,Fin.sum_univ_four]; karith
  have e₂ (y) : spin (u y) (v y) 2 2 = y 2 * v y 2 - y 1 * v y 1 := by
    simp [spin,u,dotProduct,Fin.sum_univ_four]; karith
  have e₃ (y) : spin (u y) (v y) 1 2 = y 1 * v y 2 + y 2 * v y 1 := by
    simp [spin,u]; karith
  have e₄ (y) : spin (u y) (v y) 2 1 = y 2 * v y 1 + y 1 * v y 2 := by
    simp [spin,u]; karith
  rcases hi with rfl|rfl
  · simp only [e₁,e₄]
    rw [H_sub (k 1 1) (k 2 2),H_add (k 2 1) (k 1 2)]
    karith [p 1,q₂]
  · simp only [e₂,e₃]
    rw [H_sub (k 2 2) (k 1 1),H_add (k 1 2) (k 2 1)]
    karith [p 2,q₁]

/-! ### Divergence prescription -/

namespace Canvas

omit [ArcTheory] [AxK.Theory] [Cal.ZoomTheory] in
private theorem here (hx : disc 0 x ⊆ cap) : Inside x := hx (NearZ.disc _ _).mem

omit [ArcTheory] [AxK.Theory] [Cal.ZoomTheory] in
private theorem near (hx : disc 0 x ⊆ cap) : ∀ᶠ y in hood x, Inside y := ⟨0,hx⟩

omit [ArcTheory] [AxK.Theory] [Cal.ZoomTheory] in
theorem tangent_B (c : Canvas) (hx : Inside x) : c.B x *ᵥ n x = 0 := by
  rw [B,smul_mulVec,c.tangential hx,smul_zero]

namespace Setup

variable {w p : ℝ} {r} {c : Canvas} (h : c.Setup w r p)
variable [GenericTheory] [IntegrationTheory] [SolveTheory] [ElemTheory]
include h

omit [AxK.Theory] [Cal.ZoomTheory] in
theorem nice_C (hx : disc 0 x ⊆ cap) : niceM c.C x :=
  fun i j => (h.fC i j).hol h.budget hx

omit [AxK.Theory] [Cal.ZoomTheory] in
theorem nice_B (hx : disc 0 x ⊆ cap) : niceM c.B x :=
  fun i j => (h.fB i j).hol h.budget hx

omit [Cal.ZoomTheory] in
private theorem time_C (hx : Inside x) (t) : c.C (AxK.shiftT t x) = c.C x := by
  simpa [Action.pt, Action.M_eq, Action.R] using h.C_pt (.shift t) hx

private theorem angular (hx : disc 0 x ⊆ cap) (i) (hi : Horiz i) :
    divDen c.g c.B x i = ρ x * c.F x i := by
  have hy : niceV (fun y j => c.C y j i) x := fun j => h.nice_C hx j i
  have ht : AxK.StationaryAt (fun y j => c.C y j i) x :=
    fun t => by simp only [h.time_C (here hx)]
  have d := div_horiz (here hx) hy ht ((near hx).mono fun y hy =>
    congrFun (normal (c.symmC y) (c.tangential hy)) i)
  change x 3 * partials c.B x i =
    ρ x * (H 1 (fun y => c.C y 1 i) x + H 2 (fun y => c.C y 2 i) x) at d
  rw [funext (fun y => c.block y (.inl rfl) hi),
    funext (fun y => c.block y (.inr rfl) hi),
    spin_horiz (here hx) (h.fv.hol h.budget hx) (h.v_rot (here hx)) i hi] at d
  have ev := congrFun (h.v_eq h.budget hx) i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at ev
  rw [ev,mul_left_comm] at d
  rw [decompose,Pi.add_apply,mul_left_cancel₀ (here hx).zn d]
  rw [show c.B x = ρ x • c.C x from rfl,(linearΓ _ _).smul,Pi.smul_apply,smul_eq_mul]
  karith

omit [AxK.Theory] in
private theorem normal_force (hx : disc 0 x ⊆ cap) :
    divDen c.g c.B x ⬝ᵥ n x = (ρ x • c.F x) ⬝ᵥ n x := by
  have e := partials_radial (h.nice_B hx) ((near hx).mono fun _ hy => c.tangent_B hy)
  calc
    _ = c.L x (c.B x) := by
      rw [decompose,add_dotProduct,e,L,dotProduct_comm (Γ _ _ _)]
      karith
    _ = _ := by
      rw [B,(c.linearL _).smul,c.balance (h.radial (here hx)).ne,
        smul_dotProduct,dotProduct_comm]

variable [EE.Theory]

private theorem killing (hx : disc 0 x ⊆ cap) (hg : IsMetricAt c.g x) :
    divDen c.g c.B x ⬝ᵥ c.k x = (ρ x • c.F x) ⬝ᵥ c.k x := by
  have hi := here hx
  have time := (h.symmetrized.toric x).time
  have d := conserved hg time ⟨h.nice_B hx,Eventually.of_forall c.symmB⟩
  let Y y := c.C y *ᵥ c.k y
  have eq : (fun y => c.B y *ᵥ (c.g y *ᵥ T)) = (fun y => ρ y • Y y) := by
    funext y
    rw [B,smul_mulVec]; rfl
  rw [eq] at d
  have hy : niceV Y x := (h.nice_C hx).mulVec (hg.nice.mulVec (.const _))
  have ht : AxK.StationaryAt Y x := by
    intro t; unfold Y k; rw [h.time_C hi,time t]
  have tan : ∀ᶠ y in hood x, n y ⬝ᵥ Y y = 0 := by
    refine (near hx).mono (fun y hy => ?_)
    unfold Y
    rw [dotProduct_mulVec, normal (c.symmC y) (c.tangential hy), zero_dotProduct]
  have e (i) (hh : Horiz i) :
      H i (fun y => Y y i) x = H i (fun y => y i * c.m y) x :=
    H_congr (hy i) ((near hx).mono fun _ hz =>
      (c.current (h.time hz).ne hh).trans (mul_comm _ _)) _
  apply mul_left_cancel₀ hi.zn
  have mn : nice c.m x := h.fm.hol h.budget hx
  conv => lhs; rw [k,d, div_horiz hi hy ht tan,
    e 1 (.inl rfl), e 2 (.inr rfl), H_pair hi mn, h.m_eq h.budget hx, dotProduct_comm]
  rw [smul_dotProduct,smul_eq_mul,mul_left_comm]

theorem divergence (hx : disc 0 x ⊆ cap) (hg : IsMetricAt c.g x) :
    divDen c.g c.B x = c.f x := by
  have hi := here hx
  have e : divDen c.g c.B x = ρ x • c.F x :=
    vector_unique hi (h.time hi).ne (h.angular hx) (h.normal_force hx) (h.killing hx hg)
  rw [e,F,ρ,smul_smul,mul_inv_cancel₀ (abs_ne_zero.mpr hi.zn),one_smul]

end Setup
end Canvas
end Cap

/-! ### Through the valve -/

open Matrix Cap Cal Ell EE.Spot

variable [Zoom] {w p : ℝ} {r : Probes} {g : Cloth K}

/-- The algebraic conditions that allowed relief. In the application
these are open conditions inherited on the small shell from Kerr. -/
structure Anchor (g : Cloth K) : Prop where
  metric : ∀ x ∈ shell 0.36, ∀ i j, Bounded (g x i j)
  connection : ∀ x ∈ shell 0.36, ∀ i j k, Bounded (christ g x i j k)
  time : ∀ x ∈ shell 0.36, Firm (g x 0 0)
  radial : ∀ x ∈ shell 0.36, Firm (n x ⬝ᵥ (fun i => christ g x i 0 0))

theorem Warm.metric (hg : Warm w r g) (x) : IsMetricAt g x :=
  ⟨hg.toRegular.nice x, Filter.Eventually.of_forall hg.symm, (hg.det_price x).ne_zero⟩

private theorem radial_eq (c : Canvas) (x) :
    c.L x TT = n x ⬝ᵥ (fun i => christ c.g x i 0 0) := by
  have e : Γ c.g x TT = fun i => christ c.g x i 0 0 := by
    funext i
    simp [Γ,TT,T,axis,vecMulVec_apply,Pi.single_apply]
  have t : TT.trace = TT 0 0 := by
    simp [TT,T,axis,trace,Pi.single_apply,vecMulVec_apply]
  rw [Canvas.L,e,t,sub_self,sub_zero]

private theorem prepare [ArcTheory] (c : Canvas)
    (hw : 0 ≤ w) (ht : Tracks w r)
    (hg : Warm w r c.g) (hn : Canvas.NaturalΓ c.g) (ha : Anchor c.g)
    (hf : Pull w r c.f) (hp : Price p c.f) :
    c.Setup w r p where
  budget := hw
  symmetrized := hg.toKSymM
  symmetrizedForce := hf.toKSymV
  natural := hn
  f i := ⟨.of_reg (hf.toRegular.apply i),fun {x} _ => (hp x).apply i⟩
  metric := fun i j =>
    ⟨.of_reg (hg.toRegular.entry i j),fun hx => ha.metric _ hx.shell_mem i j⟩
  connection := fun i j k =>
    ⟨.of_reg ((((ht.christ_reg hg).apply i).apply j).apply k),
      fun hx => ha.connection _ hx.shell_mem i j k⟩
  time hx := by
    rw [Canvas.k,T,mulVec_single_one]
    exact ha.time _ hx.shell_mem
  radial hx := by
    rw [radial_eq]
    exact ha.radial _ hx.shell_mem

namespace Valve

variable {deep ribbon larger : Set (KV 4)}
  (v : Valve w r deep ribbon larger) (compact : larger ⊆ shell 0.30)

private theorem radial_all [AxK.Theory] (x) (hx : x ∈ deep) :
    ∃ z, ∀ i, D i v.c x = z * n x i := by
  obtain ⟨z,h⟩ := v.radial x hx
  refine ⟨z,fun i => ?_⟩
  rcases four i with rfl|rfl|rfl|rfl
  · rw [stationary (fun t => v.mask.time t x),show n x 0 = 0 from rfl,mul_zero]
  · exact h 0
  · exact h 1
  · exact h 2

include compact

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [SolveTheory]
  {c : Canvas} (hc : c.Setup w r p)
include hc

private theorem price : Price p (fun x => v.c x • c.B x) := by
  intro x
  dsimp only
  by_cases hz : v.c x = 0
  · rw [hz,zero_smul]
    exact .zero
  have hp : Price p (c.B x) := fun i j => (hc.fB i j).tiny (inside v compact hz)
  simpa only [zero_add] using (v.mask.bound x).smul hp

private theorem reg {h} (ht : Trackable h r) :
    Regular w r (fun x => v.c x • c.B x) :=
  .matrix fun i j => patch v compact hc.budget ht (hc.fB i j).toGood

variable [AxK.Theory]

private theorem sym : KSymM (fun x => v.c x • c.B x) := by
  refine Action.toSym (fun x => (c.symmB x).smul _) ?_
  intro a x
  rw [a.scalar v.mask,map_smul]
  by_cases hz : v.c x = 0
  · rw [hz,zero_smul,zero_smul]
  rw [hc.B_pt a (inside v compact hz)]

variable [Cal.ZoomTheory] [EE.Theory]

private theorem force (hg : Warm w r c.g)
    (hr : Regular w r (fun x => v.c x • c.B x)) (x) (hx : x ∈ deep) :
    divDen c.g (fun y => v.c y • c.B y) x = v.c x • c.f x := by
  by_cases hi : disc 0 x ⊆ Cap.cap
  · rw [divDen_cut _ (hc.nice_B hi) (c.symmB x)
        (c.tangent_B (hi (mem_disc_self ..))) (v.mask.toRegular.atZ x) (v.radial_all _ hx),
      hc.divergence hi (hg.metric x)]
  have k (y) (hy : y ∈ disc 0 x) : v.c y = 0 := by
    by_contra h
    exact hi (by rw [← disc_eq hy]; exact room v compact h)
  have e : Set.EqOn (fun y => v.c y • c.B y) 0 (disc 0 x) :=
    fun y hy => by dsimp only; rw [k y hy,zero_smul]; rfl
  rw [div_congr hr e,div_zero,k x (mem_disc_self ..),zero_smul]
  rfl

end Valve

/-! ### Relief in the session -/

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [SolveTheory]
  [AxK.Theory] [Cal.ZoomTheory] [EE.Theory] [RailTheory] [Request] [Design] [Forecast]

theorem Booth.relief {b : Booth} (armed : b.d.Armed) (ht : b.terrain)
    (hr : Reserved b.d b.A b.seed b.R) {i : ℕ} (hi : i < b.N)
    (hw : b.R.fee + 10*b.gain < b.ask i)
    (hg : b.eligible i g) (hn : Canvas.NaturalΓ g) (ha : Anchor g) :
    b.Relief i g := by
  intro p f hf hp
  obtain ⟨v⟩ := hr.valve _ hi hw
  have sub := hr.ribbon (i+1) hi
  have hi' : i+1 ≤ b.N+1 := Nat.succ_le_succ hi.le
  have hg' := (ht.eligible (Nat.le_succ i) hi' hg).toWarm
  have tr := ht.track _ hi'
  let c : Canvas := ⟨g,f⟩
  have hc := prepare c (armed.width_pos _).le (RailTheory.tracks tr) hg' hn ha hf hp
  have reg := v.reg sub hc tr
  refine ⟨_,⟨reg,v.sym sub hc⟩,v.price sub hc,?_,?_⟩
  · exact fun x hx => v.support (fun e => hx (by dsimp only; rw [e,zero_smul]))
  · exact fun x hx => ⟨v.c x, v.mask.bound x,v.full x hx,v.force sub hc hg' reg x hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
