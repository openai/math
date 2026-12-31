module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.StencilOuter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Dress

/-!
# Extension via uniform stencils for wedge regions

Spatial slices admit a common stencil, also inward on chamber balls.
For spacetime extension we cut into small time tiles; after centering,
we can use a finite menu of stencils.
Then we prove the dresser specifications by actually building such extensions.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped SmoothBranching.RealLinear
open SmoothBranching SmoothBranching.Wedge

open Branching.Ha SmoothBranching.Ha SmoothBranching.Micro _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

local notation "X" => V 3
local notation "Z" => V 4
variable {n : ℕ}

/-! ### Copies -/

def tor (U : Set (V n)) : Set (V n) := {x | ∃ k, x + grid k ∈ U}
def Small (U : Set (V n)) := ∀ x ∈ U, ‖x‖ ≤ 0.25
variable {U : Set (V n)}

lemma to_tor : U ⊆ tor U := fun x hx => ⟨0,by simpa⟩

lemma tor_per (x : V n) (k) : x + grid k ∈ tor U ↔ x ∈ tor U := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨k+j,by rwa [grid_add,← add_assoc]⟩
  · rintro ⟨j,h⟩
    exact ⟨j-k,by simpa [grid_sub,add_assoc]⟩

lemma tor_open (h : IsOpen U) : TorOpen (tor U) where
  shift := tor_per
  isOpen := isOpen_iff_mem_nhds.2 <| by
    rintro x ⟨k,hx⟩
    exact mem_of_superset ((continuous_id.add continuous_const).continuousAt (h.mem_nhds hx))
      fun _ hy => ⟨k,hy⟩

lemma Small.cl (h : Small U) : Small (closure U) :=
  fun _ hx => closure_minimal h (isClosed_le continuous_norm continuous_const) hx

lemma unique {x : V n} {k j} (hx : ‖x + grid k‖ ≤ 0.6) (hy : ‖x + grid j‖ ≤ 0.25) : k = j := by
  by_contra ne
  have := one_le_norm_grid (sub_ne_zero.mpr ne)
  rw [grid_sub, ← add_sub_add_left_eq_sub _ _ x] at this
  rlinear [this, hx,hy,norm_sub_le (x + grid k) (x + grid j)]

lemma Small.read (h : Small U) {x} {k} (e : ‖x + grid k‖ ≤ 0.6) :
    x ∈ tor U ↔ x + grid k ∈ U :=
  ⟨by rintro ⟨j,hj⟩; rwa [unique e (h _ hj)], fun p => ⟨k,p⟩⟩

lemma Small.center (h : Small U) {x} (e : ‖x‖ ≤ 0.5) : x ∈ tor U ↔ x ∈ U := by
  simpa using h.read (k := 0) (x := x) (by simpa using le_trans e (by rlinear))

lemma tile (x : V n) : ∃ k, ∀ᶠ z in 𝓝 x, ‖z + grid k‖ ≤ 0.6 := by
  obtain ⟨k,h⟩ := exists_norm_add_grid_le x
  exact ⟨k,(continuousAt_id.add continuousAt_const).norm.eventually
    (ge_mem_nhds (h.trans_lt (by rlinear)))⟩

lemma Small.torClosure (h : Small U) : closure (tor U) = tor (closure U) := by
  ext x
  obtain ⟨k,e⟩ := tile x
  rw [h.cl.read e.self_of_nhds]
  let i := Homeomorph.addRight (grid k)
  change _ ↔ x ∈ i ⁻¹' closure U
  rw [i.preimage_closure, mem_closure_iff_frequently,mem_closure_iff_frequently]
  exact frequently_congr (e.mono fun _ hz => h.read hz)

structure Family (P : Set (V n) → Prop) : Prop where
  op {U : _} : P U → IsOpen U
  small {U : _} : P U → Small U
  cone (x : V n) : ∃ v : V n, ∃ ρ > 0, ∀ᶠ z in 𝓝 x, ∀ U, P U → z ∈ closure U →
    ∀ y : V n, ‖y - v‖ ≤ ρ → ∀ t ∈ Ioc (0:ℝ) ρ, z + t • y ∈ U

lemma Family.stencil [ParaAPI] {P : Set (V n) → Prop} (h : Family P) {δ} (d : 0 < δ) :
    ∃ st : Stencil n, st.Narrow δ ∧ ∀ U, P U → st.Inward (tor U) := by
  let D := tor '' {U | P U}
  have op : ∀ O ∈ D, TorOpen O := by rintro _ ⟨U,p,rfl⟩; exact tor_open (h.op p)
  refine (exists_stencil_inward D op ?_ d).imp fun st ⟨a,b⟩ =>
    ⟨a, fun U p => b _ ⟨U,p,rfl⟩⟩
  intro x
  obtain ⟨k,e⟩ := tile x
  obtain ⟨v,ρ,r,c⟩ := h.cone (x + grid k)
  refine ⟨_,eventually_mem_set.mp (e.and ((continuousAt_id.add continuousAt_const).eventually c)),
    ρ • v, ρ * ρ,by positivity,?_⟩
  rintro _ ⟨U,p,rfl⟩ z ⟨⟨e,c⟩,hz⟩ y hy t ht
  rw [(h.small p).torClosure,(h.small p).cl.read e] at hz
  refine ⟨k,?_⟩
  have e' : ‖ρ⁻¹ • y - v‖ ≤ ρ := by
    apply le_of_mul_le_mul_left _ r
    rw [← Real.norm_of_nonneg r.le,← norm_smul,smul_sub]
    simpa [Real.norm_of_nonneg r.le,r.ne',Metric.mem_ball,dist_eq_norm] using
      (Metric.mem_ball.mp hy).le
  rw [add_right_comm]
  simpa [mul_smul,r.ne'] using c U p hz _ e' (t * ρ)
    ⟨mul_pos ht.1 r,mul_le_of_le_one_left r.le ht.2⟩

/-! ### Replication and past steps -/

variable {ε : ℝ} {D : Set Z}

section
def slice (D : Set Z) (t : ℝ) : Set X := {x | tx t x ∈ D}

lemma closed_slice (t) : IsClosed (slice (closure D) t) :=
  isClosed_closure.preimage (continuous_const.tx continuous_id)

lemma cl_sub (t) : closure (slice D t) ⊆ slice (closure D) t :=
  closure_minimal (fun _ h => subset_closure h) (closed_slice t)

variable (h : Roomy ε D)
include h

lemma small_cl (t) : Small (slice (closure D) t) := by
  intro x hx
  exact (norm_le_rad x).trans (by simpa using h.small hx)

lemma small_slice (t) : Small (slice D t) :=
  fun _ hx => small_cl h t _ (subset_closure hx)

lemma cone_slice {x : X} {t} (hx : x ∈ slice (closure D) t)
    {y : X} (hy : ‖y + x‖ ≤ ε) {s} (hs : s ∈ Ioc (0:ℝ) ε) : x + s • y ∈ slice D t := by
  have e : ‖tx 0 y + tx 0 (sp (tx t x))‖ ≤ ε := by
    simpa [← tx_add,norm_tx,le_trans (norm_nonneg _) hy]
  change tx _ _ ∈ D
  simpa [← tx_add, ← tx_smul] using h.cone hx e hs

lemma cl_slice (e : 0 < ε) (t) : closure (slice D t) = slice (closure D) t := by
  refine subset_antisymm (cl_sub t) fun x hx => ?_
  have l : Tendsto (fun s : ℝ => x + s • (-x)) (𝓝[>] 0) (𝓝 x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using tendsto_const_nhds (x := x) |>.add ((tendsto_id (x := 𝓝 (0:ℝ))).smul_const (-x))
  exact mem_closure_of_tendsto l ((eventually_mem_set.mpr (Ioc_mem_nhdsGT e)).mono fun _ hs =>
    cone_slice h hx (by simpa using e.le) hs)

lemma cl_rep (e : 0 < ε) (t) :
    closure (replicate D t) = replicate (closure D) t := by
  change closure (tor (slice D t)) = tor (slice (closure D) t)
  rw [(small_slice h t).torClosure,cl_slice h e]

lemma past (e : 0 < ε) {g : Z → Mat 4 4} {T : Set ℝ}
    (hp : ∀ t ∈ T, TPer (fun x => g (tx t x)))
    (step : ∀ x ∈ closure D, x 0 ∈ T → PDE.PastStep g (closure D) x) :
    Shop.Past g T (replicate D) := by
  have r (x : Z) : x ∈ Shop.region (replicate D) ↔ sp x ∈ tor (slice (closure D) (x 0)) := by
    change sp x ∈ closure _ ↔ _
    rw [cl_rep h e]; rfl
  constructor
  · refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨k,b⟩ := tile (sp x)
    have f : ∃ᶠ z in 𝓝 x, tx (z 0) (sp z + grid k) ∈ closure D :=
      ((mem_closure_iff_frequently.mp hx).and_eventually (continuous_sp.continuousAt.eventually b)).mono
        fun z p => ((small_cl h _).read p.2).mp ((r z).mp p.1)
    exact (r x).mpr ⟨k,(isClosed_closure.preimage ((continuous_apply _).tx
      (continuous_sp.add continuous_const))).closure_subset (mem_closure_iff_frequently.mpr f)⟩
  · intro x hx ht v vp vn
    obtain ⟨k,hk⟩ := (r x).mp hx
    have eg : g (tx (x 0) (sp x + grid k)) = g x := by simpa using hp _ ht (sp x) k
    filter_upwards [step _ hk ht v vp (by rwa [eg])] with s hs
    refine (r _).mpr ⟨k,?_⟩
    have a (z : Z) : tx (z 0) (sp z + grid k) = z + tx 0 (grid k) := by
      simpa using tx_add (z 0) 0 (sp z) (grid k)
    change tx _ _ ∈ closure D
    rwa [a,sub_add_eq_add_sub,← a]

end

/-! ### A spatial stencil -/

lemma two (x : X) : rad x ≤ 2 * ‖x‖ :=
  (rad_le x).trans (mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (norm_nonneg _))

lemma cone_rad {r t} (r₀ : 0.05 ≤ r) {x y : X} (hx : rad x ≤ r) (hy : ‖y+x‖ ≤ 0.01)
    (p : t ∈ Ioc (0:ℝ) 1) : rad (x + t • y) < r := by
  rw [show x + t • y = (1-t) • x + t • (y+x) by module]
  refine (rad_add_le ..).trans_lt ?_
  rw [rad_smul,rad_smul,abs_of_nonneg (sub_nonneg.mpr p.2),abs_of_pos p.1]
  refine lt_of_lt_of_eq (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hx (by rlinear [p]))
    (mul_lt_mul_of_pos_left (show rad (y+x) < r by rlinear [two (y+x),r₀,hy]) p.1)) ?_
  ring

def Radial (ρ : ℝ) (U : Set X) :=
  IsOpen U ∧ Small U ∧
    ∀ x ∈ closure U, ∀ y : X, ‖y+x‖ ≤ ρ → ∀ t ∈ Ioc (0:ℝ) ρ, x + t • y ∈ U

lemma radial {ρ : ℝ} (r : 0 < ρ) : Family (Radial ρ) where
  op h := h.1
  small h := h.2.1
  cone x := by
    refine ⟨-x, ρ/2, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (half_pos r)] with z d U h hz y e t p
    rw [Metric.mem_ball,dist_eq_norm] at d
    refine h.2.2 z hz y ?_ t ⟨p.1,by rlinear [r,p]⟩
    rw [show y + z = (y - -x) + (z-x) by abel]
    exact (norm_add_le ..).trans (by rlinear [d,e])

lemma spatial [ParaAPI] {δ : ℝ} (e : 0 < ε) (d : 0 < δ) :
    ∃ st : Stencil 3, st.Narrow δ ∧ ForBall st ∧ ∀ D, Roomy ε D → ∀ t, st.Inward (replicate D t) := by
  obtain ⟨s,l,h⟩ := (radial (ρ := min ε 0.01) (by positivity)).stencil
    (δ := min δ 0.00001) (by positivity)
  refine ⟨s,fun i => (lt_min_iff.mp (l i)).1,⟨fun i => (lt_min_iff.mp (l i)).2,?_⟩,?_⟩
  · intro r hr
    refine h {x | rad x < r} ⟨isOpen_lt continuous_rad continuous_const,?_,?_⟩
    · exact fun x (hx : rad x < r) => (norm_le_rad x).trans (hx.le.trans hr.2)
    · intro x hx y hy t p
      exact cone_rad hr.1 (closure_minimal (fun _ (h : rad _ < r) => h.le)
        (isClosed_le continuous_rad continuous_const) hx) (le_min_iff.mp hy).2
        ⟨p.1,(le_min_iff.mp p.2).2.trans (by rlinear)⟩
  · intro D b t
    exact h (slice D t) ⟨b.isOpen.preimage (continuous_const.tx continuous_id), small_slice b t,
      fun x hx y hy _ p => cone_slice b (cl_sub t hx) (le_min_iff.mp hy).1
        ⟨p.1,(le_min_iff.mp p.2).1⟩⟩

/-! ### Spacetime tiles

Half-width a ≤ min(ε/8, 0.0001). Recenter in time.
A cut tile may be further restricted in time by a slab;
when needed in the extension there's a time interval left
about one of a finite set of marks.
-/

def width (ε : ℝ) := min (ε/8) 0.0001
structure Right (a ε : ℝ) : Prop where
  pos : 0 < a
  cone : a ≤ ε/8
  tiny : a ≤ 0.0001

lemma right (e : 0 < ε) : Right (width ε) ε :=
  ⟨lt_min (by positivity) (by norm_num), min_le_left .., min_le_right ..⟩

inductive Body (ε : ℝ) : Bool → Set Z → Prop
  | inside {D : _} (h : Roomy ε D) : Body ε false D
  | outside {D : _} (h : Roomy ε D) (i : Inside122 D) : Body ε true (exterior D)

variable {a : ℝ} {b : Bool}

lemma Body.op (h : Body ε b D) : IsOpen D := by
  cases h with
  | inside h => exact h.isOpen
  | outside => exact exterior_open _

lemma Body.small (h : Body ε b D) {z : Z} (hz : z ∈ D) : rad (sp z) ≤ 0.25 := by
  cases h with
  | inside h => exact h.small (subset_closure hz)
  | outside => exact (show rad (sp z) < _ from hz.1).le.trans (by norm_num)

/-- Near the inner boundary of an exterior we go outward. -/
def Enters (b : Bool) (a : ℝ) (x y : X) :=
  ((b = false ∨ 0.126 ≤ rad x) ∧ ‖y + x‖ ≤ a) ∨
  (b = true ∧ rad x ≤ 0.130 ∧ ‖y - x‖ ≤ a)

lemma tx_bound {z : Z} {c : ℝ} (ht : |z 0| ≤ c) (hs : ‖sp z‖ ≤ c) : ‖z‖ ≤ c := by
  rw [← tx_sp z,norm_tx]
  exact max_le ht hs

lemma full {y : Z} {x : X} (r : Right a ε) (ht : |y 0| ≤ 3*a) (he : ‖sp y + x‖ ≤ 3*a) :
    ‖y + tx 0 x‖ ≤ ε := by
  have k : 3*a ≤ ε := by rlinear [r.pos,r.cone]
  exact tx_bound (by simpa using ht.trans k) (by simpa [sp_add] using he.trans k)

lemma Body.move (r : Right a ε) (h : Body ε b D) {z : Z} (hz : z ∈ closure D) {y : Z}
    (ht : |y 0| ≤ 3*a) (he : Enters b a (sp z) (sp y))
    {s} (p : s ∈ Ioc (0:ℝ) a) : z + s • y ∈ D := by
  have p' : s ∈ Ioc (0:ℝ) ε := ⟨p.1, by rlinear [p,r.cone]⟩
  cases h with
  | inside h =>
    rcases he with ⟨_,e⟩|⟨e,_⟩
    · exact h.cone hz (full r ht (by rlinear [e,r.pos])) p'
    · contradiction
  | @outside D h i =>
    have c : Continuous (fun z : Z => rad (sp z)) := continuous_rad.comp continuous_sp
    have rz : rad (sp z) ≤ 0.133 :=
      closure_minimal (fun _ h => le_of_lt h.1) (isClosed_le c continuous_const) hz
    have nz := (norm_le_rad _).trans rz
    have nd : ‖s • sp y‖ ≤ a := by
      rw [norm_smul,Real.norm_of_nonneg p.1.le]
      refine (mul_le_of_le_one_right p.1.le ?_).trans p.2
      rcases he with ⟨_,e⟩|⟨_,_,e⟩
      · have := norm_sub_le (sp y + sp z) (sp z)
        rw [add_sub_cancel_right] at this
        rlinear [this,e,nz,r.tiny]
      · have := norm_add_le (sp y - sp z) (sp z)
        rw [sub_add_cancel] at this
        rlinear [this,e,nz,r.tiny]
    have diff : |rad (sp (z + s • y)) - rad (sp z)| ≤ 2 * a := by
      refine (abs_rad_sub_rad_le ..).trans ((two _).trans ?_)
      rw [sp_add,sp_smul,add_sub_cancel_left]
      gcongr
    rcases he with ⟨big,e⟩|⟨_,low,e⟩
    · refine ⟨?_,fun H => ?_⟩
      · rw [mem_ofPred,sp_add,sp_smul]
        exact cone_rad (by norm_num) rz (by rlinear [e,r.tiny]) ⟨p.1,by rlinear [p,r.tiny]⟩
      · rlinear [i _ H,diff,big.resolve_left (by decide),r.tiny]
    · have ne : z ∉ D :=
        closure_minimal (show exterior D ⊆ Dᶜ from fun _ h h' => h.2 (subset_closure h')) h.isOpen.isClosed_compl hz
      refine ⟨show rad (sp (z+s • y)) < 0.133 by rlinear [low,diff,r.tiny],fun H => ne ?_⟩
      have hf : ‖sp (-y) + sp (z + s • y)‖ ≤ 3*a := by
        rw [sp_add,sp_smul,sp_neg,← add_assoc, show -sp y + sp z = -(sp y - sp z) by abel]
        refine (norm_add_le ..).trans ?_
        rw [norm_neg]
        rlinear [nd,e,r.pos]
      simpa using h.cone H (full r (by simpa using ht) hf) p'

lemma where_sp (r : Right a ε) (b : Bool) (x : Z) :
    ∃ u : X, ∀ᶠ z : Z in 𝓝 x, ∀ y : X, ‖y-u‖ ≤ a/2 → Enters b a (sp z) y := by
  have e : ∀ᶠ z in 𝓝 x, ‖sp z - sp x‖ < a/2 :=
    (continuous_sp.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simpa using half_pos r.pos))
  have c := (continuous_rad.comp continuous_sp).continuousAt (x := x)
  by_cases h : b = true ∧ rad (sp x) < 0.130
  · refine ⟨sp x,?_⟩
    filter_upwards [e,c.eventually (ge_mem_nhds h.2)] with z d l y hy
    exact .inr ⟨h.1,l,(norm_sub_le_norm_sub_add_norm_sub y (sp x) (sp z)).trans
      (by rw [norm_sub_rev (sp x)]; rlinear [d,hy])⟩
  · have l : ∀ᶠ z in 𝓝 x, b = false ∨ 0.126 ≤ rad (sp z) := by
      cases b
      · exact .of_forall fun _ => .inl rfl
      · exact (c.eventually (le_mem_nhds (show 0.126 < rad (sp x) by push Not at h; rlinear [h rfl]))).mono
          fun _ => Or.inr
    refine ⟨-sp x,?_⟩
    filter_upwards [e,l] with z d g y hy
    refine .inl ⟨g, ?_⟩
    rw [show y + sp z = (y - -sp x) + (sp z - sp x) by abel]
    exact (norm_add_le ..).trans (by rlinear [d,hy])

def shift (t : ℝ) : Z := tx t 0

def piece (D : Set Z) (c l r : ℝ) : Set Z :=
  {z | z 0 ∈ Ioo l r ∧ z + shift c ∈ D}

def Cut (ε a m : ℝ) (b : Bool) (U : Set Z) :=
  ∃ D c l r, Body ε b D ∧ -a ≤ l ∧ l ≤ m-a/8 ∧ m+a/8 ≤ r ∧ r ≤ a ∧ U = piece D c l r

lemma combo {z v l r t : ℝ} (h : z ∈ Icc l r) (hv : z + v ∈ Ioo l r)
    (p : t ∈ Ioc (0:ℝ) 1) : z + t * v ∈ Ioo l r := by
  rcases le_or_gt v 0 with g|g
  · refine ⟨by rlinear [hv,mul_le_mul_of_nonpos_right p.2 g],?_⟩
    rcases g.eq_or_lt with g|g
    · simpa [g] using hv.2
    · rlinear [h,mul_neg_of_pos_of_neg p.1 g]
  · exact ⟨by rlinear [h,mul_pos p.1 g],
      by rlinear [hv,mul_le_mul_of_nonneg_right p.2 g.le]⟩

@[simp] lemma sp_shift (z : Z) (c) : sp (z + shift c) = sp z := by simp [shift,sp_add]

lemma cut (r : Right a ε) (m b) : Family (Cut ε a m b) where
  op := by
    rintro _ ⟨_,_,_,_,h,_,_,_,_,rfl⟩
    exact (isOpen_Ioo.preimage (continuous_apply _)).inter
      (h.op.preimage (continuous_id.add continuous_const))
  small := by
    rintro _ ⟨_,_,_,_,h,lo,_,_,hi,rfl⟩ z ⟨zt,d⟩
    have := h.small d
    rw [sp_shift] at this
    exact tx_bound (by rlinear [lo,hi,zt,r.tiny]) ((norm_le_rad _).trans this)
  cone x := by
    obtain ⟨u,e⟩ := where_sp r b x
    have d : ∀ᶠ z in 𝓝 x, |z 0 - x 0| < a/16 :=
      ((continuous_apply 0).continuousAt.sub (continuousAt_const (y := x 0))).abs.eventually
        (gt_mem_nhds (show |x 0 - x 0| < a/16 by rlinear [r.pos]))
    refine ⟨tx (m-x 0) u,a/16,by rlinear [r.pos],?_⟩
    filter_upwards [e,d] with z g d
    rintro _ ⟨D,c,l,k,h,lo,ml,mk,hi,rfl⟩ hz y hy t p
    have zt : z 0 ∈ Icc l k :=
      closure_minimal (t := {z : Z | z 0 ∈ Icc l k}) (fun _ h => Ioo_subset_Icc_self h.1)
        (isClosed_Icc.preimage (continuous_apply _)) hz
    have zd : z + shift c ∈ closure D :=
      closure_minimal (t := {z : Z | z + shift c ∈ closure D}) (fun _ h => subset_closure h.2)
        (isClosed_closure.preimage (continuous_id.add continuous_const)) hz
    have yt : |y 0 - (m - x 0)| ≤ a/16 :=
      le_trans (norm_le_pi_norm (y - tx (m - x 0) u) 0) hy
    have s : z 0 + y 0 ∈ Ioo l k := by constructor <;> rlinear [d,yt,ml,mk]
    refine ⟨combo zt s ⟨p.1, by rlinear [p,r.tiny]⟩,?_⟩
    rw [add_right_comm]
    refine h.move r zd (by rlinear [s,zt,lo,hi]) ?_ ⟨p.1, by rlinear [p]⟩
    have n := (norm_sp_le _).trans hy
    rw [sp_sub,sp_tx] at n
    rw [sp_shift]
    exact g _ (by rlinear [n,r.pos])

def mark (a : ℝ) : Bool → ℝ | false => -(3/4)*a | true => 3/4*a
def Cover (ε : ℝ) (U : Set Z) :=
  ∃ i : Bool × Bool, Cut ε (width ε) (mark (width ε) i.1) i.2 U

def Allowed (ε : ℝ) (D : Set Z) := Roomy ε D ∨ DressExtra ε D

def box (ε : ℝ) (D : Set Z) (c : ℝ) :=
  piece D c (-(width ε)) (width ε)

lemma Body.cover (e : 0 < ε) (h : Body ε b D) (c) : Cover ε (box ε D c) := by
  refine ⟨(false,b),D,c,_,_,h, le_rfl, ?_,?_,le_rfl,rfl⟩ <;>
    simp only [mark] <;> rlinear [(right e).pos]

lemma piece_slab (a c l k : ℝ) (D : Set Z) :
    piece (roomSlab D l k) c (-a) a =
    piece D c (max (-a) (l-c)) (min a (k-c)) := by
  ext z
  simp [piece,roomSlab,shift,sub_lt_iff_lt_add,lt_sub_iff_add_lt]
  tauto

lemma Allowed.cover (e : 0 < ε) (h : Allowed ε D) (c : ℝ) {x : Z} (hx : x ∈ D)
    (xt : |x 0 - c| ≤ width ε / 2) : Cover ε (box ε D c) := by
  rcases h with h|h
  · exact Body.cover e (.inside h) c
  cases h with
  | outer h i => exact Body.cover e (.outside h i) c
  | @slab D l k h d =>
    have t : x 0 ∈ Ioo l k := hx.2
    have r := right e
    rw [box,piece_slab]
    obtain ⟨b,hb⟩ : ∃ b, max (-(width ε)) (l-c) ≤ mark (width ε) b - width ε / 8 ∧
        mark (width ε) b + width ε / 8 ≤ min (width ε) (k-c) := by
      rcases le_or_gt (l-c) (-(width ε)) with low|low
      · refine ⟨false,max_le ?_ ?_,le_min ?_ ?_⟩ <;> simp only [mark] <;> rlinear [xt,t,low,r.pos]
      · refine ⟨true,max_le ?_ ?_,le_min ?_ ?_⟩ <;> simp only [mark] <;>
          rlinear [xt,t,low,r.pos,r.cone,d]
    exact ⟨(b,false),D,c,_,_,.inside h,le_max_left ..,hb.1,hb.2,min_le_left ..,rfl⟩

/-! ### Extension on one tile -/

def Nice (k : ℕ) (A : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : G → E) (x) :=
  ContDiffAt ℝ k f x ∧ jnorm k f x ≤ A

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Nice.add_right {k : ℕ} {A : ℝ} {x y : Z} {f : Z → E} (h : Nice k A f (x+y)) :
    Nice k A (fun z => f (z+y)) x :=
  ⟨h.1.comp x (contDiffAt_id.add contDiffAt_const), by rw [jnorm_comp_add_right]; exact h.2⟩

section
open Classical in
def stamp (U : Set Z) : (Z → E) →ₗ[ℝ] (Z → E) where
  toFun f x := if h : x ∈ tor U then f (x + grid h.choose) else 0
  map_add' _ _ := by funext x; by_cases h : x ∈ tor U <;> simp [h]
  map_smul' _ _ := by funext x; by_cases h : x ∈ tor U <;> simp [h]

variable {U : Set Z}

lemma stamp_read (h : Small U) (f : Z → E) {x k} (hx : x + grid k ∈ U) :
    stamp U f x = f (x + grid k) := by
  have hx' : x ∈ tor U := ⟨k,hx⟩
  simp [stamp,hx',unique ((h _ hx'.choose_spec).trans (by norm_num)) (h _ hx)]

lemma stamp_zero (f : Z → E) {x} (hx : x ∉ tor U) : stamp U f x = 0 := by simp [stamp,hx]

lemma stamp_per (h : Small U) (f : Z → E) : TPer (stamp U f) := by
  intro x k
  by_cases hx : x ∈ tor U
  · obtain ⟨j,hj⟩ := hx
    rw [stamp_read h f hj,stamp_read h f (k := j-k)] <;> simp [grid_sub,add_assoc,hj]
  · rw [stamp_zero f hx,stamp_zero f ((tor_per ..).not.mpr hx)]

lemma Nice.congr {k : ℕ} {A : ℝ} {x} {f g : Z → E} (h : Nice k A f x) (e : g =ᶠ[𝓝 x] f) :
    Nice k A g x :=
  ⟨h.1.congr_of_eventuallyEq e,(jnorm_congr e).trans_le h.2⟩

lemma stamp_nice (s : Small U) (o : IsOpen U) {k : ℕ} {A : ℝ} {f : Z → E}
    (h : ∀ x ∈ U, Nice k A f x) (x) (hx : x ∈ tor U) : Nice k A (stamp U f) x := by
  obtain ⟨n,hx⟩ := hx
  exact (h _ hx).add_right.congr
    (((continuousAt_id.add continuousAt_const).eventually (o.mem_nhds hx)).mono
      fun _ hy => stamp_read s f hy)

lemma stamp_map (L : E →L[ℝ] F) (f : Z → E) :
    L ∘ stamp U f = stamp U (L ∘ f) := by
  funext x
  by_cases h : x ∈ tor U <;> simp [stamp,h]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open Classical
def printTile (st : Stencil 4) (U : Set Z) : (Z → E) →ₗ[ℝ] (Z → E) where
  toFun f x := if x ∈ tor U then stamp U f x else st.extendPhys (tor U) (stamp U f) x
  map_add' _ _ := by funext x; by_cases h : x ∈ tor U <;> simp [h]
  map_smul' _ _ := by funext x; by_cases h : x ∈ tor U <;> simp [h]

variable (st : Stencil 4)

lemma print_congr {f g : Z → E} (h : EqOn f g U) : printTile st U f = printTile st U g := by
  have e : stamp U f = stamp U g := by
    funext x
    by_cases hx : x ∈ tor U <;> simp [stamp,hx]
    exact h hx.choose_spec
  simp [printTile,e]

lemma print_here (s : Small U) (f : Z → E) {x} (hx : x ∈ U) : printTile st U f x = f x := by
  simpa [printTile,to_tor hx] using stamp_read s f (x := x) (k := 0) (by simpa)

lemma print_per (s : Small U) (f : Z → E) : TPer (printTile st U f) := by
  intro x k
  simp only [printTile,LinearMap.coe_mk, AddHom.coe_mk, tor_per, stamp_per s f x k]
  rw [show st.extendPhys (tor U) (stamp U f) (x + grid k) = st.extendPhys (tor U) (stamp U f) x from
    Physical.tper_lift ..]

lemma print_map (L : E →L[ℝ] F) (f : Z → E) (x) :
    L (printTile st U f x) = printTile st U (L ∘ f) x := by
  simp only [printTile,LinearMap.coe_mk,AddHom.coe_mk,← stamp_map]
  split
  · rfl
  · exact congrFun (Physical.lift_natural_any _ _ _) x

lemma print_nice [ParaPhysAPI] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U, Small U → IsOpen U → st.Inward (tor U) →
      ∀ (f : Z → E) (A : ℝ), 0 ≤ A → (∀ x ∈ U, Nice (k+7) A f x) →
      ∀ x, Nice k (C*A) (printTile st U f) x := by
  obtain ⟨c,cp,h⟩ := ParaPhysAPI.extendPhys_intrinsic (E := E) st (k := k+7) (by omega)
  let B := jetEmbedC 4 k (↑(k+7 : ℕ) - 1)
  refine ⟨max 1 B * c,mul_pos (lt_of_lt_of_le one_pos (le_max_left ..)) cp,
    fun U s o inw f A p n x => ?_⟩
  have n' := stamp_nice s o n
  have e : (tor U).indicator (stamp U f) = stamp U f := by
    funext y
    by_cases hy : y ∈ tor U
    · exact indicator_of_mem hy _
    · rw [stamp_zero f hy, indicator_of_notMem hy]
  obtain ⟨bd,eq⟩ := h inw (f := stamp U f) (e.symm ▸ stamp_per s f)
    (fun y hy => (n' y hy).1.contDiffWithinAt) p
    (fun y hy => (norm_le_jnorm ..).trans (n' y hy).2)
    (fun y hy => (iteratedFDeriv_le_jnorm le_rfl).trans (n' y hy).2)
  rw [e] at bd eq
  have ext : printTile st U f = st.extendPhys (tor U) (stamp U f) := by
    funext y
    simp only [printTile,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · exact (eq ‹_›).symm
    · rfl
  rw [ext,mul_assoc]
  exact ⟨(bd.contDiff (by push_cast; rlinear)).contDiffAt, (bd.jnorm_le (by push_cast; rlinear) _).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
end

lemma Nice.mono {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {A B : ℝ} {x} {f : G → E} (h : Nice k A f x) (e : A ≤ B) :
    Nice k B f x := ⟨h.1,h.2.trans e⟩

section Sheet
variable [ParaAPI]
abbrev Code := Bool × Bool

def select (e : 0 < ε) (i : Code) :=
  ((cut (right e) (mark (width ε) i.1) i.2).stencil (δ := 1) one_pos).choose

lemma Cover.selected (e : 0 < ε) {U : Set Z} (h : Cover ε U) :
    Small U ∧ IsOpen U ∧ (select e h.choose).Inward (tor U) :=
  ⟨(cut (right e) _ _).small h.choose_spec, (cut (right e) _ _).op h.choose_spec,
    ((cut (right e) _ _).stencil (δ := 1) one_pos).choose_spec.2 _ h.choose_spec⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
open Classical in
def printer (e : 0 < ε) (U : Set Z) : (Z → E) →ₗ[ℝ] (Z → E) :=
  if h : Cover ε U then printTile (select e h.choose) U else 0

def sheet (e : 0 < ε) (D : Set Z) (c : ℝ) : (Z → E) →ₗ[ℝ] (Z → E) where
  toFun f x := printer e (box ε D c) (fun z => f (z + shift c)) (x - shift c)
  map_add' f g := congrArg (fun v => v ∘ (· - shift c))
    (map_add (printer e _) (f ∘ _) (g ∘ _))
  map_smul' r f := congrArg (fun v => v ∘ (· - shift c)) (map_smul (printer e _) r (f ∘ _))

variable (e : 0 < ε) {c : ℝ}

lemma sheet_apply (f : Z → E) (x) :
    sheet e D c f x = printer e (box ε D c) (fun z => f (z + shift c)) (x - shift c) := rfl

lemma sheet_here (h : Allowed ε D) (f : Z → E) {x} (hx : x ∈ D)
    (hxt : |x 0 - c| ≤ width ε / 2) : sheet e D c f x = f x := by
  have b := h.cover e c hx hxt
  have m : x - shift c ∈ box ε D c := by
    exact ⟨show x 0 - c ∈ _ from abs_lt.mp (lt_of_le_of_lt hxt (by rlinear [(right e).pos])),
      by simpa⟩
  rw [sheet_apply,printer,dite_eq_left b,print_here _ (b.selected e).1 _ m,sub_add_cancel]

lemma sheet_per (f : Z → E) : TPer (sheet e D c f) := by
  intro x k
  simp_rw [sheet_apply]
  rw [add_sub_right_comm]
  unfold printer
  split
  next b => exact print_per _ (b.selected e).1 ..
  next => rfl

lemma sheet_map (L : E →L[ℝ] F) (f : Z → E) (x) :
    L (sheet e D c f x) = sheet e D c (L ∘ f) x := by
  rw [sheet_apply,sheet_apply]
  unfold printer
  split
  · exact print_map ..
  · exact map_zero L

omit [ParaAPI] in
lemma box_echo {P} (he : Function.Periodic (· ∈ D) (shift P)) :
    box ε D (c + P) = box ε D c := by
  have ec : shift (c+P) = shift c + shift P := by simp [shift,← tx_add]
  simp [box,piece,ec,← add_assoc,he _]

lemma sheet_echo {P} (he : Function.Periodic (· ∈ D) (shift P)) (f : Z → E) (x) :
    sheet e D (c+P) f (x + shift P) = sheet e D c (fun z => f (z + shift P)) x := by
  have ec : shift (c+P) = shift c + shift P := by simp [shift,← tx_add]
  simp [sheet_apply,box_echo he,ec,← add_assoc]

lemma sheet_congr {f g : Z → E}
    (h : ∀ z ∈ D, |z 0 - c| < width ε → f z = g z) : sheet e D c f = sheet e D c g := by
  funext x
  rw [sheet_apply,sheet_apply]
  unfold printer
  split
  · exact congrFun (print_congr _ (fun z hz => h _ hz.2 (by
      simpa [shift] using (abs_lt.mpr hz.1)))) _
  · rfl

lemma sheet_nice [ParaPhysAPI] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set Z) (c : ℝ) (f : Z → E) (A : ℝ), 0 ≤ A →
      (∀ z ∈ D, |z 0 - c| < width ε → Nice (k+7) A f z) →
      ∀ x, Nice k (C*A) (sheet e D c f) x := by
  choose B p h using fun i => print_nice (E := E) (select e i) k
  obtain ⟨C,g⟩ := (finite_range B).bddAbove
  have pc := lt_of_lt_of_le (p default) (g (mem_range_self _))
  refine ⟨C,pc, fun D c f A pa n x => ?_⟩
  rw [show sheet e D c f = _ from funext (sheet_apply e f)]
  simp only [sub_eq_add_neg]
  apply Nice.add_right
  unfold printer
  split
  next b =>
    obtain ⟨s,o,inw⟩ := b.selected e
    exact (h _ _ s o inw _ _ pa (fun z hz =>
      (n _ hz.2 (by simpa [shift] using (abs_lt.mpr hz.1))).add_right) _).mono
      (mul_le_mul_of_nonneg_right (g (mem_range_self _)) pa)
  next => exact ⟨contDiffAt_const, by simpa [jnorm_zero_fun] using (mul_nonneg pc.le pa)⟩

end Sheet

/-! ### Patching

A smooth switch between two neighboring sheets. Mesh chosen to
divide P; uniform bounds on its reciprocal when P bounded below.
-/

lemma Nice.minus {k : ℕ} {A B} {f g : Z → E} {x} (h : Nice k A f x) (j : Nice k B g x) :
    Nice k (A+B) (f-g) x :=
  ⟨h.1.sub j.1,(jnorm_sub h.1 j.1).trans (add_le_add h.2 j.2)⟩

lemma Nice.plus {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {A B} {f g : G → E} {x} (h : Nice k A f x) (j : Nice k B g x) :
    Nice k (A+B) (f+g) x :=
  ⟨h.1.add j.1,(jnorm_add h.1 j.1).trans (add_le_add h.2 j.2)⟩

lemma Nice.smul {k : ℕ} {A B} {f : Z → ℝ} {g : Z → E} {x} (h : Nice k A f x) (j : Nice k B g x) :
    Nice k (2^k*A*B) (f • g) x :=
  ⟨h.1.smul j.1,(jnorm_smul h.1 j.1).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left h.2 (by positivity)) j.2 (jnorm_nonneg ..)
    (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans h.2)))⟩

def gate (t : ℝ) := Real.smoothTransition (2*t - 0.5)

lemma gate_weight (k : ℕ) {B : ℝ} (b : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc 0 B, ∀ x : Z, ∀ c : ℝ, r * x 0 - c ∈ Icc 0 1 →
      Nice k C (fun z => gate (r * z 0 - c)) x := by
  have h : ContDiff ℝ k gate := Real.smoothTransition.contDiff.comp (by fun_prop)
  obtain ⟨A,a⟩ := (isCompact_Icc.image h.continuous_jnorm
    (s := Icc 0 1)).bddAbove
  let L : Z →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine ⟨(1+B*‖L‖)^k * (1+|A|), by positivity,fun r p x c hx => ?_⟩
  let f := fun t => gate (t + -c)
  have hf : ContDiff ℝ k f := h.comp (by fun_prop)
  change Nice k _ (fun z => gate (r * z 0 - c)) x
  simp only [sub_eq_add_neg]
  refine ⟨hf.contDiffAt.comp x (r • L).contDiff.contDiffAt,
    (jnorm_comp_clm (r • L) hf.contDiffAt).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) ?_ (jnorm_nonneg ..) (by positivity))⟩
  · rw [norm_smul,Real.norm_of_nonneg p.1.le]
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((mul_le_mul_of_nonneg_right p.2 (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
  · unfold f
    rw [jnorm_comp_add_right]
    exact (a ⟨_, (by rw [← sub_eq_add_neg]; exact hx),rfl⟩).trans (by rlinear)

section
variable (f : ℤ → E)
def bridge (t : ℝ) (i : ℤ) := f i + gate (t-i) • (f (i+1) - f i)

lemma bridge_change (s : ℝ) :
    ∀ᶠ t in 𝓝 s, ∀ g : ℤ → E, bridge g t ⌊t⌋ = bridge g t ⌊s⌋ := by
  let i := ⌊s⌋
  filter_upwards [Ioo_mem_nhds (show (i : ℝ) - 0.25 < s by
    exact lt_of_lt_of_le (by rlinear) (Int.floor_le s)) (Int.lt_floor_add_one s)] with t h g
  change _ = bridge g t i
  by_cases e : (i : ℝ) ≤ t
  · rw [Int.floor_eq_iff.mpr ⟨e,h.2⟩]
  · have p := not_le.mp e
    have d : ⌊t⌋ = i-1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> rlinear [p,h.1]
    rw [d,bridge,bridge]
    unfold gate
    push_cast
    rw [Real.smoothTransition.one_of_one_le (by rlinear [h.1]),
        Real.smoothTransition.zero_of_nonpos (by rlinear [p])]
    simp
end

variable {P P₀ : ℝ}
def ticks (ε P : ℝ) : ℤ := ⌈2 / width ε * P⌉
def rate (ε P : ℝ) : ℝ := (ticks ε P : ℝ) / P
def left (ε P : ℝ) (t : ℝ) := ⌊rate ε P * t⌋
def center (ε P : ℝ) (i : ℤ) := (i : ℝ) / rate ε P

lemma fast (p : 0 < P) : 2 / width ε ≤ rate ε P :=
  (le_div_iff₀ p).mpr (Int.le_ceil _)

lemma mild (e : 0 < ε) (p₀ : 0 < P₀) (p : P₀ ≤ P) :
    rate ε P ∈ Ioc 0 (2 / width ε + 1 / P₀) := by
  have w := (right e).pos
  refine ⟨lt_of_lt_of_le ?_ (fast (p₀.trans_le p)),
    (div_le_iff₀ (p₀.trans_le p)).mpr ((Int.ceil_lt_add_one _).le.trans ?_)⟩
  · positivity
  · rw [add_mul,div_mul_eq_mul_div (1 : ℝ), one_mul]
    gcongr
    exact (one_le_div p₀).mpr p

lemma close (e : 0 < ε) (p : 0 < P) (t : ℝ) :
    |t - center ε P (left ε P t)| ≤ width ε / 2 ∧
    |t - center ε P (left ε P t + 1)| ≤ width ε / 2 := by
  have l : (left ε P t : ℝ) ≤ rate ε P * t := Int.floor_le _
  have u : rate ε P * t < (left ε P t : ℝ) + 1 := Int.lt_floor_add_one _
  have b := (mild e p le_rfl).1
  have hi := (div_le_iff₀ (right e).pos).mp (fast p (ε := ε))
  constructor <;> apply le_of_mul_le_mul_left _ b <;>
    rw [← abs_of_pos b,← abs_mul,abs_of_pos b,mul_sub,center,mul_div_cancel₀ _ b.ne'] <;>
    push_cast <;> rw [abs_le] <;> constructor <;> linarith

section
variable [ParaAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def loom (e : 0 < ε) (P : ℝ) (D : Set Z) : (Z → E) →ₗ[ℝ] (Z → E) where
  toFun f x :=
    bridge (fun i => sheet e D (center ε P i) f x) (rate ε P * x 0) (left ε P (x 0))
  map_add' f g := by funext x; simp [bridge]; module
  map_smul' c f := by funext x; simp [bridge]; module

variable (e : 0 < ε)

lemma loom_eq (f : Z → E) (x) :
    loom e P D f x =
    bridge (fun i => sheet e D (center ε P i) f x) (rate ε P * x 0) (left ε P (x 0)) := rfl

lemma loom_here (p : 0 < P) (h : Allowed ε D) (f : Z → E) {x} (hx : x ∈ D) :
    loom e P D f x = f x := by
  rw [loom_eq,bridge, sheet_here _ h f hx (close e p _).1,
    sheet_here _ h f hx (close e p _).2]; simp

lemma loom_map (L : E →L[ℝ] F) (f : Z → E) (x) :
    L (loom e P D f x) = loom e P D (L ∘ f) x := by
  simp only [loom_eq,bridge,map_add,map_smul,map_sub,sheet_map]

lemma loom_per (f : Z → E) (t) :
    TPer (fun z => loom e P D f (tx t z)) := by
  intro x k
  have e' : ∃ l : Λ 4, tx t (x+grid k) = tx t x + grid l := by
    refine ⟨Fin.cons 0 k, ?_⟩
    funext i
    cases i using Fin.cases <;> simp [grid_apply]
  obtain ⟨l,el⟩ := e'
  simp only [loom_eq,tx_zero]
  simp only [el, sheet_per e f _ _]

lemma loom_echo (p : 0 < P) (he : Function.Periodic (· ∈ D) (shift P)) (f : Z → E) (x) :
    loom e P D f (x + shift P) = loom e P D (fun z => f (z + shift P)) x := by
  have ep : rate ε P * P = ticks ε P := div_mul_cancel₀ _ p.ne'
  have ci (i) : center ε P (i + ticks ε P) = center ε P i + P := by
    rw [center, Int.cast_add,add_div,← ep,mul_div_cancel_left₀ _ (mild e p le_rfl).1.ne']; rfl
  rw [loom_eq,loom_eq]
  simp only [bridge,left]
  rw [Pi.add_apply,show shift P 0 = P from rfl,mul_add,ep,Int.floor_add_intCast,
    add_right_comm _ (ticks ε P) (1:ℤ),ci,ci,sheet_echo _ he,sheet_echo _ he,
    Int.cast_add,add_sub_add_right_eq_sub]

omit [ParaAPI] in
lemma window {s t c} (e : 0 < ε) (ct : |t - c| ≤ width ε / 2) (cs : |s - c| < width ε) :
    |s - t| < 0.5 := by rlinear [ct,cs,(right e).tiny]

lemma loom_local (p : 0 < P) {f g : Z → E} {x : Z}
    (h : ∀ z ∈ D, |z 0 - x 0| < 0.5 → f z = g z) :
    loom e P D f x = loom e P D g x := by
  have s {c} (ct : |x 0 - c| ≤ width ε / 2) :=
    sheet_congr e (fun z hz cs => h z hz (window e ct cs))
  rw [loom_eq,loom_eq,bridge,bridge, s (close e p _).1,s (close e p _).2]

lemma loom_nice [ParaPhysAPI] (p₀ : 0 < P₀) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ≥ P₀, ∀ D, ∀ (f : Z → E) (x : Z) (A : ℝ), 0 ≤ A →
      (∀ z ∈ D, |z 0 - x 0| < 0.5 → Nice (k+7) A f z) →
      Nice k (C*A) (loom e P D f) x := by
  have b := (right e).pos
  obtain ⟨B,pb,hg⟩ := gate_weight k (B := 2 / width ε + 1 / P₀) (by positivity)
  obtain ⟨C,pc,hs⟩ := sheet_nice (E := E) e k
  refine ⟨C + 2^k*B*(C+C),by positivity,fun P p D f x A pa hf => ?_⟩
  let i := left ε P (x 0)
  have g := hg _ (mild e p₀ p) x i
    ⟨sub_nonneg.mpr (Int.floor_le _),sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le⟩
  have n {c} (ct : |x 0 - c| ≤ width ε / 2) :=
    hs D c f A pa (fun z hz cs => hf z hz (window e ct cs)) x
  have l := close e (p₀.trans_le p) (x 0)
  refine (((n l.1).plus (g.smul ((n l.2).minus (n l.1)))).mono (le_of_eq (by ring))).congr ?_
  filter_upwards [((continuous_const.mul (continuous_apply 0)).continuousAt (x := x)).eventually
    (bridge_change (E := E) (rate ε P * x 0))] with z hz
  rw [loom_eq]
  exact hz _
end

/-! ### Smooth dependence on parameters

The extension acts linearly with a fixed loss (7 derivatives) for any
order. We want joint Cᵏ estimates given joint Cᵏ⁺⁸ inputs. To handle
the mixed orders we induct on k, working also with a secant
in the parameter direction: this costs one joint derivative but its
extension will still have k ordinary spatial derivatives.
-/

open ContinuousLinearMap
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Nice

variable {f : G → E} {k : ℕ} {C : ℝ} {x : G}

lemma val (h : Nice k C f x) : ‖f x‖ ≤ C := (norm_le_jnorm ..).trans h.2

lemma fd (h : Nice (k+1) C f x) : Nice k C (fderiv ℝ f) x :=
  ⟨h.1.fderiv_right (by simp),jnorm_fderiv_le.trans h.2⟩

lemma diff (h : Nice (k+1) C f x) : DifferentiableAt ℝ f x :=
  h.1.differentiableAt (by simp)

lemma of_le {l} (h : Nice k C f x) (e : l ≤ k) : Nice l C f x :=
  ⟨h.1.of_le (by exact_mod_cast e),(jnorm_mono e).trans h.2⟩

lemma map (L : E →L[ℝ] F) (b : ∀ y, ‖L y‖ ≤ ‖y‖) (h : Nice k C f x) :
    Nice k C (L ∘ f) x :=
  ⟨L.contDiff.contDiffAt.comp x h.1,(jnorm_clm_comp_of_le_one _ h.1
    (L.opNorm_le_bound zero_le_one fun y => by simpa using b y)).trans h.2⟩

lemma pull (L : H →L[ℝ] G) (b : ∀ y, ‖L y‖ ≤ ‖y‖) {y : H} (h : Nice k C f (L y)) :
    Nice k C (f ∘ L) y := by
  have l : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simpa using b y
  exact ⟨h.1.comp y L.contDiff.contDiffAt,
    (jnorm_comp_clm L h.1).trans (by simpa [max_eq_left l] using h.2)⟩

lemma pre (L : H →L[ℝ] E) (b : ∀ y, ‖L y‖ ≤ ‖y‖)
    {g : G → E →L[ℝ] F} (h : Nice k C g x) :
    Nice k C (fun x => (g x).comp L) x :=
  h.map ((compL ℝ H E F).flip L) fun q => opNorm_le_bound _ (norm_nonneg _) fun y =>
    (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b y) (norm_nonneg _))

lemma slice {p : H} {g : H × G → E} (h : Nice k C g (p,x)) :
    Nice k C (fun y => g (p,y)) x := by
  let v := (p, (0:G))
  have j : Nice k C (fun y => g (v+y)) (inr ℝ H G x) := by
    have e : v + inr ℝ H G x = (p,x) := by simp [v]
    rw [← e] at h
    exact ⟨h.1.comp _ (contDiffAt_const.add contDiffAt_id), by rw [jnorm_comp_add_left]; exact h.2⟩

  simpa [Function.comp_def,v] using j.pull _ (by simp)

end Nice

def dx (f : G × Z → E) (z : G × Z) := fderiv ℝ (fun y => f (z.1,y)) z.2
def par (f : G × Z → E) (z : G × Z) := fderiv ℝ (fun p => f (p,z.2)) z.1

lemma Nice.snd_deriv {C} {k : ℕ} {f : G × Z → E} {x} (h : Nice (k+1) C f x) :
    Nice k C (dx f) x := by
  have q := h.fd.pre (inr ℝ G Z) (by simp)
  have e : dx f =ᶠ[𝓝 x] fun y => (fderiv ℝ f y).comp (inr ℝ G Z) := by
    filter_upwards [h.1.eventually (by simp)] with y c
    exact (((c.differentiableAt (by simp)).hasFDerivAt.comp y.2
      ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2)))).fderiv
  exact ⟨q.1.congr_of_eventuallyEq e,(jnorm_congr e).trans_le q.2⟩

lemma Nice.turn {C k} {x : H} {f : H → G →L[ℝ] E →L[ℝ] F} (h : Nice k C f x) :
    Nice k C (fun y => (f y).flip) x :=
  h.map (flipₗᵢ ℝ G E F).toLinearIsometry.toContinuousLinearMap (by simp)

structure Links (k : ℕ) (C : ℝ) (S : Set G) (T : Set Z) (f : G × Z → E)
    (g : (G × G) × Z → G →L[ℝ] E) : Prop where
  base {p x} : p ∈ S → x ∈ T → Nice k C (fun y => f (p,y)) x
  sec {p q x} : p ∈ S → q ∈ S → x ∈ T → Nice k C (fun y => g ((p,q),y)) x
  joint {p q x} : 0 < k → p ∈ S → q ∈ S → x ∈ T → Nice (k-1) C g ((p,q),x)
  sub {p q x} : p ∈ S → q ∈ S → x ∈ T → f (p,x) - f (q,x) = g ((p,q),x) (p-q)

namespace Links

variable {k : ℕ} {C : ℝ} {S : Set G} {T : Set Z} {f : G × Z → E}
  {g : (G × G) × Z → G →L[ℝ] E} {p : G} {x : Z}

lemma down (t : IsOpen T) (h : Links (k+1) C S T f g) :
    Links k C S T (dx f) (fun y => (dx g y).flip) where
  base a b := (h.base a b).fd
  sec a b c := (h.sec a b c).fd.turn
  joint hk a b c := by
    cases k
    · contradiction
    · exact (h.joint (by omega) a b c).snd_deriv.turn
  sub {p q x} a b c := by
    have r := (h.base a c).diff.hasFDerivAt.sub (h.base b c).diff.hasFDerivAt
    have L := ((ContinuousLinearMap.apply ℝ E (p-q)).hasFDerivAt.comp x (h.sec a b c).diff.hasFDerivAt)
    exact r.unique (L.congr_of_eventuallyEq
      ((eventually_mem_set.mpr (t.mem_nhds c)).mono fun _ m => h.sub a b m))

lemma continuous (s : IsOpen S) (t : IsOpen T)
    (h : Links k C S T f g) (a : p ∈ S) (b : x ∈ T) :
    ContinuousAt f (p,x) := by
  have l : Tendsto (fun y => f y - f (p,y.2)) (𝓝 (p,x)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y => C * ‖y.1 - p‖) ?_ ?_
    · filter_upwards [(s.prod t).mem_nhds ⟨a,b⟩] with ⟨q,z⟩ hq
      rw [h.sub hq.1 a hq.2]
      exact (le_opNorm ..).trans
        (mul_le_mul_of_nonneg_right (h.sec hq.1 a hq.2).val (norm_nonneg _))
    · simpa using (tendsto_const_nhds (x := C)).mul
        (((continuousAt_fst (p := (p,x))).sub continuousAt_const).norm.tendsto
          (f := fun y : G × Z => ‖y.1 - p‖))
  have m : Tendsto (fun y => f (p,y.2)) (𝓝 (p,x)) (𝓝 (f (p,x))) :=
    (h.base a b).1.continuousAt.tendsto.comp continuousAt_snd
  simpa [ContinuousAt] using l.add m

lemma deriv (s : IsOpen S) (t : IsOpen T) (h : Links (k+1) C S T f g)
    (a : p ∈ S) (b : x ∈ T) :
    HasFDerivAt f ((g ((p,p),x)).comp (fst ℝ G Z) + (dx f (p,x)).comp (snd ℝ G Z)) (p,x) := by
  have d : HasFDerivAt (fun y => f y - f (p,y.2)) ((g ((p,p),x)).comp (fst ℝ G Z)) (p,x) := by
    apply hasFDerivAt_iff_isLittleO.mpr
    refine .of_bound fun c cp => ?_
    have n : Tendsto (fun y : G × Z => g ((y.1,p),y.2)) (𝓝 (p,x)) (𝓝 (g ((p,p),x))) :=
      (h.joint (by omega) a a b).1.continuousAt.tendsto.comp
        ((continuousAt_fst.prodMk_nhds tendsto_const_nhds).prodMk_nhds continuousAt_snd)
    filter_upwards [(s.prod t).mem_nhds ⟨a,b⟩,n.eventually (Metric.ball_mem_nhds _ cp)]
      with ⟨q,z⟩ hq l
    change ‖f (q,z) - f (p,z) - (f (p,x) - f (p,x)) - g _ (q-p)‖ ≤ _
    rw [sub_self, sub_zero,h.sub hq.1 a hq.2,← sub_apply]
    rw [dist_eq_norm] at l
    exact (le_opNorm ..).trans (mul_le_mul l.le
      (norm_fst_le ((q,z)-(p,x))) (norm_nonneg _) cp.le)
  have d' : HasFDerivAt (fun y => f (p,y.2)) ((dx f (p,x)).comp (snd ℝ G Z)) (p,x) :=
    (h.base a b).diff.hasFDerivAt.comp (g := fun x => f (p,x)) (p,x) (snd ℝ G Z).hasFDerivAt
  exact (d.add d').congr_of_eventuallyEq (.of_forall (by simp))

lemma result (s : IsOpen S) (t : IsOpen T)
    (h : Links k C S T f g) (a : p ∈ S) (b : x ∈ T) :
    Nice k (((k : ℝ)+1)*C) f (p,x) := by
  induction k generalizing E with
  | zero =>
    have c : ContDiffOn ℝ 0 f (S ×ˢ T) := contDiffOn_zero.mpr fun y hy =>
      (h.continuous s t hy.1 hy.2).continuousWithinAt
    exact ⟨c.contDiffAt ((s.prod t).mem_nhds ⟨a,b⟩),
      by simpa [jnorm_zero] using (h.base a b).val⟩
  | succ k ih =>
    let F (y : G × Z) :=
      (g ((y.1,y.1),y.2)).comp (fst ℝ G Z) + (dx f y).comp (snd ℝ G Z)
    have d : ∀ᶠ y in 𝓝 (p,x), HasFDerivAt f (F y) y :=
      (eventually_mem_set.mpr ((s.prod t).mem_nhds ⟨a,b⟩)).mono
        fun _ h' => h.deriv s t h'.1 h'.2
    let L := ((fst ℝ G Z).prod (fst ℝ G Z)).prod (snd ℝ G Z)
    have j := Nice.pull L (fun y => by simp [L,Prod.norm_def]) (y := (p,x))
      (h.joint (by omega) a a b)

    have n : Nice k (C + ((k:ℝ)+1)*C) F (p,x) :=
      (j.pre (fst ℝ G Z) (fun y => norm_fst_le y)).plus
        ((ih (h.down t)).pre (snd ℝ G Z) (fun y => norm_snd_le y))
    have np := (h.base a b).val
    have cp := (norm_nonneg _).trans np
    refine ⟨?_,?_⟩
    · rw [Nat.cast_succ]
      exact contDiffAt_succ_iff_hasFDerivAt.mpr
        ⟨F, ⟨_,eventually_mem_set.mp d,fun _ h => h⟩,n.1⟩
    · rw [jnorm_succ',jnorm_congr (show fderiv ℝ f =ᶠ[_] F from d.mono fun _ e => e.fderiv),
        Nat.cast_succ, add_mul,one_mul,add_comm _ C]
      exact max_le (np.trans (le_add_of_nonneg_right (by positivity))) n.2

lemma dpar (s : IsOpen S) (t : IsOpen T)
    (h : Links k C S T f g) (a : p ∈ S) (b : x ∈ T) (hk : 1 ≤ k) :
    par f (p,x) = g ((p,p),x) := by
  cases k
  · omega
  have v := ((h.deriv s t a b).comp (f := fun y => (y,x)) p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p))).fderiv
  unfold par
  simp only [Function.comp_def] at v
  rw [v]
  ext
  simp

end Links

def Quality (k : ℕ) (A : ℝ) (S : Set G) (U : Set Z) (f : G × Z → E) :=
  ∀ p ∈ S, ∀ x ∈ U, Nice k A f (p,x)

lemma make_secant [CompleteSpace E] {S : Set G} {U : Set Z} {k A} {f : G × Z → E}
    (s : Convex ℝ S) (h : Quality (k+1) A S U f) :
    ∃ g, Quality k A (S ×ˢ S) U g ∧
      (∀ p ∈ S, ∀ x ∈ U, g ((p,p),x) = par f (p,x)) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ x ∈ U, f (p,x) - f (q,x) = g ((p,q),x) (p-q) := by
  let L :=
    (((fst ℝ G G).comp (fst ℝ _ Z)).prod (snd ℝ _ Z)).prod
      (((snd ℝ G G).comp (fst ℝ _ Z)).prod (snd ℝ _ Z))
  have line {p q x} (a : p ∈ S) (b : q ∈ S) (c : x ∈ U) :
      ∀ z ∈ segment ℝ (p,x) (q,x), Nice (k+1) A f z := by
    rintro _ ⟨r,t,hr,ht,e,rfl⟩
    exact h _ (s a b hr ht e) (r • x + t • x) (by rwa [← add_smul,e,one_smul])
  refine ⟨fun y => (chord f (L y)).comp (inl ℝ G Z),?_,?_,?_⟩
  · rintro ⟨p,q⟩ ⟨a,b⟩ x c
    have l := line a b c
    refine (Nice.pull L ?_ (f := chord f) (y := ((p,q),x)) ?_).pre _ (by simp)
    · rintro ⟨⟨_,_⟩,_⟩
      simp [L,Prod.norm_def]; rlinear
    · exact ⟨contDiffAt_chord (fun z hz => by simpa using (l z hz).1) (by simp),
        jnorm_chord_le (fun z hz => (l z hz).fd.1) fun z hz => (l z hz).fd.2⟩
  · intro p a x c
    change (chord f ((p,x),(p,x))).comp _ = _
    rw [chord_diag]
    exact ((h p a x c).diff.hasFDerivAt.comp (f := fun y => (y,x)) p
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p))).fderiv.symm
  · intro p a q b x c
    rw [← chord_apply_sub (fun z hz => (line a b c z hz).1.of_le (by simp))]
    rw [Prod.mk_sub_mk,sub_self]
    rfl

variable [ParaAPI] [FiniteDimensional ℝ E]
def across (e : 0 < ε) (P : ℝ) (D : Set Z) (f : G × Z → E) (x : G × Z) :=
  loom e P D (fun z => f (x.1,z)) x.2

def Margin (D U T : Set Z) :=
  ∀ x ∈ T, ∀ y ∈ D, |y 0 - x 0| < 0.5 → y ∈ U

variable [ParaPhysAPI] (e : 0 < ε)

lemma joint [FiniteDimensional ℝ G] (p₀ : 0 < P₀) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ≥ P₀, ∀ D U T, IsOpen T → Margin D U T →
      ∀ S, IsOpen S → Convex ℝ S → ∀ (f : G × Z → E) A, 0 ≤ A → Quality (k+8) A S U f →
        Quality k (C*A) S T (across e P D f) ∧
        (1 ≤ k → ∀ p ∈ S, ∀ x ∈ T,
          par (across e P D f) (p,x) = across e P D (par f) (p,x)) := by
  induction k using Nat.strong_induction_on generalizing G E with
  | h k ih =>
    obtain ⟨B,b,m⟩ := loom_nice (E := E) e p₀ k
    obtain ⟨B',b',m'⟩ := loom_nice (E := G →L[ℝ] E) e p₀ k
    choose J j v using fun hk : 0 < k =>
      ih (G := G × G) (E := G →L[ℝ] E) (k-1) (by omega)

    let C := max B (max B' (if h : 0 < k then J h else 0))
    have cp : 0 < C := b.trans_le (le_max_left ..)
    refine ⟨((k:ℝ) + 1)*C,by positivity,fun P p D U T t r S s c f A a h => ?_⟩
    obtain ⟨g,n,w,q⟩ := make_secant (k := k+7) c h
    have pp := p₀.trans_le p
    suffices l : Links k (C*A) S T (across e P D f) (across e P D g) by
      rw [mul_assoc]
      refine ⟨fun _ u _ y => l.result s t u y, fun hk z u x y => ?_⟩
      rw [l.dpar s t u y hk]
      exact loom_local e pp fun _ d ct => w z u _ (r _ y _ d ct)
    refine ⟨fun {z x} u y => ?_, fun u l y => ?_,fun hk u l y => ?_,
      fun {z z' x} u l y => ?_⟩
    · exact (m P p D (fun x => f (z,x)) x A a
        (fun _ d ct => ((h _ u _ (r _ y _ d ct)).slice).of_le (by omega))).mono
        (mul_le_mul_of_nonneg_right (le_max_left ..) a)
    · exact (m' P p D _ _ A a (fun _ d ct =>
        (n _ ⟨u,l⟩ _ (r _ y _ d ct)).slice)).mono
        (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) a)
    · exact ((v hk P p D U T t r _ (s.prod s) (c.prod c) g A a
        (by rwa [show k-1+8 = k+7 by omega])).1 _ ⟨u,l⟩ _ y).mono
        (mul_le_mul_of_nonneg_right (show J hk ≤ C by simp [C,hk]) a)
    · let L := ContinuousLinearMap.apply ℝ E (z-z')
      change _ = L (loom e P D (fun x => g ((z,z'),x)) x)
      unfold across
      rw [loom_map,← Pi.sub_apply,← map_sub]
      exact loom_local e pp fun _ d ct => q _ u _ l _ (r _ y _ d ct)

def candidate : Dresser where
  op ε P D := if h : 0 < ε then loom h P D else 0

omit [ParaPhysAPI] in
lemma op : (candidate.op ε P D : (Z → E) →ₗ[ℝ] _) = loom e P D := by simp [candidate,e]

omit [ParaPhysAPI] in
lemma stats (p : 0 < P) (h : Allowed ε D) (e : 0 < ε) : candidate.Stats ε P D E where
  eqOn f := by rw [op e]; exact fun _ hx => loom_here e p h f hx
  per f := by rw [op e]; exact loom_per e f
  localize m := by
    rw [op e]
    exact loom_local e p fun _ d ct => m _ d (ct.trans (by norm_num))
  echo he f x := by rw [op e]; exact loom_echo e p he f x
  map L f x := by rw [op e,op e]; exact loom_map e L.toContinuousLinearMap f x

lemma bd (p : 0 < P₀) (k : ℕ) (e : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ≥ P₀, ∀ D, ∀ (f : Z → E) (x : Z), ∀ A ≥ 0,
      (∀ y ∈ D, |y 0 - x 0| < 1 → Nice (k+8) A f y) →
      Nice k (C*A) (candidate.op ε P D f) x := by
  obtain ⟨C,c,h⟩ := loom_nice (E := E) e p k
  refine ⟨C,c,fun P u D f x A a n => ?_⟩
  rw [op e]
  exact h P u D f x A a fun _ d ct => (n _ d (ct.trans (by norm_num))).of_le (by omega)

lemma extraOK : candidate.ExtraOK where
  stats e p h _ := stats p (.inr h) e
  bd e p E _ _ _ k := by
    obtain ⟨C,c,h⟩ := bd (E := E) p k e
    exact ⟨C,c,fun P u D _ => h P u D⟩

lemma ok : candidate.OK where
  stats e p h _ := stats p (.inl h) e
  bd e p E _ _ _ k := by
    obtain ⟨C,c,h⟩ := bd (E := E) p k e
    exact ⟨C,c,fun P u D _ => h P u D⟩
  bd_param e p G _ _ _ E _ _ _ k := by
    obtain ⟨C,c,h⟩ := joint (E := E) (G := G) e p k
    refine ⟨C,c,fun P u D _ f v x A a n => ?_⟩
    obtain ⟨r,b,m⟩ := Metric.eventually_nhds_iff.mp n
    let U := {y ∈ D | |y 0 - x 0| < 1}
    let T := {y : Z | |y 0 - x 0| < 0.5}
    have t : IsOpen T := isOpen_lt ((continuous_apply _).sub continuous_const).abs continuous_const
    have l : Margin D U T :=
      fun y (i : |y 0 - x 0| < 0.5) _ d ct => ⟨d,by rlinear [i,ct]⟩
    obtain ⟨q,j⟩ := h P u D U T t l (Metric.ball v r) Metric.isOpen_ball (convex_ball ..)
      (Function.uncurry f) A a fun _ y _ z => m y _ z.1 z.2
    have n' := q v (Metric.mem_ball_self b) x (by norm_num [T])
    simp only [op e]
    exact ⟨n'.1,n'.2,fun hk => j hk v (Metric.mem_ball_self b) x (by norm_num [T])⟩

theorem stencilOuter_provider : StencilOuterAPI where
  dresserExtra_ok := Classical.epsilon_spec ⟨_,extraOK⟩

theorem moldStencil_provider : MoldStencilAPI where
  dresser_ok := Classical.epsilon_spec ⟨_,ok⟩
  exists_roomy_stencil := spatial
  closure_slice := cl_slice
  closure_replicate := cl_rep
  replicate_iff h t _ hx := ⟨(small_slice h t).center hx,(small_cl h t).center hx⟩
  past := past

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.Dress.stencilOuter_provider
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.Dress.moldStencil_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Dress
