module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Scene

/-!
# Corners and slopes of cap scores

Secant estimates give precise enough slopes of our wafer depth.
This both justifies a family of test vectors and checks the
criteria we need at corners.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open scoped KSolve

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom] [Request] [Design] [Forecast] [Block]

/-- A seat with both depths in range, allowing a little
extension of each, but short of the edge of Inlet. -/
structure Tight (p : Ground) (b : Brochure) (i : Seat) (v : K) (x u : K4) : Prop where
  grid : p.Grid i x u
  above : -0.001 ≤ p.d u
  in_slot : -0.001 ≤ p.D b i v x

variable {p : Ground} {b : Brochure} {i : Seat} {v : K} {x u y a : K4}

variable [Desk] [Calendar] [Observatory] {w : ℝ}

omit [Forecast] [Desk] [Calendar] in
theorem Here.level_lip (g : p.Here i x u) (k : p.park.Coastline)
    (hx : size (y-x) ≤ p.ε 613) :
    |p.level y - p.level x| ≤ p.M 602 * size (y-x) := by
  obtain ⟨_,f,s⟩ := g.move k hx
  rw [f.level_eq k, g.grid.level_eq k]
  exact BigZ.size_vector_le_iff.mp s 2

namespace Live
variable (h : p.Live b w) (g : p.Here i x u)
include h g

theorem D_lip (hx : size (y-x) ≤ p.ε 613) (v) :
    |p.D b i v y - p.D b i v x| ≤ p.M 613 * size (y-x) := by
  rw [Ground.D,Ground.D,sub_sub_sub_cancel_left,abs_sub_comm]
  exact h.m_lip g hx v

theorem transfer {b' w'} (h' : p.Live b' w') (hx : size (y-x) ≤ p.ε 613) (v v') :
    |p.D b' i v' y - p.D b i v x| ≤ p.M 613 * size (y-x) + p.ε 641 :=
  (abs_sub_le ..).trans (add_le_add (h'.D_lip g hx v') (h'.tie_D g.grid h v' v))

end Live

namespace Tight
variable (t : p.Tight b i v x u) (h : p.Live b w)
include t h

theorem inlet : p.Inlet b i v x u :=
  ⟨t.grid,le_trans (by norm_num) t.above,h.top (le_trans (by norm_num) t.in_slot)⟩

theorem here : p.Here i x u := (t.inlet h).here h

theorem move {b' w'} (h' : p.Live b' w') (hy : size (y-x) ≤ p.ε 614) (v') :
    ∃ a, p.Inlet b' i v' y a ∧ size (a-u) ≤ p.M 602 * size (y-x) := by
  have hs := hy.trans (show _ ≤ p.ε 613 by ks p.park [])
  obtain ⟨a,g,s⟩ := (t.here h).move h.coast hs
  exact ⟨_,⟨g,by ks p.park [p.d_lip a u,s,hy,t.above],
    h'.top (by ks p.park [t.in_slot,hy,h.transfer (t.here h) h' hs v v'])⟩,s⟩

end Tight

omit [Observatory] in
theorem Edge.tight (e : p.Edge b i v x u) (h : p.Live b w) : p.Tight b i v x u :=
  ⟨e.grid,
    le_trans (by norm_num) (e.grid.nonneg h.coast e.level),
    by ks p.park [e.at_slot]⟩

theorem Access.tight {k} (t : p.Access b i k v x) (h : p.Live b w) :
    ∃ u, p.Tight b i v x u :=
  let ⟨_,g⟩ := t.inlet h
  ⟨_,g.grid,
    le_trans (by norm_num) (g.grid.nonneg h.coast (t.positive h)),
    by ks p.park [t.D h]⟩

/-- Slope of the dose on a fixed spatial vector. -/
@[expose] def slope (p : Ground) (b : Brochure) (i : Seat) (v : K) :=
  difZ (p.D b i v)

namespace Live
variable (h : p.Live b w)
include h

theorem uniform_m (i) : UniformZ (1e17*fare w) (Function.uncurry (p.m b i)) :=
  (h.ready i).spool

theorem lift_D (i) : Lifts (Function.uncurry (p.D b i)) :=
  (LiftsOn.const _).sub (h.uniform_m i).lifts

theorem hol_D (i y) : HolAt (Function.uncurry (p.D b i)) y :=
  (HolAt.const _).sub ⟨_,(h.uniform_m i).hol y⟩

theorem hol_D_slice (i v y) : HolAt (p.D b i v) y :=
  (h.hol_D i (v,y)).comp ((HolAt.const v).pair .id)

theorem slope_eq (i v y τ) :
    difZ (Function.uncurry (p.D b i)) (v,y) (0,τ) = p.slope b i v y τ :=
  (((HasDifZ.const _).pair .id).comp (h.hol_D i _)).difZ.symm

variable (g : p.Here i x u)
include g

open ZoomCalc.Cart ZoomCalc.BigZ

theorem slope_size (v τ) :
    |p.slope b i v x τ| ≤ p.M 613 * size τ := by
  have t := (h.hol_D_slice i v x).hasDifZ τ
  rw [← size_k]
  apply Bounds.tangent_size t
  filter_upwards [Bounds.near_size (limZ_line x τ) (p.park.pos 613)] with s hs
  have k := h.D_lip g hs.le v
  rw [add_sub_cancel_left,size_smul] at k
  simpa only [size_k,mul_left_comm] using k

theorem slope_diff (v τ σ) :
    |p.slope b i v x τ - p.slope b i v x σ| ≤ p.M 613 * size (τ - σ) := by
  rw [slope,← (h.hol_D_slice ..).difZ_dir_sub]
  exact h.slope_size g _ _

end Live

/-- Projection of a vector, in units of the footprint. -/
@[expose] def lat (p : Ground) (n : K4) := n 3 / p.L

/-- Cartesian vector. -/
abbrev push (p : Ground) (i u) := difZ (p.J i) u

section
variable (p : Ground)

omit [Forecast] [Desk] [Calendar] [Observatory] in
theorem vec_step (i u t n) :
    p.d (u + t • n) - p.d u = t * p.d n ∧
    p.z i (u + t • n) - p.z i u = t * p.lat n := by
  simp only [d,Park.v,z,Park.z,lat,L,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> ring

end

namespace Live
variable (h : p.Live b w) (g : p.Here i x u)
include h g

/-- First we allow a percentage on the secant by using one
of the endpoints as an approximate midpoint. -/
private theorem sec_near (v) (ha : size (a-u) ≤ p.ε 612) :
    |p.D b i v (p.J i a) - p.D b i v x +
      ((p.d a - p.d u) + p.z i u * (p.z i a - p.z i u))| ≤
      (0.001*|p.d a - p.d u| + 0.01*|p.z i a - p.z i u|) + p.ε 641 * size (a-u) := by
  let c := p.park.bend i * (p.z i a + p.z i u)
  have z : |p.z i a - p.z i u| ≤ 0.001 := by ks p.park [ha,p.z_lip i a u]
  have t : |c - p.z i u| ≤ 0.009 := by unfold c; ksolve [h.bend i,z,g.grid.z]
  have s := h.secant (g.expand ha) g.grid v
  change |_ - (_ + c * _)| ≤ _ at s
  unfold Ground.D
  have k : p.ε 600 ≤ 0.001 := by ks p.park []
  ksolve [s,t,k]

/-- Slope on a vector through the chart, in terms of pocket
components. -/
theorem slope_vector (v n) :
    |p.slope b i v x (p.push i u n) +
      (p.d n + p.z i u * p.lat n)| ≤
      (0.001*|p.d n| + 0.01*|p.lat n|) + p.ε 641 * size n := by
  obtain rfl := g.pos
  have f := ((g.grid.coast h.coast).hol.hasDifZ n).comp (h.hol_D_slice i v _)
  rw [← sub_neg_eq_add, ← Cart.size_k]
  apply Bounds.tangent f
  filter_upwards [Bounds.near_size (limZ_line u n) (p.park.pos 612)] with t ht
  have k := h.sec_near g v ht.le
  rw [(p.vec_step i ..).1,(p.vec_step i ..).2,add_sub_cancel_left] at k
  rw [Cart.size_k,smul_eq_mul,mul_neg,sub_neg_eq_add,mul_add t,mul_left_comm t (p.z i u)]
  exact k.trans (by rw [Cart.size_smul,abs_mul,abs_mul]; exact le_of_eq (by ring))

private theorem high_slope {n τ} (hn : size n ≤ p.M 605)
    (close : size (p.push i u n - τ) ≤ p.ε 619)
    (aim : p.d n + p.z i u * p.lat n ≤
      -0.02*(|p.d n|+|p.lat n|)-2)
    (v) : 1 ≤ p.slope b i v x τ := by
  have d : |p.slope b i v x (p.push i u n) - p.slope b i v x τ| ≤ 0.5 :=
    (h.slope_diff g v _ _).trans (by kv p.park [close])
  have m : p.ε 641 * size n ≤ 0.5 := by ks p.park [hn]
  ksolve [aim,d,m,h.slope_vector g v n]

end Live

omit [Forecast] [Desk] [Calendar] in
theorem Grid.push_matrix (g : p.Grid i x u) (k : p.park.Coastline) (n) :
    p.push i u n = T.Glide.jac (p.J i) u *ᵥ n :=
  (T.Glide.jac_mulVec (g.coast k).hol _).symm

omit [Forecast] [Desk] [Calendar] in
theorem Grid.push_small (g : p.Grid i x u) (k : p.park.Coastline) (n) :
    size (p.push i u n) ≤ p.M 603 * size n := by
  rw [g.push_matrix k]
  have m : size (T.Glide.jac (p.J i) u) ≤ p.M 602 := (g.coast k).J
  kv p.park [m]

omit [Forecast] [Desk] [Calendar] in
theorem Grid.push_close (g : p.Grid i x u) (k : p.park.Coastline)
    (f : p.Grid i y a) (s : size (a-u) ≤ p.ε 621)
    {n τ} (hn : size n ≤ p.M 605)
    (close : size (p.push i u n - τ) ≤ p.ε 620) :
    size (p.push i a n - τ) ≤ p.ε 619 := by
  have m : size (T.Glide.jac (p.J i) a - T.Glide.jac (p.J i) u) ≤ p.M 602 * size (a-u) :=
    k.d_lip i.south f.sea g.sea
  have e : size (p.push i a n - p.push i u n) ≤ p.ε 620 := by
    rw [g.push_matrix k,f.push_matrix k,← Matrix.sub_mulVec]
    kv p.park [m,s,hn]
  exact (BigZ.size_sub_le_size_sub_add_size_sub _ (p.push i u n) _).trans
    ((add_le_add e close).trans (by ks p.park []))

/-- Strongly inward. -/
@[expose] def Deep (p : Ground) (z : K) (n : K4) :=
  n 2 / p.L + z * n 3 ≤
    -0.03*(|n 2 / p.L| + |n 3|) - 2*p.L

omit [Forecast] [Desk] [Calendar] [Observatory] in
theorem Deep.opening {n z z'} (hn : p.Deep z n) (e : |z'-z| ≤ 0.01) :
    p.d n + z'*p.lat n ≤ -0.02*(|p.d n|+|p.lat n|)-2 := by
  have d : p.d n * p.L = n 2 / p.L := by
    change _ / p.L^2 * _ = _
    field_simp [p.L_pos.ne']
  have f : p.lat n * p.L = n 3 := div_mul_cancel₀ _ p.L_pos.ne'
  apply le_of_mul_le_mul_right _ p.L_pos
  rw [add_mul,d,mul_assoc,f,sub_mul,mul_assoc,add_mul]
  have eabs (x : K) : |x| * p.L = |x*p.L| := by rw [abs_mul,abs_of_pos p.L_pos]
  rw [eabs,eabs,d,f]
  unfold Deep at hn
  ksolve [hn,e]

/-- A test classification at this scene point. -/
def Clean (p : Ground) (i : Seat) (u τ : K4) :=
  ∃ n, size (p.push i u n - τ) ≤ p.ε 620 ∧ size n ≤ p.M 605 ∧ p.Deep (p.z i u) n

theorem Tight.attack (t : p.Tight b i v x u) (h : p.Live b w)
    {τ} (c : p.Clean i u τ)
    (hy : size (y-x) ≤ p.ε 622)
    {b' w'} (h' : p.Live b' w') (v') :
    1 ≤ p.slope b' i v' y τ := by
  obtain ⟨n,m,r,k⟩ := c
  obtain ⟨a,f,s⟩ := t.move h h' (hy.trans (by ks p.park [])) v'
  have e : size (a-u) ≤ p.ε 621 := by ks p.park [s,hy]
  exact h'.high_slope (f.here h') r (t.grid.push_close h.coast f.grid e r m)
    (k.opening (by ks p.park [p.z_lip i a u,e])) v'

/-! ## Using the test family -/

end

open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom] [Request] [Design] [Block]

variable {p : Ground} {i : Seat} {x u τ : K4}

/-- Our criteria on an outgoing vector. -/
@[expose] def Goes (p : Ground) := Going p.hall

namespace Goes
variable {z : K} {n : K4} (g : p.Goes z n)
include g

theorem min : p.ε 605 ≤ |n 3| := g.rate.1

theorem positive : 0 < |n 3| := (p.park.pos _).trans_le g.min

theorem small : Cart.size n ≤ 6 := by ksolve [g.size,g.rate.2]

theorem slope' : |n 2 / p.L| ≤ 2 * |n 3| := by
  rw [abs_div,abs_of_pos p.L_pos,div_le_iff₀ p.L_pos,mul_right_comm]
  exact g.slope

theorem heading' : n 2 / p.L + z * n 3 ≤ 0.02 * |n 3| := g.heading

theorem forward (h : 0.2 ≤ |z|) : z * n 3 = |z| * |n 3| := by
  ksolve [g.outer,h]

theorem falls (h : 1.3 ≤ |z|) : n 2 ≤ -p.ε 612 := by
  have t := g.heading'
  rw [g.forward (by ksolve [h])] at t
  ks p.park [t,h,g.min]

/-- Crosses into the other footprint. -/
theorem enters {z'} (h : 0.2 ≤ |z|) (s : |z+z'| ≤ 0.05) :
    p.Deep z' n := by
  unfold Deep
  have d : z' * n 3 ≤ -0.15 * |n 3| := by ksolve [s,h,g.forward h]
  ks p.park [g.slope',g.outer,g.heading',d,g.min]

theorem turns {z'} (h : 0.2 ≤ |z|) (s : z*z' < 0) : z' * n 3 < 0 := by
  ksolve [g.forward h,s,h,g.positive]

end Goes

variable [Observatory]

theorem Grid.push_same (g : p.Grid i x u) (k : p.park.Coastline)
    {a} (f : p.Grid i x a) :
    p.z i a = p.z i u ∧ p.push i a = p.push i u := by
  obtain ⟨z,hz,rfl⟩ := (f.both k g).2
  refine ⟨by simp [Ground.z,Park.z], ?_⟩
  funext n
  apply difZ_congr_line
  have t : |u 2| < p.ε 603 := g.low.trans_lt (by ks p.park [])
  filter_upwards [near_abs ((limZ_line u n).apply 2) t] with s h
  rw [add_right_comm]
  exact k.shift _ h.le hz

/-- Outbound vectors on a footprint. -/
theorem Here.out (g : p.Here i x u) (k : p.park.Coastline) :
    Outbound p.hall i x τ ↔ ∃ n, p.push i u n = τ ∧ p.Goes (p.z i u) n := by
  rw [z_eq]
  refine ⟨fun h => @h (i.site u) g.patch,?_⟩
  rintro ⟨n,rfl,v⟩ a f
  obtain ⟨e,s⟩ := g.grid.through k f
  rw [e]
  obtain ⟨t,m⟩ := g.grid.push_same k s
  rw [z_eq,z_eq] at t
  refine ⟨n, congrFun m n, ?_⟩
  exact show p.Goes (p.Z i a.u - i.c) n from t.symm ▸ v

private theorem sample (p : Ground) {z : K} (hz : |z| ≤ 1.44) :
    ∃ n, p.Goes z n ∧ size n ≤ p.ε 605 ∧ p.Deep z n := by
  obtain ⟨r,e,f⟩ : ∃ r, |r| = p.ε 605 ∧ 0 ≤ z*r := by
    rcases le_total 0 z with h|h
    · exact ⟨p.ε 605,by ks p.park [],by ks p.park [h]⟩
    · exact ⟨-(p.ε 605),by ks p.park [],by ks p.park [h]⟩
  let n : K4 := ![0,0,-(2*p.L*p.ε 605),r]
  have v : size n ≤ p.ε 605 := by
    apply BigZ.size_vector_le_iff.mpr
    intro j; fin_cases j
    · change |(0:K)| ≤ _; ks p.park []
    · change |(0:K)| ≤ _; ks p.park []
    · change |-(2*p.L*p.ε 605)| ≤ _; ks p.park []
    · exact e.le
  have d : n 2 / p.L = -(2*p.ε 605) := by
    change -(_ * _ * _) / _ = _
    field_simp [p.L_pos.ne']
  have t : z*n 3 ≤ 1.44*p.ε 605 := by change z*r ≤ _; ksolve [hz,e]
  have e : |n 3| = p.ε 605 := e
  refine ⟨n,⟨⟨le_of_eq e.symm,by ks p.park [e]⟩,by ksolve [v,e],?_,?_,?_⟩,v,?_⟩
  · rw [e]
    exact le_of_eq (show |-(2*p.L*p.ε 605)| = 2*p.L*p.ε 605 by ks p.park [])
  · exact le_trans (by ksolve []) f
  · change _ / p.L + _ ≤ _
    ks p.park [t,d]
  · unfold Deep
    ks p.park [e,t,d]

private theorem clean (n) (r : size n ≤ p.M 605) (m : p.Deep (p.z i u) n) :
    p.Clean i u (p.push i u n) :=
  ⟨n,by rw [sub_self,Cart.size_zero]; exact (p.park.pos _).le,r,m⟩

/-! ## Edge tests -/

variable [Forecast] [Desk] [Calendar]

namespace Edge
variable {b v w} (e : p.Edge b i v x u) (h : p.Live b w)
include e h

theorem test :
    ∃ τ, Outbound p.hall i x τ ∧ size τ ≤ 1 ∧ p.Clean i u τ := by
  obtain ⟨n,g,r,m⟩ := sample p (e.z h)
  exact ⟨_,((e.here h).out h.coast).mpr ⟨_,rfl,g⟩,
    (e.grid.push_small h.coast n).trans (by kv p.park [r]),
    clean n (r.trans (by ks p.park [])) m⟩

theorem crossing {j} (f : p.Edge b j v x u) (s : i.Same j) (sep : i ≠ j)
    (t : Outbound p.hall i x τ) : p.Clean j u τ := by
  obtain ⟨n,rfl,g⟩ := ((e.here h).out h.coast).mp t
  obtain ⟨l,m⟩ := e.cross h f s sep
  unfold push
  rw [← p.same_J s]
  exact clean n (g.small.trans (by ks p.park [])) (g.enters l m)

theorem falling (d : p.d u ≤ 0.1) (t : Outbound p.hall i x τ) :
    difZ p.level x τ ≤ -p.ε 612 ∧ size τ ≤ p.M 605 := by
  obtain ⟨n,rfl,g⟩ := ((e.here h).out h.coast).mp t
  obtain rfl := e.grid.pos
  exact ⟨((e.grid.coast h.coast).level_rate n).le.trans (g.falls (e.shallow h d).1),
    (e.grid.push_small h.coast n).trans (by kv p.park [g.small])⟩

theorem inbound (t : Inbound p.hall (i.site u) τ) : p.Clean i u τ := by
  obtain ⟨n,c,m,r⟩ := t
  change size n ≤ p.M 605 at m
  refine ⟨n,c,m,?_⟩
  unfold Deep
  rcases r with r | ⟨d,f,s,k⟩
  · change n 2 ≤ -p.ε 609 at r
    have b : |n 3| ≤ p.M 605 := BigZ.size_vector_le_iff.mp m 3
    have a : p.z i u * n 3 ≤ 1.44*p.M 605 := by ksolve [b,e.z h]
    ks p.park [r,a,b]
  · change |n 2| ≤ p.ε 620 at f
    change p.ε 605 ≤ _ at s
    change p.Z i u * _ < _ at k
    have z := e.shallow h d
    have a : p.z i u * n 3 ≤ -1.3*|n 3| := by ksolve [z,k,i.bound,p.Z_eq i u]
    ks p.park [a,s,f]

end Edge

namespace Live
variable {b w} (h : p.Live b w)
include h

open DSL

omit [Forecast] [Desk] [Calendar] h in
private theorem heading_aux {c : Coord K} {r : Ride p.park i}
    (s : r.Sails) (g : p.park.Box c) (t : |p.park.σ c| ≤ 1.6) :
    |r.f.vel c 2 / p.L + p.z i (r.f.pos c) * r.f.vel c 3| ≤ 0.01 := by
  let v := p.park.vy i
  have hv : |v-1| ≤ 0.01 := s.pilot.vy i
  have hx : |r.f.vel c 2 / p.L + p.park.accel i * p.park.σ c| ≤ 0.001 := by
    rw [Park.σ,← mul_div_assoc,← add_div,abs_div,abs_of_pos p.L_pos,div_le_iff₀ p.L_pos]
    exact (s.vx g.label g.time).trans (by ks p.park [])
  have hz : |p.z i (r.f.pos c) - v*p.park.σ c| ≤ 0.001 :=
    (s.lat g).trans (by ks p.park [])
  have hy : |r.f.vel c 3 - v| ≤ 0.001 := (s.vy g.label g.time).trans (by ks p.park [])
  have ha : |p.park.accel i - v*v| ≤ 0.003 := by
    rw [s.pilot.accel_eq]
    change |_ * (2*v^2)-v*v| ≤ _
    rw [show p.park.bend i * _ - _ = 2*(p.park.bend i-0.5)*v^2 by ring]
    ksolve [s.pilot.bend i,hv]
  have hm : |p.z i (r.f.pos c) * r.f.vel c 3 - (v*p.park.σ c)*v| ≤ 0.003 := by
    ksolve [hz,hy,hv,t]
  ksolve [hx,ha,hm,t]

omit [Forecast] [Desk] [Calendar] h in
private theorem departing {c : Coord K} {r : Ride p.park i}
    (s : r.Sails) (g : p.park.Box c)
    (hz : |p.z i (r.f.pos c)| ≤ 1.44)
    {d} (hd : |d| = 1) (low : -0.001 ≤ d*p.park.σ c) :
    p.Goes (p.z i (r.f.pos c)) (d • r.f.vel c) := by
  let z := p.z i (r.f.pos c)
  let n := d • r.f.vel c
  have ht : |p.park.σ c| ≤ 1.6 := by ks p.park [s.lat g,hz,s.pilot.vy i]
  have hv : |r.f.vel c 3 - 1| ≤ 0.02 := by
    have a : |r.f.vel c 3 - p.park.vy i| ≤ _ := s.vy g.label g.time
    ks p.park [a,s.pilot.vy i]
  have m : |n 2 / p.L + z*n 3| ≤ 0.01 := by
    change |d * _ / _ + z*(d * _)| ≤ _
    rw [mul_div_assoc, mul_left_comm z d, ← mul_add, abs_mul, hd, one_mul]
    exact heading_aux s g ht
  have y : 0.98 ≤ |n 3| ∧ |n 3| ≤ 1.02 := by
    change _ ≤ |d*_| ∧ |d*_| ≤ _
    ksolve [hd,hv]
  have q : Cart.size n ≤ 1.02 := by
    rw [show n = d • r.f.vel c from rfl, Cart.size_smul,hd,one_mul]
    exact s.vel_bound g.label g.time

  change p.Goes z n
  refine ⟨⟨le_trans (show p.ε 605 ≤ _ by ks p.park []) y.1,y.2.trans (by norm_num)⟩,
    by ksolve [y,q], ?_, ?_, ?_⟩
  · have k : |n 2 / p.L| ≤ 2*|n 3| := by ksolve [m,y,show |z| ≤ _ from hz]
    rw [abs_div,abs_of_pos p.L_pos,div_le_iff₀ p.L_pos,mul_right_comm] at k
    exact k
  · have k : -0.01 ≤ p.z i (r.f.pos c) * d := by
      ks p.park [s.lat g,hd,low,s.pilot.vy i]
    have l : z * n 3 = p.z i (r.f.pos c) * d * r.f.vel c 3 := (mul_assoc ..).symm
    ksolve [k,y,l,hv]
  · change n 2 / p.L + _ ≤ _
    ksolve [m,y]

/-- The actual departure vector on a ruling meets our test
requirements. -/
theorem ruling {c v} (g : p.park.Strip 40 4 c) (top : p.park.M₀ c ≤ 1.02)
    (level : 0 ≤ p.level (p.pos b i v c))
    {d} (hd : |d| = 1) (low : -0.001 ≤ d*p.park.σ c) :
    Outbound p.hall i (p.pos b i v c) (difZ (p.pos b i v) c (0,d)) := by
  have t := h.launch i v g top level
  have box := (show p.park.Pad c from g.mono (by norm_num) (by norm_num)).box
  have s := (h.safe i v).toSails
  refine ((t.here h).out h.coast).mpr
    ⟨_, ?_, departing s box (t.z h) hd low⟩
  have l := s.at_box box
  have f := (l.hol_pos.hasDifZ (0,d)).comp (t.grid.coast h.coast).hol
  have k := f.congr (g.near.mono fun _ a => h.x_pos i v a)
  rw [k.difZ, show (0,d) = d • ((0,1) : Coord K) by simp,
    l.hol_pos.difZ_dir_smul,l.speed]

end Live

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ground
