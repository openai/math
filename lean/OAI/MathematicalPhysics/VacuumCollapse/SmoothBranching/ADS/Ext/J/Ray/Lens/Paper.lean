module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens.Old
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Mixed

/-!
# Shell identity

* Stops: Old spatial variables
* Ticket: Ticket relation between old and new
* Paper: Polar generating function
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
# Stops: Old spatial variables

We identify the old axial centers in terms of the pilot graph and
heading. We get a characterization of the old tiles in terms of
position, direction and energy criteria, and record optics and the
factor for comparing the energy discrepancy with the quadratic
Hamiltonian.
-/

section

open ZoomCalc

open T.Glide Rotor
open scoped Matrix

variable [Zoom]

def view (x : Orbit) : Point := (x.1,ksp x.2)
def board (z : Point) (E : K) : Orbit := (z.1,ktx E z.2)

theorem view_board (z E) : view (board z E) = z :=
  Prod.ext rfl (ksp_ktx E z.2)

theorem disc_view {x y q} :
    x ∈ disc q y ↔ view x ∈ disc q (view y) ∧ High q (x.2 0 - y.2 0) := by
  rw [mem_disc, mem_disc]
  refine ⟨fun h => ⟨h.fst.pair h.snd.ksp,h.snd.apply 0⟩,fun ⟨k,e⟩ => k.fst.pair ?_⟩
  rw [← ktx_ksp (x.2 - y.2)]
  exact e.ktx k.snd

namespace Good
variable {I X R S : Type} [Reps I R] [Reps X S] [Arcs X] {α : I → Type} {U : Tiles α X}
variable {n : ℕ}

theorem tail {f : I → X → KV (n+1)} (h : Good U f) :
    Good U (fun i x => ksp (f i x)) :=
  .pi (fun _ => h.apply _)

theorem put {f : I → X → K} {g : I → X → KV n} (h : Good U f) (k : Good U g) :
    Good U (fun i x => ktx (f i x) (g i x)) := by
  apply Good.pi
  intro j
  cases j using Fin.cases with
  | zero => exact h
  | succ j => simp only [ktx_succ]; exact k.apply j

theorem project {f : I → X → Orbit} (h : Good U f) :
    Good U (fun i x => view (f i x)) :=
  h.fst.pair h.snd.tail

theorem embark {f : I → X → Point} {g : I → X → K} (h : Good U f) (k : Good U g) :
    Good U (fun i x => board (f i x) (g i x)) :=
  h.fst.pair (k.put h.snd)

end Good

variable [Request] [Design] [Forecast] (s : Tour)

def stop (i) (n) := view (root s i n)
abbrev stops := cover (stop s)

def dir (z : Point) := (z.2 0)⁻¹ • z.2 - gl s.b z.1
def owe (x : Orbit) := x.2 0 + pil s.b (view x)
def inverse (y) := (s.b.g y)⁻¹
def current (x : Orbit) := wind s.b (view x) 0 + inverse s x.1 0 0 * owe s x / 2

variable {s} {i : s.index} {n : Stem} {z : Point} {y : X4} {x : Orbit} {q : ℝ}

theorem roots_stop (hx : x ∈ roots s q i n) :
    view x ∈ stops s q i n :=
  (disc_view.mp hx).1

theorem stops_street (hz : z ∈ stops s q i n) :
    z.1 ∈ streets s q i n :=
  mem_disc.mpr (mem_disc.mp hz).fst

namespace Sound

variable {c : Chord s} (h : Sound s c)
include h

theorem street_near (le : s.cost1 ≤ q) (hy : y ∈ streets s q i n) : s.Near y :=
  ⟨i,(h.street_high hy).mono le⟩

variable [ArcTheory]

theorem stop_ax (i n) : (stop s i n).2 0 = n.N := h.root_ax i n

theorem stops_rich (le : 0 ≤ q) (hz : z ∈ stops s q i n) : Rich (z.2 0) := by
  apply n.rich.more
  rw [← h.stop_ax i n]
  exact ((mem_disc.mp hz).snd.apply 0).mono le

theorem stops_low (le : 0 ≤ q) (hz : z ∈ stops s q i n) : Low 0 z.2 :=
  fun k => (h.stops_rich le hz).exact.low (k.apply 0)

theorem stops_price (le : 0 ≤ q) (hz : z ∈ stops s q i n) : Price (-s.cost1) z.2 :=
  disc_price (h.old_price le_rfl mem_disc_self).ksp
    (mem_disc.mpr (mem_disc.mp hz).snd) (by zprice [le,h.geo_pos])

theorem stops_domain (le : s.cost1 ≤ q) (hz : z ∈ stops s q i n) :
    s.Near z.1 ∧ z.2 ≠ 0 :=
  ⟨h.street_near le (stops_street hz),
    (h.stops_low (by zprice [le,h.geo_pos]) hz).ne_zero⟩

variable [GeometryTheory]

omit [ArcTheory] in
theorem street_heading (le : s.cost1 ≤ q) (hy : y ∈ streets s q i n) :
    s.Heading y :=
  h.geometry.heading (h.street_near le hy)

theorem stops_optical (le : s.cost1 ≤ q) (hz : z ∈ stops s q i n) : s.Optical z :=
  let k := h.stops_domain le hz
  h.geometry.optical k.1 k.2

theorem pilot_price (le : s.cost1 ≤ q) (hz : z ∈ stops s q i n) :
    Price (-s.cost2) (pil s.b z) :=
  ((h.stops_optical le hz).price (h.stops_price (by zprice [le,h.geo_pos]) hz)).mono
    (by zprice [h.geo_pos])

/-! ### Axial centers -/

omit [ArcTheory] in
theorem foot_heading (i n) : s.Heading (foot s i n) :=
  h.street_heading le_rfl mem_disc_self

omit [ArcTheory] in
theorem base_optical (i n) : s.Optical (foot s i n, gl s.b (foot s i n)) := by
  apply h.geometry.optical (h.street_near le_rfl mem_disc_self)
  exact fun e => one_ne_zero ((h.foot_heading i n).axial.symm.trans (congrFun e 0))

omit [GeometryTheory] in
theorem walk_axis_vel (i n) :
    jacWalk s i n.y *ᵥ Pi.single 3 1 = s.b.vel (foot s i n) := by
  have v := (h.scene.flown.along (h.quiet i) n.axis).vel
  change (jacWalk s i n.y)⁻¹ *ᵥ s.b.vel (foot s i n) = _ at v
  rw [← v,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (h.nonsing i n.sleeve),
    Matrix.one_mulVec]

omit [GeometryTheory] [ArcTheory] in
theorem axis_column (i) (n : Stem) :
    s.b.gMoving (s.p i) n.y *ᵥ Pi.single 3 1 = ![0,1,0,0] := by
  have k := h.scene.flown.axis (h.p_near i) n.axis
  have r := h.scene.flown.row (h.gdom i n.sleeve)
  apply funext
  apply Plane.byFour <;> simp [Matrix.mulVec,k.ys,k.us,k.ss,r]

theorem root_mom (i n) :
    (root s i n).2 = n.N • down s.b (foot s i n,gl s.b (foot s i n)) := by
  change ((jacWalk s i n.y)⁻¹)ᵀ *ᵥ ((cu s i * n.N) • ![0,1,0,0]) = _
  have m : s.b.gMoving (s.p i) n.y = (jacWalk s i n.y)ᵀ * s.b.g (foot s i n) * jacWalk s i n.y :=
    (h.way i).metric n.sleeve
  rw [Matrix.mulVec_smul,← h.axis_column i n,m,← Matrix.mulVec_mulVec,h.walk_axis_vel,
    ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (h.nonsing i n.sleeve),Matrix.transpose_one,Matrix.one_mulVec]
  rw [← (h.base_optical i n).mul,(h.foot_heading i n).wind_eq,h.foot_two,Matrix.mulVec_smul,
    smul_smul,mul_comm (cu s i)]
  rfl

theorem stop_dir (i n) : (stop s i n).2 = n.N • gl s.b (foot s i n) := by
  change ksp (root s i n).2 = _
  rw [h.root_mom,ksp_smul,down,ksp_ktx]

theorem dir_stop (i n) : dir s (stop s i n) = 0 := by
  rw [dir,h.stop_ax,h.stop_dir,inv_smul_smul₀ n.exact.ne_zero]
  exact sub_self _

theorem root_owe (i n) : owe s (root s i n) = 0 := by
  change (root s i n).2 0 + pil s.b (foot s i n,(stop s i n).2) = 0
  rw [h.root_mom,h.stop_dir,(h.base_optical i n).conic n.N n.pos]
  simp [down]

/-! ### Regularity -/

omit [ArcTheory] in
theorem good_gl (le : s.cost1 ≤ q) : Good (streets s q) (fun _ => gl s.b) where
  hol i n := (h.foot_heading i n).hol.mono (disc_anti le)
  lifts := h.geometry.lifts_gl.comp (f := Prod.snd) LiftsOn.id.snd
    (fun _ ⟨_,hy⟩ => h.street_near le hy)

omit [ArcTheory] in
theorem good_inv (le : s.cost1 ≤ q) : Good (streets s q) (fun _ => inverse s) where
  hol i n := (h.scene.regular.g_inv_reg.hol _ (h.foot_heading i n).band).mono
    (disc_anti (by zprice [le,h.geo_pos]))
  lifts := h.scene.regular.g_inv_reg.lifts.comp (f := Prod.snd) LiftsOn.id.snd
    (fun _ ⟨_,hy⟩ => (h.street_heading le hy).band)

theorem good_dir (le : s.cost1 ≤ q) : Good (stops s q) (fun _ => dir s) :=
  (((Good.id.snd.apply 0).inv (fun _ _ => ⟨0,fun _ hz =>
    (h.stops_rich (by zprice [le,h.geo_pos]) hz).exact⟩)).smul Good.id.snd).sub
      ((h.good_gl le).bind Good.id.fst (fun _ _ _ => stops_street))

theorem good_pil (le : s.cost3 ≤ q) : Good (stops s q) (fun _ => pil s.b) := by
  have base : s.cost1 ≤ q := by zprice [le,h.geo_pos]
  constructor
  · exact h.geometry.lifts_pil.comp (f := Prod.snd) LiftsOn.id.snd
      (fun _ ⟨_,hz⟩ => h.stops_domain base hz)
  · intro i n
    have hz : stop s i n ∈ stops s q i n := mem_disc_self
    exact ((h.stops_optical base hz).hol
      ((h.stops_low (by zprice [base,h.geo_pos]) hz).mono (by zprice [h.geo_pos]))).mono (disc_anti le)

theorem good_wind (le : s.cost3 ≤ q) : Good (stops s q) (fun _ => wind s.b) := by
  have base : s.cost1 ≤ q := by zprice [le,h.geo_pos]
  constructor
  · exact h.geometry.lifts_wind.comp (f := Prod.snd) LiftsOn.id.snd
      (fun _ ⟨_,hz⟩ => h.stops_domain base hz)
  · intro i n
    have hz : stop s i n ∈ stops s q i n := mem_disc_self
    exact ((h.stops_optical base hz).wind_hol
      ((h.stops_low (by zprice [base,h.geo_pos]) hz).mono (by zprice [h.geo_pos]))).mono (disc_anti le)

theorem good_owe (le : s.cost3 ≤ q) : Good (roots s q) (fun _ => owe s) :=
  (Good.id.snd.apply 0).add ((h.good_pil le).bind Good.id.project (fun _ _ _ => roots_stop))

theorem good_current (le : s.cost3 ≤ q) : Good (roots s q) (fun _ => current s) :=
  let a := ((h.good_inv (by zprice [le,h.geo_pos])).bind
    (Good.id (U := roots s q)).fst (fun _ _ _ => roots_street)).entry 0 0
  let b := ((h.good_wind le).bind Good.id.project (fun _ _ _ => roots_stop)).apply 0
  b.add ((a.mul (h.good_owe le)).div_const 2)

/-! ### Tile characterization -/

theorem dir_price (le : s.cost1 ≤ q) (hz : z ∈ stops s q i n) :
    Price (-s.cost1) (dir s z) := by
  have nn : 0 ≤ q := by zprice [le,h.geo_pos]
  apply Price.sub _ (h.street_heading le (stops_street hz)).price
  zprice [(h.stops_rich nn hz).exact,h.stops_price nn hz]

theorem stops_dir (le : s.cost1 ≤ q) (hz : z ∈ stops s q i n) :
    High (q-s.cost2) (dir s z) := by
  have e := ((h.good_dir le_rfl).hol i n).high_sub_disc (fun _ => h.dir_price le_rfl)
    (disc_anti le hz) mem_disc_self (mem_disc.mp hz)
  rw [h.dir_stop,sub_zero] at e
  exact e.mono (by zprice [h.geo_pos])

theorem street_gl (le : s.cost1 ≤ q) (hy : y ∈ streets s q i n) :
    High (q-s.cost2) (gl s.b y - gl s.b (foot s i n)) :=
  (((h.good_gl le_rfl).hol i n).high_sub_disc
    (fun _ hy => (h.street_heading le_rfl hy).price)
    (disc_anti le hy) mem_disc_self (mem_disc.mp hy)).mono (by zprice [h.geo_pos])

omit [ArcTheory] [GeometryTheory] in
theorem find_foot (hy : High q (y 2 - s.p i)) {N} (hN : Rich N) :
    ∃ n, y ∈ streets s q i n ∧ n.N = N := by
  let z : X4 := ![y 0,y 1,s.p i,y 3]
  have hz : z ∈ Spine.strip (s.p i) s.geo := by
    change High _ (s.p i - s.p i)
    simp
  have e : retrace s i z 2 = 0 := by
    have a := h.scene.regular.ungauss_n ((h.way i).in_udom hz)
    simpa [z] using! a
  refine ⟨⟨retrace s i z,N,e,hN.pos,hN.exact⟩,?_,rfl⟩
  change y ∈ disc q (walk s i (retrace s i z))
  rw [walk,retrace,(h.way i).into_back hz]
  simpa [disc_four,z] using hy

theorem find_stop (le : s.cost1 ≤ q) (axial : Rich (z.2 0))
    (hy : High q (z.1 2 - s.p i)) (hd : High q (dir s z)) :
    ∃ n, z ∈ stops s (q-s.cost2) i n := by
  obtain ⟨n,k,en⟩ := h.find_foot hy axial
  refine ⟨n,mem_disc.mpr (((mem_disc.mp k).mono (by zprice [h.geo_pos])).pair ?_)⟩
  rw [h.stop_dir,en]
  have u := (hd.mono (by zprice [h.geo_pos])).sub_trans (h.street_gl le k)
  have v := axial.exact.price.smul_high u
  simpa [smul_sub,smul_inv_smul₀ axial.exact.ne_zero] using v

theorem stops_pil (le : s.cost3 ≤ q) (hz : z ∈ stops s q i n) :
    High (q - 2*s.cost3) (pil s.b z - pil s.b (stop s i n)) :=
  (((h.good_pil le_rfl).hol i n).high_sub_disc
    (fun _ => h.pilot_price (by zprice [h.geo_pos]))
    (disc_anti le hz) mem_disc_self (mem_disc.mp hz)).mono (by zprice [h.geo_pos])

theorem roots_owe (le : s.cost3 ≤ q) (hx : x ∈ roots s q i n) :
    High (q - 2*s.cost3) (owe s x) := by
  rw [← sub_zero (owe s x), ← h.root_owe i n, owe, owe, add_sub_add_comm]
  exact (((mem_disc.mp hx).snd.apply 0).mono (by zprice [h.geo_pos])).add
    (h.stops_pil le (roots_stop hx))

theorem roots_of_stop (le : s.cost3 ≤ q) (hz : view x ∈ stops s q i n)
    (ho : High q (owe s x)) : x ∈ roots s (q - 2*s.cost3) i n := by
  refine disc_view.mpr ⟨disc_anti (by zprice [h.geo_pos]) hz,?_⟩
  have k := ho.mono (show q - 2*s.cost3 ≤ q by zprice [h.geo_pos])
  rw [← sub_zero (owe s x), ← h.root_owe i n, owe, owe, add_sub_add_comm] at k
  simpa [stop] using k.sub (h.stops_pil le hz)

/-! ### Factorization -/

omit h [GeometryTheory] [ArcTheory] in
theorem owe_split (x : Orbit) :
    x.2 = down s.b (view x) + Pi.single 0 (owe s x) := by
  apply funext
  intro j
  cases j using Fin.cases <;> simp [down,owe,view,ksp_apply]

theorem current_factor (le : s.cost1 ≤ q) (hx : x ∈ roots s q i n) :
    (x.2 ⬝ᵥ (inverse s x.1 *ᵥ x.2)) / 2 = current s x * owe s x := by
  have k := h.stops_optical le (roots_stop hx)
  have g : (inverse s x.1).IsSymm := (h.street_heading le (roots_street hx)).symm.inv
  have v : inverse s x.1 *ᵥ down s.b (view x) = wind s.b (view x) := rfl
  rw [owe_split (s:=s) x,Matrix.mulVec_add,v,add_dotProduct,
    dotProduct_add,k.null,Matrix.dotProduct_mulVec,dotProduct_single,← Matrix.mulVec_transpose,
    g.eq,v,single_dotProduct,Pi.add_apply]
  simp only [current,Matrix.mulVec,dotProduct_single]
  ring

omit [ArcTheory] in
theorem inverse_price (le : s.cost1 ≤ q) (hy : y ∈ streets s q i n) :
    Price (-s.geo) (inverse s y) :=
  h.scene.regular.g_inv_reg.val _ (h.street_heading le hy).band _ mem_disc_self

theorem current_cost (le : loss s ≤ q) (hx : x ∈ roots s q i n) :
    Price (-s.cost2) (current s x) ∧ Low s.cost2 (current s x) := by
  have lo : s.cost1 ≤ q := by zprice [le,h.geo_pos]
  have nn : 0 ≤ q := by zprice [lo,h.geo_pos]
  have z := roots_stop hx
  have k := h.stops_optical lo z
  have p := (k.wind_price (h.stops_price nn z)).apply 0
  have l := k.wind_low (h.stops_low nn z)
  have r := h.inverse_price lo (roots_street hx) 0 0
  have e := h.roots_owe (by zprice [le,h.geo_pos]) hx
  unfold current
  constructor <;> zprice [p,l,r,e,le,h.geo_pos]

/-! ### Symmetries -/

omit [ArcTheory] in
theorem inverse_add (le : s.cost1 ≤ q) (hy : y ∈ streets s q i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) :
    inverse s (y+v) = inverse s y := by
  let w : X4 := ![0,0,0,v 3]
  have dw : Deck w := by
    refine ⟨rfl,?_,rfl,v₃⟩
    change IntK (0 / _)
    rw [zero_div]
    exact IntK.zero
  have near : s.Near (y+w) := by
    refine ⟨i,?_⟩
    simpa [w] using (h.street_high hy).mono le
  have e : y + v = T.Glide.slide (v 0) (v 1) (y+w) := by
    apply funext
    apply Plane.byFour <;> simp only [w,v₂,slide,Pi.add_apply,Plane.getFour,add_zero]
  unfold inverse
  rw [e,h.scene.regular.g_slide (h.geometry.heading near).band,
    h.scene.regular.g_deck (h.street_heading le hy).band dw]

theorem pil_jump (le : s.cost1 ≤ q) (hz : z ∈ stops s q i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) {a : K} (ha : 0 < a) :
    pil s.b (z.1+v,a • z.2) = a * pil s.b z := by
  have k := h.stops_domain le hz
  have o : s.Optical (z.1,a • z.2) :=
    h.geometry.optical k.1 (smul_ne_zero ha.ne' k.2)
  exact (o.periodic _ v₂ v₃).trans ((h.stops_optical le hz).conic a ha)

theorem current_jump (le : s.cost1 ≤ q) (hx : x ∈ roots s q i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) {a : K} (ha : 0 < a) :
    current s (jump v a x) = a * current s x := by
  have ip : inverse s (jump v a x).1 = inverse s x.1 :=
    h.inverse_add le (roots_street hx) v₂ v₃
  have hp : pil s.b (view (jump v a x)) = a * pil s.b (view x) :=
    h.pil_jump le (roots_stop hx) v₂ v₃ ha
  have dp : down s.b (view (jump v a x)) = a • down s.b (view x) := by
    rw [down,hp,down,← ktx_smul,mul_neg]
    rfl
  have w : wind s.b (view (jump v a x)) = a • wind s.b (view x) := by
    change inverse s (jump v a x).1 *ᵥ _ = _
    rw [ip,dp,Matrix.mulVec_smul]
    rfl
  rw [current,w,owe,hp,ip,current,owe]
  simp only [jump,Pi.smul_apply,smul_eq_mul]
  ring

end Sound
end

/-!
# Ticket: Ticket relation between old and new

We combine the old and new renderings with the core transformation
to form a single ticket with three faces: left (old), right (new),
and intrinsic (the mixed bag). The two outer faces determine the
ticket on suitable tiles and we can turn the mixed equation into
a comparison on the ticket. This is the stationary pilot identity.
-/

section

open ZoomCalc

open T.Glide Osc Rotor

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

open scoped Matrix

/-- Ticket = mixed bag near the axis. -/
abbrev tickets := buds s (route s)

/-- A radius for root tiles transforming back to tickets. -/
abbrev office := 2 * route s

/-- New neighborhoods pulled back exactly from branches tiles. -/
abbrev leaves (q : ℝ) : Tiles (fun _ : s.index => Stem) Orbit :=
  fun i n => loadNew s i ⁻¹' branches s q i n

namespace Chord

variable {s} (c : Chord s) (i : s.index)

def left (b : Bag) := oldPort s i (c.src i b)
def right (b : Bag) := newPort s i (c.tgt i b)

def readLeft (x) := c.fromSrc i (loadOld s i x)
def readRight (x) := c.fromTgt i (loadNew s i x)

def beat (b : Bag) :=
  speed s i (b.1 3) * factor s i (loc (c.src i b)) ((c.src i b).2 3)

def rate (b : Bag) := current s (c.left i b) / nval s i b.2 / c.beat i b

end Chord

/-- Deck/conic adjustment by physical position shift and scaling. -/
def transfer (i) (v) := adjust (straight s i v)

variable {s} {i : s.index} {n : Stem} {c : Chord s}
variable {b : Bag} {x : Orbit} {q : ℝ}

theorem ticket (le : route s ≤ q) (hb : b ∈ buds s q i n) : b ∈ tickets s i n :=
  disc_anti le hb

theorem leaves_mem : x ∈ leaves s q i n ↔ loadNew s i x ∈ branches s q i n := Iff.rfl

theorem leaves_mono {p} (le : p ≤ q) (hx : x ∈ leaves s q i n) : x ∈ leaves s p i n :=
  disc_anti le (leaves_mem.mp hx)

theorem leaves_rich (le : 0 ≤ q) (hx : x ∈ leaves s q i n) : Rich (x.2 1) :=
  (branches_load le (leaves_mem.mp hx)).toRich

theorem transfer_mem (hb : b ∈ buds s q i n) {v : X4} (v₂ : v 2 = 0)
    {a} (ha : Rich a) :
    ∃ n', transfer s i v a b ∈ buds s q i n' :=
  adjust_mem hb (Sound.straight_two i v₂) ha.pos ha.exact

namespace Sound

variable (h : Sound s c)
include h

theorem reserve : limit s ≤ route s := h.margin.trans h.d_route

theorem zero_route : 0 ≤ route s := by zprice [h.pos]

theorem base_route : s.cost1 ≤ route s := by zprice [h.reserve,h.geo_pos]

theorem geo_route : s.geo ≤ route s := h.geo_le.trans h.d_route

theorem zero_office : 0 ≤ office s := by zprice [h.pos]

theorem office_cut : route s ≤ office s - s.cost2 := by zprice [h.reserve,h.geo_pos]

theorem route_office : route s ≤ office s := by zprice [h.pos]

theorem rich (hb : b ∈ tickets s i n) : Rich (b.2 1) :=
  (buds_load h.zero_route hb).toRich

theorem in_tile (hb : b ∈ tickets s i n) : inTile s (loc b) :=
  (loc_high hb).mono h.d_route

theorem in_sleeve (hb : b ∈ tickets s i n) : b.1 ∈ sleeve s.geo :=
  floor_sleeve h.geo_route (buds_floor hb)

/-! ### Tickets and leaves -/

theorem right_price (hb : b ∈ tickets s i n) : Price (-s.cost1) (c.right i b).2 :=
  h.unpack_price _ (buds_load h.zero_route hb).price

theorem load_right (hb : b ∈ tickets s i n) :
    loadNew s i (c.right i b) = c.tgt i b :=
  h.loadPort i (h.rich hb).pos.ne'

variable [ArcTheory] [PlaneTheory]

theorem ticket_src (hb : b ∈ tickets s i n) : c.src i b ∈ tickets s i n :=
  h.src_mem h.d_route hb

theorem ticket_tgt (hb : b ∈ tickets s i n) : c.tgt i b ∈ branches s (route s) i n :=
  h.tgt_mem h.d_route hb

theorem right_mem (le : route s ≤ q) (hb : b ∈ buds s q i n) :
    c.right i b ∈ leaves s q i n := by
  rw [leaves_mem,h.load_right (ticket le hb)]
  exact h.tgt_mem (h.d_route.trans le) hb

theorem readRight_mem (le : route s ≤ q) (hx : x ∈ leaves s q i n) :
    c.readRight i x ∈ buds s q i n :=
  h.fromTgt_mem (h.d_route.trans le) (leaves_mem.mp hx)

theorem read_right (hb : b ∈ tickets s i n) : c.readRight i (c.right i b) = b := by
  rw [Chord.readRight,h.load_right hb,h.fromTgt_tgt h.d_route hb]

omit [ArcTheory] in
theorem right_read (hx : x ∈ leaves s (route s) i n) : c.right i (c.readRight i x) = x := by
  rw [Chord.right,Chord.readRight,h.tgt_fromTgt h.d_route (leaves_mem.mp hx)]
  exact h.portLoad i (leaves_rich h.zero_route hx).pos.ne'

omit [PlaneTheory] in
theorem leaves_stable (le : 0 ≤ q) (hx : x ∈ leaves s q i n)
    {q'} (le' : q + s.cost2 ≤ q') : disc q' x ⊆ leaves s q i n := by
  intro x' hx'
  rw [← h.portLoad i (leaves_rich le hx).pos.ne'] at hx'
  have d := h.loadNew_close (branches_load le (leaves_mem.mp hx))
    (by zprice [le,le',h.geo_pos]) hx'
  exact disc_subset (leaves_mem.mp hx) (disc_anti (by zprice [le']) d)

/-! ### Left and right -/

omit [PlaneTheory] in
theorem left_ax (hb : b ∈ tickets s i n) :
    (c.left i b).2 1 = b.2 1 :=
  h.old_ax i (b := c.src i b) (h.in_sleeve (b := b) hb)

omit [PlaneTheory] in
theorem time_eq (hb : b ∈ tickets s i n) :
    (c.right i b).2 0 = (c.left i b).2 0 :=
  (h.old_tim i (b := c.src i b) (h.in_sleeve (b := b) hb)).symm

theorem position_gap (hb : b ∈ tickets s i n) :
    Price (-s.geo) ((c.right i b).1 - (c.left i b).1) := by
  suffices k : Price 0 ((c.tgt i b).1 - b.1) by
    apply Price.sub_trans _ (h.walk_price i (h.in_sleeve hb)).sub_symm
    rw [show (c.right i b).1 = ort s i ((c.tgt i b).1 - b.1) + ort s i b.1 from by
      rw [← ort_add,sub_add_cancel]; rfl,add_sub_cancel_right]
    simpa using h.ort_price i k
  have k := (mem_disc.mp (branches_mem.mp (h.ticket_tgt hb)).1).price.mono h.zero_route
  have l := (mem_disc.mp (buds_mem.mp hb).1).price.mono h.zero_route
  apply k.sub_trans
  apply Price.sub_trans _ l.sub_symm
  apply Plane.byFour <;> simp only [branch,setClock,Pi.sub_apply,Plane.getFour,sub_self]
  · exact Price.zero
  · exact Price.zero
  · exact Price.zero
  · exact ((h.bounds i).θ _).price

theorem read_left (hb : b ∈ tickets s i n) : c.readLeft i (c.left i b) = b := by
  have hs := h.ticket_src hb
  rw [Chord.readLeft,Chord.left,h.old_return i (h.in_sleeve hs) (h.rich hs).pos.ne',
    h.fromSrc_src h.d_route hb]

theorem left_transfer (hb : b ∈ tickets s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) (a) :
    c.left i (transfer s i v a b) = jump v a (c.left i b) := by
  have k := straight_two i v₂
  rw [Chord.left,transfer,h.src_adjust (h.in_tile hb) k v₃,
    h.old_adjust i (h.in_sleeve (h.ticket_src hb)) k v₃,h.ort_straight]
  rfl

theorem right_transfer (hb : b ∈ tickets s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) (a) :
    c.right i (transfer s i v a b) = jump v a (c.right i b) := by
  rw [Chord.right,transfer,h.tgt_adjust (h.in_tile hb) (straight_two i v₂) v₃,
    new_adjust,h.ort_straight]
  rfl

/-! ### Profile of the pilot -/

theorem beat_exact (hb : b ∈ tickets s i n) : ExactPrice 0 (c.beat i b) := by
  have hs := h.ticket_src hb
  have hl := (disc_ax.mp (buds_mem.mp hs).2).2.2.2.mono h.zero_route
  simpa using! (h.speed_exact i (b.1 3)).mul (h.factor_exact i (h.in_tile hs) hl)

theorem beat_transfer (hb : b ∈ tickets s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) (a) :
    c.beat i (transfer s i v a b) = c.beat i b := by
  have k := straight_two i v₂
  rw [Chord.beat,transfer,h.src_adjust (h.in_tile hb) k v₃,
    loc_adjust k,show straight s i v 3 = v 3 from rfl,
    h.factor_turn i (h.in_tile (h.ticket_src hb)) v₃]
  change speed s i (b.1 3 + v 3) * _ = _
  rw [h.speed_turn i _ v₃]
  rfl

omit [PlaneTheory] [ArcTheory] in
theorem score_link (hb : b ∈ tickets s i n) :
    nval s i b.2 * ((c.src i b).2 3 + ham s i (loc (c.src i b))) =
      speed s i (b.1 3) * c.p.R i (c.right i b) := by
  have nn : (c.tgt i b).2 1 ≠ 0 := (h.rich hb).exact.ne_zero
  rw [Chord.right,h.target_R i nn]
  let I := area ((c.tgt i b).1 2,b.2 2)
  let A := (s.frame i).Φ * I + s.scale^2 * c.p.W i (b.2 0/s.scale,I/s.scale)
  let σ := speed s i (b.1 3)
  let N := nval s i b.2
  have e : difZ (c.F i) (loc b) da + ham s i (loc (c.src i b)) = σ * A :=
    h.song.eqn _ _ (loc_high hb)
  change N * (σ * b.2 3 + difZ (c.F i) (loc b) da + _) = σ * (N * (b.2 3 + A))
  rw [add_assoc,e]
  ring

omit [PlaneTheory] in
theorem co_walk (hb : b ∈ tickets s i n) :
    co s i (loc b) =
      (jacWalk s i b.1)⁻¹ *
      (inverse s (walk s i b.1) * ((jacWalk s i b.1)⁻¹)ᵀ) := by
  have e : beam (loc b) = slide (-b.1 0) (-b.1 1) b.1 := by
    apply funext
    apply Plane.byFour <;>
      simp only [beam,ray,loc,slide,Pi.add_apply,Plane.getFour,add_zero,add_neg_cancel]
  have k : s.b.gMoving (s.p i) b.1 =
      (jacWalk s i b.1)ᵀ * s.b.g (walk s i b.1) * jacWalk s i b.1 :=
    (h.way i).metric (h.in_sleeve hb)
  rw [co,movingMetric,e,h.scene.flown.toric (h.gdom i (h.in_sleeve hb)),k,
    Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.transpose_nonsing_inv]
  rfl

omit [PlaneTheory] in
theorem norm_walk (hb : b ∈ tickets s i n) :
    ((oldPort s i b).2 ⬝ᵥ (inverse s (oldPort s i b).1 *ᵥ (oldPort s i b).2)) =
      bill s i b.2 ⬝ᵥ (co s i (loc b) *ᵥ bill s i b.2) := by
  symm
  rw [h.co_walk hb, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rfl

theorem energy_walk (hb : b ∈ tickets s i n) :
    ((c.left i b).2 ⬝ᵥ (inverse s (c.left i b).1 *ᵥ (c.left i b).2)) / 2 =
      nval s i b.2 * c.beat i b * c.p.R i (c.right i b) := by
  have hs := h.ticket_src hb
  have v : bill s i (c.src i b).2 = nval s i b.2 • cov (loc (c.src i b)) ((c.src i b).2 3) := rfl
  rw [Chord.left,h.norm_walk hs,v, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_div_assoc,mul_div_assoc,
    h.factored i (h.in_tile hs),Chord.beat]
  linear_combination
    nval s i b.2 * factor s i (loc (c.src i b)) ((c.src i b).2 3) * h.score_link hb

variable [TransferTheory] [FilterTheory]

/-! ### Ticket coverage on the left -/

theorem left_mem (le : route s ≤ q) (hb : b ∈ buds s q i n) :
    c.left i b ∈ roots s (q - s.cost2) i n :=
  h.old_mem (h.base_route.trans le) (h.src_mem (h.d_route.trans le) hb)

theorem left_root (hb : b ∈ tickets s i n) :
    c.left i b ∈ roots s (loss s) i n :=
  disc_anti (by zprice [h.reserve,h.geo_pos]) (h.left_mem le_rfl hb)

theorem readLeft_mem (le : office s ≤ q) (hx : x ∈ roots s q i n) :
    c.readLeft i x ∈ buds s (q - s.cost2) i n :=
  h.fromSrc_mem (h.d_route.trans (by zprice [le,h.office_cut]))
    (h.load_mem (by zprice [le,h.reserve,h.geo_pos]) hx)

theorem readLeft_ticket (hx : x ∈ roots s (office s) i n) :
    c.readLeft i x ∈ tickets s i n :=
  ticket h.office_cut (h.readLeft_mem le_rfl hx)

theorem left_read (hx : x ∈ roots s (office s) i n) : c.left i (c.readLeft i x) = x := by
  have le := h.d_route.trans h.office_cut
  rw [Chord.left,Chord.readLeft,h.src_fromSrc le
    (h.load_mem (h.base_route.trans h.route_office) hx)]
  exact h.old_restore (h.street_strip (h.geo_route.trans h.route_office) (roots_street hx))
    (h.roots_rich h.zero_office hx).pos.ne'

/-! ### Ticket regularity -/

theorem good_left : Good (tickets s) c.left :=
  (h.good_oldPort h.base_route).bind (h.good_src h.d_route) (fun _ _ _ => h.ticket_src)

theorem good_right : Good (tickets s) c.right :=
  (h.good_newPort (U := branches s (route s))).bind (h.good_tgt h.d_route) (fun _ _ _ => h.ticket_tgt)

theorem good_readLeft : Good (roots s (office s)) c.readLeft :=
  let le := h.base_route.trans h.route_office
  (h.good_fromSrc (h.d_route.trans h.office_cut)).bind (h.good_loadOld le)
    (fun _ _ _ => h.load_mem le)

theorem good_readRight : Good (leaves s (route s)) c.readRight :=
  (h.good_fromTgt h.d_route).bind
    (h.good_loadNew Good.id (fun _ _ _ hx => (leaves_rich h.zero_route hx).exact))
    (fun _ _ _ => leaves_mem.mp)

theorem good_beat [ElemTheory] : Good (tickets s) c.beat := by
  have f : Good (tickets s) (fun i b => factor s i (loc b) (b.2 3)) :=
    ((Concert.loc_pull h.d_route h.den_good).add
      ((Concert.loc_pull h.d_route (h.co_good.entry 3 3)).mul (Good.id.snd.apply 3))).div_const 2
  exact (Concert.loc_pull h.d_route (h.base h.good_speed)).mul
    (f.bind (h.good_src h.d_route) (fun _ _ _ => h.ticket_src))

variable [GeometryTheory]

theorem good_rate [ElemTheory] : Good (tickets s) c.rate :=
  let le : s.cost3 ≤ loss s := by zprice [h.geo_pos]
  let g := (h.good_current le).bind h.good_left (fun _ _ _ => h.left_root)
  (h.good_div_n Good.id.snd (fun _ _ _ hb => (h.rich hb).exact) g).div
    h.good_beat (fun _ _ => ⟨0, fun _ => h.beat_exact⟩)

theorem rate_cost (hb : b ∈ tickets s i n) :
    Price (-s.cost3) (c.rate i b) ∧ Low s.cost3 (c.rate i b) := by
  have k := h.current_cost le_rfl (h.left_root hb)
  unfold Chord.rate nval
  constructor <;>
    zprice [k.1,k.2,h.pcu i,h.lcu i,(h.rich hb).exact,h.beat_exact hb,h.geo_pos]

theorem rate_transfer (hb : b ∈ tickets s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) {a : K} (ha : 0 < a) :
    c.rate i (transfer s i v a b) = c.rate i b := by
  rw [Chord.rate,h.beat_transfer hb v₂ v₃,h.left_transfer hb v₂ v₃,
    h.current_jump (by zprice [h.geo_pos]) (h.left_root hb) v₂ v₃ ha]
  simp only [transfer,adjust,Chord.rate,nval,Plane.getFour]
  rw [mul_left_comm (cu s i),mul_div_mul_left _ _ ha.ne']

/-! ### Pilot identity -/

theorem bridge (hb : b ∈ tickets s i n) :
    c.p.R i (c.right i b) = c.rate i b * owe s (c.left i b) := by
  have k := h.energy_walk hb
  rw [h.current_factor (by zprice [h.geo_pos]) (h.left_root hb)] at k
  rw [Chord.rate,div_div,div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (h.n_ne i (h.rich hb).pos.ne') (h.beat_exact hb).ne_zero),
    mul_comm,← k]

end Sound
end

/-!
# Paper: Polar generating function

Here we add the mixed face of the ticket (physical position, new
momentum). The generating function on this face is decomposed into
a trivial transport term and a periodic polar correction. We prove
its differential identity.
-/

open ZoomCalc

open T.Glide Osc Rotor

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

def face (i : s.index) (b : Bag) : Orbit := (walk s i b.1,unpack s i b.2)
def readFace (i : s.index) (x : Orbit) : Bag := (retrace s i x.1,pack s i x.2)

abbrev faces : Tiles (fun _ : s.index => Stem) Orbit :=
  fun i n => face s i '' tickets s i n

def row (q P : X4) := q 0 * P 0 + q 1 * P 1 + q 3 * P 3

def flatten (z : Polar) : Orbit := (ray z.1.1 z.1.2,z.2)
abbrev pages : Tiles (fun _ : s.index => Stem) Polar :=
  fun i n => flatten ⁻¹' faces s i n

namespace Chord

variable {s} (c : Chord s)

/-- Total generating function at the mixed face. -/
def total (i) (x : Orbit) :=
  let b := readFace s i x
  b.1 0 * charge s i x.2 + b.1 1 * nval s i x.2 +
    (pl s i).θ (b.1 3) * due s i x.2 +
    nval s i x.2 * c.F i (loc b)

/-- Correction to trivial transport. -/
def cut (i) (x) := c.total i x - row x.1 x.2

def paper (i) (z) := c.cut i (flatten z)

end Chord

namespace Sound

variable {s} {i : s.index} {n : Stem} {c : Chord s}
variable {b : Bag} {x : Orbit} {z : Polar}
variable (h : Sound s c)
include h

theorem read_face (hb : b ∈ tickets s i n) :
    readFace s i (face s i b) = b :=
  Prod.ext ((h.way i).back_into (h.in_sleeve hb)) (h.pack_unpack i (h.rich hb).pos.ne')

theorem readFace_mem (hx : x ∈ faces s i n) : readFace s i x ∈ tickets s i n := by
  obtain ⟨b,hb,rfl⟩ := hx
  rwa [h.read_face hb]

theorem faces_rich (hx : x ∈ faces s i n) : Rich (x.2 1) :=
  h.rich (b := readFace s i x) (h.readFace_mem hx)

variable [ArcTheory]

theorem faces_street (hx : x ∈ faces s i n) :
    x.1 ∈ streets s (loss s) i n := by
  obtain ⟨b,hb,rfl⟩ := hx
  exact disc_anti (by zprice [h.reserve,h.geo_pos])
    (h.walk_mem (by zprice [h.reserve,h.geo_pos]) (buds_floor hb))

theorem good_readFace : Good (faces s) (readFace s) :=
  let g := h.good_retrace (show s.geo ≤ loss s by zprice [h.geo_pos])
  (g.bind Good.id.fst (fun _ _ _ hx => h.faces_street hx)).pair
    (h.good_pack Good.id.snd (fun _ _ _ hx => (h.faces_rich hx).exact))

theorem faces_stable (hx : x ∈ faces s i n) :
    disc (office s) x ⊆ faces s i n := by
  intro y hy
  have s₀ := h.street_strip (by zprice [h.geo_pos]) (h.faces_street hx)
  rw [disc_prod, Set.mem_prod] at hy
  have s₁ := h.street_strip (by zprice [h.geo_pos])
    (disc_subset (h.faces_street hx) (disc_anti (by zprice [h.reserve,h.geo_pos]) hy.1))
  have d := (h.way i).back_rate.high_diff s₀ (mem_disc.mp hy.1)
    (by zprice [h.reserve,h.geo_pos])
  have p : Price (-s.cost1) x.2 :=
    let ⟨_,hb,e⟩ := hx
    e ▸ h.unpack_price _ (buds_load h.zero_route hb).price
  have k := h.pack_close (i := i) (h.faces_rich hx) p h.zero_office hy.2
  have mem : readFace s i y ∈ tickets s i n :=
    disc_subset (h.readFace_mem hx)
      (mem_disc.mpr ((d.mono (by zprice [h.reserve,h.geo_pos])).pair
        ((mem_disc.mp k).mono h.office_cut)))
  have pos : 0 < y.2 1 := (h.rich mem).pos
  exact ⟨_,mem,Prod.ext ((h.way i).into_back s₁) (h.unpack_pack i pos.ne')⟩

theorem pages_stable (hz : z ∈ pages s i n) : disc (office s) z ⊆ pages s i n := by
  intro w hw
  apply h.faces_stable (x := flatten z) hz
  rw [disc_prod,Set.mem_prod] at hw ⊢
  refine ⟨?_,hw.2⟩
  simpa [disc_four,flatten,ray] using And.intro (mem_disc.mp hw.1).fst (mem_disc.mp hw.1).snd

variable [PlaneTheory]

theorem face_transfer (hb : b ∈ tickets s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) (a) :
    face s i (transfer s i v a b) = jump v a (face s i b) :=
  let e := congrArg Prod.fst (h.left_transfer hb v₂ v₃ a)
  let f := congrArg Prod.snd (h.right_transfer hb v₂ v₃ a)
  Prod.ext e f

/-! ### Paper regularity -/

theorem good_total : Good (faces s) (c.total) := by
  have b := h.good_readFace.fst
  have n : Good (faces s) (fun i x => nval s i x.2) := h.good_n Good.id.snd
  have r {u} (g : Good (tickets s) u) : Good (faces s) (fun i x => (u i (readFace s i x) : K)) :=
    g.bind h.good_readFace (fun _ _ _ hx => h.readFace_mem hx)
  exact ((((b.apply 0).mul (h.good_charge Good.id.snd)).add ((b.apply 1).mul n)).add
    ((r (Concert.loc_pull h.d_route (h.base h.good_θ))).mul (h.good_due Good.id.snd))).add
      (n.mul (r (Concert.loc_pull h.d_route h.song.good)))

theorem good_cut : Good (faces s) c.cut := by
  have p j : Good (faces s) (fun _ x => x.1 j * x.2 j) :=
    (Good.id.fst.apply j).mul (Good.id.snd.apply j)
  exact h.good_total.sub (((p 0).add (p 1)).add (p 3))

theorem good_paper : Good (pages s) c.paper :=
  h.good_cut.bind
    (((Good.const 0).vec4 (.const 0) Good.id.fst.fst Good.id.fst.snd).pair Good.id.snd)
    (fun _ _ _ hz => hz)

omit h [PlaneTheory] [ArcTheory] in
theorem cut_split (x) :
    c.cut i x =
      let b := readFace s i x
      row (ort s i b.1 - x.1) x.2 +
        ((pl s i).θ (b.1 3) - b.1 3) * due s i x.2 +
        nval s i x.2 * c.F i (loc b) := by
  simp only [Chord.cut,Chord.total,row,ort,Pi.sub_apply,Plane.getFour,
    due,transit,nval,charge]
  ring

omit [ArcTheory] in
theorem cut_price (hx : x ∈ faces s i n) : Price (-s.cost2) (c.cut i x) := by
  obtain ⟨b,hb,rfl⟩ := hx
  rw [cut_split,h.read_face hb]
  let v := ort s i b.1 - (face s i b).1
  let P := (face s i b).2
  have g : Price (-s.geo) v := (h.walk_price i (h.in_sleeve hb)).sub_symm
  have p : Price (-s.cost1) P := h.right_price hb
  have f := h.song.price i _ (h.in_tile hb) _ h.d_route (loc_high hb).price
  change Price _ (row v P + _ * due s i P + nval s i P * _)
  unfold row due transit nval
  zprice [g 0,g 1,g 3,p 0,p 1,p 3,h.pτ i,h.pdz i,h.pcu i,
    ((h.bounds i).θ (b.1 3)).price,f,h.geo_pos,h.zero_route]

theorem cut_jump (hx : x ∈ faces s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) {a} (ha : Rich a) :
    c.cut i (jump v a x) = a * c.cut i x := by
  obtain ⟨b,hb,rfl⟩ := hx
  obtain ⟨_,hb'⟩ := transfer_mem hb v₂ ha
  have e : readFace s i (jump v a (face s i b)) = transfer s i v a b := by
    rw [← h.face_transfer hb v₂ v₃,h.read_face hb']
  rw [cut_split,e,cut_split,h.read_face hb]
  simp only [transfer,loc_adjust (straight_two i v₂),jump,
    show straight s i v 3 = v 3 from rfl,
    h.song.periodic i _ (h.in_tile hb) _ v₃]
  simp only [adjust,ort_add,h.ort_straight,add_sub_add_right_eq_sub,Pi.add_apply,
    show straight s i v 3 = v 3 from rfl,h.θ_turn i _ v₃,row,due,transit,nval,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem paper_period (hz : z ∈ pages s i n) {u} (hu : Turn u) :
    c.paper i ((z.1.1,z.1.2+u),z.2) = c.paper i z := by
  let v := ray 0 u
  have e : flatten ((z.1.1,z.1.2+u),z.2) = jump v 1 (flatten z) := by
    refine Prod.ext (funext ?_) (one_smul ..).symm
    apply Plane.byFour <;> simp [flatten,jump,v,ray]
  rw [Chord.paper,e,
    h.cut_jump (x := flatten z) hz (v := v) rfl hu ⟨one_pos,ExactPrice.one⟩,one_mul]
  rfl

omit [ArcTheory] [PlaneTheory] in
theorem polar_jump (hx : x ∈ faces s i n) :
    ∃ v : X4, v 2 = 0 ∧ Turn (v 3) ∧
      Rich (x.2 1)⁻¹ ∧ flatten (polar x) = jump v (x.2 1)⁻¹ x := by
  refine ⟨![-x.1 0,-x.1 1,0,0],rfl,?_,?_,Prod.ext (funext ?_) rfl⟩
  · change IntK (0 / _)
    rw [zero_div]
    exact IntK.zero
  · exact ⟨inv_pos.mpr (h.faces_rich hx).pos,by simpa using (h.faces_rich hx).exact.inv⟩
  · apply Plane.byFour <;> simp only [flatten,polar,ray,jump,Pi.add_apply,Plane.getFour,
      add_zero,add_neg_cancel]

theorem polar_page (hb : b ∈ tickets s i n) :
    ∃ n, polar (face s i b) ∈ pages s i n := by
  have hx : face s i b ∈ faces s i n := ⟨_,hb,rfl⟩
  obtain ⟨v,v₂,v₃,ha,e⟩ := h.polar_jump hx
  obtain ⟨_,k⟩ := transfer_mem hb v₂ ha
  exact ⟨_,_,k,(h.face_transfer hb v₂ v₃ _).trans e.symm⟩

theorem mixed_eq (hx : x ∈ faces s i n) :
    mixed (c.paper i) x = c.total i x := by
  obtain ⟨v,v₂,v₃,ha,e⟩ := h.polar_jump hx
  change row x.1 x.2 + x.2 1 * c.cut i (flatten (polar x)) = _
  rw [e,h.cut_jump hx v₂ v₃ ha,mul_inv_cancel_left₀ (h.faces_rich hx).pos.ne',Chord.cut]
  abel

/-! ### Differential identity -/

omit h [ArcTheory] [PlaneTheory] in
theorem frame_dot (y D) :
    ort s i y ⬝ᵥ D =
      y 0 * charge s i D + y 1 * nval s i D +
      y 2 * (κ s i * D 2) + y 3 * due s i D := by
  simp only [dotProduct,Fin.sum_univ_four,ort,Plane.getFour,
    charge,nval,due,transit]
  ring

omit h [ArcTheory] [PlaneTheory] [Request] [Design] [Forecast] in
private theorem differential_sum
    (Y U t r k N σ θ F Fa Ft Fx Fr : K)
    (dY dU dx da dt dr dC dN dR dD : K)
    (ht : N * dt = dC - t * dN) (hr : N * dr = dR - r * dN) :
    (dY * (N * t) + Y * dC) + (dU * N + U * dN) +
      (da * σ * (N * k) + θ * dD) +
      (dN * F + N * (da * Fa + dt * Ft + dx * Fx + dr * Fr)) =
    (dY * (N * t) + dU * (N * 1) + dx * (N * Fx) + da * (N * (σ * k + Fa))) +
      ((Y + Ft) * dC + (U + (F - t * Ft - r * Fr)) * dN + Fr * dR + θ * dD) := by
  linear_combination Ft * ht + Fr * hr

omit h [ArcTheory] [PlaneTheory] [Request] [Design] [Forecast] in
private theorem dif_quotient {f g : Orbit → K} {x v a b}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) (nz : g x ≠ 0) :
    ∃ t, HasDifZ (fun x => f x / g x) x v t ∧ g x * t = a - (f x / g x) * b := by
  refine ⟨_,hf.div hg nz,?_⟩
  field_simp

omit h [PlaneTheory] [Request] [Design] [Forecast] in
private theorem loc_dir {f : Loc → K} {y} (g : HolAt f y) (a t x r) :
    difZ f y (a,t,x,r) = a * difZ f y da + t * difZ f y dt +
      x * difZ f y dx + r * difZ f y dr := by
  have e : (a,t,x,r) = a • da + t • dt + x • dx + r • dr := by
    simp [da,dt,dx,dr]
  simp only [e,g.difZ_dir_add,g.difZ_dir_smul,smul_eq_mul]

open scoped Matrix

omit [PlaneTheory] in
private theorem retrace_d (hb : b ∈ tickets s i n) (v : Orbit) :
    HasDifZ (fun x => retrace s i x.1) (face s i b) v
      ((jacWalk s i b.1)⁻¹ *ᵥ v.1) := by
  have hy := h.in_sleeve hb
  have g : HolAt (retrace s i) (face s i b).1 :=
    (h.way i).back_rate.atZ ((h.way i).into hy)
  have j : (jacWalk s i b.1)⁻¹ = jacBack s i (face s i b).1 := ((h.way i).jac_info hy).2
  rw [j,jac_mulVec g]
  exact HasDifZ.id.fst.comp g

theorem total_d (hb : b ∈ tickets s i n) (v : Orbit) :
    HasDifZ (c.total i) (face s i b) v
      ((v.1 ⬝ᵥ (c.left i b).2) + ((c.right i b).1 ⬝ᵥ v.2)) := by
  let x := face s i b
  let dy := (jacWalk s i b.1)⁻¹ *ᵥ v.1
  let r := readFace s i
  have b0 : r x = b := h.read_face hb
  have y : HasDifZ (fun x => (r x).1) x v dy := h.retrace_d hb v

  -- Momentum variations.
  have p (a : K) (j) : HasDifZ (fun x => a * x.2 j) x v (a * v.2 j) := by
    simpa using (HasDifZ.const a).mul ((HasDifZ.id (x := x) (v := v)).snd.apply j)
  have N : HasDifZ (fun x => nval s i x.2) x v (nval s i v.2) := p _ _
  have C : HasDifZ (fun x => charge s i x.2) x v (charge s i v.2) :=
    (p _ _).add (p _ _)
  have D : HasDifZ (fun x => due s i x.2) x v (due s i v.2) :=
    (HasDifZ.id.snd.apply 3).add ((p _ _).add (p _ _))
  have ne : nval s i x.2 ≠ 0 := h.n_ne (P := b.2) i (h.rich hb).pos.ne'
  obtain ⟨t',ht,et⟩ := dif_quotient C N ne
  obtain ⟨r',hr,er⟩ := dif_quotient (p (κ s i) 2) N ne
  change nval s i b.2 * t' = _ - (r x).2 0 * _ at et
  change nval s i b.2 * r' = _ - (r x).2 2 * _ at er
  rw [b0] at et er

  -- Core phase variation.
  have g : HolAt (pl s i).θ ((r x).1 3) := ⟨_,h.good_θ.hol _ _⟩
  have A : HasDifZ (fun x => (pl s i).θ ((r x).1 3)) x v
      (dy 3 * speed s i ((r x).1 3)) := by
    rw [speed,← smul_eq_mul,← g.difZ_dir_smul,smul_eq_mul,mul_one]
    exact (y.apply 3).comp g
  have l : HasDifZ (fun x => loc (r x)) x v (dy 3,t',dy 2,r') :=
    (y.apply 3).pair (ht.pair ((y.apply 2).pair hr))
  have f : HolAt (c.F i) (loc (r x)) :=
    at_in h.song.good i (by rw [b0]; exact h.in_tile hb)
  have sum :=
    ((((y.apply 0).mul C).add ((y.apply 1).mul N)).add (A.mul D)).add
      (N.mul (l.comp f))
  have ec : charge s i x.2 = _ := h.charge_unpack i b.2
  have ed : due s i x.2 = _ := due_unpack i b.2
  rw [loc_dir f,b0,ec,ed] at sum

  -- Collect into contributions from the two sides.
  have el : v.1 ⬝ᵥ (c.left i b).2 = dy ⬝ᵥ bill s i (c.src i b).2 := by
    simp only [Chord.left,oldPort,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    rfl
  rw [el,show (c.right i b).1 = ort s i (c.tgt i b).1 from rfl,frame_dot,
    dotProduct,Fin.sum_univ_four]
  rw [show nval s i x.2 = nval s i b.2 from rfl,
    differential_sum (ht := et) (hr := er)] at sum
  exact sum

theorem mixed_d (hb : b ∈ tickets s i n) (v : Orbit) :
    difZ (mixed (c.paper i)) (face s i b) v =
      (v.1 ⬝ᵥ (c.left i b).2) + ((c.right i b).1 ⬝ᵥ v.2) := by
  apply HasDifZ.difZ
  apply (h.total_d hb v).congr
  have hx : face s i b ∈ faces s i n := ⟨_,hb,rfl⟩
  exact Filter.eventually_of_mem (disc_mem_nhdsZ (office s))
    (fun _ hy => (h.mixed_eq (h.faces_stable hx hy)).symm)

theorem mixed_left (hb : b ∈ tickets s i n) :
    OpticK.dx (mixed (c.paper i)) (face s i b) = (c.left i b).2 := by
  funext j
  rw [OpticK.dx,h.mixed_d hb]
  simp

theorem mixed_right (hb : b ∈ tickets s i n) :
    Shell.dst (mixed (c.paper i)) (face s i b) = c.right i b := by
  suffices OpticK.dp (mixed (c.paper i)) (face s i b) = (c.right i b).1 from
    Prod.ext this rfl
  funext j
  rw [OpticK.dp,h.mixed_d hb]
  simp

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens
