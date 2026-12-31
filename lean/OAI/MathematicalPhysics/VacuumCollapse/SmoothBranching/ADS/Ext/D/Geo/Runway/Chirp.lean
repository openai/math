module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway.FlightChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Warp and chirp

For the Rosen chart of one sector in the annulus (ADS `dann`,
`bchirp`). Write Γ for the screen metric and G for its inverse.

* Width estimates near each star. Γ ≈ I.
* Proxy coordinate τ read off from the changing diagonal. Its rate
  at the star is controlled by the depth-only quadratic launch
  curvature (the χ scale). In particular, τ is calibrated as in
  `Chord.Ready`.
* ODEs along the ray: primitive of G/2 and polarization transport
  (orthonormal for Γ). A tiny flow again.
* Signals to render values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Shore ZoomCalc.KRing ZoomCalc.ZRead KArith
open Ultra ZoomCalc T.Glide Set
open scoped Matrix

open DSL

attribute [local instance] Loom.toArcTheory Loom.toElemTheory Loom.toGenericTheory
  Loom.toTransferTheory Loom.toFilterTheory Loom.toSolveTheory Loom.toMeridianTheory
  Loom.toPocketTheory Loom.toLocate

abbrev Duo (R : Type) := Matrix (Fin 2) (Fin 2) R

namespace Duo
open scoped ZoomCalc.ZMove
section
variable {R : Type} [Field R]

def tr (A : Duo R) : R := A 0 0 + A 1 1

def ht (A : Duo R) : R := tr A⁻¹ / 2

/-- Proxy measuring relative slopes. Expressed using A rather than
the inverse. -/
def proxy (χ : R) (A : Duo R) : R := χ * ((A 0 0 - A 1 1) / tr A)

/-- Orthonormalizer for A. -/
def unit [Roots R] (A : Duo R) : Duo R :=
  (root (A 0 0))⁻¹ • !![1, -A 0 1 / root A.det; 0, A 0 0 / root A.det]

end

variable [Zoom]

structure Fresh (A : Duo K) : Prop where
  symm : A.IsSymm
  delta : High 0 (A - 1)

namespace Fresh
open scoped ZoomCalc.FPrice
variable {A : Duo K} (h : Fresh A)
include h

theorem price : Price 0 A := by
  rw [← sub_add_cancel A 1]
  exact h.delta.price.add .one

theorem diag (i) : High 0 (A i i - 1) := by simpa using (h.delta.apply i).apply i

theorem off : High 0 (A 0 1) := by simpa using (h.delta.apply 0).apply 1

theorem det_delta : High 0 (A.det - 1) := by
  rw [Matrix.det_fin_two, show A 0 0 * A 1 1 - A 0 1 * A 1 0 - 1 =
      (A 0 0 - 1) * A 1 1 + (A 1 1 - 1) - A 0 1 * A 1 0 by karith]
  zprice [h.diag 0, h.diag 1, h.off, h.price]

theorem dpos : 0 < A.det := by kshore [speck h.det_delta]

theorem det : ExactPrice 0 A.det := substantial (by kshore [speck h.det_delta])

theorem tr_exact : ExactPrice 0 (tr A) :=
  substantial (by unfold tr; kshore [speck (h.diag 0), speck (h.diag 1)])

theorem inv_price : Price 0 A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  zprice [h.price, h.det]

theorem inv : Fresh A⁻¹ := by
  refine ⟨h.symm.inv, ?_⟩
  rw [show A⁻¹ - 1 = -((A - 1) * A⁻¹) by rw [sub_mul, Matrix.mul_nonsing_inv _ h.det.ne_zero.isUnit,
    one_mul, neg_sub]]
  zprice [h.delta, h.inv_price]

theorem ht_bound : ht A ∈ Icc 0.99 1.01 := by
  unfold ht tr; kshore [speck (h.inv.diag 0), speck (h.inv.diag 1)]

theorem proxy_price {χ} (p : Price 0 χ) : Price 0 (proxy χ A) := by
  unfold proxy; fprice [p, h.price, h.tr_exact]

theorem proxy_eq (χ) :
    proxy χ A = χ * ((A⁻¹ 1 1 - A⁻¹ 0 0) / tr A⁻¹) := by
  unfold proxy tr
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  change χ * _ = χ * ((A.det⁻¹ * A 0 0 - A.det⁻¹ * A 1 1) / (A.det⁻¹ * A 1 1 + A.det⁻¹ * A 0 0))
  rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ (inv_ne_zero h.det.ne_zero),
    add_comm (A 1 1)]

theorem root_sq : K.sqrt (A 0 0) ^ 2 = A 0 0 :=
  K.sq_sqrt (by kshore [speck (h.diag 0)])

theorem root_price : ExactPrice 0 (K.sqrt (A 0 0)) :=
  substantial (by
    have t := root_bounds (x := A 0 0) (by kshore [speck (h.diag 0)])
    kshore [t])

theorem det_root_price : ExactPrice 0 (K.sqrt A.det) :=
  substantial (by
    have t := root_bounds (x := A.det) (by kshore [speck h.det_delta])
    kshore [t])

theorem unit_price : Price 0 (unit A) := by
  unfold unit
  rw [show (Roots.root : K → K) = K.sqrt from rfl]
  zprice [h.root_price, h.det_root_price, h.price]

theorem basis : (unit A)ᵀ * A * unit A = 1 := by
  unfold unit
  rw [show (Roots.root : K → K) = K.sqrt from rfl]
  let x := K.sqrt (A 0 0)
  let d := K.sqrt A.det
  change ((x⁻¹ • !![1, -A 0 1 / d;0, A 0 0 / d])ᵀ * A *
      (x⁻¹ • !![1, -A 0 1 / d;0, A 0 0 / d])) = 1
  have hx : x ^ 2 = A 0 0 := h.root_sq
  have hd : d ^ 2 = A 0 0 * A 1 1 - A 0 1 * A 0 1 := by
    rw [← h.symm.apply 0 1]
    have u := Matrix.det_fin_two A
    rw [← h.symm.apply 0 1] at u
    exact (K.sq_sqrt h.dpos.le).trans u
  have xn : x ≠ 0 := h.root_price.ne_zero
  have dn : d ≠ 0 := h.det_root_price.ne_zero
  clear_value x d
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h.symm.apply 0 1, -mul_eq_zero] <;>
    kring +merge [xn, dn, hx, hd]

variable {B : Hy (Duo ℝ)}

theorem read_unit (p : Reads A B) : Reads (unit A) (unit B) := by
  have r : Reads (root (A 0 0)) (root (B 0 0)) := (p 0 0).sqrt
  have d : Reads (root A.det) (root B.det) := p.det.sqrt
  unfold unit
  zread [r, d, p]
  · exact h.root_price.ne_zero
  all_goals exact h.det_root_price.ne_zero

theorem read_proxy (p : Reads A B) {χ} {x : Hy ℝ} (q : Reads χ x) :
    Reads (proxy χ A) (proxy x B) :=
  q.mul (((p 0 0).sub (p 1 1)).div ((p 0 0).add (p 1 1)) h.tr_exact.ne_zero)

theorem read_ht (p : Reads A B) : Reads (ht A) (ht B) := by
  unfold ht tr; zread [p.inv_mat h.det.ne_zero]; norm_num

end Fresh

theorem unit_one : unit (1 : Duo K) = 1 := by
  unfold unit
  rw [show (Roots.root : K → K) = K.sqrt from rfl]
  simp; ext i j; fin_cases i <;> fin_cases j <;> rfl

def group : Set (Duo K) := {A | Fresh A}

theorem hol_tr {D} : Hol tr (D : Set (Duo K)) :=
  ((Hol.id.apply 0).apply 0).add ((Hol.id.apply 1).apply 1)

theorem hol_det : Hol Matrix.det (group : Set (Duo K)) := by
  rw [show Matrix.det = (fun A : Duo K => A 0 0 * A 1 1 - A 0 1 * A 1 0) from funext Matrix.det_fin_two]
  zmove

variable [ArcTheory]

theorem hol_inv : Hol (fun A => A⁻¹) (group : Set (Duo K)) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  refine (hol_det.inv (fun _ h => Fresh.det h)).smul ?_
  zmove

theorem hol_proxy (χ : K) : Hol (proxy χ) group :=
  (Hol.const χ).mul ((((Hol.id.apply 0).apply 0).sub ((Hol.id.apply 1).apply 1)).div
    hol_tr (fun _ h => Fresh.tr_exact h))

theorem hol_ht : Hol ht (group : Set (Duo K)) := by
  unfold ht
  simp only [div_eq_mul_inv]
  exact (hol_tr.comp hol_inv (mapsTo_univ _ _)).mul (.const _)

theorem hol_unit [ElemTheory] : Hol unit (group : Set (Duo K)) := by
  have e : Hol (fun A => (K.sqrt (A 0 0))⁻¹) (group : Set (Duo K)) :=
    ((hol_sqrt ExactPrice.one.low).comp ((Hol.id.apply 0).apply 0) (fun _ h => Fresh.diag h 0)).inv
      (fun _ h => Fresh.root_price h)
  have d : Hol (fun A => (K.sqrt A.det)⁻¹) (group : Set (Duo K)) :=
    ((hol_sqrt ExactPrice.one.low).comp hol_det (fun _ h => Fresh.det_delta h)).inv
      (fun _ h => Fresh.det_root_price h)
  unfold unit
  rw [show (Roots.root : K → K) = K.sqrt from rfl]
  apply e.smul
  simp only [div_eq_mul_inv]
  zmove [d]
  exact fun _ _ h _ _ => h

end Duo

/-! ## Screen metric -/

namespace Kit

def step (i : Fin 4) : Coord ℝ :=
  (fun j => if j.castSucc = i then 1 else 0, if 3 = i then 1 else 0)

variable (m : Kit ℝ)

def edgeReal (i : Fin 2) (a : Coord ℝ) : Vec ℝ :=
  Render.difZ m.ℓ m.pos a (step (Wing.ys i))

def screenReal (a : Coord ℝ) : Duo ℝ :=
  Matrix.of fun i j => m.edgeReal i a ⬝ᵥ m.g (m.pos a) *ᵥ m.edgeReal j a

def warpReal (a : Coord ℝ) : Duo ℝ := Render.difZ m.ℓ m.screenReal a (0, 1)

def proxyReal (a : Coord ℝ) : ℝ := Duo.proxy m.χ (m.screenReal a)

def slopeReal (a : Coord ℝ) : ℝ := Render.difZ m.ℓ m.proxyReal a (0, 1)

end Kit

namespace Setup
variable [Zoom] [Loom] (s : Setup) {a : Coord K} {z : K × K}

def edge (i : Fin 2) (a : Coord K) : Vec K :=
  difZ s.r.pos a (Wing.unit (Wing.ys i))

def Γ (a : Coord K) : Duo K :=
  Matrix.of fun i j => s.edge i a ⬝ᵥ s.r.g (s.r.pos a) *ᵥ s.edge j a

def warp (a : Coord K) : Duo K := difZ s.Γ a (0, 1)

def proxy (a : Coord K) := Duo.proxy s.r.χ (s.Γ a)

def slope (a : Coord K) := difZ s.proxy a (0, 1)

theorem edge_z (z) : s.edge 0 (s.r.star z) = s.r.Z :=
  (s.dif_pos_star _ _).trans s.J_Z

theorem edge_x (z) : s.edge 1 (s.r.star z) = s.r.X :=
  (s.dif_pos_star _ _).trans s.J_X

theorem Γ_star (z) : s.Γ (s.r.star z) = 1 := by
  simp only [Γ, s.pos_star, s.origin]
  ext i j; rw [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num <;>
    simp [s.edge_x, s.edge_z, s.XX, s.ZX, s.XZ, s.ZZ]

theorem close_pos (ha : s.Deck a) : Meridian.Close (s.r.g (s.r.pos a)) :=
  s.air.close (s.cabin ha)

theorem Γ_symm (ha : s.Deck a) : (s.Γ a).IsSymm := by
  refine Matrix.IsSymm.ext_iff.mpr fun i j => ?_
  rw [Γ, Matrix.of_apply, Matrix.of_apply, dot_dual (s.close_pos ha).symm, dotProduct_comm]

theorem hol_edge (z i) : Hol (s.edge i) (disc (4 * s.p.buffer) (s.r.star z)) :=
  (s.hol_pos z).hol_difZ_const (.disc ..) _

theorem hol_Γ (z) : Hol s.Γ (disc (4 * s.p.buffer) (s.r.star z)) := by
  have g := (s.air.g (s.hall z)).hol.comp (s.hol_pos z) (fun _ => s.pos_near)
  exact hol_pi_iff.mpr (fun i => hol_pi_iff.mpr (fun j =>
    (s.hol_edge z i).dotZ (g.mulVecZ (s.hol_edge z j))))

theorem at_Γ (ha : s.Deck a) : HolAt s.Γ a :=
  (s.hol_Γ _).at_disc (s.deck_disc ha)

theorem Γ_price (ha : a ∈ disc (10 * s.p.buffer) (s.r.star z)) :
    Price 0 (s.Γ a) := by
  have e (i) : Price 0 (s.edge i a) :=
    (s.pad_wide z (by karith [s.room])).strip.dif ha (unit_price _)
  have g := g_price (s.close_pos ((s.aisle ha).mono (by karith [s.room])))
  intro i j
  rw [Γ, Matrix.of_apply]
  zprice [e i, e j, g]

/-- Width at which the warp is prepared (Γ near identity). -/
def Patch (a : Coord K) : Prop := s.Aisle (20 * s.p.buffer) a

theorem patch (ha : a ∈ s.p.window s.y) : s.Patch a :=
  (s.window ha).mono (by karith [s.room])

theorem patch_deck (ha : s.Patch a) : s.Deck a :=
  Aisle.mono ha (by karith [s.room])

theorem patch_disc (ha : s.Patch a) : a ∈ disc (20 * s.p.buffer) (s.r.star (s.peg a.1)) :=
  Aisle.star ha

theorem patch_near (ha : s.Patch a) {b} (hb : b ∈ disc (20 * s.p.buffer) a) : s.Patch b :=
  Aisle.near ha hb

theorem fresh (ha : s.Patch a) : Duo.Fresh (s.Γ a) := by
  have h := s.patch_disc ha
  refine ⟨s.Γ_symm (s.patch_deck ha), ?_⟩
  have e : 10 * s.p.buffer ≤ 20 * s.p.buffer := by karith [s.room]
  rw [← s.Γ_star (s.peg a.1)]
  exact (((s.hol_Γ _).mono (disc_anti (by karith [s.room]))).price_sub_disc (fun _ => s.Γ_price)
    (disc_anti e h) mem_disc_self (mem_disc.mp h).price).high (by karith [s.room])

theorem hol_patch (ha : s.Patch a) : Hol s.Γ (disc (20 * s.p.buffer) a) := by
  rw [disc_eq (s.patch_disc ha)]
  exact (s.hol_Γ _).mono (disc_anti (by karith [s.room]))

theorem maps_group (ha : s.Patch a) : MapsTo s.Γ (disc (20 * s.p.buffer) a) Duo.group :=
  fun _ h => s.fresh (s.patch_near ha h)

theorem hol_warp (ha : s.Patch a) : Hol s.warp (disc (20 * s.p.buffer) a) :=
  (s.hol_patch ha).hol_difZ_const (.disc ..) _

theorem warp_price (ha : s.Patch a) : Price (-(20 * s.p.buffer)) (s.warp a) :=
  ((s.hol_patch ha).price_difZ_disc (fun _ h => (s.fresh (s.patch_near ha h)).price)
    mem_disc_self (Price.zero.pair Price.one)).mono (by karith)

theorem hol_proxy (ha : s.Patch a) : Hol s.proxy (disc (20 * s.p.buffer) a) :=
  (Duo.hol_proxy _).comp (s.hol_patch ha) (s.maps_group ha)

theorem hol_ht (ha : s.Patch a) : Hol (fun x => Duo.ht (s.Γ x)) (disc (20 * s.p.buffer) a) :=
  Duo.hol_ht.comp (s.hol_patch ha) (s.maps_group ha)

theorem proxy_price (ha : s.Patch a) : Price 0 (s.proxy a) :=
  (s.fresh ha).proxy_price (s.χ.price.mono (by karith [s.room]))

theorem proxy_star (z) : s.proxy (s.r.star z) = 0 := by
  simp [proxy, s.Γ_star, Duo.proxy]

theorem hol_slope (ha : s.Patch a) : Hol s.slope (disc (20 * s.p.buffer) a) :=
  (s.hol_proxy ha).hol_difZ_const (.disc ..) _

theorem slope_price (ha : s.Patch a) : Price (-(20 * s.p.buffer)) (s.slope a) :=
  ((s.hol_proxy ha).price_difZ_disc (fun _ h => s.proxy_price (s.patch_near ha h))
    mem_disc_self (Price.zero.pair Price.one)).mono (by karith)

/-! ### Slides -/

theorem slide_eq (a t z) : s.r.slide t z a = a + (s.r.shift t z, 0) :=
  Prod.ext rfl (add_zero _).symm

theorem edge_slide (ha : s.Deck a) (i t z) :
    s.edge i (s.r.slide t z a) = s.edge i a := by
  have hp := s.at_pos ha
  let d := Wing.unit (Wing.ys i)
  have m := (HasDifZ.id (x := a) (v := d)).add (.const (s.r.shift t z, 0))
  rw [add_zero] at m
  rw [edge, s.slide_eq]
  have hn := s.at_pos (Aisle.slide ha t z)
  rw [s.slide_eq] at hn
  have e := (hp.hasDifZ d).add (.const ![t, z, 0, 0])
  rw [add_zero] at e
  refine ((m.comp hn).congr ?_).uniq e
  refine ⟨4 * s.p.buffer, fun _ hx => ?_⟩
  simp only [mem_ofPred]
  rw [← s.slide_eq]
  exact s.pos_slide (s.near ha hx) t z

theorem Γ_slide (ha : s.Deck a) (t z) :
    s.Γ (s.r.slide t z a) = s.Γ a := by
  have g : s.r.g (s.r.pos (s.r.slide t z a)) = s.r.g (s.r.pos a) := by
    rw [s.pos_slide ha]; exact s.air.shift (s.cabin ha) t z
  simp only [Γ, g, s.edge_slide ha]

theorem warp_slide (ha : s.Deck a) (t z) :
    s.warp (s.r.slide t z a) = s.warp a := by
  rw [s.slide_eq]
  refine dif_shift _ ⟨4 * s.p.buffer, fun _ h => ?_⟩ _
  simp only [mem_ofPred]
  rw [← s.slide_eq, s.Γ_slide (s.near ha h)]

theorem proxy_slide (ha : s.Deck a) (t z) :
    s.proxy (s.r.slide t z a) = s.proxy a :=
  congrArg (Duo.proxy s.r.χ) (s.Γ_slide ha t z)

theorem slope_slide (ha : s.Deck a) (t z) :
    s.slope (s.r.slide t z a) = s.slope a := by
  rw [s.slide_eq]
  refine dif_shift _ ⟨4 * s.p.buffer, fun _ h => ?_⟩ _
  simp only [mem_ofPred]
  rw [← s.slide_eq, s.proxy_slide (s.near ha h)]

theorem slope_star (z) : s.slope (s.r.star z) = s.slope (s.r.star (0, 0)) := by
  have e : s.r.star z = s.r.slide z.1 z.2 (s.r.star (0, 0)) := by
    simp [Kit.star, Kit.slide, Kit.mark, Kit.shift]
  rw [e, s.slope_slide (s.deck_star _)]

/-! ### Rendering -/

namespace Signal
variable {s} {m} (h : s.Signal m) {x : Hy (Coord ℝ)}
include h

theorem edge (ha : s.Deck a) (p : Reads a x) (i) :
    Reads (s.edge i a) (m.edgeReal i x) := by
  have f : ModelsOn s.r.pos m.pos (disc (4 * s.p.buffer) a) :=
    fun _ hu _ => h.pos (s.near ha hu)
  have g : Hol s.r.pos (disc (4 * s.p.buffer) a) := by
    rw [disc_eq (s.deck_disc ha)]; exact s.hol_pos _
  apply f.render_difZ g h.ℓ s.length s.h.fee_pos (by karith [s.room]) p
  unfold Wing.unit Kit.step
  refine Reads.pair ?_ ?_
  · intro j
    dsimp only
    split
    · exact .one
    · exact .zero
  · split
    · exact .one
    · exact .zero

theorem screen (ha : s.Deck a) (p : Reads a x) :
    Reads (s.Γ a) (m.screenReal x) := by
  unfold Γ Kit.screenReal
  zread [h.edge ha p, h.g (s.cabin ha) (h.pos ha p)]

theorem warp (ha : s.Patch a) (p : Reads a x) :
    Reads (s.warp a) (m.warpReal x) := by
  have f : ModelsOn s.Γ m.screenReal (disc (20 * s.p.buffer) a) :=
    fun _ hu _ => h.screen (s.patch_deck (s.patch_near ha hu))
  exact f.render_difZ (s.hol_patch ha) h.ℓ s.length s.h.fee_pos (by karith [s.room]) p (.pair .zero .one)

theorem proxy (ha : s.Patch a) (p : Reads a x) :
    Reads (s.proxy a) (m.proxyReal x) :=
  (s.fresh ha).read_proxy (h.screen (s.patch_deck ha) p) h.χ

theorem slope (ha : s.Patch a) (p : Reads a x) :
    Reads (s.slope a) (m.slopeReal x) := by
  have f : ModelsOn s.proxy m.proxyReal (disc (20 * s.p.buffer) a) :=
    fun _ hu _ => h.proxy (s.patch_near ha hu)
  exact f.render_difZ (s.hol_proxy ha) h.ℓ s.length s.h.fee_pos (by karith [s.room]) p (.pair .zero .one)

end Signal

/-! ## Rate calibration

We only need one warp combination, the difference of diagonal
entries at a star. It has a large contribution precisely from the
launch phase's xx Hessian. All derivatives of the metric involved
are low-cost compared to that χ⁻¹ scale.
-/

def edgeRate (i : Fin 2) (a : Coord K) : Vec K :=
  difZ s.r.vel a (Wing.unit (Wing.ys i))

theorem edge_ode (ha : s.Deck a) (i) :
    HasDifZ (s.edge i) a (0, 1) (s.edgeRate i a) := by
  have h := s.at_pos ha
  have e : difZ (s.edge i) a (0, 1) = s.edgeRate i a := by
    unfold edge edgeRate
    rw [h.difZ_comm]
    exact difZ_congr ⟨_, fun _ hb => s.dif_pos (s.near ha hb)⟩ _
  rw [← e]
  exact (h.holAt_difZ_const _).hasDifZ _

theorem warp_diag (ha : s.Deck a) (i) :
    let E := s.edge i a
    let u := s.r.pos a
    s.warp a i i = (E ⬝ᵥ difZ s.r.g u (s.r.vel a) *ᵥ E) +
      2 * (E ⬝ᵥ s.r.g u *ᵥ s.edgeRate i a) := by
  have g : HolAt s.r.g (s.r.pos a) := (s.air.g (s.cabin ha)).holAt
  have d := s.edge_ode ha i
  have e := d.dotZ ((((s.at_pos ha).hasDifZ (0, 1)).comp g).mulVecZ d)
  dsimp only
  refine (((((s.at_Γ ha).hasDifZ (0, 1)).apply i).apply i).uniq e).trans ?_
  rw [s.dif_pos ha, dotProduct_add, dot_dual (s.close_pos ha).symm,
    dotProduct_comm (s.r.g _ *ᵥ _)]
  karith

/-- The launch covector has only the rank-one quadratic change on
tangential components. Pair with a *fixed* tangential vector. -/
theorem launch_tangent {l} (hl : s.Ticket l) {E : Vec K} (hy : E 3 = 0) :
    let u := s.r.pos (l, 0)
    E ⬝ᵥ s.r.g u *ᵥ s.r.vel (l, 0) =
      -(s.r.P ⬝ᵥ E + u 2 / s.r.χ * E 2) := by
  dsimp only
  rw [s.pos_launch hl, s.vel_launch hl, dotProduct_comm]
  have h : s.r.g (s.r.vertex l) *ᵥ s.r.velo l = -s.r.charge l := s.charge hl
  rw [h, neg_dotProduct, s.tangent l hy]; rfl

omit [Loom] in
private theorem launch_dir (l : Launch K) (i) :
    HasDifZ (fun l => (l, (0 : K))) l (Wing.unit (Wing.ys i)).1 (Wing.unit (Wing.ys i)) := by
  have e : (Wing.unit (Wing.ys i)).2 = 0 := by fin_cases i <;> rfl
  simpa only [← e] using
    ((HasDifZ.id (x := l) (v := (Wing.unit (Wing.ys i)).1)).pair (.const (0 : K)))

/-- Differentiate the tangential identity in an edge direction. -/
theorem edge_launch {l} (hl : s.Ticket l) (i)
    (hy : s.edge i (l, 0) 3 = 0) :
    let E := s.edge i (l, 0)
    let u := s.r.pos (l, 0)
    (E ⬝ᵥ difZ s.r.g u E *ᵥ s.r.vel (l, 0)) +
      (E ⬝ᵥ s.r.g u *ᵥ s.edgeRate i (l, 0)) = -(E 2 / s.r.χ * E 2) := by
  intro E u
  have ha := s.deck_ticket hl
  have g : HolAt s.r.g u := (s.air.g (s.cabin ha)).holAt
  have d : HasDifZ (fun l => s.r.pos (l, 0)) l (Wing.unit (Wing.ys i)).1 E :=
    (launch_dir l i).comp (s.at_pos ha)
  have v : HasDifZ (fun l => s.r.vel (l, 0)) l (Wing.unit (Wing.ys i)).1 (s.edgeRate i (l, 0)) :=
    (launch_dir l i).comp (s.at_vel ha)
  have p := (HasDifZ.const E).dotZ ((d.comp g).mulVecZ v)
  have q := ((HasDifZ.const (s.r.P ⬝ᵥ E)).add ((deriv_div s.r.χ (d.apply 2)).mul (.const (E 2)))).neg
  rw [zero_dotProduct, zero_add, dotProduct_add] at p
  rw [zero_add, mul_zero, add_zero] at q
  refine (p.congr ?_).uniq q
  exact ⟨_, fun _ h => s.launch_tangent (s.ticket_near hl h) hy⟩

theorem warp_diag_error (z i) :
    High 0 (s.r.χ * s.warp (s.r.star z) i i + 2 * (s.edge i (s.r.star z) 2) ^ 2) := by
  let a := s.r.star z
  have h : s.Deck a := s.deck_star z
  let E := s.edge i a
  let u := s.r.pos a
  have p : Price 0 E := by
    unfold E edge a; rw [s.dif_pos_star]; exact s.J (unit_price _)
  have q := s.price_vel h
  have ey : E 3 = 0 := by
    dsimp [E, a]
    fin_cases i <;> norm_num <;> simp [s.edge_z, s.edge_x, s.Z3, s.X3]
  have g := s.air.g (s.cabin h)
  have dg {v} (hv : Price 0 v) : Price (-2 * s.p.cost) (difZ s.r.g u v) :=
    (g.hol.price_difZ_disc g.bound mem_disc_self hv).mono (by karith)
  have t : s.r.χ * s.warp a i i + 2 * (E 2) ^ 2 =
      s.r.χ * ((E ⬝ᵥ difZ s.r.g u (s.r.vel a) *ᵥ E) -
        2 * (E ⬝ᵥ difZ s.r.g u E *ᵥ s.r.vel a)) := by
    have e := s.edge_launch h.1 i ey
    rw [show (a.1, (0 : K)) = a from rfl] at e
    dsimp only at e
    rw [s.warp_diag h i]
    kring +merge [s.χ.ne_zero, e]
  rw [t]
  zprice [s.χ, p, q, dg q, dg p, s.room]

theorem slope_formula (z) :
    let a := s.r.star z
    s.slope a = s.r.χ * (s.warp a 0 0 - s.warp a 1 1) / 2 := by
  intro a
  have g : HasDifZ s.Γ a (0, 1) (s.warp a) :=
    (s.at_Γ (s.deck_star z)).hasDifZ _
  have d := (g.apply 0).apply 0
  have e := (g.apply 1).apply 1
  have ha : s.Γ a = 1 := s.Γ_star _
  have u : s.Γ a 0 0 + s.Γ a 1 1 ≠ 0 := by rw [ha]; norm_num
  refine (deriv_mul s.r.χ ((d.sub e).div (d.add e) u)).difZ.trans ?_
  rw [ha]; simp; kring +merge

theorem slope_bound (ha : a ∈ s.p.window s.y) :
    s.slope a ∈ Icc 0.95 1.05 := by
  let z := s.peg a.1
  have h : a ∈ disc s.p.broad (s.r.star z) := (s.window ha).star
  have g : s.Patch (s.r.star z) := s.star z
  have d : High 0 (s.slope a - s.slope (s.r.star z)) :=
    ((s.hol_slope g).price_sub_disc (fun _ hb => s.slope_price (s.patch_near g hb))
      (disc_anti (by karith [s.room]) h) mem_disc_self (mem_disc.mp h).price).high (by karith [s.room])
  have i := s.warp_diag_error z 0
  have j := s.warp_diag_error z 1
  rw [s.edge_z, s.Z2] at i
  rw [s.edge_x] at j
  have t := s.slope_formula z
  dsimp only at t
  kshore [speck d, speck i, speck j, t, s.X2_range * s.X2_range]

end Setup

/-! ## Polarization and primitive

Transport a two-by-two frame (column action); take initial condition
identity first, and postmultiply to choose an orthonormal frame.
Simultaneously integrate half of the inverse metric.
-/

abbrev Load (R : Type) := Coord R × Duo R × Duo R

def pack {R : Type} [Field R] (l : Launch R) : Load R := ((l, 0), 0, 1)

def speed {R : Type} [Field R] (Γ warp : Coord R → Duo R) (p : Load R) : Load R :=
  let g := (Γ p.1)⁻¹
  ((0, 1), (1 / 2 : R) • g, (-1 / 2 : R) • (g * warp p.1 * p.2.2))

namespace Kit
variable (m : Kit ℝ)

def carryReal (a : Coord ℝ) :=
  marchReal (speed m.screenReal m.warpReal) (pack a.1, a.2)

def polReal (a : Coord ℝ) :=
  (m.carryReal a).2.2 * Duo.unit (m.screenReal (a.1, 0))

end Kit

namespace Setup
open scoped KArith.Vector
variable [Zoom] [Loom] (s : Setup) {l : Launch K} {a : Coord K}

def carry (a : Coord K) : Load K :=
  march (speed s.Γ s.warp) (pack a.1, a.2)

def w (a : Coord K) := (s.carry a).2.1

def post (l) := Duo.unit (s.Γ (l, 0))

def pol (a : Coord K) := (s.carry a).2.2 * s.post a.1

theorem carry0 (l) : s.carry (l, 0) = pack l :=
  march_zero _ _

theorem pol0 (l) : s.pol (l, 0) = s.post l := by simp [pol, s.carry0, pack]

theorem w0 (l) : s.w (l, 0) = 0 := by simp [w, s.carry0, pack]

theorem pol_star (z) : s.pol (s.r.star z) = 1 := by
  rw [Kit.star, s.pol0, post, ← Kit.star, s.Γ_star, Duo.unit_one]

theorem tick (hl : l ∈ s.p.labels s.y) :
    Tick (20 * s.p.buffer) s.p.broad (speed s.Γ s.warp) (pack l) := by
  have h := s.patch (s.launch_window hl)
  have m : MapsTo Prod.fst (disc (20 * s.p.buffer) (pack l))
      (disc (20 * s.p.buffer) (l, 0)) :=
    fun _ hp => (mem_disc.mp hp).fst
  refine ⟨⟨by karith [s.room], ?_, ?_⟩, by karith [s.room]⟩
  · have g := (Duo.hol_inv.comp (s.hol_patch h) (s.maps_group h)).comp Hol.id.fst m
    have d := (s.hol_warp h).comp Hol.id.fst m
    exact (Hol.const _).pair (((Hol.const _).smul g).pair
      ((Hol.const _).smul ((g.mul d).mul Hol.id.snd.snd)))
  · intro p hp
    have t := s.patch_near h (m hp)
    have q : Price 0 p.2.2 := by
      rw [← sub_add_cancel p.2.2 (pack l).2.2]
      exact ((mem_disc.mp hp).snd.snd.price.mono (by karith [s.room])).add Price.one
    simp only [speed]
    refine Price.pair ((Price.zero.pair Price.one).mono (by karith [s.room])) ?_
    zprice [s.warp_price t, (s.fresh t).inv_price, q, s.room]

theorem hol_carry (ha : a ∈ s.p.window s.y) : Hol s.carry (disc s.p.broad a) := by
  apply ((s.tick ha.1).discHol ha.2).comp
    (((Hol.id.fst.pair (.const _)).pair (.const _)).pair Hol.id.snd)
  intro b hb
  rw [disc_prod]
  refine ⟨?_, (mem_disc.mp hb).snd⟩
  rw [pack, disc_prod, disc_prod]
  exact ⟨⟨(mem_disc.mp hb).fst, mem_disc_self⟩, mem_disc_self⟩

theorem has_carry (ha : a ∈ s.p.window s.y) :
    HasDifZ s.carry a (0, 1) (speed s.Γ s.warp (s.carry a)) := by
  have t := s.tick ha.1
  have e := HasDifZ.id (x := a) (v := (0, 1))
  have g : HasDifZ (fun b : Coord K => (pack b.1, b.2)) a (0, 1) (0, 1) :=
    ((e.fst.pair (.const _)).pair (.const _)).pair e.snd
  have d := g.comp ((t.discHol ha.2).at_disc mem_disc_self)
  rw [t.ode ha.2] at d
  exact d

theorem carry_price (ha : a ∈ s.p.window s.y) : Price 0 (s.carry a).2 := by
  rw [← sub_add_cancel (s.carry a).2 (pack a.1).2]
  exact (((s.tick ha.1).change ha.2).snd.price.mono (by karith [s.room])).add
    (Price.zero.pair Price.one)

theorem conserved {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {F : Coord K → B} (ha : a ∈ s.p.window s.y)
    (h : Hol F (disc s.p.broad (a.1, 0)))
    (d : ∀ x ∈ s.p.window s.y, difZ F x (0, 1) = 0) :
    F a = F (a.1, 0) :=
  holds h (fun _ hx => d _ ((s.window ha).launch.near hx)) ha.2

theorem clock (ha : a ∈ s.p.window s.y) : (s.carry a).1 = a := by
  have h := s.conserved ha ((s.hol_carry (s.launch_window ha.1)).fst.sub Hol.id) ?_
  · rw [s.carry0] at h
    exact sub_eq_zero.mp (h.trans (sub_self _))
  · intro x hx
    exact (((s.has_carry hx).fst.sub HasDifZ.id).difZ).trans (sub_self _)

theorem has_w (ha : a ∈ s.p.window s.y) :
    HasDifZ s.w a (0, 1) ((1 / 2 : K) • (s.Γ a)⁻¹) := by
  have h := (s.has_carry ha).snd.fst
  simp only [speed, s.clock ha] at h
  exact h

theorem hol_post (hl : l ∈ s.p.labels s.y) : Hol s.post (disc s.p.broad l) := by
  have h := s.patch (s.launch_window hl)
  apply (Duo.hol_unit.comp (s.hol_patch h) (s.maps_group h)).comp (Hol.id.pair (.const _))
  intro m hm
  rw [disc_prod]
  exact ⟨disc_anti (by karith [s.room]) hm, mem_disc_self⟩

theorem hol_pol (ha : a ∈ s.p.window s.y) : Hol s.pol (disc s.p.broad a) :=
  (s.hol_carry ha).snd.snd.mul ((s.hol_post ha.1).comp Hol.id.fst
    (fun _ hb => (mem_disc.mp hb).fst))

theorem hol_w (ha : a ∈ s.p.window s.y) : Hol s.w (disc s.p.broad a) :=
  (s.hol_carry ha).snd.fst

theorem pol_price (ha : a ∈ s.p.window s.y) : Price 0 (s.pol a) :=
  ((s.carry_price ha).snd.mul (s.fresh (s.patch (s.launch_window ha.1))).unit_price).mono
    (by karith)

theorem has_pol (ha : a ∈ s.p.window s.y) :
    HasDifZ s.pol a (0, 1) ((-1 / 2 : K) • ((s.Γ a)⁻¹ * s.warp a * s.pol a)) := by
  have h := ((HasDifZ.id (x := a) (v := (0, 1))).fst).comp ((s.hol_post ha.1).at_disc mem_disc_self)
  have g := (s.has_carry ha).snd.snd.mul h
  simp only [speed, s.clock ha, difZ_dir_zero, mul_zero, add_zero,
    smul_mul_assoc, mul_assoc] at g
  simp only [mul_assoc, pol]
  exact g

/-! ### Symmetry and orthonormality -/

section
variable {f : Coord K → Duo K}

omit [Loom] in
private theorem hol_trans {D} (h : Hol f D) : Hol (fun x => (f x)ᵀ) D :=
  h.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap

omit [Loom] in
private theorem has_trans {d v} (h : HasDifZ f a d v) :
    HasDifZ (fun x => (f x)ᵀ) a d vᵀ :=
  h.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap

end

theorem w_symm (ha : a ∈ s.p.window s.y) : (s.w a).IsSymm := by
  have h := s.hol_w (s.launch_window ha.1)
  apply sub_eq_zero.mp
  refine (s.conserved ha ((hol_trans h).sub h) ?_).trans (by simp [s.w0])
  intro x hx
  refine ((has_trans (s.has_w hx)).sub (s.has_w hx)).difZ.trans ?_
  rw [Matrix.transpose_smul, (s.fresh (s.patch hx)).symm.inv.eq, sub_self]

theorem warp_symm (ha : s.Deck a) : (s.warp a).IsSymm := by
  have h : HasDifZ s.Γ a (0, 1) (s.warp a) := (s.at_Γ ha).hasDifZ _
  exact ((has_trans h).congr ⟨_, fun _ hx => s.Γ_symm (s.near ha hx)⟩).uniq h

omit [Loom] in
private theorem balance {A W : Duo K} (h : Duo.Fresh A) (g : W.IsSymm)
    (P : Duo K) :
    let d := (-1 / 2 : K) • (A⁻¹ * W * P)
    (dᵀ * A + Pᵀ * W) * P + Pᵀ * A * d = 0 := by
  intro d
  have e : A * d = (-1 / 2 : K) • (W * P) := by
    unfold d
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc,
      Matrix.mul_nonsing_inv _ h.det.ne_zero.isUnit, one_mul]
  have t : dᵀ * A = (-1 / 2 : K) • (Pᵀ * W) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, h.symm.eq, g.eq] using
      congrArg Matrix.transpose e
  rw [t, add_mul, smul_mul_assoc, mul_assoc Pᵀ A, e, mul_smul_comm, mul_assoc]
  kmodule K

theorem orthogonal (ha : a ∈ s.p.window s.y) :
    (s.pol a)ᵀ * s.Γ a * s.pol a = 1 := by
  have b := s.launch_window ha.1
  have p := s.hol_pol b
  have g := (s.hol_patch (s.patch b)).mono (disc_anti (show _ ≤ s.p.broad by karith [s.room]))
  refine (s.conserved ha (((hol_trans p).mul g).mul p) ?_).trans ?_
  · intro x hx
    have d := s.has_pol hx
    exact (((has_trans d).mul ((s.at_Γ (s.deck hx)).hasDifZ _)).mul d).difZ.trans
      (balance (s.fresh (s.patch hx)) (s.warp_symm (s.deck hx)) _)
  · rw [s.pol0]
    exact (s.fresh (s.patch b)).basis

/-! ### Slides -/

theorem carry_slide (ha : a ∈ s.p.window s.y) (t z) :
    (s.carry (s.r.slide t z a)).2 = (s.carry a).2 := by
  let e : Load K := ((s.r.shift t z, 0), 0)
  have u : pack (s.r.slide t z a).1 = pack a.1 + e := by
    simp [pack, Kit.slide, e]
  have p : s.carry (s.r.slide t z a) = s.carry a + e := by
    unfold carry; rw [u]
    apply (s.tick ha.1).slide ha.2
    · rw [← u]; exact s.tick ((s.window ha).slide t z).1
    · intro v hv
      have h := s.patch_deck (s.patch_near (s.patch (s.launch_window ha.1)) (mem_disc.mp hv).fst)
      have i : (v + e).1 = s.r.slide t z v.1 := (s.slide_eq ..).symm
      have j : (v + e).2 = v.2 := add_zero _
      simp only [speed, i, j, s.Γ_slide h, s.warp_slide h]
  rw [p]; exact add_zero _

theorem pol_slide (ha : a ∈ s.p.window s.y) (t z) :
    s.pol (s.r.slide t z a) = s.pol a := by
  have e : s.Γ ((s.r.slide t z a).1, 0) = s.Γ (a.1, 0) :=
    s.Γ_slide (s.deck (s.launch_window ha.1)) t z
  rw [pol, s.carry_slide ha, post, e]
  rfl

/-! ### Rendering -/

namespace Signal
variable {s} {m} (h : s.Signal m) {x : Hy (Coord ℝ)}
include h

theorem carry (ha : a ∈ s.p.window s.y) (p : Reads a x) :
    Reads (s.carry a) (m.carryReal x) := by
  apply (s.tick ha.1).reads ha.2
  · intro v hv y q
    have d := s.patch_near (s.patch (s.launch_window ha.1)) (mem_disc.mp hv).fst
    have g := (h.screen (s.patch_deck d) q.fst).inv_mat (s.fresh d).det.ne_zero
    unfold speed
    zread [g, h.warp d q.fst, q]
    all_goals norm_num
  · unfold pack
    exact ((p.fst.pair .zero).pair (.pair .zero .one)).pair p.snd

theorem pol (ha : a ∈ s.p.window s.y) (p : Reads a x) :
    Reads (s.pol a) (m.polReal x) := by
  have d := s.launch_window ha.1
  exact (h.carry ha p).snd.snd.mul ((s.fresh (s.patch d)).read_unit
    (h.screen (s.deck d) (p.fst.pair .zero)))

end Signal
end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway
