module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Screen

/-!
# Aperture step

A small aperture in cartesian coordinates suffices for reading a thin
momentum slit, including its whole required inset.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast]

open Head Lyre Pole E.Ark

namespace Screen

variable [Zoom] {i : Issue} (x : Screen i)

/-- Transverse boost. -/
def stretch : Pole.Mat := Matrix.diagonal x.v.stretch

def raise (z : K4) (pc : K4) : K4 :=
  (x.p.jac z)ᵀ *ᵥ pc

namespace Bright

variable [Pen.Press] [Flute] {x} (a : x.Bright)

omit [Pen.Press] [Flute] in
theorem jac_stretch (x : Screen i) (z : K4) :
    x.p.jac z = x.J z * x.stretch :=
  rfl

include a

theorem raised {z} (hz : z ∈ x.s.D) (pc) :
    x.p.plate.launch (z, x.raise z pc) = (x.p.hit z,pc) := by
  refine Prod.ext rfl ?_
  change (x.p.jac z)⁻¹ᵀ *ᵥ ((x.p.jac z)ᵀ *ᵥ pc) = pc
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (a.jac_det hz)),
    Matrix.transpose_one, Matrix.one_mulVec]

theorem stretch_price (j : Fin 4) :
    ExactPrice (if j = 0 then 2*x.A else if j = 3 then 0 else x.A) (x.v.stretch j) := by
  have e : ExactPrice x.A x.v.beta := a.gallery.beta
  fin_cases j
  · change ExactPrice (2*x.A) (x.v.beta^2)
    simpa using e.pow 2
  · exact e
  · exact e
  · exact ExactPrice.one

theorem J_width {z} (hz : z ∈ x.s.D) :
    Hol x.J (box x.width z) := by
  have h : x.stretch.det ≠ 0 := by
    have := a.jac_det hz
    rw [jac_stretch, Matrix.det_mul] at this
    exact right_ne_zero_of_mul this
  have j := a.room.jac hz
  rw [a.cost] at j
  have j' := j.matMulZ (.const x.stretch⁻¹)
  simpa only [jac_stretch, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    mul_one] using j'

theorem stable {z} (hz : z ∈ x.s.D) : box x.width z ⊆ x.s.D := by
  rw [← a.cost]
  exact x.p.r.stable hz

theorem gap {y z} (h : y ∈ box (Curtain.narrow i.menu i.y.f) z) (j) :
    Price (x.width j + x.s.N / 5) ((y : K4) j - z j) := by
  apply (h j).price.mono
  change bands x.A _ j + _ ≤ if j = 0 then -x.A else _
  rw [← a.tariff]
  have n := a.dilation
  have m := a.good.tariff
  have mp := m.N_pos
  have m1 := m.w_lt_h
  have m2 := m.hN
  fin_cases j <;> simp [bands] <;> linarith

theorem stable_narrow {z} (hz : z ∈ x.s.D) :
    box (Curtain.narrow i.menu i.y.f) z ⊆ x.s.D :=
  (box_anti a.width_le_narrow).trans (a.stable hz)

theorem hit_width {z} (hz : z ∈ x.s.D) : Hol x.p.hit (box x.width z) := by
  rw [a.hit]
  apply (a.gallery.hit _ (a.sub hz)).mono
  apply box_anti
  have e : x.full.g = x.s.g := by rw [a.scene]; rfl
  change _ ≤ bands x.A (Lyre.tariff i.menu i.y.f).w
  rw [e,← a.tariff]
  intro j
  have t := a.good.tariff
  fin_cases j
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact (t.g_lt_p.trans t.p_lt_w).le

theorem close [ArcTheory] {z z'} (hz : z ∈ x.s.D) (h : z' ∈ box (Curtain.narrow i.menu i.y.f) z) :
    Price (x.s.N/10) (x.p.hit z' - x.p.hit z) ∧
      Price (x.s.N/10) ((x.J z')⁻¹ - (x.J z)⁻¹) := by
  have w := box_anti a.width_le_narrow h
  have hz' := a.stable hz w
  have t := a.good.tariff
  have n := t.N_pos
  constructor
  · have m := ((a.hit_width hz).sub (.const _)).price_sub_box (fun _ => a.motion hz)
      w mem_box_self (a.gap h)
    rw [sub_self, sub_zero] at m
    exact m.mono (by linarith)
  have m := (a.J_width hz).price_sub_box (fun _ h => a.J_price (a.stable hz h))
      w mem_box_self (a.gap h)
  have d := (((a.Ji_price hz').matMul m).matMul (a.Ji_price hz)).neg
  rw [mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (a.J_ne hz')),
    sub_mul, one_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (a.J_ne hz)),
    mul_one, neg_sub] at d
  exact d.mono (by
    linarith [t.g_lt_p,t.p_lt_w,t.w_lt_h,t.hN,t.g_pos])

theorem det_arc [ArcTheory] {z} (hz : z ∈ x.s.D) :
    Hol (fun u => (x.J u).det⁻¹) (box (Curtain.narrow i.menu i.y.f) z) := by
  have g := (a.J_width hz).detZ
  intro y ay ym
  apply (g.arc ay fun _ h => box_anti a.width_le_narrow (ym h)).inv_of_price_sub
    (p := 4*x.s.g)
  · have d {t} (ht : t ∈ delta) : Price (4*x.s.g) ((x.J (y t)).det - (x.J z).det) :=
      (g.price_sub_box (fun _ h => (a.J_price (a.stable hz h)).detZ)
        (box_anti a.width_le_narrow (ym ht)) mem_box_self (a.gap (ym ht))).mono (by
          have t := a.good.tariff
          norm_num
          linarith [t.g_lt_p,t.p_lt_w,t.w_lt_h,t.hN,t.g_pos])
    exact fun _ ht => by simpa using (d ht).sub (d zero_mem_delta)
  · have h := a.stable_narrow hz (ym zero_mem_delta)
    have u := (a.Ji_price h).detZ
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at u
    norm_num at u
    zprice [u,a.J_ne h]

theorem inv_arc [ArcTheory] {z} (hz : z ∈ x.s.D) :
    Hol (fun u => (x.p.jac u)⁻¹) (box (Curtain.narrow i.menu i.y.f) z) := by
  simp only [jac_stretch, Matrix.mul_inv_rev]
  exact (Hol.const _).matMulZ
    (((a.J_width hz).mono (box_anti a.width_le_narrow)).matrix_inv_of_holZ (a.det_arc hz))

variable {d : Slit} (hN : d.N = x.s.N) (hA : d.A = x.A)
include hN hA

theorem peel {u pc : K4} (hu : u ∈ d.thin (x.raise d.z pc)) :
    ∃ v : K4, Price (x.s.N/4) v ∧ u = x.stretchᵀ *ᵥ ((x.J d.z)ᵀ *ᵥ pc + v) := by
  refine ⟨fun j => (x.v.stretch j)⁻¹ * (u j - x.raise d.z pc j), fun j => ?_, ?_⟩
  · have e := (hu j).price
    rw [Slit.uFee,hA,hN] at e
    simpa using (a.stretch_price j).inv.price.mul e
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← jac_stretch,
    ← raise]
  ext j
  rw [Pi.add_apply, Screen.stretch, Matrix.diagonal_transpose, Matrix.mulVec_diagonal,
    mul_inv_cancel_left₀ (a.stretch_price j).ne_zero, add_sub_cancel]

omit hN hA in
theorem lower {z} (hz : z ∈ x.s.D) (w : K4) :
    (x.p.jac z)⁻¹ᵀ *ᵥ (x.stretchᵀ *ᵥ w) = (x.J z)⁻¹ᵀ *ᵥ w := by
  have e : x.stretch = (x.J z)⁻¹ * x.p.jac z := by
    rw [jac_stretch, ← mul_assoc, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (a.J_ne hz)), one_mul]
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, e, mul_assoc, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (a.jac_det hz)), mul_one]

omit [Request] [Design] [Forecast] [Pen.Press] [Flute] a hN hA in
private theorem trans {r} {M : Pole.Mat} (p : Price r M) : Price r Mᵀ :=
  fun i j => p j i

variable (hz : d.z ∈ x.s.D) (hQ : d.Q ≤ x.A) {pc : K4} (pc_price : Plain i.y pc)
include hz hQ pc_price

theorem momentum [ArcTheory] {z} (hx : z ∈ d.room) {u} (hu : u ∈ d.thin (x.raise d.z pc)) :
    High x.s.h ((x.p.jac z)⁻¹ᵀ *ᵥ u - pc) := by
  have zD := x.p.r.stable hz (a.slit_room hN hQ hx)
  have inv := (a.close hz (a.slit_width hN hQ hx)).2
  obtain ⟨v,p,rfl⟩ := a.peel hN hA hu
  rw [a.lower zD, Matrix.mulVec_add, add_sub_right_comm]
  have g := a.good.tariff
  have pf : Price (-x.s.g) pc := pc_price.1.mono (by
    rw [a.tariff]
    change -(i.y.f * (db i.menu * c 8.5)) ≤ _
    eprice [i.y.pos])
  have gp := g.g_pos
  have gh := g.g_lt_p.trans (g.p_lt_w.trans g.w_lt_h)
  have hN := g.hN
  apply High.add
  · have e := ((trans inv).mulVec ((trans (a.J_price hz)).mulVec pf))
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec pc ((x.J d.z)⁻¹ᵀ),
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (a.J_ne hz)),
      Matrix.transpose_one, Matrix.one_mulVec] at e
    exact e.high (by linarith)
  · exact ((trans (a.Ji_price zD)).mulVec p).high (by linarith)

omit hA pc_price in
theorem hol [ArcTheory] (u) : Hol x.p.plate.launch (d.inset u) := by
  intro y ay ym
  have z : Set.MapsTo (fun t => (y t).1) delta (box (Curtain.narrow i.menu i.y.f) d.z) :=
    fun _ h => a.slit_width hN hQ (ym h).1
  refine ⟨(a.hit_width hz).arc ay.fst fun _ h => box_anti a.width_le_narrow (z h), ?_⟩
  exact (Arc.mulVecZ (fun i j => ((a.inv_arc hz).arc ay.fst z) j i) ay.snd)

theorem aperture [ArcTheory] :
    Set.MapsTo x.p.plate.launch (d.inset (x.raise d.z pc))
      (disc x.s.h (x.p.hit d.z, pc)) := by
  rintro ⟨z,u⟩ ⟨hx,hu⟩
  have t := a.good.tariff
  have hh : High x.s.h (x.p.hit z - x.p.hit d.z) :=
    (a.close hz (a.slit_width hN hQ hx)).1.high (by linarith [t.h_pos,t.hN])
  have hp := a.momentum hN hA hz hQ pc_price hx hu
  exact high_prod_iff.mpr ⟨hh,hp⟩

end Bright
end Screen

namespace Booth

variable [Zoom] [Pen.Press] [Flute] [E.Size]
variable {m : Menu} (b : Booth m) {h} (p : Podium b.y h)

/-- Permission at one angle, in terms of an aperture in cartesian coordinates. -/
structure OpenAt (z pc : K4) : Prop where
  region : disc p.s.h (p.hit z,pc) ⊆ b.Ω
  χ : ∀ w ∈ disc p.s.h (p.hit z,pc), (b.stove.dev p.σ).χ w = 1
  ether {f} : b.hearth.ether f → Hol (f p.σ) (disc p.s.h (p.hit z,pc))

variable {i : Issue} {B : Booth i.menu} {k : Hue i.menu}
variable {p : Podium B.y k}

theorem read [ArcTheory] (e : EChi) (L : KC)
    (a : (Screen.mk (i := i) e k B.y L p).Bright)
    {d : Slit} (hN : d.N = p.s.N) (hA : d.A = dilation i.menu i.y.f)
    (hz : d.z ∈ p.s.D) (hQ : d.Q ≤ dilation i.menu i.y.f)
    {pc : K4} (price : Plain i.y pc) (m : B.OpenAt p d.z pc)
    {g : Ticket i.menu 24} {J Y q} (v : B.Viewed p g J Y q) :
    p.Outlook B.post g J Y d ((p.jac d.z)ᵀ *ᵥ pc) (q.2 p.σ (p.hit d.z, pc)) := by
  let x : Screen i := ⟨e,k,B.y,L,p⟩
  have A := a.aperture hN hA hz hQ price
  have gate : B.Lens p d (x.raise d.z pc) := {
    plate := a.plate hz hN hQ
    room := ⟨d.z,hz,a.slit_room hN hQ⟩
    Ω := fun _ h => m.region (A h)
    χ := fun h => m.χ _ (A h)
    ether := fun h => (m.ether h).comp (a.hol hN hz hQ _) A }
  have u := v rfl d _ gate
  have pos : p.phase d (x.raise d.z pc) = (p.hit d.z, pc) := a.raised hz pc
  rw [pos] at u
  exact u

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
