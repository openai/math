module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Mirror.Mirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylAxis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Reversing a branch of the arch

We want to turn the ascent into a descending shot, to compare the two
targets at a precision finer than any of the round-profile errors.
The general mirror calculation handles the evolution, and we identify
the new seed explicitly here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Mirror

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped KArith KArith.Vector

open ZoomCalc DSL AxK Geod Filter Matrix
open Alloy (west)
open ZoomCalc.Cart (size)

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring
set_option linter.unusedSectionVars false

variable [Zoom]

abbrev bil (g : Mat4 K) (v w : K4) : K := Geod.bil g v w

/-- Coarse signs near the arch. -/
structure Signs (g : Mat4 K) : Prop where
  time : bil g dt dt ≤ -0.2
  spatial (v) : v 0 = 0 → (v ⬝ᵥ v) / 2 ≤ bil g v v
  bound (v w) : v ⬝ᵥ v ≤ 1 → w ⬝ᵥ w ≤ 1 → |bil g v w| ≤ 10

variable [ArcTheory] [AxK.Theory]

theorem flip {g : Mat4 K} (h : g.IsSymm) (x y : K4) :
    bil g x y = bil g y x := by
  unfold bil Geod.bil
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

theorem gram_nonzero {g : Background K} {x : K4} (h : Signs (g x))
    (hs : (g x).IsSymm) (hx : cylrad x ≠ 0) : (gram g x).det ≠ 0 := by
  have e (i j : Fin 2) :
      gram g x i j = bil (g x) (generator i x) (generator j x) := by
    have m (k : Fin 2) (l) : M x l k = generator k x l := by
      fin_cases k <;> simp [M, generator]
    rw [gram, dual, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, m]
    rfl
  have a : axis x ⬝ᵥ axis x = cylrad x ^ 2 := by
    rw [cylrad_sq]
    simp [axis, dotProduct, Fin.sum_univ_four, vec4]
    karith
  have b := h.spatial (axis x) rfl
  rw [a] at b
  rw [det_fin_two, e, e, e, e]
  change bil _ dt dt * bil _ (axis x) (axis x) - bil _ dt (axis x) * bil _ (axis x) dt ≠ 0
  rw [flip hs (axis x) dt]
  apply ne_of_lt
  refine sub_neg.mpr (lt_of_lt_of_le ?_ (mul_self_nonneg _))
  exact mul_neg_of_neg_of_pos (by karith [h.time]) (by karith [b,sq_pos_of_ne_zero hx])

theorem neighbor {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x : A} {f : A → K} (h : HolAt f x) {r : K} (hr : 0 < r) :
    ∀ᶠ y in nhdsZ x, |f y - f x| < r := by
  apply h.contAtZ.tendsto.eventually (p := fun a => |a - f x| < r)
  obtain ⟨p,hp⟩ := exists_mon_lt hr
  filter_upwards [disc_mem_nhdsZ p] with a ha
  exact (High.abs_lt_mon ha).trans hp

theorem neighbor_ne {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x : A} {f : A → K} (h : HolAt f x) (hx : f x ≠ 0) :
    ∀ᶠ y in nhdsZ x, f y ≠ 0 := by
  filter_upwards [neighbor h (abs_pos.mpr hx)] with y hy e
  rw [e, zero_sub, abs_neg] at hy
  exact lt_irrefl _ hy

theorem srad_hol {x : K4} (h : srad x ≠ 0) : HolAt srad x :=
  let ⟨_,h⟩ := exists_low h
  (hol_srad h).at_disc mem_disc_self

@[simp] theorem band_act {x : K4} {a : Pair} :
    act a x ∈ Round.band ↔ x ∈ Round.band := by
  unfold Round.band
  simp only [Set.mem_ofPred_eq, act_eq, srad_shiftT, srad_rot]

variable [IntegrationTheory] [GenericTheory] [SolveTheory] [TransferTheory] [FilterTheory]
variable [Cal.ZoomTheory]

theorem clear_of_Z {g : Background K}
    (breath : Breathes g Round.band)
    (toric : ∀ x ∈ Round.band, ToricAt g x)
    (symm : ∀ x ∈ Round.band, (g x).IsSymm)
    (signs : ∀ x ∈ Round.band, Signs (g x))
    {x : K4} (h : |srad x - 3| ≤ 0.001) (det : (g x).det ≠ 0)
    (hx : cylrad x ≠ 0) (twist : Ell.Orbit.Z g x = 0) :
    Clear g x := by
  have pt {x : K4} (h : x ∈ Round.band) (det : (g x).det ≠ 0)
      (hx : cylrad x ≠ 0) : Point g x :=
    { regular := det
      symm := symm x h
      gram_ne := gram_nonzero (signs x h) (symm x h) hx
      hol_after := fun _ => breath.atZ (band_act.mpr h)
      equiv := by
        intro a
        have hb : rot (a 1) x ∈ Round.band := by
          change |_-3| ≤ _
          rw [srad_rot]
          exact h
        rw [act_eq, (toric _ hb).time]
        exact (toric x h).axial _ }
  have band : x ∈ Round.band := h.trans (by karith)
  refine clear (pt band det hx) ?_ hx (fun a => (mul_eq_zero.mp
    (show EE.Spot.vol g x * _ = 0 from congrFun twist a)).resolve_left (Cal.rt_ne det))
  obtain ⟨_,hxe⟩ := exists_low hx
  filter_upwards [
    neighbor_ne ((hol_cylrad hxe).at_disc mem_disc_self) hx,
    neighbor_ne (breath.atZ band).detZ det,
    neighbor (srad_hol (x := x) (by karith [abs_le.mp h])) (r := 0.001) (by karith)]
      with y hy hd he
  exact pt (abs_le.mpr ⟨by karith [abs_lt.mp he,abs_le.mp h],
    by karith [abs_lt.mp he,abs_le.mp h]⟩) hd hy

/-! ## The new seed -/

theorem b_add (g : Mat4 K) (v x y : K4) :
    bil g v (x+y) = bil g v x + bil g v y := by
  unfold bil Geod.bil
  rw [mulVec_add, dotProduct_add]

theorem b_add' (g : Mat4 K) (v x y : K4) :
    bil g (v+x) y = bil g v y + bil g x y :=
  add_dotProduct ..

theorem b_smul (g : Mat4 K) (v x : K4) (r : K) :
    bil g v (r • x) = r * bil g v x := by
  unfold bil Geod.bil
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem b_smul' (g : Mat4 K) (v x : K4) (r : K) :
    bil g (r • v) x = r * bil g v x :=
  smul_dotProduct ..

theorem west_unit : (west : K4) ⬝ᵥ west = 1 := by
  simp [west, dotProduct, Fin.sum_univ_four, vec4]

theorem Signs.west_pos {g : Mat4 K} (h : Signs g) :
    0.5 ≤ bil g west west := by
  have e := h.spatial west rfl
  rw [west_unit] at e
  karith [e]

theorem correction {g : Mat4 K} (h : Signs g) (symm : g.IsSymm)
    {n v w : K4} (unit : n ⬝ᵥ n ≤ 1)
    {a b d : K} (decomp : w = v + a • dt + b • west + d • n)
    (hd : |d| ≤ 1e-8)
    (t : bil g dt w = bil g dt v)
    (s : bil g west w = bil g west v) :
    |a| ≤ 0.001 := by
  have tu : dt ⬝ᵥ dt ≤ 1 := by rw [dt_dotProduct,dt_zero]
  let D := bil g dt west ^ 2 - bil g dt dt * bil g west west
  have lb : 0.1 ≤ D := by
    unfold D
    karith [h.time,h.west_pos,h.time * h.west_pos,sq_nonneg (bil g dt west)]
  have e : a * D = d * (bil g west west * bil g dt n - bil g dt west * bil g west n) := by
    rw [decomp] at t s
    simp only [b_add, b_smul, flip symm west dt] at t s
    unfold D
    karith [t * bil g west west,s * bil g dt west]
  have m : |a| * 0.1 ≤ 1e-8 * (10*10+10*10) := by
    apply (mul_le_mul_of_nonneg_left (lb.trans (le_abs_self D)) (abs_nonneg _)).trans
    rw [← abs_mul, e, abs_mul]
    apply mul_le_mul hd _ (abs_nonneg _) (by karith)
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul (h.bound _ _ west_unit.le west_unit.le)
        (h.bound _ _ tu unit) (abs_nonneg _) (by karith))
      (mul_le_mul (h.bound _ _ tu west_unit.le)
        (h.bound _ _ west_unit.le unit) (abs_nonneg _) (by karith))
  karith [m]

theorem west_uniqueness {g : Mat4 K} (h : Signs g) (symm : g.IsSymm)
    {v w : K4} {a : K} (step : v = w + a • west)
    (nv : bil g v v = 0) (nw : bil g w w = 0)
    (pv : 0 ≤ bil g west v) (pw : 0 ≤ bil g west w) :
    v = w := by
  have m : a * (bil g west v + bil g west w) = 0 := by
    rw [step] at nv ⊢
    simp only [b_add, b_add', b_smul, b_smul', flip symm w west] at nv ⊢
    karith [nv,nw]
  have z : a = 0 := by
    rcases mul_eq_zero.mp m with u|u
    · exact u
    · have p := add_eq_zero_iff_of_nonneg pv pw |>.mp u
      have q := p.left
      rw [step,b_add,b_smul,p.right,zero_add] at q
      exact (mul_eq_zero.mp q).resolve_right (by karith [h.west_pos])
  rw [step, z, zero_smul, add_zero]

theorem west_aim {f : Alloy K} {p : Turn K}
    (h : Signs (f.g (f.point p))) (symm : (f.g (f.point p)).IsSymm) :
    0 ≤ bil (f.g (f.point p)) west (f.aim p) := by
  let g := f.g (f.point p)
  let v := f.poiseWith K.sqrt p
  let b := bil g v west
  let a := bil g west west
  let d := b^2 - a * bil g v v
  have ha : a ≠ 0 := by karith [show 0.5 ≤ a from h.west_pos]
  change 0 ≤ bil g west (v + ((-b + K.sqrt d) / a) • west)
  rw [b_add, b_smul, flip symm west v, div_mul_cancel₀ _ ha]
  karith [K.sqrt_nonneg d]

variable {g : Background K} {x : K4}

def opposite (g : Background K) (x v : K4) : K4 :=
  -(reflectM g x *ᵥ v)

theorem vertical (p : Point g x) (v : K4) (a : Pair) :
    bil (g x) (M x *ᵥ a) (opposite g x v) = bil (g x) (M x *ᵥ a) v := by
  have e := p.reflect_apply 0 a
  rw [zero_add, mulVec_zero, sub_zero, zero_sub] at e
  unfold bil Geod.bil opposite
  rw [mulVec_neg, dotProduct_neg, mulVec_mulVec, p.adjoint, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, e,
    neg_dotProduct, neg_neg]

theorem vertical_pair (p : Point g x) (cyl : cylrad x ≠ 0) (hx : x 2 = 0) (v : K4) :
    bil (g x) dt (opposite g x v) = bil (g x) dt v ∧
    bil (g x) west (opposite g x v) = bil (g x) west v := by
  constructor
  · simpa only [M_apply, cons_val_zero, cons_val_one, one_smul, zero_smul, add_zero]
      using vertical p v ![1,0]
  have hm : 0 < x 1 ^ 2 := by
    have h := sq_pos_of_ne_zero cyl
    simpa [cylrad_sq,hx] using h
  have e : axis x = (-x 1) • west := by
    ext i
    fin_cases i <;> simp [axis,west,vec4,hx]
  have h := vertical p v ![0,1]
  simp only [M_apply, cons_val_zero, cons_val_one, one_smul, zero_smul,
    zero_add, e, b_smul'] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (sq_pos_iff.mp hm)) h

theorem opposite_phase (p : Point g x) (v : K4) :
    reflected g ((x, -(g x *ᵥ v)), 0) = (x, g x *ᵥ opposite g x v) := by
  simp only [reflected, act_zero, rotator_zero, Matrix.one_mul, opposite, mulVec_neg,
    mulVec_mulVec, p.adjoint]

theorem plus_energy (p : Point g x) (v : K4) :
    energy g (x,g x *ᵥ v) = -(bil (g x) v v)/2 := by
  unfold energy Geod.vel
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.regular), one_mulVec,
    dotProduct_neg, dotProduct_comm]
  rfl

theorem null_velocity (p : Point g x) (v : K4) (h : energy g (x,-(g x *ᵥ v)) = 0) :
    bil (g x) v v = 0 := by
  unfold energy Geod.vel at h
  rw [mulVec_neg,neg_neg,mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.regular),
    one_mulVec,neg_dotProduct,dotProduct_comm] at h
  change -bil (g x) v v /2 = 0 at h
  karith [h]

theorem opposite_null (p : Point g x) (v : K4) (h : energy g (x,-(g x *ᵥ v)) = 0) :
    bil (g x) (opposite g x v) (opposite g x v) = 0 := by
  rw [← p.energy_eq (z := ((x, -(g x *ᵥ v)),0)),
    opposite_phase p v, plus_energy p] at h
  karith [h]

theorem aim_form (f : Alloy K) (p : Turn K) :
    f.aim p = K.sqrt 27 • dt + (f.S*p.2.2) • Arch.radial p.1 + f.amount p • west := by
  rw [show K.sqrt 27 • dt = vec4 (K.sqrt 27) 0 0 0 from by
    ext i
    fin_cases i <;> simp [dt,vec4]]
  rfl

theorem point_second (f : Alloy K) (p : Turn K) : f.point p 2 = 0 := by
  simp [Alloy.point,Alloy.pointWith,radialWith,vec4]

theorem shift (hx : x 2 = 0) (v n : K4) (l r s : K)
    (e : v = l • dt + r • n + s • west) :
    ∃ a b : K, opposite g x v = v + a • dt + b • west + (-2*r) • n := by
  have ew : axis x = (-x 1) • west := by
    ext i
    fin_cases i <;> simp [axis,west,vec4,hx]
  let c := slope g x *ᵥ v
  refine ⟨-2*l-c 0,-2*s+x 1*c 1,?_⟩
  rw [opposite,reflectM,add_mulVec,one_mulVec,←mulVec_mulVec]
  change -(v + M x *ᵥ c) = _
  rw [M_apply,ew]
  kmodule K [e]

/-- Reverse the turn velocity, normalizing with factor r. -/
def altered (p : Turn K) (r : K) : Turn K :=
  (p.1,p.2.1,-(p.2.2/r))

abbrev units : Set K := Set.Icc 0.999 1.001

theorem scale_factor (a : K) (ha : |a| ≤ 0.001) :
    ∃ r ∈ units, r * K.sqrt 27 = K.sqrt 27 + a := by
  have q : 1 < K.sqrt 27 := by
    rw [←not_le,K.sqrt_le_left zero_le_one]
    karith
  have pos : 0 < K.sqrt 27 := zero_lt_one.trans q
  exact ⟨_,⟨(le_div_iff₀ pos).mpr (by karith [abs_le.mp ha,q]),
    (div_le_iff₀ pos).mpr (by karith [abs_le.mp ha,q])⟩,div_mul_cancel₀ _ pos.ne'⟩

theorem unit_pos {r : K} (h : r ∈ units) : 0 < r := by karith [h.1]

/-- Reflect a turn velocity, then remove a factor r to restore the
normalization. This gives another turn velocity. -/
theorem seed_reversed (f : Alloy K) (p : Turn K)
    (pt : Point f.g (f.point p))
    (cyl : cylrad (f.point p) ≠ 0)
    (signs : Signs (f.g (f.point p)))
    (u : Arch.radial p.1 ⬝ᵥ Arch.radial p.1 ≤ 1)
    (slow : |-2 * (f.S * p.2.2)| ≤ 1e-8)
    (null : energy f.g (f.seed p) = 0)
    (shifted : ∀ r ∈ units, energy f.g (f.seed (altered p r)) = 0) :
    ∃ r ∈ units, reflected f.g (f.seed p, 0) =
      Round.rescale (-r) (f.seed (altered p r)) := by
  have ⟨t,s⟩ := vertical_pair pt cyl (point_second f p) (f.aim p)
  obtain ⟨a,b,e⟩ := shift (g := f.g) (point_second f p) _ _ _ _ _ (aim_form f p)
  obtain ⟨r,hr,er⟩ := scale_factor a (correction signs pt.symm u e slow t s)
  have pos := unit_pos hr
  let q := altered p r
  have k : opposite f.g (f.point p) (f.aim p) = r • f.aim q := by
    refine west_uniqueness signs pt.symm (a := f.amount p + b - r*f.amount q)
      ?_ (opposite_null pt _ null) ?_ ?_ ?_
    · rw [e,aim_form,aim_form,show q.1 = p.1 from rfl]
      have z : r * (f.S * q.2.2) = -(f.S*p.2.2) := by
        change r * (f.S * (-(p.2.2/r))) = _
        karith [div_mul_cancel₀ p.2.2 pos.ne' * f.S]
      kmodule K [er * dt, z * Arch.radial p.1]
    · rw [b_smul',b_smul,null_velocity pt (f.aim q) (shifted r hr),mul_zero,mul_zero]
    · rw [s]
      exact west_aim signs pt.symm
    · rw [b_smul]
      exact mul_nonneg pos.le (west_aim (f := f) (p := q) signs pt.symm)
  refine ⟨r,hr,(opposite_phase pt (f.aim p)).trans ?_⟩
  change _ = (f.point p, (-r) • (-(f.g (f.point p) *ᵥ f.aim q)))
  rw [k,mulVec_smul,neg_smul,smul_neg,neg_neg]

/-! ## Retracing -/

theorem crown_unit : Arch.radial crown ⬝ᵥ Arch.radial crown = 1 := by
  have e : crown^2 = 1 - 0.08^2 := K.sq_sqrt (by karith)
  have f : pitchWith K.sqrt crown ^ 2 = 1-crown^2 :=
    K.sq_sqrt (by karith [e])
  simp [Arch.radial,radialWith,dotProduct,Fin.sum_univ_four,vec4]
  karith [f]

theorem off_axis {x : K4} (h : |srad x - 3| ≤ 0.001) (lo : 0 ≤ lat x)
    (hi : lat x ≤ 0.997) : cylrad x ≠ 0 := by
  intro e
  have sq := srad_sq' x
  rw [e] at sq
  have pos : 0 < srad x := by karith [abs_le.mp h]
  rw [lat,le_div_iff₀ pos,zero_mul] at lo
  rw [lat,div_le_iff₀ pos] at hi
  have u : x 3 < srad x := by karith [hi,pos]
  karith [pow_lt_pow_left₀ u lo (show (2 : ℕ) ≠ 0 by decide),sq]

variable [Request] [Design] [Block] {f : Forge K}

theorem dial_limits (draw : f.Drawn) :
    |f.dial.1.1 + 1.570796326795| ≤ 1e-9 ∧
    |f.dial.1.2 - 1.570796326795| ≤ 1e-9 ∧
    |f.core.2.2| ≤ 1e-9 := by
  have h := draw.box
  rw [Dial.box,Set.mem_ofPred_eq,size_pair_le,size_pair_le,size_pair_le] at h
  simp only [Prod.fst_sub,Prod.snd_sub,Dial.center,Cart.size_k,
    sub_neg_eq_add,sub_zero] at h
  exact ⟨h.1.1,h.1.2,h.2.2⟩

variable {dw : ℝ}

theorem zero_in_span (tiny : f.Tiny dw) (draw : f.Drawn) : 0 ∈ f.span :=
  have toe : 0 ≤ f.toe := pow_nonneg tiny.d_pos.le _
  let ⟨a,b,_⟩ := dial_limits draw
  ⟨by karith [abs_le.mp a,toe], by karith [abs_le.mp b,toe]⟩

theorem altered_seed (draw : f.Drawn) (r : K) (hr : r ∈ units) :
    Round.Seed f.S f.g (f.seed (altered f.core r)) := by
  have pos := unit_pos hr
  refine (draw.seeds (-(f.core.2.2/r)) ?_).1
  rw [abs_neg,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  karith [hr.1,(dial_limits draw).2.2]

@[simp] theorem meridian_act (x : K4) (a : Pair) :
    f.meridian (act a x) = f.meridian x := by
  simp only [Forge.meridian,lat,Round.R,act_eq,srad_shiftT,srad_rot]
  rfl

theorem retrace [ActionAPI] (prime : f.Primed dw) (draw : f.Drawn)
    (signs : ∀ x ∈ Round.band, Signs (f.g x))
    (twist : ∀ t ∈ f.span, t ≤ 0 → Ell.Orbit.Z f.g (f.pos f.core t) = 0) :
    f.Mirror := by
  obtain ⟨E,C,_,_,prof,serv⟩ := prime.supply
  have ms : 0 ≤ f.m := prof.m_pos.le
  have zero := zero_in_span prime.toTiny draw
  have band t ht : f.pos f.core t ∈ Round.band := (draw.path t ht).frame.band.trans (by karith)
  have cyl t ht : cylrad (f.pos f.core t) ≠ 0 :=
    let tr := draw.path t ht
    off_axis tr.frame.band ((pow_nonneg ms _).trans tr.y_range.1) tr.y_range.2
  have good t ht h : Clear f.g (f.pos f.core t) :=
    let tr := draw.path t ht
    clear_of_Z prof.breathes prime.toric prof.symm signs tr.frame.band tr.frame.regular
      (cyl t ht) (twist t ht h)
  have slow : |-2 * (f.S * f.core.2.2)| ≤ 1e-8 := by
    have s0 := (pow_nonneg ms _).trans prof.s_lo
    have s1 := prof.s_hi.trans (pow_le_one₀ ms (prof.loss_lo.trans prof.loss_hi))
    rw [abs_mul,abs_mul,abs_of_nonneg s0,abs_neg,abs_of_pos (by karith : (0 : K) < 2)]
    karith [mul_le_mul s1 (dial_limits draw).2.2 (abs_nonneg _) zero_le_one]
  have eq : f.ray f.core 0 = f.seed f.core := sail_zero _ _
  have e : f.point f.core = f.pos f.core 0 := congrArg Prod.fst eq.symm
  obtain ⟨r,hr,key⟩ := seed_reversed f.toAlloy f.core
    (by rw [e]; exact (good 0 zero le_rfl).point) (by rw [e]; exact cyl 0 zero)
    (by rw [e]; exact signs _ (band 0 zero)) crown_unit.le slow
    (by rw [←eq]; exact (draw.path 0 zero).frame.null)
    (fun r hr => (altered_seed draw r hr).null)
  refine ⟨r,hr,fun t ht h => ?_⟩
  have seg : Set.uIcc 0 t ⊆ f.span := Set.ordConnected_Icc.uIcc_subset zero ht
  have hr0 := unit_pos hr
  have time : |-t*r| ≤ 4 := by
    rw [abs_mul,abs_neg,abs_of_pos hr0]
    exact (mul_le_mul (draw.path t ht).time hr.2 hr0.le (by karith)).trans (by karith)
  have fuel := (serv.fuel (altered_seed draw r hr) time).1
  have n := neg_ne_zero.mpr hr0.ne'
  have reach := fuel.reach _ n
  have scale := fuel.scale _ n
  rw [show -t*r / -r = t from (div_eq_iff n).mpr (by karith), ←key] at reach scale
  obtain ⟨a,ha⟩ := mirror prof.breathes (draw.path t ht).reaches reach
    (fun u hu _ => band_act.mpr (band u (seg hu)))
    (fun u hu => good u (seg hu) (by rw [Set.uIcc_of_ge h] at hu; exact hu.2))
  have finish : act a (f.pos f.core t) = f.pos (altered f.core r) (-t*r) :=
    congrArg Prod.fst (ha.trans scale)
  exact (meridian_act _ a (f := f)).symm.trans (congrArg f.meridian finish)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Mirror
