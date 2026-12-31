module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Curb

/-!
# Parabolic spectra

Fix a hard color and admissible label. We prove nondegeneracy of
its plane-model momentum (at the Penrose dilation). In particular
its square doesn't vanish at price zero unless this is a vertex label.
For longitude one has to separate an optical exception instead. We
also place the resulting longitudinal components at the proper
*subprice* scales to prepare a similar analysis on mixtures.
Cf. ADS `dann`, F.C2. As in `Curb`, the phase ticks are not needed
for these symbol tests.

Then we work out the symbols with multiple colors, including the
hinge regime with a single normal hard color among exceptions.
At any allowed probe pitch, leading speed cannot cancel within
either group: this time we need not just nonzero at price zero,
but suppression of all but the first color at the tier scale.
Here we use the small growth of knots and our family choice
retaining planar nondegeneracy even at sub-tier scales.
In the exceptional case one more potential cancellation is
avoided by the choice of longitudinal shims of the palette,
with a suitable stencil geometry.

This file stays with the parabolic symbols; later we compare
actual phase gradients. Main results under `Roll.Temper`:

* `plays_model`: longitude and square tests at price zero,
* `listen_tag`, `eye_red`, etc.: pitch tests,
* `base_red`, `base_soft`, `ratio_save`, etc.: price ranges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

open Ultra ZoomCalc
open scoped Matrix BandPrice

/-- Matching at price zero (e.g., after normalization to Penrose coordinates). -/
structure Ease {A : Type} [Prices A] [Sub A] (w : ℝ) (a b : A) : Prop where
  left : Price 0 a
  right : Price 0 b
  err : Price w (a-b)

namespace Ease
variable {A : Type} [Prices A] {w v : ℝ} {ι κ : Type}

section
variable [Sub A]

theorem mono {a b : A} (h : Ease w a b) (le : v ≤ w) : Ease v a b :=
  ⟨h.left,h.right,h.err.mono le⟩

theorem pi {x y : ι → A} (h : ∀ i, Ease w (x i) (y i)) : Ease w x y :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).err⟩

theorem apply {x y : ι → A} (h : Ease w x y) (i) : Ease w (x i) (y i) :=
  ⟨h.left i,h.right i,h.err i⟩

theorem entry {x y : Matrix ι κ A} (h : Ease w x y) (i j) : Ease w (x i j) (y i j) :=
  ⟨h.left i j,h.right i j,h.err i j⟩
end

section
variable [AddCommGroup A] [PriceGroup A] {a b c d : A}

theorem refl (h : Price 0 a) : Ease w a a :=
  ⟨h,h,by rw [sub_self]; exact .zero⟩

theorem of_right (p : Price 0 b) (e : Price w (a-b)) (h : 0 ≤ w) : Ease w a b :=
  ⟨by simpa using (e.mono h).add p, p, e⟩

theorem symm (h : Ease w a b) : Ease w b a := ⟨h.right,h.left,h.err.sub_symm⟩

theorem trans (h : Ease w a b) (g : Ease w b c) : Ease w a c :=
  ⟨h.left,g.right,h.err.sub_trans g.err⟩

theorem add (h : Ease w a b) (g : Ease w c d) : Ease w (a+c) (b+d) :=
  ⟨h.left.add g.left,h.right.add g.right,by rw [add_sub_add_comm]; exact h.err.add g.err⟩

theorem neg (h : Ease w a b) : Ease w (-a) (-b) :=
  ⟨h.left.neg,h.right.neg,by rw [neg_sub_neg]; exact h.err.sub_symm⟩

theorem sub (h : Ease w a b) (g : Ease w c d) : Ease w (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {s : Finset ι} {x y : ι → A} (h : ∀ i ∈ s, Ease w (x i) (y i)) :
    Ease w (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
  ⟨.sum fun i hi => (h i hi).left, .sum fun i hi => (h i hi).right, by
    rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (h i hi).err⟩
end

variable [Zoom] {x y u v' : K}

theorem smul [AddCommGroup A] [PriceGroup A] [Module K A] [PriceSMul K A]
    {a b : A} (h : Ease w x y) (g : Ease w a b) : Ease w (x • a) (y • b) := by
  constructor
  · simpa using h.left.smul g.left
  · simpa using h.right.smul g.right
  · apply Price.sub_trans (b := x • b)
    · simpa only [smul_sub,zero_add] using h.left.smul g.err
    · simpa only [sub_smul,add_zero] using h.err.smul g.right

theorem mul (h : Ease w x y) (g : Ease w u v') : Ease w (x*u) (y*v') := h.smul g

theorem half (h : Ease w x y) : Ease w (x/2) (y/2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (.refl (by zprice []))

theorem dot [Fintype ι] {x y u v : ι → K} (h : Ease w x y) (g : Ease w u v) :
    Ease w (x ⬝ᵥ u) (y ⬝ᵥ v) :=
  .sum fun i _ => (h.apply i).mul (g.apply i)

theorem mulVec [Fintype κ] {x y : Matrix ι κ K} {u v : κ → K}
    (h : Ease w x y) (g : Ease w u v) :
    Ease w (x *ᵥ u) (y *ᵥ v) :=
  .pi fun i => dot (.pi fun j => h.entry i j) g

theorem low (h : Ease w x y) (p : 0 < w) (l : Low 0 y) : Low 0 x := by zprice [h.err,p,l]

end Ease

variable [Zoom]

theorem Ease.vec4 {w} {a b c d x y u v : K}
    (ha : Ease w a x) (hb : Ease w b y) (hc : Ease w c u) (hd : Ease w d v) :
    Ease w ![a,b,c,d] ![x,y,u,v] := by
  refine .pi fun i => ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem Ease.ray {w} {g k : Sym K} {x y : Two K} (h : Ease w g k) (l : Ease w x y) :
    Ease w (Roll.ray g x) (Roll.ray k y) :=
  .vec4 (.refl .one) (l.apply 0) (l.apply 1) (l.dot (h.mulVec l)).half

theorem Ease.square {w} {g k : Sym K} {x y : KV 4} (h : Ease w g k) (l : Ease w x y) :
    Ease w (Roll.square g x) (Roll.square k y) := by
  have t : Ease w (![x 1,x 2]) (![y 1,y 2]) := by
    refine .pi fun i => ?_
    fin_cases i
    · exact l.apply 1
    · exact l.apply 2
  have e : Ease w (2 : K) 2 := .refl (by zprice [])
  exact (t.dot (h.mulVec t)).sub ((e.mul (l.apply 0)).mul (l.apply 3))

namespace Roll
open scoped ZoomCalc.KGrow
namespace Temper

/-! ## Comparison to a planar family -/

section
variable [Pen.Press] (o : Bool) (k : Label K) (L : K)

def wire (i : Fin 24) : Two K := ![Curb.u o i,L * Curb.u o i]

def flat : KV 4 :=
  ∑ i, Curb.vote o k i • Roll.ray 1 (wire o L i)

theorem flat_eq : flat o k L = ![Curb.E o k, Curb.B o k, L*Curb.B o k,
    (1+L^2)/2*Curb.J o k] := by
  ext i
  fin_cases i <;> simp [flat,Finset.sum_apply,ray,wire,Curb.E,Curb.B,Curb.J,
    Finset.mul_sum,dotProduct,Fin.sum_univ_two]
  all_goals exact Finset.sum_congr rfl fun _ _ => by ring

theorem square_flat : square 1 (flat o k L) = -(1+L^2)*Curb.result .square o k := by
  rw [flat_eq]
  simp [square,dotProduct,Fin.sum_univ_two,Curb.result]
  ring

end

theorem axial_half [Pen.Press] (n : K) :
    Curb.B true (Label.half n) = n * K.real intercept := by
  unfold Curb.B intercept
  simp only [Pen.momentT,map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Curb.vote, Curb.u, Label.full_half, Pen.counts, Pen.Voice.half]
  split_ifs <;> simp
  exact mul_assoc ..

end Temper

variable [Request] [Design] [Forecast] {m : Menu} {b : Roll m K}
    {h : Hue m} {d : Hard m K}

section
variable (b d)

/-- Longitude. -/
def mass : K := ∑ i ∈ vertexSet d.pool, b.vote d i

/-- Transverse numerator. -/
def drift : Two K := ∑ i ∈ vertexSet d.pool, b.vote d i • b.vel d.pool i

theorem plane_zero (g) : b.plane d g 0 = mass b d := by
  simp [mass,plane,ray,Finset.sum_apply]

theorem plane_one (g) : b.plane d g 1 = drift b d 0 := by
  simp [drift,plane,ray,Finset.sum_apply]

theorem plane_two (g) : b.plane d g 2 = drift b d 1 := by
  simp [drift,plane,ray,Finset.sum_apply]
end

namespace Temper
variable [Pen.Press] {f : ℝ} (r : b.Temper f)
include r

theorem full_halo (u : b.Tight h d) (p i) :
    (d.knot p).full i ≲ₖ[b.halo] 1 := by
  cases i using Fin.lastCases
  · rw [Label.full_last]; exact .zero
  · rw [Label.full_castSucc]; exact u.knot_halo r.toRegister _ _

theorem full_price (u : b.Tight h d) (p i) : Price 0 ((d.knot p).full i) := by
  kgrow [r.full_halo u p i]

theorem clear_label (u : b.Tight h d) (t o) (a : Curb.plays t o d.label) :
    1 ≲ₖ[b.halo] Curb.result t o d.label := by
  refine r.clear _ (u.int_knot _) (fun i => ?_) _ _ a
  kgrow [r.limit_pos, (small_pos_iff r.limit_pos).mp (u.knot d.pool i)]

theorem tol_pos : 0 < tol m f := by eprice [r.pos]

theorem tol_yaw : tol m f ≤ yawRate m f := by eprice [r.pos]

theorem ref_ae {p} (hp : solo p = false) (i) :
    Ease (tol m f) (b.ref p i) (K.real ((fore p).wt i)) :=
  .of_right (.real _) ((r.refErr hp i).mono (r.tol_yaw.trans r.yaw_q.le)) r.tol_pos.le

theorem vel_ae {p} (hp : solo p = false) (i) :
    Ease (tol m f) (b.vel p i) (wire (pole p) (K.real (slope p)) i) := by
  let L := K.real (slope p)
  have e : (fore p).velocities (Pen.Print.yaw 0 L) i = wire (pole p) L i := by
    ext j
    fin_cases j <;> simp [Pen.Family.velocities,Pen.Print.yaw,Matrix.mulVec,dotProduct,
      wire]
    · rfl
    · left; rfl
  rw [r.vel_eq hp,← e]
  refine .pi fun j => ?_
  have g := Pen.Print.approx_vel r.yaw_pos.le (fore p) r.yawTag.price
    (.real (slope p)) i j
  exact ⟨g.left,g.right,g.error.mono r.tol_yaw⟩

theorem g_ae {g : Sym K} (hg : Price (tol m f) (g - 1)) :
    Ease (tol m f) g 1 :=
  .of_right .one hg r.tol_pos.le

theorem plane_ae (u : b.Tight h d) (hp : solo d.pool = false)
    {g : Sym K} (hg : Price (tol m f) (g - 1)) :
    Ease (tol m f) (b.plane d g)
      (flat (pole d.pool) d.label (K.real (slope d.pool))) := by
  rw [plane,vertexSet,ite_eq_right (by simp [hp])]
  refine .sum fun i _ => ?_
  exact ((Ease.refl (r.full_price u _ i)).mul (r.ref_ae hp i)).smul
    ((r.g_ae hg).ray (r.vel_ae hp i))

theorem first_ae (u : b.Tight h d) (hp : solo d.pool = false) :
    Ease (tol m f) (b.mass d) (Curb.E (pole d.pool) d.label) := by
  have a := r.plane_ae u hp (g := 1) (by rw [sub_self]; exact .zero)
  rw [flat_eq] at a
  rw [← plane_zero b d 1]
  exact a.apply 0

theorem plane_low (u : b.Tight h d) (a : d.play) (v : d.sec = false)
    {g : Sym K} (hg : Price (tol m f) (g - 1)) :
    Low 0 (square g (b.plane d g)) := by
  have n := Bool.eq_false_iff.mp v
  have hp : solo d.pool = false :=
    Bool.eq_false_iff.mpr fun hs => n (Hard.solo_sec u.teeth a hs)
  apply ((r.g_ae hg).square (r.plane_ae u hp hg)).low r.tol_pos
  rw [square_flat]
  have k := r.clear_label u .square (pole d.pool)
    ⟨Hard.label_ne a, fun _ h => n (Hard.sec_of_sings h)⟩
  let L := slope d.pool
  kgrow [k,sq_nonneg (K.real L)]

theorem ref_halo (p i) : b.ref p i ≲ₖ[b.halo] 1 := by
  by_cases hp : solo p = false
  · kgrow [r.tol_pos,(r.ref_ae hp i).err]
  rw [r.printed.ref]
  cases p <;> first | contradiction | exact .refl _

theorem mass_halo (u : b.Tight h d) : b.mass d ≲ₖ[b.halo] 1 := by
  refine .sum fun i _ => ?_
  rw [vote]
  kgrow [r.full_halo u d.pool i,r.ref_halo d.pool i]

theorem mass_price (u : b.Tight h d) : Price 0 (b.mass d) := by kgrow [r.mass_halo u]

theorem mass_solid (u : b.Tight h d) (a : d.play) (n : d.exc = false) :
    1 ≲ₖ[b.halo] b.mass d := by
  by_cases hs : solo d.pool
  · have e : d.label = Label.single 0 (d.label 0) := (u.teeth.fits _).solo_label hs
    have hn : d.label 0 ≠ 0 := fun h =>
      Hard.label_ne a (e.trans (by rw [h,Label.single_zero]))
    have z : b.ref d.pool 0 = 1 := by
      rw [r.printed.ref]
      generalize d.pool = p at hs ⊢
      cases p <;> first | contradiction | rfl
    rw [mass,vertexSet,ite_eq_left hs,Finset.sum_singleton,vote,z,mul_one,
      show (0 : Fin 24) = (0 : Fin 23).castSucc from rfl, Label.full_castSucc]
    kgrow [one_int (u.int_knot _ _) hn]
  · have k : 1 ≲ₖ[b.halo] Curb.E (pole d.pool) d.label :=
      r.clear_label u .longitudinal _
        ⟨Hard.label_ne a, fun g h => (Bool.eq_false_iff.mp n) (Hard.exc_iff.mpr ⟨g,h⟩)⟩
    kgrow [k,r.tol_pos,(r.first_ae u (Bool.eq_false_iff.mpr hs)).err]

theorem mass_low (u : b.Tight h d) (a : d.play) (n : d.exc = false) :
    Low 0 (b.mass d) := by kgrow [r.mass_solid u a n]

theorem plane_tag (u : b.Tight h d) {g : Sym K} (hg : Price 0 g) : Price 0 (b.plane d g) := by
  refine .sum fun i _ => ?_
  rw [vote,ray]
  ezprice [r.full_price u d.pool i, r.refTag d.pool i, r.velTag d.pool i, hg]

/-! ## Filled counts give the same plane -/

theorem ray_sum {p} (hp : solo p = false) (g) :
    ∑ i, b.ref p i • ray g (b.vel p i) = 0 := by
  have t := r.balance hp
  funext j
  rw [Finset.sum_apply]
  fin_cases j <;> simp only [Pi.smul_apply,ray,smul_eq_mul]
  · simpa using! t.scalar
  · exact congrFun t.vector 0
  · exact congrFun t.vector 1
  · change ∑ i, b.ref p i * ((b.vel p i ⬝ᵥ (g *ᵥ b.vel p i)) / 2) = 0
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [moment_square,t.matrix]
    simp [Pen.contract]

theorem filled (u : d.teeth) (g) :
    ∑ i ∈ vertexSet d.pool,
        (d.label.fill d.label i * b.ref d.pool i) • ray g (b.vel d.pool i) =
      b.plane d g := by
  simp only [Label.fill, add_mul, add_smul, Finset.sum_add_distrib]
  refine Eq.trans ?_ (add_zero _)
  congr 1
  simp only [mul_smul, ← Finset.smul_sum]
  by_cases hp : solo d.pool
  · have e : d.label = Label.single 0 (d.label 0) := (u.fits _).solo_label hp
    rw [e,Label.atLast_single,ite_eq_right (by decide),zero_smul]
  · rw [vertexSet,ite_eq_right hp,r.ray_sum (Bool.eq_false_iff.mpr hp),smul_zero]

theorem plane_vertex (u : d.teeth) (a : d.sec) (g) :
    b.plane d g = (d.count * b.ref d.pool d.vertex) • ray g (b.vel d.pool d.vertex) := by
  rw [← r.filled u, Hard.label_single a]
  simp [Label.fill_single, ite_mul, ite_smul,
    Hard.vertex_mem u (Hard.play_of_sec a)]

/-! ## Optical exception -/

end Temper

/-- Meridian parabolic numerators. In the optical exception
the shim gives the precise longitude on this scale too. -/
def long (b : Roll m K) (d : Hard m K) :=
  if d.exc then b.mass d / b.q else b.mass d

def veer (b : Roll m K) (d : Hard m K) :=
  if d.exc then b.drift d else 0

namespace Temper
variable [Pen.Press] {f : ℝ} (r : b.Temper f)
include r

/-- Signature of the exception: a common amplitude and a
**positive integer** lever for longitude. -/
theorem exceptional (u : b.Tight h d) (a : d.exc) :
    ∃ (j : Node m) (z : K), z ≐ₖ[b.halo] 1 ∧
      b.long d = z * (j.val + 1) ∧
      Price (tol m f) (b.veer d 0 - z) ∧
      Price (tol m f) (b.veer d 1 - K.real (slope d.pool)*z) := by
  obtain ⟨hp,ep⟩ := Hard.exc_iff.mp a
  have hs : solo d.pool = false := by
    generalize d.pool = p at *
    cases p <;> first | rfl | contradiction
  obtain ⟨L,j,pol,P⟩ : ∃ L j pol, d.pool = .pole L j pol := by
    generalize d.pool = p at *
    cases p <;> first | contradiction | exact ⟨_,_,_,rfl⟩
  let n := d.label 0
  have E : d.label = Label.half n := (Label.pair_iff.mp ep).2
  refine ⟨j,n * K.real intercept, ?_, ?_, ?_⟩
  · kgrow [one_int (u.int_knot _ _) (Label.pair_unit ep), intercept_ne,
      u.knot_halo r.toRegister d.pool 0]
  · have e : b.mass d = n * Pen.momentH (b.ref d.pool) := by
      rw [mass,vertexSet,ite_eq_right (Bool.eq_false_iff.mp hs),Pen.momentH,Pen.momentA,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [vote,E,Label.full_half,Pen.counts,Pen.Voice.half]
      split_ifs <;> simp
    rw [long,ite_eq_left a,e,P,r.paired,div_eq_iff r.qTag.low.ne_zero]
    ring
  · have z := r.plane_ae u hs (g := 1) (by rw [sub_self]; exact .zero)
    rw [hp,E,flat_eq,axial_half] at z
    rw [veer, ite_eq_left a, ← b.plane_one d 1, ← b.plane_two d 1]
    exact ⟨(z.apply 1).err,(z.apply 2).err⟩

theorem long_halo (u : b.Tight h d) (a : d.play) :
    b.long d ≐ₖ[b.halo] 1 := by
  by_cases e : d.exc
  · obtain ⟨j,z,l,g,_⟩ := r.exceptional u e
    rw [g]
    kgrow [l]
  · rw [long,ite_eq_right e]
    exact ⟨r.mass_halo u,r.mass_solid u a (Bool.eq_false_iff.mpr e)⟩

theorem axial_halo (u : b.Tight h d) (a : d.exc) : b.veer d 0 ≐ₖ[b.halo] 1 := by
  obtain ⟨_,_,l,_,g,_⟩ := r.exceptional u a
  kgrow [l,g,r.tol_pos]

theorem veer_halo (u : b.Tight h d) (i) : b.veer d i ≲ₖ[b.halo] 1 := by
  by_cases e : d.exc
  · fin_cases i
    · exact (r.axial_halo u e).1
    · obtain ⟨_,_,l,_,_,g⟩ := r.exceptional u e
      change b.veer d 1 ≲ₖ[b.halo] 1
      kgrow [l,g,r.tol_pos]
  · rw [veer,ite_eq_right e]; exact .zero

theorem angle_bounded (h) : b.angle h ≲ₖ 1 := by rw [r.angle]; kgrow []

theorem angle_price (h) : Price 0 (b.angle h) := by rw [r.angle]; exact .real _

/-! ## Passage through another pitch -/

theorem away {c} (hc : b.Away h c) :
    b.angle h - c ≐ₖ 1 ∧
    ∀ n : ℕ, n ≤ Spice.samples m → -1 ≤ (n+1:K) * (b.angle h - c) := by
  rw [r.angle]
  rcases hc with g|⟨k,ne,rfl⟩
  · have l : 9/2 < K.real (tune h) := by
      simpa [map_ofNat] using K.real_strictMono ((by norm_num : (9/2:ℝ) < _).trans (tune_bounds h).1)
    have p : (1:K)/2 ≤ K.real (tune h) - c :=
      le_trans (by norm_num) (sub_le_sub l.le (le_of_abs_le g))
    exact ⟨by kgrow [p,g],fun _ _ => (neg_nonpos.mpr zero_le_one).trans
      (mul_nonneg (by positivity) (le_trans (by positivity) p))⟩
  · rw [r.angle, ← map_sub]
    have n := sub_ne_zero.mpr (tune_strict.injective.ne ne.symm)
    refine ⟨by kgrow [n],fun j hj => ?_⟩
    have s := (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le (α:=ℝ) |>.mpr hj) 1) (tune_band h).1.le).trans
      (tune_band h).2
    have v : -1 ≤ (j+1:ℝ)*(tune h - tune k) := by
      rw [mul_comm, neg_le, ← neg_mul, neg_sub]
      have t : tune k ≤ 4.7505 := sub_nonneg.mp (tune_band k).1.le
      exact (mul_le_mul_of_nonneg_right (sub_le_sub t le_rfl) (by positivity)).trans
        (s.trans (by norm_num : _ ≤ (1:ℝ)))
    simpa only [map_neg,map_one,map_add,map_mul,map_natCast] using K.real_strictMono.monotone v

theorem away_lever {c} (hc : b.Away h c) (n : ℕ) (hn : n ≤ Spice.samples m) :
    ((n:K)+1) * (b.angle h - c) / 2 + 1 ≐ₖ 1 := by
  have l : (1:K)/2 ≤ ((n:K)+1) * (b.angle h - c) / 2 + 1 := by
    linarith only [(r.away hc).2 n hn]
  kgrow [l,(r.away hc).1]

theorem through_mask {c} (hc : b.Away h c) : b.yawMask h c 3 ≐ₖ 1 := by
  have e : b.yawMask h c 3 = (b.angle h - c) *
      (((0:ℕ)+1:K) * (b.angle h - c) / 2 + 1) := by
    simp [yawMask,arc]; ring
  rw [e]
  kgrow [(r.away hc).1,r.away_lever hc 0 (Nat.zero_le _)]

end Temper

/-- Parabolic model before multiplying by tier. -/
def glyph (b : Roll m K) (h) (d) (c) :=
  arc (b.long d) (b.veer d) (b.angle h - c)

theorem yaw_glyph (b : Roll m K) (h d c) :
    b.yawHard h d c = b.tier h • b.glyph h d c := by
  simp only [yawHard,glyph,long,veer]
  split_ifs <;> rfl

theorem glyph_home (b : Roll m K) (h d) :
    b.glyph h d (b.angle h) = ![b.long d,b.veer d 0,b.veer d 1,0] := by
  simp [glyph,arc]

namespace Temper
variable [Pen.Press] {f : ℝ} (r : b.Temper f)
include r

theorem glyph_halo (u : b.Tight h d) (a : d.play) {c} (hc : c ≲ₖ[b.halo] 1) (i) :
    b.glyph h d c i ≲ₖ[b.halo] 1 := by
  have l := r.long_halo u a
  have v := r.veer_halo u 0
  have g : b.angle h - c ≲ₖ[b.halo] 1 := by kgrow [hc,r.angle_bounded h]
  fin_cases i
  · exact l.1
  · change b.long d * (b.angle h - c) + _ ≲ₖ[b.halo] 1
    kgrow [l,g,v]
  · exact r.veer_halo u 1
  · change b.long d * (b.angle h - c)^2/2 + _ ≲ₖ[b.halo] 1
    kgrow [l,g,v]

theorem glyph_price (u : b.Tight h d) (a : d.play) {c} (hc : Price 0 c) :
    Price 0 (b.glyph h d c) := by
  have l : Price 0 (b.long d) := by kgrow [r.long_halo u a]
  have v (i) : Price 0 (b.veer d i) := by kgrow [r.veer_halo u i]
  rw [glyph,arc]
  ezprice [l,v 0,v 1,r.angle_price h,hc]

theorem through_glyph (u : b.Tight h d) (a : d.play) {c} (hc : b.Away h c) :
    b.glyph h d c 3 ≐ₖ[b.halo] 1 := by
  let x := b.angle h - c
  have g : x ≐ₖ 1 := (r.away hc).1
  change b.long d * x^2/2 + x * b.veer d 0 ≐ₖ[b.halo] 1
  by_cases e : d.exc
  · obtain ⟨j,z,l,k,p,_⟩ := r.exceptional u e
    have s : ((j.val:K)+1)*x/2+1 ≐ₖ 1 := r.away_lever hc j.val j.isLt.le
    rw [k, show z*((j.val:K)+1)*x^2/2 + _ =
      (z*(((j.val:K)+1)*x/2+1) + (b.veer d 0 - z))*x by ring]
    kgrow [l,s,g,p,r.tol_pos]
  · rw [veer,ite_eq_right e,Pi.zero_apply,mul_zero,add_zero]
    kgrow [g,r.long_halo u a]

theorem tier_lt {i j} (h : i < j) : b.tier j ≺ₖ[b.halo] b.tier i := by
  rw [r.tier,r.tier]
  kgrow [r.toRegister.tau_halo,level_strict h,r.tau_pos]

end Temper

/-! ## Several hard colors -/

/-- Parabolic choir on a color set. Thus `pitchNormal` for the horns
and `pitchExc` for the optical exceptions. -/
def chime (b : Roll m K) (s : Score m K) (T : Finset (Hue m)) (c) :=
  ∑ h ∈ T, b.yawHard h (s.hard h) c

theorem split_chime (b : Roll m K) (s : Score m K) {T} (y : h ∈ T) (c i) :
    b.chime s T c i =
      b.tier h * b.glyph h (s.hard h) c i + b.chime s (T.erase h) c i := by
  unfold chime
  rw [← Finset.add_sum_erase _ _ y, Pi.add_apply, yaw_glyph]
  rfl

namespace Temper
variable [Pen.Press] {f : ℝ} {s : Score m K} {T : Finset (Hue m)} {c : K}
    (r : b.Temper f) (u : b.Range f s)
include r u

theorem chime_price (g : T ⊆ s.pegs) (hc : Price 0 c) : Price 0 (b.chime s T c) := by
  refine .sum fun j e => ?_
  rw [yaw_glyph]
  simpa only [add_zero] using (r.tierTag j).price.smul
    (r.glyph_price (u.hard j).1 (Score.mem_pegs.mp (g e)) hc)

section
variable (g : T ⊆ s.pegs) (y : h ∈ T) (minimum : ∀ j ∈ T, h ≤ j)
include g minimum

theorem tail (hc : c ≲ₖ[b.halo] 1) (i) : b.chime s (T.erase h) c i ≺ₖ[b.halo] b.tier h := by
  rw [chime,Finset.sum_apply]
  refine KLittle.strict (.sum fun j e => ?_) (r.tierTag h).low.ne_zero
  obtain ⟨n,x⟩ := Finset.mem_erase.mp e
  have l := r.tier_lt ((minimum _ x).lt_of_ne (Ne.symm n))
  have v := r.glyph_halo (u.hard j).1 (Score.mem_pegs.mp (g x)) hc i
  rw [yaw_glyph,Pi.smul_apply,smul_eq_mul]
  kgrow [l,v]

include y

theorem chime_halo (hc : c ≲ₖ[b.halo] 1) (i) : b.chime s T c i ≲ₖ[b.halo] b.tier h := by
  rw [b.split_chime s y]
  kgrow [r.glyph_halo (u.hard h).1 (Score.mem_pegs.mp (g y)) hc i, r.tail u g minimum hc i]

theorem chime_zero (hc : c ≲ₖ[b.halo] 1) : b.chime s T c 0 ≐ₖ[b.halo] b.tier h := by
  rw [b.split_chime s y]
  have z : b.glyph h (s.hard h) c 0 ≐ₖ[b.halo] 1 :=
    r.long_halo (u.hard h).1 (Score.mem_pegs.mp (g y))
  kgrow [z,r.tail u g minimum hc 0]

theorem chime_three (hc : b.Away h c) : b.chime s T c 3 ≐ₖ[b.halo] b.tier h := by
  have z : c ≲ₖ[b.halo] 1 := by kgrow [(r.away hc).1,r.angle_bounded h]
  rw [b.split_chime s y]
  kgrow [r.through_glyph (u.hard h).1 (Score.mem_pegs.mp (g y)) hc,r.tail u g minimum z 3]

end

theorem low_zero (g : T ⊆ s.pegs) (n : T.Nonempty) (hc : c ≲ₖ 1) :
    Low 0 (b.chime s T c 0) := by
  have e := r.chime_zero u g (T.min'_mem n) (fun _ => T.min'_le _) hc.up
  kgrow [e,r.tierTag (T.min' n)]

theorem exact_three (g : T ⊆ s.pegs) (n : T.Nonempty) (hc : ∀ h ∈ T, b.Away h c) :
    ExactPrice 0 (b.chime s T c 3) := by
  have e := r.chime_three u g (T.min'_mem n) (fun _ => T.min'_le _) (hc _ (T.min'_mem n))
  kgrow [e,r.tierTag (T.min' n)]

/-! In the anchor's frame, the square of a normal choir has
its leading cross term between first and second tier.
For exceptional choir the square is already seen on the first tier. -/

omit r u [Pen.Press] [Request] [Design] [Forecast] in
theorem square_one (x : KV 4) : square 1 x = (x 1)^2 + (x 2)^2 - 2*x 0*x 3 := by
  simp [square,dotProduct,Fin.sum_univ_two,sq]

theorem chime_square (g : T ⊆ s.pegs) (y : h ∈ T) (minimum : ∀ j ∈ T, h ≤ j)
    (mult : 1 < T.card) : Low 0 (square 1 (b.chime s T (b.angle h))) := by
  let x := b.chime s T (b.angle h)
  let z := b.chime s (T.erase h) (b.angle h)
  let w := b.tier h
  have hc := (r.angle_bounded h).up (b := b.halo)
  have e : x 0 ≐ₖ[b.halo] w := r.chime_zero u g y minimum hc
  have a : x 1 = w * b.veer (s.hard h) 0 + z 1 := by
    rw [show x 1 = _ from b.split_chime s y _ _,glyph_home]; rfl
  have j : x 2 = w * b.veer (s.hard h) 1 + z 2 := by
    rw [show x 2 = _ from b.split_chime s y _ _,glyph_home]; rfl
  have t : x 3 = z 3 := by
    rw [show x 3 = _ from b.split_chime s y _ _,glyph_home]
    exact (show w * 0 + z 3 = _ by simp)
  have l : ExactPrice 0 w := r.tierTag h
  have hz (i) : z i ≺ₖ[b.halo] w := r.tail u g minimum hc i
  change Low 0 (square 1 x)
  rw [square_one,t]
  by_cases k : (s.hard h).exc
  · have q : x 1 ≐ₖ[b.halo] w := by
      rw [a]
      kgrow [hz 1,r.axial_halo (u.hard h).1 k]
    kgrow [q,e,hz 3,l]
  · rw [a,j,veer,ite_eq_right k,Pi.zero_apply,Pi.zero_apply,mul_zero,zero_add,zero_add]
    have g' := (T.erase_subset h).trans g
    obtain ⟨p,yp,mp⟩ : ∃ p ∈ T.erase h, ∀ j ∈ T.erase h, p ≤ j := by
      have n : (T.erase h).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem y]; omega)
      exact ⟨_, Finset.min'_mem _ n, fun j => Finset.min'_le _ j⟩
    have C : z 3 ≐ₖ[b.halo] b.tier p :=
      r.chime_three u g' yp mp (.inr ⟨h,(Finset.mem_erase.mp yp).1.symm,rfl⟩)
    have Y (i) : z i ≲ₖ[b.halo] b.tier p := r.chime_halo u g' yp mp hc i
    kgrow [hz 3,C,e,Y 1,Y 2,r.tierTag p,l]

section
variable {G : Sym K} (hg : Price (tol m f) (G - 1))
include hg

omit u in
theorem plays_model_of {x : KV 4} (p : Price 0 x)
    (l : Low 0 (x 0)) (j : Low 0 (square 1 x)) :
    PlaysModel s G x :=
  ⟨p,fun _ => l,fun _ => ((r.g_ae hg).square (.refl p)).low r.tol_pos j⟩

theorem plays_chime (g : T ⊆ s.pegs) (y : h ∈ T) (minimum : ∀ j ∈ T, h ≤ j)
    (mult : 1 < T.card) :
    PlaysModel s G (b.chime s T (b.angle h)) :=
  r.plays_model_of hg (r.chime_price u g (r.angle_price h))
    (r.low_zero u g ⟨_,y⟩ (r.angle_bounded h))
    (r.chime_square u g y minimum mult)

omit u in
private theorem plays_soft : PlaysModel s G (![1,1,0,0]) := by
  refine r.plays_model_of hg (by ezprice []) ExactPrice.one.low ?_
  rw [square_one]
  simp; zprice []

omit u in
private theorem plays_hinge {a v : K} (x : ExactPrice 0 a) (y : ExactPrice 0 v) :
    PlaysModel s G (![a,0,0,v]) := by
  refine r.plays_model_of hg (by ezprice [x,y]) x.low ?_
  rw [square_one]
  simp
  ezprice [x,y]

theorem plays_model : PlaysModel s G (b.model s G) := by
  let c := b.angle s.anchor
  have ce := r.angle_bounded s.anchor
  have p := r.angle_price s.anchor
  rw [model]
  cases i : s.pattern with
  | soft => exact r.plays_soft hg
  | many =>
    have m := Score.many_iff.mp i
    exact r.plays_chime u hg Score.horns_sub
      (Score.anchor_horn (Finset.card_pos.mp (by omega)))
      (fun _ => Score.anchor_le_horn) m
  | choir =>
    obtain ⟨mult,n⟩ := Score.choir_iff.mp i
    have e := Score.halves_union_horns (s := s)
    rw [n,Finset.union_empty] at e
    change PlaysModel _ _ (b.chime s s.halves c)
    rw [e]
    exact r.plays_chime u hg (by rfl)
      (Score.anchor_peg (Finset.card_pos.mp (by omega)))
      (fun _ => Score.anchor_le_peg (by simp [n])) mult
  | hinge =>
    obtain ⟨e,n⟩ := Score.hinge_iff.mp i
    have k : s.anchor ∈ s.horns := by simp [e]
    exact r.plays_hinge hg
      ⟨(r.chime_price u Score.horns_sub p) 0, r.low_zero u Score.horns_sub ⟨_,k⟩ ce⟩
      (r.exact_three u Score.halves_sub n
        (fun j z => .inr ⟨s.anchor,fun e => Finset.disjoint_left.mp
          Score.halves_horns_disjoint z (e ▸ k),rfl⟩))
  | single =>
    have g := (u.hard s.anchor).1
    have q := Score.mem_pegs.mp (show s.anchor ∈ s.pegs by simp [Score.single_iff.mp i])
    change PlaysModel _ _ (b.plane _ _)
    refine ⟨r.plane_tag g (r.g_ae hg).left,fun n => ?_,fun n => ?_⟩
    · rw [plane_zero]; exact r.mass_low g q (by simpa [Score.exc,i] using n)
    · exact r.plane_low g q (by simpa [Score.sec,i] using n) hg
end

theorem follows (a : s.sec) (G) :
    let d := s.hard s.anchor
    b.model s G = (d.count * b.ref d.pool d.vertex) • ray G (b.vel d.pool d.vertex) := by
  obtain ⟨k,e⟩ := Score.sec_iff.mp a
  simpa [model,k] using r.plane_vertex (u.hard s.anchor).1.teeth e G

end Temper

/-! ## Meridian probes -/

def maskScale (b : Roll m K) (h : Hue m) : K := b.turn * b.soft h * b.pitch^2

def redScale (b : Roll m K) (s : Score m K) : K :=
  if s.horns.Nonempty then b.phys else b.phys * b.q

def bell (s : Score m K) :=
  if s.horns.Nonempty then s.horns else s.halves

variable {s : Score m K}

theorem bell_sub : bell s ⊆ s.pegs := by
  unfold bell; split; exact Score.horns_sub; exact Score.halves_sub

theorem halves_all (n : ¬ s.horns.Nonempty) : s.halves = s.pegs := by
  simpa [Finset.not_nonempty_iff_eq_empty.mp n] using (Score.halves_union_horns (s:=s))

theorem bell_nonempty (a : s.pegs.Nonempty) : (bell s).Nonempty := by
  unfold bell; split
  · assumption
  · rwa [halves_all ‹_›]

section
omit [Request] [Design] [Forecast]

theorem perm_price {p : KV 4} {w} (hp : Price w p) : Price w (perm p) := by
  unfold perm; zprice [hp]

theorem mer_tangent (c : K) : mer c *ᵥ tangent c = Pi.single 3 1 := by
  ext i
  fin_cases i <;> simp [mer,tangent,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem mer_price {c : K} (hc : Price 0 c) : Price 0 (mer c) := by
  unfold mer; zprice [hc]

theorem perm_smul (a : K) (x) : perm (a • x) = a • perm x := by
  ext i; fin_cases i <;> rfl

theorem perm_sum {ι : Type} (T : Finset ι) (x : ι → KV 4) :
    perm (∑ i ∈ T, x i) = ∑ i ∈ T, perm (x i) := by
  ext i
  fin_cases i <;> simp [perm,Finset.sum_apply]

theorem mer_arc (r : K) (z : Two K) (c x : K) :
    (mer c)ᵀ *ᵥ arc r z (x-c) = perm (arc r z (x-0)) := by
  ext i
  fin_cases i <;> simp [mer,arc,perm,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem mer_listen (c : K) (p : KV 4) :
    ((mer c)ᵀ *ᵥ p) ⬝ᵥ tangent c = p 3 := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, mer_tangent]
  simp

end

section
variable (b : Roll m K)

theorem mer_yawMask (h c) :
    (mer c)ᵀ *ᵥ b.yawMask h c = perm (b.yawMask h 0) := mer_arc ..

theorem mask_listen (h c) : b.castSoft h ⬝ᵥ tangent c = b.listenMask h c := by
  rw [castSoft,← b.mer_yawMask h c,smul_dotProduct,mer_listen]
  rfl

theorem mer_yawHard (h d c) :
    (mer c)ᵀ *ᵥ b.yawHard h d c = perm (b.yawHard h d 0) := by
  rw [b.yaw_glyph,b.yaw_glyph,perm_smul,Matrix.mulVec_smul,glyph,mer_arc]
  rfl

theorem mer_chime (s T c) :
    (mer c)ᵀ *ᵥ b.chime s T c = perm (b.chime s T 0) := by
  rw [chime,chime,perm_sum,Matrix.mulVec_sum]
  simp only [b.mer_yawHard]

theorem redCast (s) : b.castHard s = b.redScale s • perm (b.chime s (bell s) 0) := by
  rw [castHard, redScale, bell]
  split <;> rfl

theorem redListen (a : s.pegs.Nonempty) (c) :
    b.listen s c = b.redScale s * b.chime s (bell s) c 3 := by
  rw [listen, redScale, bell, ite_eq_left a]
  split <;> rfl

theorem redEye (a : s.pegs.Nonempty) : b.eye s = b.redScale s * b.chime s (bell s) 0 0 := by
  rw [eye, redScale, bell, ite_eq_left a]
  split <;> rfl

theorem maskEye (a : s.pegs = ∅) : b.eye s = s.mask s.anchor * b.maskScale s.anchor := by
  have n : ¬ s.pegs.Nonempty := by simp [a]
  rw [eye,ite_eq_right (fun e => n (e.mono Score.horns_sub)),ite_eq_right n]
  rfl

theorem red_arc (a : s.pegs.Nonempty) (c) : b.castHard s ⬝ᵥ tangent c = b.listen s c := by
  rw [redListen b a, redCast, ← b.mer_chime s _ c, smul_dotProduct, mer_listen]
  rfl

end

namespace Temper
variable [Pen.Press] {f : ℝ} (r : b.Temper f)
include r

abbrev bank (m : Menu) (f : ℝ) := f * Spice.hard m
abbrev maskBank (h : Hue m) (f : ℝ) := softFee f h + f * h.band.cap

theorem maskScale_tag (h) : ExactPrice (-softFee f h) (b.maskScale h) := by
  rw [maskScale,r.turn]
  ezprice [r.softTag h,r.pitchTag]

theorem yawMask_tag (h) {c} (hc : Price 0 c) : Price 0 (b.yawMask h c) := by
  rw [yawMask,arc]; ezprice [hc,r.angle_price h]

theorem listenMask_tag {c} (hc : b.Away h c) :
    ExactPrice (-softFee f h) (b.listenMask h c) := by
  change ExactPrice _ (b.maskScale h * _)
  kgrow [r.maskScale_tag h,r.through_mask hc]

theorem softCast_tag (h) : Price (-softFee f h) (b.castSoft h) := by
  simpa only [add_zero] using!
    (r.maskScale_tag h).price.smul (perm_price (r.yawMask_tag h .zero))

theorem phys_tag : ExactPrice (-bank m f - 2*qRate m f) b.phys := by
  rw [phys]; ezprice [r.nTag,r.qTag]

theorem red_tag (s) : ExactPrice (-hardFee f s) (b.redScale s) := by
  rw [redScale,hardFee]
  split <;> ezprice [r.phys_tag,r.qTag]

variable (u : b.Range f s)
include u

theorem redCast_tag : Price (-hardFee f s) (b.castHard s) := by
  rw [redCast]
  simpa only [add_zero] using
    (r.red_tag s).price.smul (perm_price (r.chime_price u bell_sub .zero))

theorem listen_tag (a : s.pegs.Nonempty) (c) (w : ∀ h ∈ s.pegs, b.Away h c) :
    ExactPrice (-hardFee f s) (b.listen s c) := by
  rw [redListen b a]
  simpa only [add_zero] using
    (r.red_tag s).mul (r.exact_three u bell_sub (bell_nonempty a)
      (fun j k => w _ (bell_sub k)))

theorem eye_red (a : s.pegs.Nonempty) : ExactPrice (-hardFee f s) (b.eye s) := by
  rw [redEye b a]
  have l : ExactPrice 0 (b.chime s (bell s) 0 0) :=
    ⟨(r.chime_price u bell_sub .zero) _, r.low_zero u bell_sub (bell_nonempty a) .zero⟩
  simpa only [add_zero] using (r.red_tag s).mul l

omit [Pen.Press] r in
theorem color_tag (e : h ∈ s.masks) {x : K} (hx : ExactPrice (-softFee f h) x) :
    Low (-softFee f h) (s.mask h * x) ∧ Price (-maskBank h f) (s.mask h * x) := by
  have l := low_int (u.mask h).1 (Score.mem_masks.mp e)
  ezprice [hx,(u.mask h).2,l]

theorem eye_soft (a : s.pegs = ∅) (p : s.play) :
    Low (-softFee f s.anchor) (b.eye s) ∧ Price (-maskBank s.anchor f) (b.eye s) := by
  rw [maskEye b a]
  exact color_tag u (Score.anchor_mask (Score.soft_iff.mpr a) p) (r.maskScale_tag _)

theorem driver_color {j} (e : s.driver = some j) :
    Low (-softFee f j) (b.driver s) ∧ Price (-maskBank j f) (b.driver s) := by
  obtain ⟨v,z⟩ := Score.driver_mem e
  rw [driver,e]
  exact color_tag u v (r.listenMask_tag (.inr ⟨_,Ne.symm z,rfl⟩))

/-! ## Checking placement of frequency prices -/

omit u in
theorem color_limits (h : Hue m) {x : K} (hx : Low (-softFee f h) x ∧ Price (-maskBank h f) x) :
    Low (-(f * (db m * c 7))) x ∧ Price (-(f * (db m * c 9))) x := by
  refine ⟨hx.1.mono ?_,hx.2.mono ?_⟩ <;> eprice [r.pos]

theorem driver_limits (a : s.driver ≠ none) :
    Low (-(f * (db m * c 7))) (b.driver s) ∧ Price (-(f * (db m * c 9))) (b.driver s) := by
  obtain ⟨j,e⟩ := Option.ne_none_iff_exists'.mp a
  exact r.color_limits _ (r.driver_color u e)

theorem base_soft_color (a : s.pegs = ∅) (p : s.play) :
    Low (-softFee f s.anchor) (b.base s) ∧ Price (-maskBank s.anchor f) (b.base s) := by
  have e : b.eye s = b.base s := by
    rw [maskEye b a, maskScale, base, Score.soft_iff.mpr a]
    ring
  rw [← e]
  exact r.eye_soft u a p

theorem base_soft (a : s.leading = false) (p : s.play) :
    Low (-(f * (db m * c 7))) (b.base s) ∧ Price (-(f * (db m * c 9))) (b.base s) :=
  r.color_limits _ (r.base_soft_color u (Score.soft_iff.mp (by simpa [Score.leading] using a)) p)

omit u in
theorem base_vertex (a : s.sec) : ExactPrice (-bank m f) (b.base s) := by
  rw [base,(Score.sec_iff.mp a).1]
  exact r.hardTag _

omit u in
theorem base_red (a : s.leading) :
    Low (-(f * (db m * c 11))) (b.base s) ∧ Price (-(f * (db m * c 11.9))) (b.base s) := by
  unfold base
  unfold Score.leading at a
  cases e : s.pattern with
  | single =>
    change Low _ (b.hard _) ∧ Price _ (b.hard _)
    ezprice [r.hardTag s.anchor,r.pos]
  | many =>
    change Low _ b.phys ∧ Price _ b.phys
    ezprice [r.phys_tag,r.pos]
  | choir | hinge =>
    change Low _ (b.phys * b.q) ∧ Price _ (b.phys * b.q)
    ezprice [r.phys_tag,r.qTag,r.pos]
  | soft => simp [e] at a

omit u in
theorem slot_plot_price (v : b.Tight h d) : Price 0 (b.plot h d.slot) := by
  kgrow [v.slot_plot,r.toRegister.limit_price]

omit u in
theorem base_red' (a : s.leading) :
    Low (-(f * (db m * c 11))) (b.base s) ∧ Price (-(f * (0.1 * Spice.ceiling m))) (b.base s) :=
  ⟨(r.base_red a).1,(r.base_red a).2.mono (by eprice [r.pos])⟩

theorem base_tag (p : s.play) : Price (-(f * (db m * c 11.9))) (b.base s) := by
  cases a : s.leading
  · exact (r.base_soft u a p).2.mono (by eprice [r.pos])
  · exact (r.base_red a).2

theorem ratio_fee : Price (bank m f - yawFee m f) (b.ratio s - 1) := by
  unfold ratio
  split
  · set d := s.hard s.anchor
    have v := r.repairTag s.anchor d.pool d.vertex 1 d.slot .one
      (r.slot_plot_price (u.hard s.anchor).1)
    rw [one_mul] at v
    dsimp only
    rw [div_sub_one (r.refTag _ _).low.ne_zero]
    simpa only [sub_zero] using v.div (r.refTag _ _).low
  · rw [sub_self]; exact .zero

theorem ratio_save : Price (f * (db m * c 11)) (b.ratio s - 1) :=
  (r.ratio_fee u).mono (by eprice [r.pos])

theorem ratio_pos : 0 < b.ratio s := by kgrow [r.ratio_save u,r.pos]

theorem ratio_tag : ExactPrice 0 (b.ratio s) := by ezprice [r.ratio_save u,r.pos]

end Temper
end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
