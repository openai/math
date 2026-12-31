module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Clearing

/-!
# Slot comparisons

Comparing a pair of expressions in the same units. We carry a discrepancy,
either qualitatively "little-oh" or pinned to a rate. We use the qualitative
version for transitions between the static models and the actual metric,
and will use the quantitative one also, when estimating the stationary columns.

We express the spatial operators as normalized maps; they are smooth
in bounded parameters and homogeneous in normalized data. This allows
qualitative comparisons of the actual operators with those on the models.
Together with `Prism`, we get `Chord` comparisons including the energy rates
and gauge decoder. Finally, verify the strong spatial gauge discrepancy
and gauge linearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator Ultra.Grow

open Ultra Filter MeasureTheory Topology
open Cal (SmoothNear)
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
open scoped TensorRing.Gen
variable {E F G : Type} [NormedAddCommGroup E]
variable [NormedAddCommGroup F] [NormedAddCommGroup G]

inductive Pace where
  | big
  | tiny
  | timed (q : Hy ℝ)

def Drift (ρ : Pace) (r : Hy ℝ) (x : Hy E) : Prop :=
  match ρ with
  | .big => ‖x‖ ≲ r
  | .tiny => ‖x‖ ≺₀ r
  | .timed q => ‖x‖ ≲ q*r

abbrev Light := Drift (E := E) .big
abbrev Dust := Drift (E := E) .tiny

structure Duet (ρ : Pace) (r : Hy ℝ) (x y : Hy E) : Prop where
  left : Light r x
  right : Light r y
  gap : Drift ρ r (x-y)

/-- Qualitative comparison. -/
abbrev Echo := Duet (E := E) .tiny

variable {r s : Hy ℝ} {x y : Hy E} {ρ : Pace}

namespace Drift
theorem big (h : Light r x) : ‖x‖ ≲ r := h
theorem tiny (h : Dust r x) : ‖x‖ ≺₀ r := h
theorem timed {q : Hy ℝ} (h : Drift (.timed q) r x) : ‖x‖ ≲ q*r := h
theorem light (h : Dust r x) : Light r x := by change ‖x‖ ≲ _; ugrow [h.tiny]

theorem smaller {z : Hy F} (h : Drift ρ r x) (hz : ‖z‖ ≲ ‖x‖) : Drift ρ r z := by
  cases ρ <;> simp only [Drift] at * <;> ugrow [hz,h]

theorem «to» (h : Drift ρ r x) (k : r ≲ s) : Drift ρ s x := by
  cases ρ <;> simp only [Drift] at * <;> ugrow [h,k]

theorem either {u : Hy G} {z : Hy F} (h : Drift ρ r x) (k : Drift ρ r u)
    (a : ‖z‖ ≲ ‖x‖ + ‖u‖) : Drift ρ r z := by
  cases ρ <;> simp only [Drift] at * <;> ugrow [a,h,k]

theorem factor {z : Hy F} (h : Drift ρ r x) {b : Hy ℝ} (k : b ≲ s)
    (a : ‖z‖ ≲ ‖x‖ * b) : Drift ρ (r*s) z := by
  cases ρ <;> simp only [Drift] at * <;> ugrow [a,h,k]

theorem zero : Drift ρ r (fun [UIdx] => (0:E)) := by
  cases ρ <;> unfold Drift <;> simp only [norm_zero] <;> ugrow []

theorem via (h : Drift ρ r x) (e : Ev (x = y)) : Drift ρ r y := h.smaller (by vgrow [e])

theorem add (h : Drift ρ r x) (k : Drift ρ r y) : Drift ρ r (x+y) := h.either k (by vgrow [])
theorem neg (h : Drift ρ r x) : Drift ρ r (-x) := h.smaller (by vgrow [])
theorem sub (h : Drift ρ r x) (k : Drift ρ r y) : Drift ρ r (x-y) := h.either k (by vgrow [])

theorem prod (h : Drift ρ r x) {z : Hy F} (k : Drift ρ r z) : Drift ρ r (x,z) :=
  h.either k (by vgrow [])
theorem fst {z : Hy (E × F)} (h : Drift ρ r z) : Drift ρ r z.1 := h.smaller (by vgrow [])
theorem snd {z : Hy (E × F)} (h : Drift ρ r z) : Drift ρ r z.2 := h.smaller (by vgrow [])

variable {a b : Hy ℝ}

theorem big_real (h : Light r a) : a ≲ r := by ugrow [h.big]
theorem tiny_real (h : Dust r a) : a ≺₀ r := by ugrow [h.tiny]
theorem of_real (h : a ≲ r) : Light r a := by change ‖a‖ ≲ r; ugrow [h]
theorem little (h : a ≺₀ r) : Dust r a := by change ‖a‖ ≺₀ r; ugrow [h]

theorem self_norm (x : Hy E) : Light ‖x‖ x := Bound.refl _
theorem self (a : Hy ℝ) : Light a a := of_real (.refl _)
theorem const (z : E) : Light 1 z := Bound.const _

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem smul (h : Drift ρ r a) (k : Light s x) : Drift ρ (r*s) (a • x) :=
  h.factor k.big (by vgrow [])
theorem scale (h : Light r a) (k : Drift ρ s x) : Drift ρ (r*s) (a • x) :=
  (k.factor h.big (by vgrow [])).to (by ugrow [])

theorem app {z : Hy (E →L[ℝ] F)} (h : Drift ρ r z) (k : Light s x) :
    Drift ρ (r*s) (z x) := h.factor k.big (by vgrow [])
theorem eval {z : Hy (E →L[ℝ] F)} (h : Light r z) (k : Drift ρ s x) :
    Drift ρ (r*s) (z x) := (k.factor h.big (by vgrow [])).to (by ugrow [])
end Drift

namespace Duet
variable {x' y' : Hy E} {z w : Hy F}

theorem via (h : Duet ρ r x y) (p : Ev (x=x')) (q : Ev (y=y')) : Duet ρ r x' y' :=
  ⟨h.left.via p,h.right.via q,h.gap.via (by filter_upwards [p,q] with _ i j; rw [i,j])⟩

theorem «to» (h : Duet ρ r x y) (e : r ≲ s) : Duet ρ s x y :=
  ⟨h.left.to e,h.right.to e,h.gap.to e⟩

theorem symm (h : Duet ρ r x y) : Duet ρ r y x :=
  ⟨h.right,h.left,h.gap.neg.via (.of_forall (neg_sub ..))⟩

theorem trans (h : Duet ρ r x y) (k : Duet ρ r y y') : Duet ρ r x y' :=
  ⟨h.left,k.right,(h.gap.add k.gap).via (.of_forall (sub_add_sub_cancel ..))⟩

theorem refl (h : Light r x) : Duet ρ r x x :=
  ⟨h,h,Drift.zero.via (.of_forall (sub_self x).symm)⟩

theorem left_of_right (k : Light r y) (g : Dust r (x-y)) : Echo r x y :=
  ⟨(g.light.add k).via (.of_forall (sub_add_cancel ..)),k,g⟩

theorem dust (h : Dust r x) (k : Dust r y) : Echo r x y :=
  ⟨h.light,k.light,h.sub k⟩

theorem zero : Duet (E:=E) ρ r 0 0 := refl Drift.zero
theorem const (x : E) : Duet ρ 1 x x := refl (Drift.const x)

theorem add (h : Duet ρ r x y) (k : Duet ρ r x' y') : Duet ρ r (x+x') (y+y') :=
  ⟨h.left.add k.left,h.right.add k.right,(h.gap.add k.gap).via (.of_forall (by intro; abel))⟩

theorem neg (h : Duet ρ r x y) : Duet ρ r (-x) (-y) :=
  ⟨h.left.neg,h.right.neg,h.gap.neg.via (.of_forall (by intro; abel))⟩

theorem sub (h : Duet ρ r x y) (k : Duet ρ r x' y') : Duet ρ r (x-x') (y-y') := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem prod (h : Duet ρ r x y) (k : Duet ρ r z w) : Duet ρ r (x,z) (y,w) :=
  ⟨h.left.prod k.left,h.right.prod k.right,h.gap.prod k.gap⟩

theorem fst {a b : Hy (E × F)} (h : Duet ρ r a b) : Duet ρ r a.1 b.1 :=
  ⟨h.left.fst,h.right.fst,h.gap.fst⟩
theorem snd {a b : Hy (E × F)} (h : Duet ρ r a b) : Duet ρ r a.2 b.2 :=
  ⟨h.left.snd,h.right.snd,h.gap.snd⟩

theorem of_pair {q : Hy ℝ} {a} (h : Pair q a x y) : Duet (.timed q) 1 x y :=
  ⟨bound_near h.left, bound_near h.right, show ‖x-y‖ ≲ _ by ugrow [h.diff]⟩

theorem near {a} (h : Near (𝓝 a) x) (k : Near (𝓝 a) y) : Echo 1 x y :=
  ⟨bound_near h, bound_near k, show ‖x-y‖ ≺₀ 1 by ugrow [tiny_sub h k]⟩

theorem anchor [ProperSpace E] (h : Echo 1 x y) : ∃ a, Near (𝓝 a) x ∧ Near (𝓝 a) y := by
  obtain ⟨C,_,i⟩ := h.right.big
  obtain ⟨a,ha⟩ := exists_near_of_norm_le (C:=C) (x:=y) (i.mono (by intro _; simp))
  exact ⟨a, near_sub ha (by ugrow [h.gap.tiny]), ha⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem smul {a b : Hy ℝ} (h : Duet ρ r a b) (k : Duet ρ s x y) :
    Duet ρ (r*s) (a • x) (b • y) :=
  ⟨h.left.smul k.left,h.right.smul k.right,
    ((h.gap.smul k.left).add (h.right.scale k.gap)).via
      (.of_forall (by intro; rw [sub_smul,smul_sub,sub_add_sub_cancel]))⟩

theorem scale {a b : Hy ℝ} (h : Duet ρ 1 a b) (k : Duet ρ s x y) :
    Duet ρ s (a • x) (b • y) := (h.smul k).to (by ugrow [])

theorem app {f g : Hy (E →L[ℝ] F)} (h : Duet ρ r f g) (k : Duet ρ s x y) :
    Duet ρ (r*s) (f x) (g y) :=
  ⟨h.left.app k.left,h.right.app k.right,
    ((h.gap.app k.left).add (h.right.eval k.gap)).via
      (.of_forall (by intro; rw [sub_apply,map_sub,sub_add_sub_cancel]))⟩

theorem apply {f g : Hy (E →L[ℝ] F)} (h : Duet ρ 1 f g) (k : Duet ρ s x y) :
    Duet ρ s (f x) (g y) := (h.app k).to (by ugrow [])

end Duet

theorem Duet.map [ProperSpace E] (h : Echo 1 x y) {f : E → F} (c : Continuous f) :
    Echo 1 (f x) (f y) := by
  obtain ⟨_,u,v⟩ := h.anchor
  exact near (u.map c.continuousAt) (v.map c.continuousAt)

section
variable [NormedSpace ℝ E]

theorem Duet.rebase (h : Echo r x y) :
    ∃ u v : Hy E, Echo 1 u v ∧ Ev (r • u = x) ∧ Ev (r • v = y) := by
  suffices e : ∀ z : Hy E, Light r z → Ev (r • r⁻¹ • z = z) from
    ⟨_, _, ((Duet.refl (Drift.self r⁻¹)).smul h).to (by ugrow []), e x h.left,e y h.right⟩
  intro z a
  obtain ⟨_,_,b⟩ := a.big
  filter_upwards [b] with _ k
  by_cases g : r = 0
  · simp [g] at k
    simp [k]
  rw [smul_smul,mul_inv_cancel₀ g,one_smul]

theorem Duet.tinted [ProperSpace E] [ProperSpace F] [NormedSpace ℝ G]
    {u v : Hy F} (k : Echo 1 u v) (h : Echo r x y)
    (p : F → E → G) (c : Continuous (Function.uncurry p))
    (w : ∀ a b (d : ℝ), p a (d • b) = d • p a b) :
    Echo r (p u x) (p v y) := by
  obtain ⟨z,t,i,a,b⟩ := h.rebase
  have j : Echo 1 (p u z) (p v t) := (k.prod i).map c
  exact (((Duet.refl (Drift.self r)).smul j).to (by ugrow [])).via
    (a.mono fun e => by rw [← w,e]) (b.mono fun e => by rw [← w,e])

end

theorem Duet.tinted₂ [ProperSpace E] [ProperSpace F] [ProperSpace G]
    [NormedSpace ℝ E] [NormedSpace ℝ G]
    {u v : Hy F} {i j : Hy G} (k : Echo 1 u v) (h : Echo r x y) (q : Echo s i j)
    (p : F → E → G → ℝ) (c : Continuous (fun a : F × E × G => p a.1 a.2.1 a.2.2))
    (w : ∀ a b t (d e : ℝ), p a (d • b) (e • t) = d * e * p a b t) :
    Echo (r*s) (p u x i) (p v y j) := by
  obtain ⟨z,t,l,a,b⟩ := h.rebase
  obtain ⟨m,n,o,d,e⟩ := q.rebase
  have g : Echo 1 (p u z m) (p v t n) := (k.prod (l.prod o)).map c
  refine (((Duet.refl (Drift.self (r*s))).smul g).to (by ugrow [])).via ?_ ?_
  · filter_upwards [a,d] with _ A B
    rw [smul_eq_mul, ← w,A,B]
  · filter_upwards [b,e] with _ A B
    rw [smul_eq_mul, ← w,A,B]

/-! ## The spatial operators in normalized units

Inputs: normalized value slots. Parameters: a value, reciprocal,
scaled gradient for the conformal weight; scaled potential, scaled
log wall gradient and derivative.
-/

abbrev Terrain := (ℝ × ℝ × X3) × (ℝ × X3 × (I3 → X3))

def dye (m : ℝ) (f : X3 → ℝ) (x : X3) :=
  (f x,(f x)⁻¹,ℓ m x • D f x)

def hill (m : ℝ) (x : X3) :=
  (ℓ m x * (m/z m x), ℓ m x • lead m x, (ℓ m x)^2 • D (lead m) x)

def terrain (m : ℝ) (f : X3 → ℝ) (x : X3) : Terrain :=
  (dye m f x,hill m x)

namespace Terrain

variable (t : Terrain)

def strainRow (p : ℝ) (u : HVal) : M3 :=
  tf (Matrix.of fun i j => (u.2 i).2 j + p * t.2.2.1 i * u.1.2 j)

def B (u : HVal) : YVal :=
  ((-t.1.1^3 * u.1.1 / 2) • (1:M3),
   fun i => ((-t.1.1^3 * (u.2 i).1 - 3*t.1.1^2*t.1.2.2 i*u.1.1)/2) • (1:M3),
   (t.1.2.1^4/2) • t.strainRow 2 u)

def P (v : YVal) : Smear :=
  (-t.1.1^3 * v.2.2.trace / 2,
   fun j => (∑ i,
     (t.1.2.1^4 * tf (v.2.1 i) i j -
       (4*t.1.2.1^5*t.1.2.2 i + 2*t.1.2.1^4*t.2.2.1 i) * tf v.1 i j))/2)

def L (u v : HVal) : ℝ :=
  (∑ i, ((u.2 i).1 + t.2.2.1 i * u.1.1) * (v.2 i).1)
    + 3*t.2.1^2*u.1.1*v.1.1
    + mdot (t.strainRow 2 u) (t.strainRow 1 v)

def dRow (v : Fork) (k : I3) :=
  tf (Matrix.of fun i j =>
    (v.2 k i).2 j + t.2.2.2 k i * v.1.1.2 j + t.2.2.1 i * (v.1.2 k).2 j)

def A (v : Fork) : Smear :=
  ((∑ i, (-(v.2 i i).1 + t.2.2.1 i * (v.1.2 i).1)) + 3*t.2.1^2*v.1.1.1,
   fun j => -(∑ i, (t.dRow v i i j - 2*t.2.2.1 i*t.strainRow 1 v.1 i j)))

section
variable {m : ℝ} {x : X3} (g : x ∈ ball m) (f : X3 → ℝ)
variable {ξ : Smearing}
include g

theorem row (p : ℝ) :
    strain m p ξ x = (terrain m f x).strainRow p (hval m ξ x) := by
  unfold strain strainRow
  congr 1
  ext
  bill_entries [hval,terrain,hill]
  tensor_ring [mul_inv_cancel₀ (Slab.ℓ_pos g).ne']

theorem l (φ ξ : Smearing) :
    lDensity m φ ξ x = (terrain m f x).L (hval m φ x) (hval m ξ x) := by
  unfold lDensity L
  rw [row g f,row g f]
  bill_entries [hval,terrain,hill]
  tensor_ring! [mul_inv_cancel₀ (Slab.ℓ_pos g).ne']

variable {f}

theorem b (p : SmoothNear f x) (a : SmoothNear ξ x) :
    yval m (lifted m f ξ) x = (terrain m f x).B (hval m ξ x) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · ext
    bill_entries [lifted,yval,B,hval,terrain,dye]
    tensor_ring
  · unfold yval lifted
    simp only
    rw [partial_step]
    bill_diff
    ext
    bill_entries [B,hval,terrain,dye,partial_D]
    norm_num only
    tensor_ring! [mul_inv_cancel₀ (Slab.ℓ_pos g).ne']
  · change _ • strain m 2 ξ x = _
    rw [row g f]
    simp [B,terrain,dye]

omit g in
private theorem tf_step {u : X3 → M3} (a : SmoothNear u x) (v) :
    Track (fun y => tf (u y)) x v (tf (u x)) (tf (step u x v)) := by
  unfold tf; bill_track
  simp [step]

theorem p {u : FieldPair} (q : SmoothNear f x) (nz : f x ≠ 0) (a : SmoothNear u x) :
    checkP m f u x = (terrain m f x).P (yval m u x) := by
  refine Prod.ext rfl (funext fun j => ?_)
  unfold checkP divW
  simp only [partial_step]
  bill_diff [tf_step]
  · simp only [P,yval,terrain,dye,hill,tf_smul,step,partial_D]
    bill_entries [partial_D]
    norm_num [← inv_pow]
    tensor_ring! [mul_inv_cancel₀ (Slab.ℓ_pos g).ne',mul_inv_cancel₀ nz]
  · exact pow_ne_zero _ nz

variable (f)
omit g in
theorem row_scale (p : ℝ) (u : HVal) (a : ℝ) (t : Terrain) :
    t.strainRow p (a • u) = a • t.strainRow p u := by
  rw [strainRow,strainRow,← tf_smul]
  congr 1
  ext
  bill_entries []
  tensor_ring

private theorem d_row (a : SmoothNear ξ x) (k) :
    D (strain m 1 ξ) x k = (terrain m f x).dRow (antenna m ξ x) k := by
  rw [partial_step]
  unfold strain
  -- expand tf too
  have p := smooth_lead g
  unfold tf
  bill_diff
  ext
  bill_entries [dRow,terrain,hill,antenna,hval,tf,partial_D]
  tensor_ring! [mul_inv_cancel₀ (Slab.ℓ_pos g).ne']

theorem a (h : SmoothNear ξ x) :
    elliptic m ξ x = (terrain m f x).A (antenna m ξ x) := by
  unfold elliptic divW A
  simp only [d_row g f h,row g f,antenna,row_scale]
  ext
  all_goals
    bill_entries [terrain,hill,hval]
    tensor_ring! [mul_inv_cancel₀ (Slab.ℓ_pos g).ne']

end

private theorem dRow_scale (v : Fork) (k) (r : ℝ) : t.dRow (r • v) k = r • t.dRow v k := by
  rw [dRow,dRow,← tf_smul]
  congr 1
  ext; bill_entries []; tensor_ring!

theorem B_scale (u) (r : ℝ) : t.B (r • u) = r • t.B u := by
  ext
  all_goals bill_entries [B,row_scale]; tensor_ring!

theorem P_scale (u) (r : ℝ) : t.P (r • u) = r • t.P u := by
  ext
  all_goals bill_entries [P,tf_smul]; tensor_ring!

theorem L_scale (u v) (r s : ℝ) : t.L (r • u) (s • v) = r*s*t.L u v := by
  bill_entries [L,mdot,row_scale]; tensor_ring!

theorem A_scale (v) (r : ℝ) : t.A (r • v) = r • t.A v := by
  ext
  all_goals bill_entries [A,dRow_scale,row_scale]; tensor_ring!

end Terrain

private theorem globally {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (h : ∀ x, SmoothNear f x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

namespace Duet
variable {t z : Hy Terrain} (h : Echo 1 t z)
include h

theorem b {u v : Hy HVal} (a : Echo r u v) : Echo r (t.B u) (z.B v) := by
  refine h.tinted a Terrain.B ?_ Terrain.B_scale
  apply globally; intro; unfold Function.uncurry Terrain.B Terrain.strainRow; bill_track

theorem p {u v : Hy YVal} (a : Echo r u v) : Echo r (t.P u) (z.P v) := by
  refine h.tinted a Terrain.P ?_ Terrain.P_scale
  apply globally; intro; unfold Function.uncurry Terrain.P; bill_track

theorem l {u v i j : Hy HVal} (a : Echo r u v) (b : Echo s i j) :
    Echo (r*s) (t.L u i) (z.L v j) := by
  refine h.tinted₂ a b Terrain.L ?_ Terrain.L_scale
  apply globally; intro; unfold Terrain.L Terrain.strainRow mdot; bill_track

theorem a {u v : Hy Fork} (a : Echo r u v) : Echo r (t.A u) (z.A v) := by
  refine h.tinted a Terrain.A ?_ Terrain.A_scale
  apply globally; intro; unfold Function.uncurry Terrain.A Terrain.dRow Terrain.strainRow; bill_track

end Duet

/-- Compatible changes of the length unit, in both directions. -/
structure Rhythm (ρ : Pace) (m n : Hy ℝ) (x : Hy X3) : Prop where
  left : Ev (x ∈ ball m)
  right : Ev (x ∈ ball n)
  tempo : Duet ρ 1 1 (ℓ m x / ℓ n x)
  back : Duet ρ 1 1 (ℓ n x / ℓ m x)

-- NB: specify type of 1 via right expression.

namespace Rhythm
variable {m n : Hy ℝ} {x : Hy X3} (k : Rhythm ρ m n x)
include k

theorem symm : Rhythm ρ n m x := ⟨k.right,k.left,k.back,k.tempo⟩

theorem yval {u : Hy FieldPair} (a : Light r (yval m u x)) :
    Duet ρ r (yval m u x) (yval n u x) := by
  refine ((k.tempo.scale (.refl a.fst)).prod (.refl a.snd)).via ?_ ?_
  · exact .of_forall (Prod.ext (one_smul ℝ _) rfl)
  · filter_upwards [k.left] with _ c
    refine Prod.ext ?_ rfl
    simp only [Slab.yval,smul_smul]
    congr 1
    field_simp [(Slab.ℓ_pos c).ne']

theorem hval {ξ : Hy Smearing} (a : Light r (hval m ξ x)) :
    Duet ρ r (hval m ξ x) (hval n ξ x) := by
  refine ((k.tempo.scale (.refl a.fst)).prod (.refl a.snd)).via ?_ ?_
  · exact .of_forall (Prod.ext (one_smul ℝ _) rfl)
  · filter_upwards [k.left] with _ c
    refine Prod.ext ?_ rfl
    simp only [Slab.hval,smul_smul]
    congr 1; field_simp [(Slab.ℓ_pos c).ne']

theorem antenna {ξ : Hy Smearing} (a : Light r (antenna m ξ x)) :
    Duet ρ r (antenna m ξ x) (antenna n ξ x) := by
  refine ((k.tempo.scale ((k.tempo.scale (.refl a.fst.fst)).prod (.refl a.fst.snd))).prod
    (.refl a.snd)).via ?_ ?_
  · exact .of_forall (by intro; rw [one_smul,one_smul])
  · filter_upwards [k.left] with _ c
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    all_goals
      simp only [Bill.antenna,Slab.hval,Prod.smul_fst,Prod.smul_snd,smul_smul]
      congr 1; field_simp [(Slab.ℓ_pos c).ne']

omit k in
theorem same (hx : Ev (x ∈ ball m)) : Rhythm ρ m m x := by
  have d : Duet ρ 1 1 (ℓ m x / ℓ m x) :=
    (Duet.const 1).via (.of_forall rfl)
      (hx.mono fun c => (div_self (Slab.ℓ_pos c).ne').symm)
  exact ⟨hx,hx,d,d⟩

omit k in
theorem small {q : Hy ℝ} (p : Rhythm (.timed q) m n x) (e : q ≺ 1) :
    Rhythm .tiny m n x := by
  have h {b : Hy ℝ} (d : Duet (.timed q) 1 1 b) : Echo 1 1 b :=
    ⟨d.left,d.right,show ‖1-b‖ ≺₀ 1 by ugrow [d.gap.timed (q:=q),e]⟩
  exact ⟨p.left,p.right,h p.tempo,h p.back⟩
end Rhythm

section
variable {m : Hy ℝ} {x : Hy X3}

theorem z_short : 1 - z m x ≲ (m * R x)^2 := by
  ugrow [show Ev (1 - z m x = (m * rad x)^2/4) from .of_forall (by intro; rw [z_eq]; ring),
    show Ev (0 ≤ rad x) from .of_forall (rad_nonneg x),
    show Ev (rad x ≤ R x) from .of_forall (rad_le_R x)]

theorem ball_zero (x : X3) : x ∈ ball 0 := by show 0 < z 0 x; simp

theorem rhythm_zero (e : Ev (x ∈ ball m)) (j : z m x ≐ 1) :
    Rhythm (.timed ((m * R x)^2)) m 0 x := by
  have p : Ev (ℓ m x / ℓ 0 x = z m x) := .of_forall (by
    intro; simp only [ℓ,z_flat,mul_one]; field_simp [(Slab.R_pos x).ne'])
  have q : Ev (ℓ 0 x / ℓ m x = (z m x)⁻¹) := p.mono fun h => by rw [← h,inv_div]
  have d : Ev (1 - ℓ 0 x / ℓ m x = -(1-z m x)/(z m x)) := by
    filter_upwards [q,e] with _ i k
    rw [i]
    field_simp [(Slab.z_pos k).ne']
    ring
  refine ⟨e,.of_forall (ball_zero x),⟨.const 1,.of_real (by ugrow [p,j]),?_⟩,
    ⟨.const 1,.of_real (by ugrow [q,j]),?_⟩⟩
  · apply Drift.of_real
    ugrow [z_short (x:=x) (m:=m), p.mono (congrArg (1 - ·))]
  · apply Drift.of_real
    ugrow [z_short (x:=x) (m:=m), j,d]

theorem base_short (near : m*R x ≺ 1) :
    Ev (x ∈ ball m) ∧ (z m x ≐ 1) := by
  refine in_ball ?_
  ugrow [near,show Ev (0 ≤ rad x) from .of_forall (rad_nonneg x),
    show Ev (rad x ≤ R x) from .of_forall (rad_le_R x)]

theorem rhythm_short (near : m*R x ≺ 1) : Rhythm .tiny m 0 x :=
  (rhythm_zero (base_short near).1 (base_short near).2).small (by ugrow [near])

-- vanishing of hill when mR tiny.

theorem light_hill (a : m ≲ 1) (e : Ev (x ∈ ball m)) : Light 1 (hill m x) := by
  unfold hill
  change ‖(_,_,_)‖ ≲ _
  vgrow [local_bound a e,lead_bound a e,Dlead_bound a e]

theorem light_dye (a : m ≲ 1) (e : Ev (x ∈ ball m)) : Light 1 (dye m ψ x) := by
  unfold dye
  change ‖(_,_,_)‖ ≲ _
  vgrow [ψ_bound x,Dψ_bound x,local_bound a e]

-- derivative explicit

def dyad (z : ℝ) (q : X3) : I3 → X3 :=
  fun i => -(q i) • q + z • ax i

theorem lead_scaled {m : ℝ} {x : X3} (g : x ∈ ball m) :
    (ℓ m x)^2 • D (lead m) x =
      dyad ((ℓ m x)^2*(-m^2/2/z m x)) (ℓ m x • lead m x) := by
  rw [(stencil_lead (fun _ h => h)).eval g]
  ext
  bill_entries [dyad,ax]; tensor_ring!

theorem dust_dyad {v : Hy ℝ} (h : Dust 1 v) (k : Dust 1 x) : Dust 1 (dyad v x) := by
  have a := (Duet.dust (h.prod k) Drift.zero).map (f := Function.uncurry dyad)
    (by apply globally; intro; unfold Function.uncurry dyad; bill_track)
  simpa [Function.uncurry,show dyad 0 0 = 0 by ext; simp [dyad]] using a.gap

theorem dust_hill (a : m ≲ 1) (near : m*R x ≺ 1) : Dust 1 (hill m x) := by
  have e := (base_short near).1
  have k := local_bound a e
  have h : Dust 1 (ℓ m x • lead m x) := by
    change ‖_ • _‖ ≺₀ _
    unfold lead; vgrow [near,k]
  refine (Drift.little (by ugrow [near,k])).prod (h.prod ?_)
  exact (dust_dyad (Drift.little (by ugrow [near,k])) h).via (e.mono fun hx => (lead_scaled hx).symm)

/-- Static spatial match. -/
structure Tuning (m n : Hy ℝ) (f g : Hy (X3 → ℝ)) (x : Hy X3) : Prop
    extends Rhythm .tiny m n x where
  first : Ev (SmoothNear f x ∧ f x ≠ 0)
  second : Ev (SmoothNear g x ∧ g x ≠ 0)
  color : Echo 1 (terrain m f x) (terrain n g x)

theorem ψ_ready (x : X3) : SmoothNear ψ x ∧ ψ x ≠ 0 :=
  ⟨.of_forall (fun _ => Slab.smooth_ψ.contDiffAt),(Slab.ψ_pos _).ne'⟩

theorem tune_af (a : m ≲ 1) (near : m*R x ≺ 1) : Tuning m 0 ψ ψ x := by
  have h := rhythm_short near
  refine ⟨h,.of_forall (ψ_ready _),.of_forall (ψ_ready _),
    Duet.prod ?_ (Duet.dust (dust_hill a near) (dust_hill (by ugrow []) (by ugrow [])))⟩
  have b := light_dye a h.left
  refine (Duet.refl b.fst).prod ((Duet.refl b.snd.fst).prod
    ((h.back.scale (.refl b.snd.snd)).via (.of_forall (one_smul ℝ _)) ?_))
  filter_upwards [h.left] with _ e
  simp only [dye,smul_smul,div_mul_cancel₀ _ (Slab.ℓ_pos e).ne']

theorem away_rad (far : 1 ≺ R x) (r : ℝ) : Ev (r < rad x) := by
  ugrow [far,rad_bound x,Bound.const r]

theorem tune_hyp (a : m ≲ 1) (e : Ev (x ∈ ball m)) (far : 1 ≺ R x) :
    Tuning m m ψ (fun _ => 1) x := by
  refine ⟨Rhythm.same e,.of_forall (ψ_ready _),.of_forall ⟨by bill_track,one_ne_zero⟩,
    Duet.prod ?_ (Duet.refl (light_hill a e))⟩
  simp only [dye,inv_one,D_const,smul_zero]
  have f : ψ x - 1 ≺ 1 := by
    have k : Ev (ψ x - 1 = 1/(2*rad x)) :=
      (away_rad far 1.5).mono fun h => sub_eq_of_eq_add' (ψ_eq h)
    ugrow [far,rad_bound x,k]
  refine (Duet.left_of_right (.const 1) (.little (by ugrow [f]))).prod
    ((Duet.left_of_right (.const 1) (.little ?_)).prod (Duet.dust ?_ .zero))
  · have i : Ev ((ψ x)⁻¹ - 1 = -(ψ x - 1) / ψ x) :=
      .of_forall (by intro; field_simp [(Slab.ψ_pos x).ne']; ring)
    ugrow [i,f,ψ_bound x]
  · change ‖_ • _‖ ≺₀ _
    vgrow [Dψ_bound x,local_bound a e,far]

end

namespace Tuning
variable {m n : Hy ℝ} {f g : Hy (X3 → ℝ)} {x : Hy X3} (h : Tuning m n f g x)
variable {u v : Hy FieldPair} {φ ξ : Hy Smearing}
include h

theorem symm : Tuning n m g f x :=
  ⟨h.toRhythm.symm,h.second,h.first,h.color.symm⟩

theorem lifted (a : Ev (SmoothNear φ x)) (c : Light r (hval m φ x)) :
    Echo r (yval m (lifted m f φ) x) (yval n (lifted n g φ) x) := by
  refine (h.color.b (h.toRhythm.hval c)).via ?_ ?_
  · filter_upwards [h.left,h.first,a] with _ i j k using (Terrain.b i j.1 k).symm
  · filter_upwards [h.right,h.second,a] with _ i j k using (Terrain.b i j.1 k).symm

theorem check (a : Ev (SmoothNear u x)) (b : Ev (SmoothNear v x))
    (c : Echo r (yval m u x) (yval n v x)) :
    Echo r (checkP m f u x) (checkP n g v x) := by
  refine (h.color.p c).via ?_ ?_
  · filter_upwards [h.left,h.first,a] with _ i j k using (Terrain.p i j.1 j.2 k).symm
  · filter_upwards [h.right,h.second,b] with _ i j k using (Terrain.p i j.1 j.2 k).symm

theorem check_scaled (a : Ev (SmoothNear u x)) (b : Ev (SmoothNear v x)) {d : Hy ℝ}
    (c : Echo r (d • yval m u x) (yval n v x)) :
    Echo r (d • checkP m f u x) (checkP n g v x) := by
  refine (h.color.p c).via ?_ ?_
  · filter_upwards [h.left,h.first,a] with _ i j k
    rw [Terrain.P_scale,Terrain.p i j.1 j.2 k]
  · filter_upwards [h.right,h.second,b] with _ i j k using (Terrain.p i j.1 j.2 k).symm

theorem l (c : Light r (hval m φ x)) (d : Light s (hval m ξ x)) :
    Echo (r*s) (lDensity m φ ξ x) (lDensity n φ ξ x) :=
  (h.color.l (h.toRhythm.hval c) (h.toRhythm.hval d)).via
    (h.left.mono fun e => (Terrain.l e _ _ _).symm)
    (h.right.mono fun e => (Terrain.l e _ _ _).symm)

theorem elliptic (a : Ev (SmoothNear ξ x)) (c : Light r (antenna m ξ x)) :
    Echo r (elliptic m ξ x) (elliptic n ξ x) :=
  (h.color.a (h.toRhythm.antenna c)).via
    ((h.left.and a).mono fun ⟨e,i⟩ => (Terrain.a e f i).symm)
    ((h.right.and a).mono fun ⟨e,i⟩ => (Terrain.a e g i).symm)

end Tuning

end
/-! ## Scene score -/

/-- Physical time of parameters. -/
abbrev Data.atTime (d : Data) (p : Params) := d.δ * p.1

namespace Scene

def ferry (s : Scene) (t : ℝ) (ξ : Smearing) : Train := sceneAt (s.send ξ) t

def tempoPrice (s : Scene) (a t : ℝ) (x : X3) := veloPrice (s.tag a (tx t x))

def receiver (s : Scene) (a t : ℝ) (x : X3) := recordTag (s.tag a (tx t x))

variable {s : Scene} {t : ℝ} {x : X3} {ξ : Smearing}
namespace OpenAt
variable (h : s.OpenAt (tx t x)) (k : SmoothNear ξ x)
include h k

theorem ferry (a) :
    parcel s.m (s.ferry t ξ) x = s.receiver a t x (antenna s.m ξ x) := by
  have i : SmoothNear ξ (sp (tx t x)) := by simpa
  have j := h.record i a
  rw [sp_tx] at j
  exact Eq.trans (pack_parcel (s:=s) (h.send_actor i).smooth).symm j

theorem ferry_ok :
    SmoothNear (s.ferry t ξ).1 x ∧ SmoothNear (s.ferry t ξ).2 x := by
  have i := (h.send_actor (show SmoothNear ξ (sp (tx t x)) by simpa)).smooth
  exact ⟨show SmoothNear (fun y => (s.send ξ (tx t y)).1) x by bill_track,
    show SmoothNear (fun y => (s.send ξ (tx t y)).2) x by bill_track⟩

end OpenAt
end Scene

structure Score (ρ : Pace) (s j : Hy Scene) (a t : Hy ℝ) (x : Hy X3) : Prop
    extends Rhythm ρ s.m j.m x where
  first : Ev (s.OpenAt (tx t x))
  second : Ev (j.OpenAt (tx t x))
  price : Duet ρ 1 (s.priceAt t x) (j.priceAt t x)
  velocity : Duet ρ 1 (s.tempoPrice a t x) (j.tempoPrice a t x)
  receiver : Duet ρ 1 (s.receiver a t x) (j.receiver a t x)

variable {r q : Hy ℝ} {ρ : Pace}
variable {s j : Hy Scene} {a t : Hy ℝ} {x : Hy X3}

theorem Rhythm.parcel {m n : Hy ℝ} (k : Rhythm ρ m n x) {v : Hy Train}
    (h : Light r (parcel m v x)) :
    Duet ρ r (parcel m v x) (parcel n v x) :=
  (k.yval h.fst).prod (k.hval h.snd)

def rank (t : Tag) := rate (tagTicket t)

theorem smooth_rank {t} (e : Quite t) : SmoothNear rank t :=
  (smooth_rate (q:=tagTicket t) e).comp (smooth_tagTicket t)

namespace Score

theorem timed (h : Rhythm (.timed q) s.m j.m x)
    (c : Ev (s.OpenAt (tx t x))) (d : Ev (j.OpenAt (tx t x))) {z}
    (e : Quite z) (p : Pair q z (s.tag a (tx t x)) (j.tag a (tx t x))) :
    Score (.timed q) s j a t x :=
  ⟨h,c,d,.of_pair (p.map (smooth_rank e)),.of_pair (p.map (smooth_veloPrice e)),
    .of_pair (p.map (smooth_recordTag e))⟩

theorem near (h : Rhythm .tiny s.m j.m x)
    (c : Ev (s.OpenAt (tx t x))) (d : Ev (j.OpenAt (tx t x))) {z} (e : Quite z)
    (p : Near (𝓝 z) (s.tag a (tx t x))) (u : Near (𝓝 z) (j.tag a (tx t x))) :
    Score .tiny s j a t x := by
  have matchAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Tag → E}
      (k : SmoothNear f z) : Echo 1 (f (s.tag a (tx t x))) (f (j.tag a (tx t x))) :=
    .near (p.map k.continuousAt) (u.map k.continuousAt)
  exact ⟨h,c,d,matchAt (smooth_rank e),matchAt (smooth_veloPrice e),matchAt (smooth_recordTag e)⟩

variable (h : Score ρ s j a t x)
include h

theorem symm : Score ρ j s a t x :=
  ⟨h.toRhythm.symm,h.second,h.first,h.price.symm,h.velocity.symm,h.receiver.symm⟩

theorem ferry {ξ : Hy Smearing} (k : Ev (SmoothNear ξ x)) (p : Light r (antenna s.m ξ x)) :
    Duet ρ r (parcel s.m (s.ferry t ξ) x) (parcel j.m (j.ferry t ξ) x) :=
  (h.receiver.apply (h.toRhythm.antenna p)).via
    ((h.first.and k).mono fun ⟨u,v⟩ => (u.ferry v a).symm)
    ((h.second.and k).mono fun ⟨u,v⟩ => (u.ferry v a).symm)

end Score

/-- Match to a static model on this slice. -/
structure Chord (d : Hy Data) (p : Hy Params) (j : Hy Scene)
    (f : Hy (X3 → ℝ)) (x : Hy X3) : Prop where
  score : Score .tiny (d.scene p.2) j d.m (d.atTime p) x
  tuning : Tuning d.m j.m ψ f x

variable {d : Hy Data} {p : Hy Params} {f : Hy (X3 → ℝ)}

theorem Shape.chord_af (h : Shape d p) (hx : Ev (x ∈ exterior d.m)) (near : d.m*R x ≺ 1) :
    Chord d p af ψ x := by
  obtain ⟨v,k⟩ := h.view (hx.mono exterior_shell)
  have u := tune_af h.tiny.bound near
  refine ⟨Score.near u.toRhythm ?_ ?_ (Prism.nice k.box) k.tagHere (k.tagAF near),u⟩
  · exact (h.ready.and hx).mono fun ⟨a,b⟩ => a.at_point b
  · filter_upwards [hx] with _ b
    exact (exact_af (edge_large.trans_le (exterior_shell b).1) _).here.openAt

theorem Shape.chord_hyp (h : Shape d p) (hx : Ev (x ∈ exterior d.m)) (far : 1 ≺ R x) :
    Chord d p (hyp d.m) (fun _ => 1) x := by
  obtain ⟨v,k⟩ := h.view (hx.mono exterior_shell)
  have u := tune_hyp h.tiny.bound (hx.mono And.left) far
  refine ⟨Score.near u.toRhythm ?_ ?_ (Prism.nice k.box) k.tagHere (k.tagHyp far),u⟩
  · exact (h.ready.and hx).mono fun ⟨a,b⟩ => a.at_point b
  · filter_upwards [hx] with _ b
    exact (Hyper.exact_hyp b.1 _).here.openAt

theorem Chord.weak {φ ξ : Hy Smearing} (h : Chord d p j f x)
    (a : Ev (SmoothNear φ x)) (u : Light r (hval d.m φ x)) (v : Light q (hval d.m ξ x)) :
    Echo (r*q)
      ((d.scene p.2).credit (d.atTime p) (bRaw d.m φ) ξ x - lDensity d.m φ ξ x)
      (j.credit (d.atTime p) (lifted j.m f φ) ξ x - lDensity j.m φ ξ x) :=
  ((h.score.price.apply ((h.tuning.lifted a u).prod .zero)).app
    (Duet.zero.prod (h.tuning.toRhythm.hval v))).sub (h.tuning.l u v)

variable {ξ : Hy Smearing}

/-- The strong spatial gauge discrepancy in a matched scene. -/
theorem Score.strong (h : Score .tiny s j a t x)
    (c : Tuning s.m j.m ψ f x)
    (k : Ev (SmoothNear ξ x)) (b : Light r (antenna s.m ξ x))
    (e : Ev (checkP j.m f (j.spawn t ξ) x = -(elliptic j.m ξ x))) :
    Dust r (gauge s.m (s.spawn t ξ) x + elliptic s.m ξ x) := by
  have u := (h.ferry k b).fst
  refine ((c.check ((h.first.and k).mono fun ⟨o,w⟩ => (o.ferry_ok w).1)
    ((h.second.and k).mono fun ⟨o,w⟩ => (o.ferry_ok w).1) u).add (c.elliptic k b)).gap.via ?_
  filter_upwards [e] with _ p
  change checkP j.m f (j.ferry t ξ).1 x = _ at p
  rw [p,neg_add_cancel,sub_zero]
  rfl

theorem Shape.strong_at [EE.Theory] (h : Shape d p)
    (hx : Ev (x ∈ exterior d.m))
    (k : Ev (SmoothNear ξ x)) (b : Light r (antenna d.m ξ x)) :
    Dust r (gauge d.m (d.ship p ξ).1 x + elliptic d.m ξ x) := by
  by_cases far : 1 ≺ R x
  · have c := h.chord_hyp hx far
    refine c.score.strong c.tuning k b ?_
    filter_upwards [hx,k] with _ i a using Hyper.strong_hyp i.1 _ a
  · have near : d.m * R x ≺ 1 := by ugrow [h.tiny,far]
    have c := h.chord_af hx near
    refine c.score.strong c.tuning k b ?_
    filter_upwards [hx,k] with _ i a using strong_af (edge_large.trans_le (exterior_shell i).1) _ a

namespace Drift
variable {E : Type} [NormedAddCommGroup E] {z : Hy E}
theorem small (h : Dust 1 z) : ‖z‖ ≺ 1 := by ugrow [h.tiny]
theorem small_real {a : Hy ℝ} (h : Dust 1 a) : a ≺ 1 := by ugrow [h.small]

theorem smul_tiny [NormedSpace ℝ E] {b : Hy ℝ} (h : Dust r z) (k : b*r ≲ q) :
    Dust q (b • z) := ((self b).scale h).to k

end Drift

theorem weight_dust {U : Hy (Set X3)} (k : Ev (Test U ξ))
    (h : Pool fun (x : Hy X3) w => Ev (x ∈ U) → Dust (w / R x) (ξ x)) :
    weight ξ ≺ 1 := by
  have i : weight ξ ≺₀ 1 := by
    refine Pool.ltwo_little (h.mono ?_)
    intro x w a
    rcases caseEv (x ∈ U) with e | e
    · exact (a e).smul_tiny (by ugrow [])
    · refine Drift.zero.via ?_ |>.tiny
      filter_upwards [k,e] with _ c j
      simp [(c.off j).self_of_nhds]
  ugrow [i]

theorem Shape.strong [EE.Theory] (h : Shape d p) (k : Ev (Test (exterior d.m) ξ))
    (a : cost d.m ξ ≲ 1) :
    (‖(yCore d.m).ι (office.gauge d p ξ)‖ ≲ 1) ∧
    (weight (gauge d.m (office.gauge d p ξ) + elliptic d.m ξ) ≺ 1) := by
  constructor
  · have i := (ship_bound h.ready k).trans a
    change ‖(board d.m (d.ship p ξ)).1‖ ≲ _
    vgrow [i]
  · refine weight_dust (U:=exterior d.m) ?_ ?_
    · filter_upwards [h.ready,k] with _ g j
      exact (test_gauge (exterior_sub _) (g.ride_ship j).pair.toTest).add
        (test_elliptic (exterior_sub _) j)
    · refine (antenna_pool (k.mono Test.full)).mono (fun x w v e => h.strong_at e
        (k.mono fun j => .of_forall fun _ => j.smooth.contDiffAt) ?_)
      exact (v (e.mono And.left)).trans (by ugrow [a])

section
variable {x : X3}

private theorem D_mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X3 → E}
    (a : SmoothNear f x) (b : SmoothNear g x) (c : ℝ) :
    D (c • f + g) x = c • D f x + D g x := by
  funext i
  rw [partial_step]
  change step (fun y => c • f y + g y) _ _ = _
  bill_diff
  simp [partial_D]

variable {ξ η : Smearing}

theorem antenna_mix (a : SmoothNear ξ x) (b : SmoothNear η x) (m c : ℝ) :
    antenna m (c • ξ + η) x = c • antenna m ξ x + antenna m η x := by
  have eq : D (c • ξ + η) =ᶠ[𝓝 x] c • D ξ + D η := by
    filter_upwards [a.eventually,b.eventually] with _ p q using D_mix p q c
  unfold antenna hval
  rw [D_congr eq,D_mix a b,D_mix (by bill_track) (by bill_track)]
  simp [smul_add,smul_comm ((ℓ m x)⁻¹) c]

-- decoding raw value

def unload (m : ℝ) (x : X3) (n : Net) : Duo :=
  ((ℓ m x • n.1.1,n.1.2.2), ℓ m x • n.2.1)

theorem unload_parcel {m : ℝ} (k : x ∈ ball m) (u : Train) :
    unload m x (parcel m u x) = location u x := by
  simp [unload,parcel,yval,hval,location,smul_smul,(Slab.ℓ_pos k).ne']

variable {s : Scene} {t : ℝ}

theorem Scene.OpenAt.ferry_location (h : s.OpenAt (tx t x)) (a : SmoothNear ξ x) :
    location (s.ferry t ξ) x = unload s.m x (s.receiver 1 t x (antenna s.m ξ x)) := by
  have k := h.pos
  rw [← h.ferry a,unload_parcel]
  show 0 < z s.m x
  simpa [Scene.Z] using k

theorem Scene.OpenAt.ferry_linear (h : s.OpenAt (tx t x)) (a : SmoothNear ξ x)
    (b : SmoothNear η x) (c : ℝ) :
    location (s.ferry t (c • ξ + η)) x =
      c • location (s.ferry t ξ) x + location (s.ferry t η) x := by
  have u : SmoothNear (fun y => c • ξ y + η y) x := by bill_track
  rw [h.ferry_location a,h.ferry_location b,h.ferry_location (ξ := c • ξ + η) u,
    antenna_mix a b,map_add,map_smul]
  unfold unload
  simp [smul_add,smul_comm (ℓ ..) c]

theorem Data.Ready.gauge_test {d : Data} {p : Params} (k : d.Ready p) (a : Test (exterior d.m) ξ) :
    PairTest (exterior d.m) (office.gauge d p ξ) := (k.ride_ship a).pair

theorem Data.Ready.gauge_linear {d : Data} {p : Params} (k : d.Ready p)
    (a : Test (exterior d.m) ξ) (b : Test (exterior d.m) η) (c : ℝ) :
    office.gauge d p (c • ξ + η) = c • office.gauge d p ξ + office.gauge d p η := by
  funext x
  by_cases i : x ∈ exterior d.m
  · exact congrArg Prod.fst ((k.at_point i).ferry_linear
      (ξ:=ξ) (η:=η) (.of_forall fun _ => a.smooth.contDiffAt)
      (.of_forall fun _ => b.smooth.contDiffAt) c)
  · exact (((k.gauge_test ((a.smul c).add b)).off i).trans
      ((((k.gauge_test a).smul c).add (k.gauge_test b)).off i).symm).self_of_nhds

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
