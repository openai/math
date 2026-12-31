module

public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.LabelTensor
public import OAI.NumberTheory.Langlands.Meter.MulJoint
public import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Elementary cocycle calculus

In a complete independent system:

* an edge split by a unary label automatically satisfies triangles
* splittings are unique up to right translation
* a compatible gauge change preserves the triangle law, and transports
  splittings in both directions.

Completeness is used to get joint readings and work with the partial group
calculus of `Meter.MulJoint`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

namespace Meter

variable [S.Complete] [S.Independent]

section Pair
variable [StandardBorelSpace A] [StandardBorelSpace B] (m : S.Label X A) (n : S.Label Y B)

theorem joint_cyl_lcyl : (m.cyl Y).Joint (n.lcyl X) :=
  (m.commute_cyl_lcyl n).joint

theorem measure_pair : (m.pair n).measure = m.measure.prod n.measure :=
  measure_pair_of_joint (m.joint_cyl_lcyl n)

theorem law_pair : (m.pair n).law = m.law.prod n.law :=
  law_pair_of_joint (m.joint_cyl_lcyl n)

end Pair

variable [StandardBorelSpace G]
  (u : S.Label X G) (v : S.Label Y G) (w : S.Label Z G)

theorem hasMul_cross : (u.cyl Y).HasMul (v.lcyl X)⁻¹ (u.cross v) :=
  (u.joint_cyl_lcyl v).inv_right.mul

theorem cross_hasMul : (u.cross v).HasMul (v.lcyl X) (u.cyl Y) := by
  simpa only [inv_inv] using (u.hasMul_cross v).inv_right

theorem push_cross {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
    (f : RankHom (S.pred (X ⊗ₒ Y)) β) :
    (u.cross v).push f = (u.cyl Y).push f * ((v.lcyl X).push f)⁻¹ := by
  simpa only [push_inv] using ((u.hasMul_cross v).push f).eq.symm

theorem cyl12_cross (Z : C) :
    (u.cross v).cyl12 Z = u.cyl (Y ⊗ₒ Z) * ((v.cyl Z).lcyl X)⁻¹ := by
  rw [← cyl12_cyl, ← cyl12_lcyl]
  exact push_cross ..

theorem lcyl_cross (X : C) :
    (v.cross w).lcyl X = (v.cyl Z).lcyl X * ((w.lcyl Y).lcyl X)⁻¹ :=
  push_cross ..

theorem cyl13_cross (Y : C) :
    (u.cross w).cyl13 Y = u.cyl (Y ⊗ₒ Z) * ((w.lcyl Y).lcyl X)⁻¹ := by
  rw [← cyl13_cyl, ← cyl13_lcyl]
  exact push_cross ..

theorem triangle_cross : S.Triangle X Y Z (u.cross v) (v.cross w) (u.cross w) := by
  rw [WireSys.Triangle, cyl12_cross, lcyl_cross, cyl13_cross]
  exact (u.commute_cyl_lcyl _).span ((v.commute_cyl_lcyl w).push _) (u.commute_cyl_lcyl _)

theorem isCocycle_edge (h : 0 < S.mass X) : S.IsCocycle X u.edge :=
  ⟨h, u.triangle_cross u u⟩

theorem connects_cross : S.Connects X Y u.edge v.edge (u.cross v) :=
  ⟨u.triangle_cross u v, u.triangle_cross v v⟩

@[simp] theorem cross_shift (g : G) :
    (u.shift g).cross (v.shift g) = u.cross v := by
  unfold cross cyl lcyl
  rw [push_shift, push_shift]
  exact (u.joint_cyl_lcyl v).shift_ratio g

variable {u v w}

theorem Commute.cyl_cross {m : S.Label X A} (h : m.Commute u) (v : S.Label Y G) :
    (m.cyl Y).Commute (u.cross v) :=
  (h.push _).hasMul_right (m.commute_cyl_lcyl v).inv_right (u.hasMul_cross v)

theorem Commute.lcyl_cross {m : S.Label Y A} (h : m.Commute v) (u : S.Label X G) :
    (m.lcyl X).Commute (u.cross v) :=
  (u.commute_cyl_lcyl m).symm.hasMul_right (h.push _).inv_right (u.hasMul_cross v)

theorem commute_cyl_cross_iff {m : S.Label X A} (hY : 0 < S.mass Y) :
    (m.cyl Y).Commute (u.cross v) ↔ m.Commute u :=
  ⟨fun h ↦ (commute_push_iff (f := S.rankCyl Y) hY).mp
    (h.hasMul_right (m.commute_cyl_lcyl v) (u.cross_hasMul v)), fun h ↦ h.cyl_cross v⟩

theorem cross_eq_one (h : u.cross v = 1) : u.cyl Y = v.lcyl X := by
  simpa only [h, one_mul] using (u.cross_hasMul v).eq.symm

end Meter

namespace Meter

variable {p : S.Label (X ⊗ₒ Y) G} {a : S.Label X G} {b : S.Label Y G}

/-- The two gauges commute with the edge. -/
structure Gaugeable (p : S.Label (X ⊗ₒ Y) G)
    (a : S.Label X G) (b : S.Label Y G) : Prop where
  left : (a.cyl Y).Commute p
  right : (b.lcyl X).Commute p

/-- Change of gauge at the two ends of an edge. Only specified if gaugeable. -/
def gauge (p : S.Label (X ⊗ₒ Y) G) (a : S.Label X G) (b : S.Label Y G) :
    S.Label (X ⊗ₒ Y) G :=
  a.cyl Y * p * (b.lcyl X)⁻¹

variable [StandardBorelSpace G] [S.Complete] [S.Independent]

namespace Gaugeable
variable (h : p.Gaugeable a b)
include h

omit [MeasurableInv G] in
theorem step : (a.cyl Y * p).Commute (b.lcyl X) :=
  (a.commute_cyl_lcyl b).mul_left h.right.symm h.left.joint

theorem hasMul : (a.cyl Y * p).HasMul (b.lcyl X)⁻¹ (p.gauge a b) :=
  h.step.inv_right.mul

theorem push_gauge {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
    (f : RankHom (S.pred (X ⊗ₒ Y)) β) :
    (p.gauge a b).push f =
      (a.cyl Y).push f * p.push f * ((b.lcyl X).push f)⁻¹ := by
  rw [← (h.hasMul.push f).eq, h.left.joint.push_mul, push_inv]

theorem commute_gauge {m : S.Label (X ⊗ₒ Y) A}
    (ha : m.Commute (a.cyl Y)) (hp : m.Commute p) (hb : m.Commute (b.lcyl X)) :
    m.Commute (p.gauge a b) :=
  (ha.mul_right hp h.left.joint).hasMul_right hb.inv_right h.hasMul

theorem back : (p.gauge a b).Gaugeable a⁻¹ b⁻¹ := by
  constructor
  · rw [cyl, push_inv]
    exact (h.commute_gauge (commute_self _) h.left (a.commute_cyl_lcyl b)).inv_left
  · rw [lcyl, push_inv]
    exact (h.commute_gauge (a.commute_cyl_lcyl b).symm h.right (commute_self _)).inv_left

theorem undo : (p.gauge a b).gauge a⁻¹ b⁻¹ = p := by
  have hx : a⁻¹.cyl Y = (a.cyl Y)⁻¹ := push_inv ..
  have hy : b⁻¹.lcyl X = (b.lcyl X)⁻¹ := push_inv ..
  have hb := (commute_self _).mul_right h.left h.left.joint
  rw [gauge, gauge, hx, hy, inv_inv, ← hb.inv_left.assoc h.step.inv_right
    (a.commute_cyl_lcyl b).inv_left.inv_right, h.left.inv_mul_cancel_left,
    h.right.symm.inv_mul_cancel_right]

end Gaugeable

variable {u : S.Label X G} {v : S.Label Y G}

theorem gaugeable_cross (ha : a.Commute u) (hb : b.Commute v) :
    (u.cross v).Gaugeable a b :=
  ⟨ha.cyl_cross v, hb.lcyl_cross u⟩

theorem gauge_cross (ha : a.Commute u) (hb : b.Commute v) :
    (u.cross v).gauge a b = (a * u).cross (b * v) := by
  have hx : (a * u).cyl Y = a.cyl Y * u.cyl Y := ha.joint.push_mul _
  have hy : (b * v).lcyl X = b.lcyl X * v.lcyl X := hb.joint.push_mul _
  have hu : (a.cyl Y).Commute (u.cyl Y) := ha.push _
  have hv : (b.lcyl X).Commute (v.lcyl X) := hb.push _
  have hb' := (a.commute_cyl_lcyl b).mul_left (u.commute_cyl_lcyl b) hu.joint
  have hv' := (a.commute_cyl_lcyl v).mul_left (u.commute_cyl_lcyl v) hu.joint
  rw [gauge, cross, cross, hx, hy,
    ← hu.assoc (u.commute_cyl_lcyl v).inv_right (a.commute_cyl_lcyl v).inv_right,
    hv'.inv_right.assoc hv.symm.inv_left.inv_right hb'.inv_right, hv.mul.inv.eq]

end Meter

namespace WireSys
open Meter

variable [StandardBorelSpace G] [S.Complete] [S.Independent]

theorem Triangle.gauge
    {p : S.Label (X ⊗ₒ Y) G} {q : S.Label (Y ⊗ₒ Z) G} {r : S.Label (X ⊗ₒ Z) G}
    {a : S.Label X G} {b : S.Label Y G} {c : S.Label Z G}
    (h : S.Triangle X Y Z p q r)
    (hp : p.Gaugeable a b) (hq : q.Gaugeable b c) (hr : r.Gaugeable a c) :
    S.Triangle X Y Z (p.gauge a b) (q.gauge b c) (r.gauge a c) := by
  have ep : (p.gauge a b).cyl12 Z =
      a.cyl (Y ⊗ₒ Z) * p.cyl12 Z * ((b.cyl Z).lcyl X)⁻¹ := by
    rw [← cyl12_cyl, ← cyl12_lcyl]
    exact hp.push_gauge _
  have eq : (q.gauge b c).lcyl X =
      (b.cyl Z).lcyl X * q.lcyl X * ((c.lcyl Y).lcyl X)⁻¹ := hq.push_gauge _
  have er : (r.gauge a c).cyl13 Y =
      a.cyl (Y ⊗ₒ Z) * r.cyl13 Y * ((c.lcyl Y).lcyl X)⁻¹ := by
    rw [← cyl13_cyl, ← cyl13_lcyl]
    exact hr.push_gauge _
  rw [Triangle, ep, eq, er]
  refine HasMul.gauge h ?_ (a.commute_cyl_lcyl q) ?_ (hq.left.push _)
    (p.commute_cyl12_lcyl c).symm (hq.right.push _) (a.commute_cyl_lcyl _)
    (a.commute_cyl_lcyl _) ((b.commute_cyl_lcyl c).push _)
  · rw [← cyl12_cyl]
    exact hp.left.push _
  · rw [← cyl12_lcyl]
    exact hp.right.push _

variable {p : S.Label (X ⊗ₒ X) G} {a u v : S.Label X G}

theorem IsCocycle.gauge (h : S.IsCocycle X p) (ha : p.Gaugeable a a) :
    S.IsCocycle X (p.gauge a a) :=
  ⟨h.pos, h.triangle.gauge ha ha ha⟩

namespace Splits
variable (hu : S.Splits X p u)
include hu

theorem isCocycle (hX : 0 < S.mass X) : S.IsCocycle X p :=
  hu.symm ▸ u.isCocycle_edge hX

theorem shift (g : G) : S.Splits X p (u.shift g) :=
  hu.trans (u.cross_shift u g).symm

theorem gaugeable : p.Gaugeable u u :=
  hu.symm ▸ gaugeable_cross u.commute_self u.commute_self

theorem commute_of_gaugeable (hX : 0 < S.mass X) (ha : p.Gaugeable a a) :
    a.Commute u :=
  (commute_cyl_cross_iff (v := u) hX).mp ((show p = u.cross u from hu) ▸ ha.left)

theorem commute (hv : S.Splits X p v) (hX : 0 < S.mass X) : u.Commute v :=
  hv.commute_of_gaugeable hX hu.gaugeable

theorem gauge (hX : 0 < S.mass X) (ha : p.Gaugeable a a) :
    S.Splits X (p.gauge a a) (a * u) := by
  have h := hu.commute_of_gaugeable hX ha
  exact hu.symm ▸ gauge_cross h h

end Splits

theorem canSplit_gauge (hX : 0 < S.mass X) (ha : p.Gaugeable a a) :
    S.CanSplit X (p.gauge a a) ↔ S.CanSplit X p :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, ha.undo ▸ h.gauge hX ha.back⟩, fun ⟨_, h⟩ ↦ ⟨_, h.gauge hX ha⟩⟩

end WireSys

namespace Meter
variable [StandardBorelSpace G] [S.Complete] [S.Independent]
  {a u : S.Label X G} {b v : S.Label Y G}

theorem commute_lcyl_cross_iff {m : S.Label Y A} (hX : 0 < S.mass X) :
    (m.lcyl X).Commute (u.cross v) ↔ m.Commute v :=
  ⟨fun h ↦ (commute_push_iff (f := S.rankLCyl X) hX).mp
    (h.inv_right.hasMul_right (u.commute_cyl_lcyl m).symm (u.cross_hasMul v).inv_left),
   fun h ↦ h.lcyl_cross u⟩

omit [StandardBorelSpace G] [S.Complete] [S.Independent] in
@[simp] theorem cross_one_one :
    (1 : S.Label X G).cross (1 : S.Label Y G) = 1 := by
  rw [cross, cyl, lcyl, push_one, push_one, inv_one, mul_one]

theorem cross_unique (hX : 0 < S.mass X) (hY : 0 < S.mass Y) (h : u.cross v = a.cross b) :
    ∃ g : G, u.shift g = a ∧ v.shift g = b := by
  have hu : u.Commute a :=
    (commute_cyl_cross_iff (v := b) hY).mp (h ▸ u.commute_self.cyl_cross v)
  have hv : v.Commute b :=
    (commute_lcyl_cross_iff (u := a) hX).mp (h ▸ v.commute_self.lcyl_cross u)
  have hr : (u⁻¹ * a).cross (v⁻¹ * b) = 1 := by
    rw [← gauge_cross hu.inv_left hv.inv_left, ← h,
      gauge_cross u.commute_self.inv_left v.commute_self.inv_left, inv_mul, inv_mul, cross_one_one]
  obtain ⟨g, ha, hb⟩ := const_replica hX hY (cross_eq_one hr)
  exact ⟨g, by rw [shift_eq_mul, ← ha, hu.mul_inv_cancel_left],
    by rw [shift_eq_mul, ← hb, hv.mul_inv_cancel_left]⟩

end Meter

/-- Splittings differ only by a right translation. -/
theorem WireSys.Splits.exists_shift [StandardBorelSpace G] [S.Complete] [S.Independent]
    {p : S.Label (X ⊗ₒ X) G} {u v : S.Label X G}
    (hu : S.Splits X p u) (hv : S.Splits X p v) (hX : 0 < S.mass X) :
    ∃ g : G, u.shift g = v :=
  let ⟨g, he, _⟩ := Meter.cross_unique hX hX (hu.symm.trans hv)
  ⟨g, he⟩

end OAI.NumberTheory.Langlands
