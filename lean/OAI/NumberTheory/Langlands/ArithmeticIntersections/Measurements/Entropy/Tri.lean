module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Chord

/-!
# Ternary kernel language

Properties for Film:
internal slot additivity, moving axial margins, tape grade.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

/-- Exact axial bound, with moving endpoint -/
def Flow (v : Plane) (a : ℕ → ℝ) (x : Air D) :=
  Germ.LiftRel (Margin D.ax v) (a : Germ D.f ℝ) x

variable {v : Plane} {r : ℝ}
lemma flow_feed {a} {f : ℕ → D.R} :
    Flow v a (feed f) ↔ ∀ᶠ n in D.ul, Margin D.ax v (a n) (f n) :=
  Germ.liftRel_coe

lemma flow_const {x : Air D} : Flow v (fun _ => r) x ↔ Under .ab v r x := by
  induction x using hence
  rw [flow_feed,Under.iff]

lemma Flow.one : Flow v 0 (1 : Air D) := flow_const.mpr .one

structure Tri (D : Tube) where
  run : Air D → Air D → Air D → Air D
  reg1 (y z) : Reg D (fun x => run x y z)
  reg2 (x z) : Reg D (fun y => run x y z)
  reg3 (x y) : Reg D (run x y)
  flow {v : Plane} (ax : v = D.v ∨ v = -D.v) {a b c x y z} :
    Flow v a x → Flow v b y → Flow v c z → Flow v (a+b+c) (run x y z)
  grade (T : Tape D) {a b c x y z} :
    x ∈ T.grade a → y ∈ T.grade b → z ∈ T.grade c → run x y z ∈ T.grade (a+b+c)

end Film

namespace Kaleid.Air.Reg
variable {D : Tube}
def hom {f} (hf : Reg D f) : Air D →+ Air D where
  toFun := f
  map_zero' := hf.van
  map_add' := hf.map_add

end Kaleid.Air.Reg

namespace Film
open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}
variable {v : Plane}

namespace Tri
instance : CoeFun (Tri D) (fun _ => Air D → Air D → Air D → Air D) := ⟨run⟩

variable (F : Tri D)

def rot : Tri D where
  run x y z := F y z x
  reg1 y z := F.reg3 y z
  reg2 x z := F.reg1 z x
  reg3 x y := F.reg2 y x
  flow h _ _ _ _ _ _ hx hy hz := by rw [add_assoc,add_comm]; exact F.flow h hy hz hx
  grade T _ _ _ _ _ _ hx hy hz := by rw [add_assoc,add_comm]; exact F.grade T hy hz hx

lemma add1 (u w y z) : F (u+w) y z = F u y z + F w y z :=
  (F.reg1 y z).map_add ..

lemma sum1 {ι : Type*} (s : Finset ι) (f : ι → Air D) (y z) :
    F (∑ j ∈ s, f j) y z = ∑ j ∈ s, F (f j) y z :=
  map_sum (F.reg1 y z).hom f _

lemma add2 (u w x z) : F x (u+w) z = F x u z + F x w z :=
  (F.reg2 x z).map_add ..

lemma sum2 {ι : Type*} (s : Finset ι) (f : ι → Air D) (x z) :
    F x (∑ j ∈ s, f j) z = ∑ j ∈ s, F x (f j) z :=
  map_sum (F.reg2 x z).hom f _

lemma add3 (u w x y) : F x y (u+w) = F x y u + F x y w :=
  (F.reg3 x y).map_add ..

lemma sum3 {ι : Type*} (s : Finset ι) (f : ι → Air D) (x y) :
    F x y (∑ j ∈ s, f j) = ∑ j ∈ s, F x y (f j) :=
  map_sum (F.reg3 x y).hom f _


variable {a b c : ℝ} {x y z : Air D}

lemma under (ax : v = D.v ∨ v = -D.v)
    (hx : Under .ab v a x) (hy : Under .ab v b y) (hz : Under .ab v c z) :
    Under .ab v (a+b+c) (F x y z) :=
  flow_const.mp (F.flow ax (flow_const.mpr hx) (flow_const.mpr hy) (flow_const.mpr hz))

lemma bound (ax : v = D.v ∨ v = -D.v)
    (hx : Bound .ab v a x) (hy : Bound .ab v b y) (hz : Bound .ab v c z) :
    Bound .ab v (a+b+c) (F x y z) := by
  intro d hd
  let e := (d-(a+b+c))/3
  exact (F.under ax (hx (a+e) (by dsimp [e]; linarith)) (hy (b+e) (by dsimp [e]; linarith))
    (hz (c+e) (by dsimp [e]; linarith))).mono (by dsimp [e]; linarith)

lemma pure (hx : Air.Pure a x) (hy : Air.Pure b y) (hz : Air.Pure c z) :
    Air.Pure (a+b+c) (F x y z) :=
  ⟨F.bound (.inl rfl) hx.up hy.up hz.up, by
    rw [neg_add,neg_add]; exact F.bound (.inr rfl) hx.lo hy.lo hz.lo⟩

end Tri

namespace Spot

structure ShardAt (d : Spot D) (f : ℝ) (s : Shard) : Prop where
  nn : 0 ≤ f
  at' : stamp D s = (f*d.val : ℝ)

variable {d : Spot D} {f : ℝ} {s : Shard}

def ShardAt.spot (h : d.ShardAt f s) (pos : 0 < f) : Spot D :=
  ofPick (mul_pos pos d.pos) h.at'

lemma ShardAt.pure (h : d.ShardAt f s) (x) : d.Pure f (pick D s x) :=
  ⟨h.nn,pick_pure D s h.at' _⟩

variable (d) {x y z : Air D}

private lemma locate (F : Tri D)
    (hx : Rises D x) (hy : Rises D y) (hz : Rises D z)
    (ne : d.op (F (pick D s x) y z) ≠ 0) : ∃ f, d.ShardAt f s := by
  have nf : ¬ Bound .ab (-D.v) (-(d.val+1)) (pick D s x) := by
    intro h
    exact ne ((d.land _).up.eq_zero
      ((F.bound (.inr rfl) h (Under.bound hy) (Under.bound hz)).axial_cut (.inr rfl) _ _)
      (by linarith))
  obtain ⟨f,a,b⟩ := Clean.finite d.pos hx rfl nf
  have k : pick D s (pick D s x) = pick D s x := by
    generalize x = u
    induction u using hence
    exact same (.of_forall fun _ => by dsimp; rw [CellCuts.proj_proj,inf_idem])
  have q : pick D s (pick D s x) ≠ 0 := by
    rw [k]
    exact fun h => nf (by rw [h]; exact Under.zero.bound)
  exact ⟨f,a,b.stamp_eq q⟩

lemma check_tri (F : Tri D)
    (hx : Rises D x) (hy : Rises D y) (hz : Rises D z) {A}
    (test : ∀ f g h s t u, d.ShardAt f s → d.ShardAt g t → d.ShardAt h u →
      f+g+h = 1 →
      d.op (F (pick D s x) (pick D t y) (pick D u z)) ≠ 0 →
      d.op (F (pick D s x) (pick D t y) (pick D u z)) ∈ layer D A) :
    d.op (F x y z) ∈ layer D A := by
  refine scan ((F.reg1 _ _).post .ab d.cell) x fun s =>
    scan ((F.reg2 _ _).post _ _) y fun t => scan ((F.reg3 _ _).post _ _) z fun u => ?_
  by_cases e : d.op (F (pick D s x) (pick D t y) (pick D u z)) = 0
  · unfold op at e; rw [e]; exact zero_mem _
  obtain ⟨f,a⟩ := d.locate F hx (hy.cut _ _) (hz.cut _ _) e
  obtain ⟨g,b⟩ := d.locate F.rot.rot hy (hz.cut _ _) (hx.cut _ _) e
  obtain ⟨h,c⟩ := d.locate F.rot hz (hx.cut _ _) (hy.cut _ _) e
  apply test _ _ _ _ _ _ a b c _ e
  apply mul_right_cancel₀ d.pos.ne'
  rw [add_mul,add_mul,one_mul]
  exact ((F.pure (a.pure x).mark (b.pure y).mark (c.pure z).mark).cut _ _).same (d.land _) e

end Spot

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
