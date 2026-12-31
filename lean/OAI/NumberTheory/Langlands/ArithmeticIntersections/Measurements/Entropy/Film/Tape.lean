module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Slope

/-!
# Tape: grade filtration, tests on positive spots

Work in the micro ring `Air D`. A spot is a projection landing
in a strictly positive pure axial frequency. Its projection
is an internal cell cut, the same in all charts. In particular
every positive micro of the axial mesh.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

structure Spot (D : Tube) where
  val : ℝ
  pos : 0 < val
  cell : ℕ → Cell Plane
  land (x) : Air.Pure val (cut D .ab cell x)
  common (i) : cut D .ab cell = cut D i cell

namespace Spot

variable (d : Spot D)

abbrev op := cut D .ab d.cell

def ofPick {a : ℝ} (ha : 0 < a) {s : Shard} (hs : stamp D s = a) : Spot D :=
  ⟨a,ha,strip D s,pick_pure _ _ hs,pick_eq D s⟩

structure Pure (f : ℝ) (x : Air D) : Prop where
  nn : 0 ≤ f
  mark : Air.Pure (f*d.val) x

lemma one : d.Pure 0 1 := ⟨le_rfl,by rw [zero_mul]; exact .one⟩

lemma commute (i c x) : d.op (cut D i c x) = cut D i c (d.op x) := by
  unfold op; rw [d.common i, cuts]

lemma op_front (x) : d.op (front D x) = d.op x := by
  rw [front,d.commute]
  exact front_pure D d.pos (d.land x)

end Spot

/-- Grade by ideals. -/
structure Tape (D : Tube) where
  track : Track D.toPlot


namespace Tape

variable (T : Tape D) {n m : ℕ} {x y : Air D}

def grade (n) := layer D (T.track.layer n)

lemma mem {f} : feed f ∈ T.grade n ↔ ∀ᶠ k in D.ul, f k ∈ T.track.layer n := mem_layer

lemma init (x : Air D) : x ∈ T.grade 0 := by
  induction x using hence
  exact T.mem.mpr (.of_forall fun _ => T.track.init _)

variable {T}

lemma lower (h : x ∈ T.grade n) (l : m ≤ n) : x ∈ T.grade m := by
  induction x using hence
  exact T.mem.mpr ((T.mem.mp h).mono fun _ a => T.track.anti l a)

lemma mul (h : x ∈ T.grade n) (k : y ∈ T.grade m) : x*y ∈ T.grade (n+m) := by
  induction x using hence; induction y using hence
  exact T.mem.mpr (((T.mem.mp h).and (T.mem.mp k)).mono fun _ a => T.track.mul a.1 a.2)

lemma gate (h : x ∈ T.grade n) (i c) : cut D i c x ∈ T.grade n := by
  induction x using hence
  exact T.mem.mpr ((T.mem.mp h).mono fun _ a => T.track.cut a _ _)

def At (T : Tape D) (n : ℕ) (x) := ∀ d : Spot D, d.op x ∈ T.grade n

def Hush (T : Tape D) (x) := ∀ n, T.At n x

lemma At.cut (h : T.At n x) (i c) : T.At n (cut D i c x) := by
  intro d
  rw [d.commute]; exact gate (h d) i c


abbrev slice (D : Tube) (a b : Bar) := cut D .ab (fun _ => band D.v a b)

variable {a b : Bar}

lemma slice_spot (d : Spot D) (x) (ha : (a : ℝ) < d.val) (hb : d.val < b) :
    d.op (slice D a b x) = d.op x := by
  rw [slice,d.commute]
  generalize hy : d.op x = y
  have h : Air.Pure d.val y := hy ▸ d.land x
  clear hy
  induction y using hence
  have l := Under.iff.mp (h.lo (-(a : ℝ)) (neg_lt_neg ha))
  have r := Under.iff.mp (h.up _ hb)
  exact same ((l.and r).mono fun _ h =>
    ((Margin.sharp (c := -a) (D.tight _)).mp h.1).inf
      ((Margin.sharp (D.tight _)).mp h.2))

lemma slice_mem (ha : 0 < (a : ℝ))
    (h : ∀ d : Spot D, (a : ℝ) ≤ d.val → d.val ≤ b → d.op x ∈ T.grade n) :
    slice D a b x ∈ T.grade n := by
  apply scan (f := id) ⟨fun _ => .id _,fun _ => rfl⟩ (slice D a b x)
  intro s
  dsimp only [id_eq]
  by_cases e : pick D s (slice D a b x) = 0
  · rw [e]; exact zero_mem _
  have lo := stamp_ge ((under_cut D (v := -D.v) (b := -(a : ℝ)) ?_ x).bound) e
  have hi := stamp_le ((under_cut D (v := D.v) (b := (b : ℝ)) ?_ x).bound) e
  have fin : ∃ r : ℝ, stamp D s = r := by
    cases e' : stamp D s <;> simp_all
  obtain ⟨r,hr⟩ := fin
  rw [hr,EReal.coe_le_coe_iff] at lo hi
  rw [slice,commute]
  exact gate (h (.ofPick (ha.trans_le lo) hr) lo hi) _ _
  · exact .of_forall fun _ _ hq => (mem_band.mp hq).2.le
  · exact .of_forall fun _ _ hq => by rw [inner_neg_left]; exact neg_le_neg (mem_band.mp hq).1.le

variable (T)

lemma slice_const {z} :
    slice D a b (const D z) ∈ T.grade n ↔ D.bandCut a b z ∈ T.track.layer n :=
  T.mem.trans eventually_const

lemma at_const {z} : T.At n (const D z) ↔ T.track.At n z := by
  refine ⟨fun h _ _ a _ => T.slice_const.mp (slice_mem a fun d _ _ => h d),
    fun h d => ?_⟩
  obtain ⟨a,l,r⟩ := Bar.between d.pos
  obtain ⟨b,s,-⟩ := Bar.between (lt_add_one d.val)
  rw [← slice_spot d _ r s]
  exact gate (T.slice_const.mpr (h _ _ l (r.trans s))) _ _

lemma tag_const {z l r} :
    (∀ d : Spot D, l < d.val → d.val < r → d.op (const D z) ∈ T.grade n) ↔
    T.track.Tag l r n z := by
  refine ⟨fun h _ _ a b _ c => T.slice_const.mp (slice_mem a fun d u v =>
      h d (b.trans_le u) (v.trans_lt c)), fun h d u v => ?_⟩
  obtain ⟨a,b,e⟩ := Bar.between (max_lt d.pos u)
  obtain ⟨c,f,g⟩ := Bar.between v
  rw [max_lt_iff] at b
  rw [← slice_spot d _ e f]
  exact gate (T.slice_const.mpr (h _ _ b.1 b.2 (e.trans f) g)) _ _

end Tape

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
