module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier.Mount
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
# From ink to slot

Projection onto any band along a regular ideal. The resulting Laurent
matrices give a slot as soon as the coefficients are supported.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

open FM Filter BSD.P3.Radial
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} (c : Carrier P V)

namespace Carrier

/-- Write into band i at a, modulo the ink I (when regular of width r). -/
def write (I : V.Ink) (r : ℝ) (i : Bool) (a : ℝ) : LM Bool (End W) :=
  c.mount I ⊤ r i a

variable {R : Quad} {I J : V.Ink} {r s t : ℝ} {i : Bool} {a : ℝ}
  {u v : Series Bool W}

lemma write_band (hi : c.Regular I r) (i a u) :
    InStrip P i a (a + r) ((c.write I r i a).act u) :=
  ((c.joint_self hi).mount i a u).1

lemma write_sub (hi : c.Regular I r) (i a u) :
    u - (c.write I r i a).act u ∈ c.kernel I :=
  ((c.joint_self hi).mount i a u).2.1

lemma write_eq (hi : c.Regular I r) (hv : InStrip P i a (a + r) v)
    (h : u - v ∈ c.kernel I) : (c.write I r i a).act u = v :=
  (c.joint_self hi).eq hv h (by rw [kernel_top]; exact Submodule.mem_top)

lemma mem_kernel_iff (hi : c.Regular I r) (i a) :
    u ∈ c.kernel I ↔ (c.write I r i a).act u = 0 :=
  ⟨fun h ↦ (c.joint_self hi).zero _ _ h,
    fun h ↦ by simpa [h] using c.write_sub hi i a u⟩

lemma write_loss (hi : c.Regular I r) (i a) : Loss P (c.write I r i a) 0 :=
  (c.joint_self hi).loss i a

lemma mem_near_iff (hi : c.Regular I r) (i a) :
    u ∈ c.near I t ↔ P.geo.Depth ((c.write I r i a).act u) t := by
  have h := c.kernel_def.mp (c.write_sub hi i a u) t
  constructor
  · intro hu
    refine c.depth_of_near hi (c.write_band hi ..) ?_
    simpa using (c.near I t).sub_mem hu h
  · intro hd
    simpa using (c.near I t).add_mem h (c.near_of_depth I hd)

lemma write_ortho (hi : c.Regular I r) {f} (hu : Ortho P f u) (i) :
    Ortho P f ((c.write I r i (f i)).act u) := by
  let t := f (!i) + (f i + r)
  obtain ⟨v, ov, hs, hv⟩ := c.local_rep hi i t hu
  have strip := hs.sub (c.write_band hi i (f i) u)
  have hm := c.kernel_def.mp (c.write_sub hi i (f i) u) t
  have hd := c.depth_of_near (t := t) hi strip (by simpa using (c.near I t).sub_mem hm hv)
  simpa using ov.sub (strip.other hd f le_rfl (by simp [t]))

/-! ### Finite window tests -/

lemma write_depth_iff (hi : c.Regular I r) (i a) (ht : R.Tria t) (hu : Ortho P R.lo u) :
    P.geo.Depth ((c.write I r i a).act u) t ↔ c.crop R u ∈ I R ⊔ V.F R t := by
  rw [← mem_near_iff _ hi, c.near_iff hi ht hu]

lemma write_zero_iff (hi : c.Regular I r) (i a) :
    (c.write I r i a).act u = 0 ↔ ∀ S : Quad, Ortho P S.lo u → c.crop S u ∈ I S := by
  rw [← mem_kernel_iff _ hi, c.kernel_iff hi]

lemma write_zero_of (hi : c.Regular I r) (i a)
    (h : ∀ t : ℝ, ∃ S : Quad, S.Tria t ∧ Ortho P S.lo u ∧ c.crop S u ∈ I S) :
    (c.write I r i a).act u = 0 := by
  rw [← mem_kernel_iff _ hi, kernel_def]
  intro t
  obtain ⟨S, ht, hu, hm⟩ := h t
  exact (c.near_iff hi ht hu).mpr (FM.mem_of_le le_sup_left hm)

lemma crop_write_mem (hi : c.Regular I r) (hu : Ortho P R.lo u)
    (ho : Ortho P R.lo ((c.write I r i a).act u)) :
    c.crop R u - c.crop R ((c.write I r i a).act u) ∈ I R := by
  rw [← map_sub]
  exact (c.kernel_iff hi).mp (c.write_sub hi i a u) R (hu.sub ho)

lemma crop_write_band (hi : c.Regular I r) (R i a u) :
    c.crop R ((c.write I r i a).act u) ∈ c.band R i a (a + r) :=
  c.crop_mem_band R (c.write_band hi ..)

/-- In a long box, writing at the corresponding bottom band is finite projection,
on elements with the given lower bounds. -/
theorem crop_write_long (hi : c.Regular I r) (hu : Ortho P R.lo u) (hl : R.Long i r) :
    c.crop R ((c.write I r i (R.lo i)).act u) =
      ap (Subobject.splitProj (c.isCompl hi hl)) (c.crop R u) := by
  let h := c.isCompl hi hl
  let x := c.crop R ((c.write I r i (R.lo i)).act u)
  have he : ap (Subobject.splitProj h) x = x := by
    have hx : x ∈ c.band R i (R.lo i) (R.lo i + r) := c.crop_write_band hi ..
    obtain ⟨y, hy⟩ := hx
    rw [← hy, ← ap_comp, Subobject.arrow_splitProj_left]
  have hker : c.crop R u - x ∈ kernelSubobject (Subobject.splitProj h) := by
    rw [Subobject.kernel_splitProj]
    exact c.crop_write_mem hi hu (c.write_ortho hi hu i)
  rw [mem_kernelSubobject, map_sub, he, sub_eq_zero] at hker
  exact hker.symm

/-- Matrix coefficient recipe. Split the input into the ideal and the band,
then read on the band contribution. There is a solution, and homogeneous
solutions have zero output by the kernel inclusion. -/
theorem write_recipe (hi : c.Regular I r) {m n} (l : R.Lens P.geo.c m n i a r 0) :
    (∃ f : W ⟶ V.obj R, imageSubobject (c.send R m - f) ≤ I R ∧
      imageSubobject f ≤ c.band R i a (a + r) ∧
      f ≫ c.read R n = End.coeHom ((c.write I r i a).entry n m)) ∧
    I R ⊓ c.band R i a (a + r) ≤ kernelSubobject (c.read R n) := by
  simpa [Trace, write] using (c.joint_self hi).trace l

/-! ### Producing slots -/

structure Ready (I : V.Ink) (r : ℝ) : Prop where
  regular : c.Regular I r
  supported (i : Bool) (a : ℝ) : P.Supported (c.write I r i a)

lemma write_range (hi : c.Regular I r) (i a) :
    P.strip i a (a + r) * c.write I r i a = c.write I r i a := by
  apply LM.act_ext
  intro u
  rw [LM.act_mul]
  exact inStrip_iff.mp (c.write_band hi i a u)

lemma write_fix (hi : c.Regular I r) (i a) :
    c.write I r i a * P.strip i a (a + r) = P.strip i a (a + r) := by
  apply LM.act_ext
  intro u
  rw [LM.act_mul]
  exact c.write_eq hi (inStrip_strip ..) (by simp)

lemma write_restrict (hi : c.Regular I r) (hj : c.Regular J s) (le : I ≤ J) (i a j b) :
    c.write J s i a * c.write I r j b = c.write J s i a := by
  apply LM.act_ext
  intro u
  rw [LM.act_mul, eq_comm, ← sub_eq_zero, ← map_sub, ← mem_kernel_iff _ hj]
  exact c.kernel_le le (c.write_sub hi j b u)

/-- Bundle as a slot. -/
def slot (I : V.Ink) (r : ℝ) (hi : c.Ready I r) : Slot P r where
  write := c.write I r
  supported := hi.supported
  range := c.write_range hi.regular
  fix := c.write_fix hi.regular
  common := c.write_restrict hi.regular hi.regular le_rfl
  filtered := c.write_loss hi.regular

lemma slot_write (hi : c.Ready I r) : (c.slot I r hi).write = c.write I r := rfl

lemma slot_restrict (hi : c.Ready I r) (hj : c.Ready J s) (le : I ≤ J) :
    (c.slot J s hj).Restricts (c.slot I r hi) :=
  c.write_restrict hi.regular hj.regular le false 0 false 0

/-- Agreement with given slots; convenient for families. -/
structure Match (I : V.Ink) {r : ℝ} (U : Slot P r) : Prop where
  regular : c.Regular I r
  write : U.write = c.write I r

lemma slot_match (hi : c.Ready I r) : c.Match I (c.slot I r hi) :=
  ⟨hi.regular, rfl⟩

namespace Match
variable {U : Slot P r} {c} (m : c.Match I U)
include m

lemma restrict {W' : Slot P s} (n : c.Match J W') (le : I ≤ J) :
    W'.Restricts U := by
  unfold Slot.Restricts Slot.rep
  rw [m.write, n.write]
  exact c.write_restrict m.regular n.regular le false 0 false 0

lemma mem_near : u ∈ c.near I t ↔ P.geo.Depth (U.rep.act u) t := by
  rw [Slot.rep, m.write]
  exact c.mem_near_iff m.regular _ _

lemma mem_kernel : u ∈ c.kernel I ↔ U.rep.act u = 0 := by
  rw [Slot.rep, m.write]
  exact c.mem_kernel_iff m.regular _ _

end Match

end Carrier

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
