module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeIntervals
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ContinuousDiv


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Filter Topology Set

@[ext]
structure Degree (X : Type*) [Lattice X] [BoundedOrder X] [MetricSpace X] where
  toFun : X → WithBot ℝ
  bot : toFun ⊥ = 0
  top : toFun ⊤ ≠ ⊥
  bounded : ∃ b : ℝ, ∀ x, toFun x ≤ b
  supermodular (x y : X) : toFun x + toFun y ≤ toFun (x ⊓ y) + toFun (x ⊔ y)
  closed (r : ℝ) : IsClosed {x | (r : WithBot ℝ) ≤ toFun x}


namespace Degree

variable {X Y : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X]
  [Lattice Y] [BoundedOrder Y] [MetricSpace Y]
  (D : Degree X) {x y : X} {r : ℝ}

instance : CoeFun (Degree X) (fun _ ↦ X → WithBot ℝ) := ⟨toFun⟩

/-- Rational, i.e. of finite degree. -/
def Rat (x : X) : Prop := D x ≠ ⊥

/-- Real degree for rational cuts. -/
def val (x : X) : ℝ := (D x).unbotD 0

attribute [simp] bot
@[simp] theorem rat_bot : D.Rat ⊥ := by unfold Rat; simp
@[simp] theorem rat_top : D.Rat ⊤ := D.top
@[simp] theorem val_bot : D.val ⊥ = 0 := by unfold val; rw [bot]; rfl

variable {D}
theorem Rat.coe (h : D.Rat x) : (D.val x : WithBot ℝ) = D x := by
  unfold Rat at h
  unfold val
  cases h' : D x
  · contradiction
  · rfl

theorem Rat.le_iff (h : D.Rat x) : (r : WithBot ℝ) ≤ D x ↔ r ≤ D.val x := by
  rw [← h.coe, WithBot.coe_le_coe]

theorem Rat.ge_iff (h : D.Rat x) : D x ≤ (r : WithBot ℝ) ↔ D.val x ≤ r := by
  rw [← h.coe, WithBot.coe_le_coe]

theorem rat_of_le (h : (r : WithBot ℝ) ≤ D x) : D.Rat x :=
  ne_bot_of_le_ne_bot WithBot.coe_ne_bot h

theorem coe_le_iff : (r : WithBot ℝ) ≤ D x ↔ D.Rat x ∧ r ≤ D.val x :=
  ⟨fun h ↦ ⟨rat_of_le h, (rat_of_le h).le_iff.mp h⟩, fun h ↦ h.1.le_iff.mpr h.2⟩

theorem Rat.inf (hx : D.Rat x) (hy : D.Rat y) : D.Rat (x ⊓ y) :=
  (WithBot.add_ne_bot.mp <| ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hx,hy⟩)
    (D.supermodular x y)).1

theorem Rat.sup (hx : D.Rat x) (hy : D.Rat y) : D.Rat (x ⊔ y) :=
  (WithBot.add_ne_bot.mp <| ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hx,hy⟩)
    (D.supermodular x y)).2

theorem val_super (hx : D.Rat x) (hy : D.Rat y) :
    D.val x + D.val y ≤ D.val (x ⊓ y) + D.val (x ⊔ y) := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add, hx.coe, hy.coe,
    (hx.inf hy).coe, (hx.sup hy).coe]
  exact D.supermodular x y

variable (D)

theorem lim {ι : Type*} {l : Filter ι} {f : ι → X} {g : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 r))
    (h : ∃ᶠ i in l, (g i : WithBot ℝ) ≤ D (f i)) :
    (r : WithBot ℝ) ≤ D x := by
  have key (t : ℝ) (ht : t < r) : (t : WithBot ℝ) ≤ D x := by
    refine (D.closed t).mem_of_frequently_of_tendsto ?_ hf
    exact (h.and_eventually (hg.eventually (le_mem_nhds ht))).mono fun i hi ↦
      (WithBot.coe_le_coe.mpr hi.2).trans hi.1
  obtain ⟨t,ht⟩ := exists_lt r
  have hx := rat_of_le (key t ht)
  exact hx.le_iff.mpr (le_of_forall_lt_imp_le_of_dense fun s hs ↦ hx.le_iff.mp (key s hs))

section Adjust

private theorem adj_le_iff {x : WithBot ℝ} {p r : ℝ} :
    ↑r ≤ x + ↑p ↔ ↑(r-p) ≤ x := by
  cases x
  · simp
  · rw [← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe, sub_le_iff_le_add]

variable (f : Y → X) (fc : Continuous f)
    (fi : ∀ y z, f (y ⊓ z) = f y ⊓ f z)
    (fs : ∀ y z, f (y ⊔ z) = f y ⊔ f z)
    (ft : D.Rat (f ⊤))
    (p : Y → ℝ) (pc : Continuous p)
    (pb : ∃ b, ∀ y, p y ≤ b)
    (ps : ∀ y z, p y + p z ≤ p (y ⊓ z) + p (y ⊔ z))
    (p0 : D (f ⊥) + p ⊥ = 0)

def adjust : Degree Y where
  toFun y := D (f y) + p y
  bot := p0
  top := WithBot.add_ne_bot.mpr ⟨ft,WithBot.coe_ne_bot⟩
  bounded := by
    obtain ⟨a,ha⟩ := D.bounded
    obtain ⟨b,hb⟩ := pb
    refine ⟨a+b, fun y ↦ ?_⟩
    rw [WithBot.coe_add]
    exact add_le_add (ha _) (WithBot.coe_le_coe.mpr (hb _))
  supermodular y z := by
    rw [add_add_add_comm, add_add_add_comm (D (f (y ⊓ z))), fi, fs]
    rw [← WithBot.coe_add, ← WithBot.coe_add]
    exact add_le_add (D.supermodular _ _) (WithBot.coe_le_coe.mpr (ps _ _))
  closed r := by
    simp only [adj_le_iff]
    exact isClosed_iff_frequently.mpr fun y h ↦
      D.lim (fc.tendsto y) ((pc.tendsto y).const_sub r) h

end Adjust

section Pullback
variable (f : Y → X) (fc : Continuous f)
    (fi : ∀ y z, f (y ⊓ z) = f y ⊓ f z)
    (fs : ∀ y z, f (y ⊔ z) = f y ⊔ f z)
    (fb : D.Rat (f ⊥)) (ft : D.Rat (f ⊤))

/-- Degree increment along the image of a lattice homomorphism. -/
def pull : Degree Y :=
  D.adjust f fc fi fs ft (fun _ ↦ -D.val (f ⊥)) continuous_const
    ⟨_, fun _ ↦ le_rfl⟩ (fun _ _ ↦ le_rfl)
    (by rw [← fb.coe, ← WithBot.coe_add]; simp)

theorem pull_apply (y : Y) :
    D.pull f fc fi fs fb ft y = D (f y) + ↑(-D.val (f ⊥)) := rfl

@[simp] theorem pull_rat (y : Y) :
    (D.pull f fc fi fs fb ft).Rat y ↔ D.Rat (f y) := by
  rw [Rat, pull_apply, WithBot.add_ne_bot, and_iff_left WithBot.coe_ne_bot]
  rfl

theorem pull_val {y : Y} (hy : D.Rat (f y)) :
    (D.pull f fc fi fs fb ft).val y = D.val (f y) - D.val (f ⊥) := by
  rw [← WithBot.coe_eq_coe, ((pull_rat ..).mpr hy).coe, pull_apply,
    sub_eq_add_neg, WithBot.coe_add, hy.coe]

end Pullback

section Interval
variable {a b : X} [Fact (a ≤ b)] (ha : D.Rat a) (hb : D.Rat b)

def interval : Degree (Icc a b) :=
  D.pull Subtype.val continuous_subtype_val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha hb

theorem interval_apply (x : Icc a b) :
    D.interval ha hb x = D x + ↑(-D.val a) := rfl

@[simp] theorem interval_rat (x : Icc a b) :
    (D.interval ha hb).Rat x ↔ D.Rat x := pull_rat ..

theorem interval_val {x : Icc a b} (hx : D.Rat x) :
    (D.interval ha hb).val x = D.val x - D.val a :=
  pull_val (f := Subtype.val) (y := x) (hy := hx) ..

@[simp] theorem interval_top :
    (D.interval ha hb).val ⊤ = D.val b - D.val a := D.interval_val ha hb hb

end Interval

end Degree
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
