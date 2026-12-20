module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Split
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.CellFan
public import OAI.NumberTheory.BSD.RADCOM.RatReal

/-!
# Prices below half-cap. Initial data for tangency.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

def Balance (P : Price) (D : Cell) (a c : ℝ) : Prop :=
  ∀ x ∈ D.closed, P.q x ≤ cap a c x.1 / 2

def rate (P : Price) (s : Side) (D : Cell) (m a c : ℝ) : ℝ :=
  m * D.integral (touchDensity P s 1 a c)

namespace Frame
variable {Λ L : Type*} [Lattice L] [SupSet L] [InfSet L]

structure Base (F : Frame Λ L) (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop
    extends F.Regular B r m a c where
  direct : F.Direct B r m a c
  rank : F.Rank B r m a c

structure Steady (F : Frame Λ L) (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop
    extends F.Base B r m a c where
  horizontal ⦃D : Cell⦄ : D.box ≤ B → ∀ ⦃P : Price⦄, P.Valid D.band → Balance P D a c →
    ∀ g, ∀ ⦃d : ℝ⦄, RatReal d → 0 ≤ d → d ≤ c/2 →
    F.Discount D P .horiz g d ∧ F.TouchRank r m a c D P .horiz g d

end Frame

variable {P : Price} {a c d m : ℝ} {D : Cell} {s : Side}

lemma Balance.mono (h : Balance P D a c) {C} (le : C ≤ D) :
    Balance P C a c :=
  fun _ hx => h _ (Cell.closed_mono le hx)

lemma Balance.frac_diff_horiz (h : Balance P D a c)
    (ha : 0 < a) (hc : 0 < c) (hp : P.Valid D.band) (hd : d ≤ c/2) :
    D.integral (P.frac a c) - D.integral (touchDensity P .horiz d a c) =
      ((c-d)/c) * D.integral (P.frac a (c-d)) := by
  rw [← D.integral_const_mul, ← Cell.integral_sub (hp.frac ha hc).continuousOn
    (continuous_touchDensity hp ha hc).continuousOn]
  refine Cell.integral_congr ?_
  intro x hx
  dsimp only
  have hc' : 0 < c-d := by linarith only [hc,hd]
  have le : cap a c x.1 / 2 ≤ cap a (c-d) x.1 := by
    rw [cap,cap,harm_comm _ c,harm_comm _ (c-d)]
    exact (half_harm_lt hc (mul_pos (Real.exp_pos _) ha) (by linarith only [hd])).le
  rw [Price.frac_eq ha hc ((h x hx).trans (half_le_self (cap_pos ha hc _).le)),
    Price.frac_eq ha hc' ((h x hx).trans le)]
  unfold touchDensity
  simp only [Side.scale]
  field_simp
  ring

lemma rate_mul :
    m * D.integral (touchDensity P s d a c) = d * rate P s D m a c := by
  rw [rate,mul_left_comm,← D.integral_const_mul d]
  apply congrArg (m * ·)
  apply Cell.integral_congr
  intro x _
  unfold touchDensity
  dsimp only
  ring

namespace Frame

variable {Λ L : Type*} [Lattice L] [InfSet L] {F : Frame Λ L} {r : L → ℝ}

/-- Dual intersection length of slab and cone. -/
def earn (F : Frame Λ L) (r : L → ℝ) (P : Price) (s : Side) (g : Λ) (d : ℝ) (D : Cell) :=
  r (F.box D.floor) - r (F.touch P s g d D)

lemma touch_iff {g} :
    F.TouchRank r m a c D P s g d ↔
      F.earn r P s g d D = d * rate P s D m a c := by
  rw [← rate_mul]; rfl

variable [SupSet L] {B : Box}

lemma Base.generate (h : F.Base B r m a c) {A : Box} (hA : A ≤ B) (hp : P.Valid A.band)
    {U : Set Λ} (hu : U.Infinite) :
    F.span P (fun g _ _ => g ∈ U) A = F.cone P A :=
  h.generation h.direct h.rank hA hp hu

lemma Base.vert_upper [Infinite Λ] (h : F.Base B r m a c) (hD : D.box ≤ B)
    (hp : P.Valid D.band) (bal : Balance P D a c)
    (g) (hd : 0 ≤ d) (hd' : d ≤ a/2) :
    F.earn r P .vert g d D ≤ d * rate P .vert D m a c := by
  rw [← rate_mul]
  exact h.touch_upper h.direct hD hp g (h.rank hD hp) hd hd' bal

lemma rational_right {d c : ℝ} (le : d < c) {f : ℝ → ℝ} (hf : Continuous f)
    {z} (lt : f d < z) :
    ∃ x, RatReal x ∧ d < x ∧ x < c ∧ f x < z := by
  obtain ⟨_,r,⟨l,r'⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hf.continuousAt (x := d) (gt_mem_nhds lt))
  obtain ⟨q,qd,qm⟩ := exists_rat_btwn (lt_min r' le)
  obtain ⟨qr,qc⟩ := lt_min_iff.mp qm
  exact ⟨q,⟨q,rfl⟩,qd,qc,s ⟨l.trans qd,qr⟩⟩

lemma Steady.upper [Infinite Λ] (h : F.Steady B r m a c) (hD : D.box ≤ B)
    (hp : P.Valid D.band) (bal : Balance P D a c)
    (g) (hd : 0 ≤ d) (hd' : d < s.width a c / 2) :
    F.earn r P s g d D ≤ d * rate P s D m a c := by
  cases s
  · exact h.vert_upper hD hp bal g hd hd'.le
  by_contra! lt
  obtain ⟨b,rb,db,bc,v⟩ := rational_right hd' (continuous_id'.mul continuous_const) lt
  refine (not_le.mpr v) ?_
  change _ ≤ b * _
  rw [← touch_iff.mp (h.horizontal hD hp bal g rb (hd.trans db.le) bc.le).2]
  exact sub_le_sub_left (h.val.mono (h.touch_mem hD) (h.touch_mem hD)
    (sup_le_sup le_rfl (Grid.onCell_mono (h.slab_anti db.le)))) _

end Frame
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
