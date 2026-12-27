module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Meter

/-!
# The analytic data at a single disk

An arrow with disk expansion and a continuous family of values
agreeing with the expansion on the disk. Used for cyclic versus
ordinary jet comparison, and its dyadic consequences.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section
namespace BSD.P3.Jensen.JImpl

open Vol Ban Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {X Y Z : Ban ℂ P}

@[ext]
structure Wheel (X Y : Ban ℂ P) where
  series : Series X Y
  val : ℂ → (X ⟶ Y)
  continuous : Continuous val
  agrees (z : ℂ) (hz : ‖z‖ ≤ 1) : HasSum (fun k => z^k • series k) (val z)

export Wheel (val)

/-- Complex condition, both formally and at all values. -/
structure Link (f : Wheel X Y) (g : Wheel Y Z) : Prop where
  series : f.series ≫ g.series = 0
  val (z : ℂ) : val f z ≫ val g z = 0

namespace Wheel

def const (e : X ⟶ Y) : Wheel X Y where
  series := Formal.const e
  val _ := e
  continuous := continuous_const
  agrees z _ := (hasSum_ite_eq' 0 e).congr_fun fun k => by cases k <;> simp

instance : Zero (Wheel X Y) where
  zero := ⟨0,0,continuous_const, fun _ _ => by simp⟩

instance : Sub (Wheel X Y) where
  sub f g := ⟨f.series - g.series, f.val - g.val, f.continuous.sub g.continuous,
    fun z hz => by simpa [smul_sub] using (f.agrees z hz).sub (g.agrees z hz)⟩

def pre (f : Wheel X Y) (a : Z ⟶ X) : Wheel Z Y where
  series := Formal.const a ≫ f.series
  val z := a ≫ f.val z
  continuous := continuous_iff_continuousAt.mpr fun z =>
    tendsto_cost_comp tendsto_const_nhds (f.continuous.tendsto z)
  agrees z hz := by simpa using (f.agrees z hz).pre a

variable (f g : Wheel X Y) (e : X ⟶ Y) (a : Z ⟶ X)
@[simp] lemma const_series : (const e).series = Formal.const e := rfl
@[simp] lemma const_val : (const e).val = fun _ => e := rfl
@[simp] lemma zero_series : (0 : Wheel X Y).series = 0 := rfl
@[simp] lemma zero_val : (0 : Wheel X Y).val = 0 := rfl
@[simp] lemma sub_series : (f-g).series = f.series - g.series := rfl
@[simp] lemma sub_val : (f-g).val = f.val - g.val := rfl
@[simp] lemma pre_series : (f.pre a).series = Formal.const a ≫ f.series := rfl
@[simp] lemma pre_val : (f.pre a).val = fun z => a ≫ f.val z := rfl

lemma head : f.val 0 = f.series 0 :=
  (f.agrees 0 (by simp)).unique ((hasSum_ite_eq' 0 _).congr_fun fun k => by cases k <;> simp)
end Wheel

@[simp] lemma link_zero (f : Wheel X Y) : Link f (0 : Wheel Y Z) := ⟨by simp, by simp⟩
@[simp] lemma zero_link (f : Wheel X Y) : Link (0 : Wheel Z X) f := ⟨by simp, by simp⟩

def clip (r : ℝ) : ℝ := if |r| ≤ 1 then r else 1
lemma clip_le (r : ℝ) : |clip r| ≤ 1 := by unfold clip; split <;> simp [*]

def scale (f : Wheel X Y) (r : ℝ) : Wheel X Y where
  series k := (clip r : ℂ)^k • f.series k
  val z := f.val (clip r*z)
  continuous := f.continuous.comp (by fun_prop)
  agrees z hz := by
    simp only [smul_smul, ← mul_pow, mul_comm z]
    exact f.agrees _ (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (clip_le r)) hz)

lemma scale_series (f : Wheel X Y) (r : ℝ) (k) :
    (scale f r).series k = (clip r : ℂ)^k • f.series k := rfl
lemma scale_val (f : Wheel X Y) {r : ℝ} (hr : |r| ≤ 1) z :
    val (scale f r) z = f.val (r*z) := by simp [scale,clip,hr]

lemma scale_val_zero (f : Wheel X Y) (r : ℝ) :
    val (scale f r) 0 = f.val 0 := by simp [scale]

lemma scale_one (f : Wheel X Y) : scale f 1 = f := by ext <;> simp [scale,clip]

lemma Link.scale {f : Wheel X Y} {g : Wheel Y Z} (h : Link f g) (r : ℝ) :
    Link (scale f r) (scale g r) where
  val _ := h.val _
  series := by
    apply Formal.ext; intro k
    trans (clip r : ℂ)^k • (f.series ≫ g.series) k
    · rw [Formal.comp_apply,Formal.comp_apply,Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [scale_series, scale_series, Linear.smul_comp, Linear.comp_smul, smul_smul,
        ← pow_add,Finset.mem_antidiagonal.mp hp]
    · simp [h.series]


end BSD.P3.Jensen.JImpl

end
end OAI.NumberTheory.BirchSwinnertonDyer
