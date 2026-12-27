module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open Real P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

/-- Translate by time y-x and scale by exp(x). -/
def zoom (x y : ℝ) : Seam →+o Seam where
  toFun φ := exp x • φ.right ⟨y-x,1⟩
  map_zero' := smul_zero _
  map_add' _ _ := by rw [← smul_add]; rfl
  monotone' _ _ h _ := mul_le_mul_of_nonneg_left (h _) (exp_pos _).le

lemma zoom_apply (x y φ z) :
    zoom x y φ z = exp x * φ ⟨z.t - (y-x),z.g⟩ := by
  change exp x * φ (z * (⟨y-x,1⟩ : TimeAxis)⁻¹) = _
  apply congrArg (fun w => exp x * φ w)
  apply TimeType.ext <;> simp [sub_eq_add_neg]

lemma zoom_pos {x y φ z} :
    0 < zoom x y φ z ↔ 0 < φ ⟨z.t - (y-x),z.g⟩ := by
  rw [zoom_apply,mul_pos_iff_of_pos_left (exp_pos _)]

lemma zoom_apart (x y) {φ ψ} (h : apart φ ψ) :
    apart (zoom x y φ) (zoom x y ψ) := by
  intro z
  simpa [zoom_apply] using h ⟨z.t - (y-x),z.g⟩


lemma zoom_null (x y) {φ} (h : φ ∈ nulls Seam) :
    zoom x y φ ∈ nulls Seam :=
  ((Seam.mem_nulls.mp h).right _).smul _

lemma mass_zoom (x y φ) :
    mass (zoom x y φ) = exp x * mass φ := by
  simp [Seam.mass_eq, zoom]

lemma zoom_rev (x y φ) :
    zoom y x (rev φ) = rev (zoom x y φ) := by
  have h (ψ : Seam) z : rev ψ z = exp (-z.t) * ψ z⁻¹ := by
    rw [exp_neg]; exact Profile.transpose_apply ..
  ext z
  rw [zoom_apply,h,h,zoom_apply,← mul_assoc,← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  · dsimp; ring
  · apply TimeType.ext <;> simp
    ring

variable {α : Type} {u x y : α → ℝ}

def zooms (hx : Lin u x) (hy : Lin u y) : Seam →+o Ctrl u Seam where
  toFun φ := ⟨fun i => zoom (x i) (y i) φ,
    ((Controlled.const u φ).seam_right (hy.sub hx)).seam_smul hx.exp⟩
  map_zero' := Ctrl.ext (funext fun _ => map_zero _)
  map_add' _ _ := Ctrl.ext (funext fun _ => map_add ..)
  monotone' _ _ h i := (zoom (x i) (y i)).monotone' h

variable (hx : Lin u x) (hy : Lin u y)

lemma zooms_short {φ : Seam} (hc : φ.Compact) : Seam.Short u (zooms hx hy φ) :=
  ((Seam.Short.const u hc).right (hy.sub hx)).smul _


lemma zooms_allowance (φ : Seam) [SeamSite Seam] :
    ∃ a b : Ctrl u ℝ, Allowance (zooms hx hy φ) a b ∧
      (∃ c, ∀ i, a i = exp (x i) * c) ∧ (∃ c, ∀ i, b i = exp (y i) * c) := by
  obtain ⟨t,ht⟩ := SeamSite.switch φ
  refine ⟨_,_,⟨_,ht.map _ (fun _ h _ => zoom_null _ _ h)
      (fun _ _ h _ => zoom_apart _ _ h),rfl,rfl⟩,?_,?_⟩
  · rw [SwitchPair.map_total]; exact ⟨_, fun _ => mass_zoom ..⟩
  · rw [SwitchPair.map_total]
    refine ⟨mass (rev t.total),fun i => ?_⟩
    change mass (rev (zoom (x i) (y i) _)) = _
    rw [← zoom_rev,mass_zoom]

/-- Estimates above the window. -/
structure Lid (φ : Seam) (T C : ℝ) : Prop where
  nonneg : 0 ≤ φ
  top z : 0 < φ z → z.t ≤ T
  pos : 0 ≤ C
  height z : φ z ≤ C
  change_le : ∀ g t u, |φ ⟨t,g⟩ - φ ⟨u,g⟩| ≤ C * |t-u|

namespace Lid

variable {φ : Seam} {T C : ℝ}

lemma layer (hp : 0 ≤ φ) (ht : ∀ z, 0 < φ z → z.t ≤ T) : ∃ C, Lid φ T C :=
  ⟨_,hp,ht,mul_nonneg (by norm_num) (φ.decayNorm_nonneg ..),
    fun _ => (le_abs_self _).trans (φ.smooth.guard_sup _),φ.smooth.guard_lip⟩


lemma of_compact (hp : 0 ≤ φ) (hc : φ.Compact) : ∃ T C, Lid φ T C :=
  hc.imp fun _ h => layer hp (fun _ hz => (le_abs_self _).trans (h _ hz.ne'))

variable (h : Lid φ T C)
include h

lemma mono {B} (e : C ≤ B) : Lid φ T B :=
  ⟨h.nonneg,h.top,h.pos.trans e,fun _ => (h.height _).trans e,
    fun _ _ _ => (h.change_le ..).trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))⟩

lemma smul {c : ℝ} (e : 0 ≤ c) : Lid (c • φ) T (c*C) :=
  ⟨fun z => mul_nonneg e (h.nonneg z),
    fun z hz => h.top _ (pos_of_mul_pos_right (show 0 < c * φ z from hz) e),
    mul_nonneg e h.pos,fun z => mul_le_mul_of_nonneg_left (h.height z) e,fun g t u => by
      change |c*_ - c*_| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg e,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.change_le ..) e⟩

lemma zoom_lid (x y : ℝ) : Lid (zoom x y φ) (T+(y-x)) (exp x * C) :=
  ⟨map_nonneg _ h.nonneg,
    fun _ hz => sub_le_iff_le_add.mp (h.top _ (zoom_pos.mp hz)),
    mul_nonneg (exp_pos _).le h.pos,fun _ => by
      rw [zoom_apply]
      exact mul_le_mul_of_nonneg_left (h.height _) (exp_pos _).le,
    fun _ _ _ => by
      rw [zoom_apply,zoom_apply,←mul_sub,abs_mul,abs_exp,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact (h.change_le ..).trans (by simp)⟩


open Rx

lemma zoom_guard (x y : ℝ) (v : Place ℚ) {s : ℝ} (hs : 0 ≤ s) :
    Guards (ofSeam (zoom x y φ).toProfile) (ofX (s • Pole.atBase v))
      ((exp (T+(y-x)) * (s + 2*(exp x * C)*(1 + log v.size))) • Pole.atBase v) := by
  obtain ⟨F,hF⟩ := (zoom x y φ).level
  have l := h.zoom_lid x y
  exact (guard_pin l.nonneg hF (exp_pos _).le
    (fun _ hz => exp_le_exp.mpr (l.top _ hz)) l.pos l.height l.change_le hs v).guards

end Lid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
