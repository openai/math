module

public import OAI.NumberTheory.Langlands.BlochKato.Floor
public import OAI.NumberTheory.Langlands.BlochKato.Kit
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Axis room contributions to Euler price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section Fam Trace _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

def pier (F : Fam B.D) (i : Bool) (p : B.Bad) : Locus F.Model where
  d := B.far i p
  Pt := (F.farScope i p).Room
  hit x m := m.Far i p ∧ (F.farScope i p).pt m = x
  solo := B.form (B.far i p)
  coeff e := Real.sqrt (B.cross (B.far i p) e)

@[simp] lemma form_far (i : Bool) (p : B.Bad) : B.form (B.far i p) = 0 := by
  cases i <;> simp [Surface.form, wp,B.cls_eq_zero.mpr (B.far_mem_pr _ _)]

variable {i : Bool} {d : B.D} {m n : F.Model}

namespace Strand

variable (hd : 0 ≤ d) (opp : B.D.deg d (!i) = 0) (pos : 0 < B.D.deg d i)
variable [AxisAPI] [F.Sound] [OrdinaryAPI] [Scope.RoomAPI]

include hd pos opp
local notation "R" => F.axisScope d F.free i

lemma charges (h : Near d F.free m) : m.charges = rk ((R).pt m) • B.D.deg d := by
  have h' : (R).Sees m := h
  rw [(F.valid_axisScope hd F.free pos).fm.rk_pt h']
  change _ = ((m.charges i - F.free.charges i) / _) • _
  rw [F.ax.charges_free]
  ext j
  simp only [Pi.smul_apply,smul_eq_mul, Pi.zero_apply,sub_zero]
  by_cases e : j = i
  · rw [e,div_mul_cancel₀ _ pos.ne']
  have ji : j = !i := by cases j <;> cases i <;> simp_all
  rw [ji,opp,mul_zero]
  obtain ⟨t,_,l,r⟩ := h.bound hd
  have a := F.ax.charges_mono l (!i)
  have b := F.ax.charges_mono r (!i)
  simp [F.ax.charges_free,F.ax.charges_twist,opp] at a b
  exact le_antisymm b a

variable [BasicAPI] [RRAPI]
variable (A : F.Affine) (ha : B.age d = 0)
include A ha

lemma inc_pt (ad : m.Admissible) (h : Near d F.free m) (e) :
    inc χ e m = B.form e + B.cross d e * rk ((R).pt m) := by
  rw [A.full ad,← A.spectral_axis A.free ad hd ha h F.rr.regular_top,A.spectral_free,
      charges hd opp pos h,B.cross_eq,B.cls_eq d,ha]
  simp [polar]
  ring

private lemma call (am : m.Admissible) (an : n.Admissible)
    (hm : Near d F.free m) (hn : Near d F.free n) (e) :
    2 * (∫ t in Set.Ioi (0:ℝ), EulerLaw.call χ d e m n t) =
      B.cross d e * sqGap ((R).pt n) ((R).pt m) := by
  rw [sqGap,mul_left_comm (B.cross d e),← integral_const_mul (B.cross d e)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  have hw := hm.trans (Near.step hd t _)
  have hz : Near d F.free (n ⊓ twist (t • d) m) := by simpa using hn.inf hw hd
  have r := (F.valid_axisScope hd F.free pos).fm
  have eq : (R).pt (twist (t • d) m) = shift ((R).pt m) t := r.pt_slide hm ht.le
  rw [EulerLaw.call,inc_pt hd opp pos A ha an hn,
    inc_pt hd opp pos A ha (A.inf an (A.twist am _)) hz,r.pt_inf hn hw,eq]
  unfold gap
  ring

lemma radius (am : m.Admissible) (an : n.Admissible)
    (hm : Near d F.free m) (hn : Near d F.free n) (e) :
    EulerLaw.radius χ d e m n =
      Real.sqrt (B.cross d e) * dist ((R).pt m) ((R).pt n) := by
  rw [EulerLaw.radius,EulerLaw.energy,mul_add,call hd opp pos A ha am an hm hn,
      call hd opp pos A ha an am hn hm,add_comm, ←mul_add, ←d₂_sq, ←dist_eq_d₂,
      Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq dist_nonneg]

end Strand

variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
variable (A : F.Affine)
include A
variable [OrdinaryAPI] [Scope.RoomAPI]

lemma pier_law (i : Bool) (p : B.Bad) :
    (pier F i p).Law Model.Admissible F.free χ where
  zero := by
    refine ⟨⟨.refl _,A.free,F.ax.chi_free⟩,?_⟩
    have h := (F.valid_axisScope (B.far_nonneg i p) F.free (B.deg_far_pos i p)).fm.pt_base 0
    change (F.farScope i p).pt (twist _ _) = _ at h
    simp at h
    exact h
  patch h := ⟨h.1.adm,h.1.near⟩
  value h := by simp [χ,h.1.chi,pier]
  nonneg e := Real.sqrt_nonneg _
  radius h k e _ := by
    rw [← h.2,← k.2]
    exact Strand.radius (B.far_nonneg i p) (by simp) (B.deg_far_pos i p)
      A (B.age_far _ _) h.1.adm k.1.adm h.1.near k.1.near _

end Descent
end OAI.NumberTheory.Langlands.BlochKato
