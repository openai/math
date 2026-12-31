module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Border.Bite

/-!
# Bite widths and tape maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Border

open FundamentalCurve TimeGroup
open scoped Ac

def pin : Nat.Primes := ⟨2,Nat.prime_two⟩

variable {B : Base} {T : Tower B} (A : T.Atlas) [A.Valid]

theorem used (p) : p ∈ A.tape.uses := by rw [A.uses]; trivial

def probe (u w : NNReal) : Mor (A.tapeWire u) (A.tapeWire w) :=
  A.rad pin u.property w.property

theorem probe_seq {u w v : NNReal} (h : u ≤ w) (g : w ≤ v) :
    probe A u w ≫ₐ probe A w v = probe A u v :=
  A.tapeValid.radT_trans (used A pin) u.property h g

theorem length [A.Unit] (w : NNReal) :
    len B.R.N (A.tapeWire w) = w := by
  have h := A.tapeValid.rank w.property
  rw [A.mult,one_mul] at h
  exact h

private theorem sum_desc {C : Ac.{0}} {X Y Z : C} {f : Mor X Z} {g : Mor Y Z}
    (h : (bip.desc f g).IsIso) :
    ∃ i j, i ≫ₐ f + j ≫ₐ g = aid _ := by
  refine ⟨h.iso.inv ≫ₐ bip.fst,h.iso.inv ≫ₐ bip.snd,?_⟩
  rw [Mor.seq_assoc,Mor.seq_assoc,← Mor.seq_add]
  exact h.iso.inv_hom

theorem probe_parts {u v w : NNReal} (e : (u : ℝ) + v = w) :
    ∃ (q : Mor (A.tapeWire v) (A.tapeWire w)), ∃ i j,
      i ≫ₐ probe A u w + j ≫ₐ q = aid _ := by
  let q : Nat.Primes := ⟨3,Nat.prime_three⟩
  have h : pin ≠ q := fun h => (by decide : 2 ≠ (3:ℕ)) (congrArg Subtype.val h)
  obtain ⟨i,j,e⟩ := sum_desc (A.tapeValid.twoPrime (used A _) (used A _) h u.property v.property e)
  exact ⟨A.rad q _ _,i,j,e⟩

namespace Bite
variable {K : Type} [TopologicalSpace K] [Group K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
    (s : Bite K) {a b : ℝ}

def width (a : ℝ) : NNReal := ⟨(s.layer a).mass, by
  rw [s.layer_mass]; exact mul_nonneg (le_max_left ..) s.mass_pos.le⟩

theorem coe_width (ha : 0 ≤ a) : (s.width a : ℝ) = a * s.mass := by
  change (s.layer a).mass = _
  rw [layer_mass,max_eq_right ha]

theorem width_mono (h : a ≤ b) : s.width a ≤ s.width b := by
  change (s.layer a).mass ≤ _
  change _ ≤ (s.layer b).mass
  rw [layer_mass,layer_mass]
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl h) s.mass_pos.le

omit [Group K] [IsTopologicalGroup K]
theorem earlier (h : a ≤ b) : Arc.Earlier (s.layer a) (s.layer b) :=
  ⟨(s.layer a).nonneg,(s.layer a).measurable,s.layer_mono h⟩

theorem layer_sub (ha : 0 ≤ a) (h : a ≤ b) :
    s.layer b - s.layer a = s.layer (b-a) := by
  ext z
  rw [Profile.coe_sub_of_le (s.layer_mono h),Pi.sub_apply]
  by_cases hz : z ∈ s.cell
  · rw [s.inside (ha.trans h) hz,s.inside ha hz,s.inside (sub_nonneg.mpr h) hz]
  · rw [s.outside hz,s.outside hz,s.outside hz,sub_self]

theorem ceiling (ha : 0 ≤ a) (z) : s.layer a z ≤ a := by
  by_cases hz : z ∈ s.cell
  · exact (s.inside ha hz).le
  · exact (s.outside hz a).le.trans ha

end Bite

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Border
