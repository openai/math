module

public import OAI.NumberTheory.Langlands.Cyc.Sample
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Subharmonic tests with relative control

First rigidity for interpolation: upper linear bounds at unbounded samples
propagate everywhere; as does exact linearity.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open BLine Cyc Set

variable {p : ℕ} [Fact p.Prime]

lemma _root_.OAI.NumberTheory.Langlands.Cyc.preconnected_punct : IsPreconnected (punct p) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let r := max (x 0) (y 0)
  have hr : r < 1 := max_lt hx.2 hy.2
  let s (x : BLine (K p)) := x.expand '' Iio (1:ℝ)
  have sub {z} (hz : z ∈ punct p) : s z ⊆ punct p := by
    rintro _ ⟨a,ha,rfl⟩
    change 0 < max (z 0) a ∧ max (z 0) a < 1
    exact ⟨hz.1.trans_le (le_max_left _ _), max_lt hz.2 ha⟩
  have con (z) : IsPreconnected (s z) :=
    isPreconnected_Iio.image _ z.continuous_expand.continuousOn
  have mem (z) : z ∈ s z := ⟨0,mem_Iio.mpr zero_lt_one,z.expand_zero⟩
  exact ⟨s x ∪ s y, union_subset (sub hx) (sub hy), .inl (mem x), .inr (mem y),
    IsPreconnected.union (gauss 0 r) ⟨r,hr,expand_gauss (le_max_left _ _)⟩
      ⟨r,hr,expand_gauss (le_max_right _ _)⟩ (con x) (con y)⟩

private lemma strong {f : K p → ℝ} (hf : WPSHOn (punct p) f) (hn : ∀ z, Good z → f z ≤ 0)
    {a b} (ha : Good a) (hz : f a = 0) (hb : Good b) : f b = 0 := by
  have mem {x} (hx : x ∈ punct p) := (isOpen_punct p).eventually_mem hx
  have h x (hx : x ∈ punct p) : extend f x ≤ 0 := by
    apply (hf x hx).boundedAt.extend_le
    filter_upwards [(tendsto_pt_cn x).eventually (mem hx)] with _ hy
    exact hn _ (pt_mem_punct.mp hy)
  let A := {x ∈ punct p | extend f x = 0}
  let B := {x ∈ punct p | extend f x < 0}
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨hx,e⟩
    have mx : IsLocalMax (extend f) x := (mem hx).mono fun y hy => (h y hy).trans_eq e.symm
    filter_upwards [mem hx,(hf x hx).strong_max mx] with y hy he using ⟨hy,he.trans e⟩)
  have hB : IsOpen B := isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨hx,e⟩
    filter_upwards [mem hx,(hf x hx).upper 0 e] with y hy he using ⟨hy,he⟩)
  have sub : punct p ⊆ A ∪ B := fun x hx =>
    (h x hx).eq_or_lt.imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  by_contra e
  obtain ⟨_,_,ha,hb⟩ := preconnected_punct _ _ hA hB sub
    ⟨_,ha.mem,ha.mem,(hf _ ha.mem).extend_pt.trans hz⟩
    ⟨_,hb.mem,hb.mem,(hf _ hb.mem).extend_pt.trans_lt ((hn _ hb).lt_of_ne e)⟩
  exact hb.2.ne ha.2

/-- Samples unlimited in depth. -/
structure Peaks {I : Type*} (Z : I → K p) : Prop where
  good (i : I) : Good (Z i)
  peak (b : ℝ) : ∃ i, b < v (Z i)

structure ClearCost (f : K p → ℝ) : Prop where
  wpsh : WPSHOn (punct p) f
  bound : ∃ M : ℝ, ∀ z, Good z → f z ≤ M * v z
  calm (ε : ℝ) : 0 < ε → ∃ R > (1 : ℝ), ∀ z, Good z →
    ∀ y, Near (R * v z) y z → f y - f z ≤ ε * v z

namespace ClearCost

variable {f : K p → ℝ} {I : Type*} {Z : I → K p} {c : ℝ}

theorem le (hf : ClearCost f) (hp : Peaks Z)
    (h : ∀ i, f (Z i) ≤ c * v (Z i)) (z) (hz : Good z) : f z ≤ c * v z :=
  rigidity hf.wpsh hf.bound c (fun b hb => by
    obtain ⟨R,hR,k⟩ := hf.calm _ (sub_pos.mpr hb)
    refine ⟨R,hR,fun D => ?_⟩
    obtain ⟨i,hi⟩ := hp.peak D
    exact ⟨_,hi,fun y hy => by linarith [k _ (hp.good i) _ hy, h i]⟩) hz

theorem eq (hf : ClearCost f) (hp : Peaks Z)
    (h : ∀ i, f (Z i) = c * v (Z i)) (z) (hz : Good z) : f z = c * v z := by
  have k := hf.wpsh.add (harmOn_v.const_mul c).neg.wpshOn
  obtain ⟨i,-⟩ := hp.peak 0
  exact sub_eq_zero.mp (strong k
    (fun z hz => sub_nonpos.mpr (hf.le hp (fun i => (h i).le) z hz))
    (hp.good i) (sub_eq_zero.mpr (h i)) hz)

end ClearCost
end OAI.NumberTheory.Langlands.ArithmeticShtukas
