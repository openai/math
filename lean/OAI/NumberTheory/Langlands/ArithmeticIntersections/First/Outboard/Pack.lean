module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Apart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Offer
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Joint evaluation: maximal generic rank, and local CRT at the exact width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open ArithmeticGeometry.Langlands

open OrdFrame Mixed Price
open scoped Ac

set_option autoImplicit false

variable {I : Type} [Fintype I]

private lemma desc_range {D : Ac} [Abel D] {X : I → D} {A : D}
    (f : ∀ i, Mor (X i) A) :
    (bipro.desc f).range = Finset.univ.sup fun i => (f i).range := by
  apply le_antisymm
  · rw [← Sb.ker_proj (Finset.univ.sup fun i => (f i).range), Mor.range_le_ker_iff]
    refine bipro.ext_out (fun i => ?_)
    rw [bipro.incl_desc_seq, Mor.seq_zero, ← Mor.range_le_ker_iff, Sb.ker_proj]
    exact Finset.le_sup (f := fun i => (f i).range) (Finset.mem_univ i)
  · refine Finset.sup_le (fun i _ => ?_)
    rw [← bipro.incl_desc f i]
    exact Mor.range_seq_le ..

lemma pack_range {C D : Ac} [Abel D] (F : AF C D) {X : I → C} {A : C}
    (f : ∀ i, Mor (X i) A) :
    (F.map (bipro.desc f)).range = Finset.univ.sup fun i => (F.map (f i)).range := by
  rw [← (F.biproIso X).inv_isIso.epic.range_seq, F.biproIso_desc, desc_range]

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
  {W U : o.Width}
local notation "K" => T.K n

variable (c : I → Chart (T.K n))

/-- Slots side by side (offsets arbitrary). -/
def train : y.L.C := bipro fun i => y.slot (c i)

lemma train_length :
    y.L.spanLen (y.train c) = y.m.r K * ∑ i, (c i).p.f.mass := by
  unfold train AR.spanLen
  rw [(len _).iso (y.L.gen.biproIso _), Length.apply_bipro, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => y.slot_size (c i))

lemma carrier_length (W : o.Width) :
    y.L.spanLen (y.carrier W) = y.m.r K * W.w := by
  simpa only [Sb.rk_eq, Length.sb_top] using! y.M.mass K y.m W

/-- Dual of joint evaluation; for matching widths. -/
def joint (W : o.Width) : Mor (y.train c) (y.carrier W) :=
  bipro.desc fun i => y.ev (c i) W

lemma joint_generic (hw : ∀ i, W.w = (c i).w) :
    (y.L.gen.map (y.joint c W)).range =
      y.M.slot K y.m W (Finset.univ.sup fun i => (c i).p.f) := by
  refine (pack_range y.L.gen (fun i => y.ev (c i) W)).trans
    ((Finset.sup_congr rfl (fun i _ => y.generic (hw i))).trans ?_)
  exact y.hull_cut W _ (fun i => (c i).p.step)

/-- On disjoint pieces, joint evaluation has maximal generic rank. -/
theorem joint_rank (hw : ∀ i, W.w = (c i).w)
    (hd : Pairwise fun i j => Disjoint (c i).p.f (c j).p.f) :
    rk (y.L.gen.map (y.joint c W)).range = y.m.r K * min W.w (∑ i, (c i).p.f.mass) := by
  rw [y.joint_generic c hw, ← mass_hull _ hd]
  exact y.full.slot_rank (step_hull _ (fun i => (c i).p.step))

/-- Degenerate intervals, to phrase local iso assertions on all windows. -/
lemma epic_empty (v : FinPlace K) {a b : ℝ} (h : b ≤ a)
    {X Y : y.L.C} (g : Mor X Y) : ((y.L.winAt v a b).map g).Epic := by
  refine Mor.epic_iff_range.mpr (eq_of_le_of_rk_ge le_top ?_)
  conv_lhs =>
    rw [← y.L.sp_top v Y a b, y.L.rk_sp, max_eq_right (sub_nonpos.mpr h), zero_mul]
  exact rk_bot.symm.trans_le (rk_mono bot_le)

/-- Exact period isomorphism; applies to any full budget of orbit-disjoint requests. -/
theorem joint_iso [BoxBranchAPI] (v : FinPlace K)
    (hw : ∀ i, W.w = (c i).w)
    (hd : Pairwise fun i j => Away v (c i).p.f (c j).p.f)
    (hfit : (Finset.univ.sup fun i => (c i).p.f).mass = W.w) (a b : ℝ) :
    ((y.L.winAt v a b).map (y.joint c W)).IsIso := by
  apply AR.iso_span_epic (y.L.span_eq_win _ v a b)
  swap
  · rw [y.train_length, y.carrier_length, ← mass_hull _ (disjoint_of_away hd), hfit]
  rcases le_total b a with h|h
  · exact y.epic_empty v h _
  apply Mor.epic_iff_range.mpr
  refine (pack_range (y.L.winAt v a b) (fun i => y.ev (c i) W)).trans
    ((Finset.sup_congr rfl (fun i _ => y.local_image (hw i) v h)).trans ?_)
  rw [y.span v hd hfit.le h,
    y.full.toSlots.slot_top (step_hull _ fun i => (c i).p.step) hfit.ge]
  exact (y.M.ar n).sp_top ..

end Yoke

open TimeGroup Set
variable {F : GField} {x z h : ℝ} {A : Set F.G}

lemma colored_mem {p : TimeGroup F.G} (hp : Profile.colored x z A h p ≠ 0) :
    p.1.toAdd ∈ Ioc x z ∧ p.2 ∈ A :=
  mem_rect.mp (by
    by_contra hn
    exact hp (indicator_of_notMem hn (fun _ => max h 0)))

lemma colored_hull {l r : I → ℝ} {B : I → Set F.G}
    (he : (⋃ i, rect (l i) (r i) (B i)) = rect x z A) (h : ℝ) :
    (Finset.univ.sup fun i => Profile.colored (l i) (r i) (B i) h) =
      Profile.colored x z A h := by
  apply le_antisymm
  · refine Finset.sup_le (fun i _ p => ?_)
    by_cases hp : p ∈ rect (l i) (r i) (B i)
    · have h' : p ∈ rect x z A := he ▸ mem_iUnion_of_mem i hp
      simp [Profile.colored, Profile.coe_bar, hp, h']
    · rw [Profile.colored, Profile.coe_bar, indicator_of_notMem hp]
      exact Profile.nonneg_apply ..
  · intro p
    by_cases hp : p ∈ rect x z A
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (he.symm ▸ hp)
      have e : Profile.colored x z A h p = Profile.colored (l i) (r i) (B i) h p := by
        simp [Profile.colored, Profile.coe_bar, hp, hi]
      exact e.trans_le (Finset.le_sup (f := fun i => Profile.colored (l i) (r i) (B i) h)
        (Finset.mem_univ i) p)
    · rw [Profile.colored, Profile.coe_bar, indicator_of_notMem hp]
      exact Profile.nonneg_apply ..

lemma orbit_small {v : FinPlace F} {p q : TimeGroup F.G} (ho : Orbit v p q)
    (hw : z-x ≤ logPrime v.p)
    (hp : p.1.toAdd ∈ Ioc x z) (hq : q.1.toAdd ∈ Ioc x z) :
    p.1.toAdd = q.1.toAdd ∧ Matched v 0 p.2 q.2 := by
  obtain ⟨i, hi, hm⟩ := ho
  obtain rfl : i = 0 := aligned_time hw (x := x)
    (by simpa using hp) (by simpa using hq) hi
  exact ⟨by simpa using hi.symm, hm⟩

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
  {W U : o.Width}
local notation "K" => T.K n

variable (c : I → Chart (T.K n))

/-- Period isomorphism for an arbitrary band subdivision. -/
theorem period_iso [BoxBranchAPI] (v : FinPlace K)
    (hw : ∀ i, W.w = (c i).w)
    {l r : I → ℝ}
    (hun : (⋃ i, Ioc (l i) (r i)) = Ioc x (x + logPrime v.p))
    (hd : Pairwise fun i j => Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j)))
    (hf : ∀ i, (c i).p.f = Profile.slab (l i) (r i) h)
    (hh : 0 ≤ h) (hw' : W.w = h * logPrime v.p) (a b : ℝ) :
    ((y.L.winAt v a b).map (y.joint c W)).IsIso := by
  have all (i) : Ioc (l i) (r i) ⊆ Ioc x (x + logPrime v.p) :=
    hun ▸ subset_iUnion (fun i => Ioc (l i) (r i)) i
  change ∀ i, (c i).p.f = Profile.colored (l i) (r i) univ h at hf
  apply y.joint_iso c v hw
  · intro i j hij
    rw [hf, hf]
    intro p q ho
    rw [mul_eq_zero]
    by_contra! hn
    have hp := (colored_mem hn.1).1
    have hq := (colored_mem hn.2).1
    rw [(orbit_small ho (by simp) (all i hp) (all j hq)).1] at hp
    exact Set.disjoint_left.mp (hd hij) hp hq
  · simp only [hf]
    rw [colored_hull (x := x) (z := x + logPrime v.p) (A := univ)]
    · have hp : 0 < logPrime v.p := Digit.logP_pos _
      rw [show Profile.colored _ _ _ _ = Profile.slab _ _ _ from rfl, Profile.mass_slab,
        hw', add_sub_cancel_left, max_eq_left hh, max_eq_left hp.le, mul_comm]
    · ext p
      simp [mem_rect, ← hun]

/-- The box version of `joint_rank` with the field degree made explicit. -/
theorem joint_boxes (hw : ∀ i, W.w = (c i).w)
    {l r t : I → ℝ} {A : I → Set (T.K n).G}
    (hd : Pairwise fun i j =>
      ∀ g ∈ A i, g ∈ A j → Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j)))
    (hf : ∀ i, (c i).p.f = Profile.colored (l i) (r i) (A i) (t i))
    (hl : ∀ i, l i ≤ r i) (ht : ∀ i, 0 ≤ t i) :
    rk (y.L.gen.map (y.joint c W)).range =
      y.m.ρ * min ((T.K n).d * W.w) (∑ i, (A i).ncard * (t i * (r i - l i))) := by
  have hd' : Pairwise fun i j => Disjoint (c i).p.f (c j).p.f := by
    intro i j hij
    rw [hf, hf]
    intro f h₁ h₂ p
    change f p ≤ 0
    by_contra! hn
    obtain ⟨hp, ha⟩ := colored_mem (hn.trans_le (h₁ p)).ne'
    obtain ⟨hq, hb⟩ := colored_mem (hn.trans_le (h₂ p)).ne'
    exact Set.disjoint_left.mp (hd hij _ ha hb) hp hq
  have hp : (0 : ℝ) < (T.K n).d := by rw [← GField.card_G]; exact_mod_cast Nat.card_pos
  rw [y.joint_rank c hw hd', show y.m.r K = y.m.ρ * (T.K n).d from rfl,
    mul_assoc, mul_min_of_nonneg _ _ hp.le, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hf, Profile.mass_colored, GField.card_G,
    max_eq_left (sub_nonneg.mpr (hl i)), max_eq_left (ht i)]
  field_simp

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
