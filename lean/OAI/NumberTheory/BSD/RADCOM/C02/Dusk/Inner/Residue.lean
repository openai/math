module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.CellAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Decode
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Settle
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Extend
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Swing

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}
variable {α : Type} [Finite α] [Nonempty α] {Ω : Set F.M}

lemma shell_cover (sh : Shell p Ω) :
    ∀ᵐ q ∂Λ F.M, ∃ j : ℤ, ∀ᶠ r in 𝓝 q, scale p (-j) • r ∈ Ω := by
  obtain ⟨w,hw,a,ha,rfl⟩ := sh
  have ne : ∀ᵐ q ∂Λ F.M, ∀ j, |⟪w,q⟫| ≠ scale p j * a := by
    refine ae_all_iff.mpr fun j => ?_
    set b := scale p j * a
    filter_upwards [ae_inner_ne hw b, ae_inner_ne hw (-b)] with q h g e
    rcases abs_choice ⟪w,q⟫ with h'|h'
    · exact h (h'.symm.trans e)
    · exact g (neg_eq_iff_eq_neg.mp (h'.symm.trans e))
  filter_upwards [ne, ae_inner_ne hw 0] with q hq h0
  obtain ⟨j,l,r⟩ := exists_mem_Ico_zpow (div_pos (abs_pos.mpr h0) ha)
    (show 1 < (p.val:ℝ) by exact_mod_cast p.property.one_lt)
  use j
  have c : Continuous (fun r => |⟪w,scale p (-j) • r⟫|) := by fun_prop
  refine c.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
  dsimp only
  rw [real_inner_smul_right, abs_mul, abs_of_pos (scale_pos ..), scale_neg, ← div_eq_inv_mul]
  refine ⟨(lt_div_iff₀' (scale_pos ..)).mpr ?_, (div_lt_iff₀' (scale_pos ..)).mpr ?_⟩
  · exact lt_of_le_of_ne ((le_div_iff₀ ha).mp l) (hq j).symm
  · rw [← mul_assoc, ← scale_one p, ← scale_add]
    exact (div_lt_iff₀ ha).mp r

lemma arrow_cell [CellAPI] [DigitAPI] (sh : Shell p Ω) (x w : F.M) (f : α → ℤ)
    (k : ℕ) {V} (hv : Away V) (b : ℝ) (h : ∀ q ∈ V, b ≤ ⟪w,q⟫) :
    cell F x (fun a => (f a : Ainf p)) k V b ≤
      digit F x (fun a => (f a : Ainf p)) k (arrow Ω w) := by
  rw [← digit_on F x _ k V hv]
  refine digit_local F x _ k (hv.licit b)
    ((digitLaw F).stamp x _ k (sh.arrow_ok w)) ?_
  filter_upwards [shell_cover sh] with q hq c hc hc'
  have hV : q ∈ V := by
    by_contra hn
    rw [Set.indicator_of_notMem hn] at hc'
    exact hc.not_gt hc'
  rw [Set.indicator_of_mem hV] at hc'
  obtain ⟨j,hj⟩ := hq
  obtain ⟨U,hu,hU,sub⟩ := exists_away_nhds (show q ≠ 0 from fun e => hv.not_zero (e ▸ hV))
    (inter_mem (hv.open_.mem_nhds hV) (eventually_mem_set.mp hj))
  refine ⟨U,hu,hU,?_⟩
  rw [← digit_on F x _ k U hu, ← (digitLaw F).frob x _ k (sh.arrow_ok w) j]
  simp only [map_intCast]
  refine (digitLaw F).mono x _ k (hu.licit c) ((sh.arrow_ok w).swing p j)
    (.of_forall fun r => ?_)
  by_cases hr : r ∈ U
  · rw [Set.indicator_of_mem hr, swing, arrow, Set.indicator_of_mem (show scale p (-j) • r ∈ Ω from (sub hr).2),
      real_inner_smul_right, ← mul_assoc, ← scale_add, add_neg_cancel, scale_zero, one_mul]
    exact hc'.le.trans ((h r (sub hr).1).trans (le_posPart _))
  · rw [Set.indicator_of_notMem hr]
    exact posPart_nonneg _

lemma copy_bit [CellAPI] [DigitAPI] (sh : Shell p Ω) (x w : F.M) (f : α → ℤ)
    (k : ℕ) (z : α → Bool)
    (hz : ∀ i j, f i ≡ f j [ZMOD (p.val:ℤ)^k] → z i = z j) :
    stamp S p (F.site (x+w)) z ≤ digit F x (fun a => (f a : Ainf p)) k (arrow Ω w) := by
  let g a := (f a : Ainf p)
  let r := digit F x g k (arrow Ω w)
  have hz0 : stamp S p (F.site x) z ≤ r := by
    refine le_trans (stamp_le S p _ ?_) ((digitLaw F).stamp x g k (sh.arrow_ok w))
    intro i j h
    have e : f i = f j := Int.cast_injective (α:=Cp p) (by
      simpa [g] using congrArg (W.ghost 0) h)
    apply hz
    rw [e]
  by_cases hw : w = 0
  · rwa [show x+w = x by simp [hw]]
  let s : Sat (Store.root r) := Classical.ofNonempty
  let v : View F x (F.site x) := Classical.ofNonempty
  let t : Tail v.base := ⟨w,hw⟩
  have good : t.Good (v.model s) k ((v.symbol s).wval g) := by
    intro b hb
    have h : Away (t.high b) := ⟨t.hc hb, t.nozero hb⟩
    have free := arrow_cell sh x w f k h b (fun _ h => (t.mem_high.mp h).le)
    exact ((v.has_cell s h).mp (Store.root_has.mpr free)).2

  have d : 0 < dist (x+w) (x-w) := by
    rw [dist_eq_norm, show x+w-(x-w) = (2:ℝ) • w by rw [two_smul]; abel, norm_smul]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hw)
  refine decode p (frame_isChart F (x+w) (x-w)) d z r fun a ha ha' => ?_
  have held : (Store.root r).Held (F.site x) z := Store.root_has.mpr hz0
  have held' := held.comp (bcode p)
  have read := s.symbol_reads v.place held'
  apply Free.le
  refine s.free_tent v (z:=bcode p ∘ z) read ha ha' hw ?_ ?_
    (tent (F.site (x+w)) (F.site (x-w)) ha) rfl rfl
  · rw [← read.norm]
    apply held'.norm s zero_le_one
    intro i
    cases h : z i <;> simp [h,bcode]
  · intro V h b hb g
    refine t.bit (v.symbol s) f good z hz h.cell hb (fun q hq => t.mem_high.mpr ?_)
    change b < ⟪w,q⟫
    linarith [le_of_le_min_left (g q hq)]

public theorem residues [CellAPI] [DigitAPI] : ResidueAPI where
  residue {S} F {p α} _ _ {Ω} sh x y f k := by
    classical
    let := Fintype.ofFinite α
    let g i := (f i : ZMod (p.val^k))
    let z (j i : α) : Bool := decide (g i = g j)
    refine le_trans (stamp_le_sum S p _ (g:=z) ?_) ?_
    · intro i j h
      simpa [z,g] using h j
    · rw [show F.site y = F.site (x+(y-x)) by rw [add_sub_cancel]]
      refine sum_le_token fun i _ => copy_bit sh x _ f k (z i) ?_
      intro a b h
      have e : g a = g b := (ZMod.intCast_eq_intCast_iff ..).mpr (by simpa)
      simp [z,e]

end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
