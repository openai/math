module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Pair
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Low
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Site calculations

For a matched test:

* Product mass law and endpoint lengths.
* Lower endpoint lies in the strict prefix.
* Assembling product subquotients via compatible arrows at singletons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace MRP

namespace Record

@[simp] theorem l_fit (π : Equiv.Perm J) (l) : (fit π l).l = l := rfl

@[simp] theorem fits_fit (π : Equiv.Perm J) (l) : (fit π l).Fits π :=
  fun _ => by simp [fit]

theorem strictMono_fit (π : Equiv.Perm J) : StrictMono (fit π) := by
  intro a b h
  exact lt_of_le_of_ne (le_of_le h.le (fun j => h.le _)) (fun e => h.ne (congrArg l e))

theorem Fits.fit_l {r : Record J} {π} (h : r.Fits π) : fit π r.l = r :=
  Record.ext rfl (funext fun j => by simp [fit,h (π.symm j)])

theorem sum_eq_fit [Fintype J] [DecidableEq J] (π : Equiv.Perm J)
    {A : Type*} [AddCommMonoid A] {f : Record J → A}
    (h : ∀ r, ¬ r.Fits π → f r = 0) :
    ∑ r, f r = ∑ l, f (fit π l) := by
  have inj : Function.Injective (fit π) := fun _ _ e => congrArg l e
  rw [← sum_image (f := f) (s := univ) inj.injOn]
  symm
  apply sum_subset (subset_univ _)
  exact fun r _ hr => h r fun g => hr (mem_image.mpr ⟨r.l, mem_univ _, g.fit_l⟩)

end Record

namespace Test
open Weave

variable (t : Test C J)

@[simp] theorem lo_zero (i j) : t.lo i j 0 = ⊥ := ite_eq_left rfl
@[simp] theorem lo_one (i j) : t.lo i j 1 = t.K i j := by simp [lo]
@[simp] theorem lo_two (i j) : t.lo i j 2 = t.T i j := by simp [lo]

@[wt] theorem Z_eq [Fintype J] : t.Z = t.V.obj univ := rfl

variable [C.Tensor]

@[simp] theorem hi_zero (i j) : t.hi i j 0 = t.K i j := ite_eq_left rfl
@[simp] theorem hi_one (i j) : t.hi i j 1 = t.T i j := by simp [hi]
@[simp] theorem hi_two (i j) : t.hi i j 2 = t.pack.full i j := by simp [hi]

theorem exists_lower (i j) {b : Fin 3} (hb : b ≠ 0) :
    ∃ a < b, t.hi i j a = t.lo i j b := by
  by_cases h : b = 1
  · subst b; exact ⟨0, by decide, by simp⟩
  · have : b = 2 := by omega
    subst b; exact ⟨1, by decide, by simp⟩

theorem sum_weight [C.Length] (i j) :
    ∑ b, t.weight i j b = (t.pack.obj i j).rk := by
  simp [Fin.sum_univ_three, weight, Pack.full]

section
variable {t} (ht : t.Valid)
include ht

@[wt] theorem Valid.hi_le (i j b) :
    t.hi i j b ≤ (t.pack.obj i j).full := by
  unfold hi; split
  · exact (ht.K_le i j).trans (ht.T_le i j)
  · split
    · exact ht.T_le i j
    · exact le_rfl

@[wt] theorem Valid.lo_le_hi (i j b) : t.lo i j b ≤ t.hi i j b := by
  unfold lo hi
  split
  · exact bot_le
  · split
    · exact ht.K_le i j
    · exact ht.T_le i j

theorem Valid.weight_nonneg [C.Length] (i j b) : 0 ≤ t.weight i j b :=
  sub_nonneg.mpr (len_mono (ht.lo_le_hi ..))

end

variable [Fintype J] (π : Equiv.Perm J)
attribute [wt_fwd] Valid.good

section
variable [C.Length]

theorem mass_fit (l) :
    t.mass π (Record.fit π l) = ∏ i, t.weight i (π i) (l i) := by simp [mass]

theorem sum_mass_prod (f : J → Fin 3 → ℝ) :
    ∑ r, t.mass π r * ∏ i, f i (r.l i) = ∏ i, ∑ b, t.weight i (π i) b * f i b := by
  rw [Record.sum_eq_fit π, Fintype.prod_sum]
  · exact sum_congr rfl fun l _ => by rw [mass_fit, Record.l_fit, prod_mul_distrib]
  · intro r hr; simp [mass, hr]

theorem Valid.mass_nonneg {t : Test C J} (ht : t.Valid) (π) (r) : 0 ≤ t.mass π r := by
  unfold mass
  split
  · exact prod_nonneg fun _ _ => ht.weight_nonneg ..
  · exact le_rfl

variable [C.Rectangle] [C.ProductLength]

theorem Valid.sum_mass {t : Test C J} (ht : t.Valid) (π) :
    ∑ r, t.mass π r = t.Z.rk := by
  rw [Z_eq, ht.good.rk_total π]
  simpa [sum_weight] using t.sum_mass_prod π (fun _ _ => 1)

theorem Valid.rk_Z_pos {t : Test C J} (ht : t.Valid) (hl : t.Live) : 0 < t.Z.rk :=
  ht.good.rk_total_pos hl

end

variable [C.Rectangle]

theorem wingLo_eq_rectLo (l) :
    t.wingLo π l =
      (t.V.paired π).rectLo
        (t.V.pairCuts π (fun i => t.lo i (π i) (l i)))
        (t.V.pairCuts π (fun i => t.hi i (π i) (l i))) univ := by
  rw [wingLo, rectLo]
  refine sup_congr rfl fun j _ => ?_
  rw [pairRect_eq]
  congr 1
  funext i
  rw [pairCuts, lowerOne]
  split <;> rfl

namespace Valid

variable {t}
variable {π : Equiv.Perm J} (ht : t.Valid)
include ht

@[wt] theorem wingHi_le (π : Equiv.Perm J) (l) :
    t.wingHi π l ≤ t.Z.full :=
  ht.good.pairRect_le ..

@[wt] theorem wingLo_le (π : Equiv.Perm J) (l) :
    t.wingLo π l ≤ t.wingHi π l :=
  Finset.sup_le fun _ _ => ht.good.pairRect_mono fun _ => by
    split
    · exact ht.lo_le_hi ..
    · exact le_rfl

@[wt] theorem siteHi_le (π : Equiv.Perm J) (r) : t.siteHi π r ≤ t.Z.full := by
  unfold siteHi; split
  · exact ht.wingHi_le ..
  · exact bot_le

@[wt] theorem siteLo_le (π : Equiv.Perm J) (r) : t.siteLo π r ≤ t.siteHi π r := by
  unfold siteLo siteHi; split
  · exact ht.wingLo_le ..
  · exact le_rfl

theorem siteHi_full (π : Equiv.Perm J) :
    t.siteHi π ⟨fun _ => 2, fun _ => 2⟩ = t.Z.full := by
  rw [siteHi, ite_eq_left (by exact fun _ => rfl)]
  exact ht.good.pairRect_of_full fun i => t.hi_two ..

/-- Skip records using a dummy layer. -/
theorem siteHi_dummy {r : Record J} (hK : ∀ i, t.K i (π i) = ⊥)
    (hr : (∃ i, r.l i = 0) ∨ (∃ j, r.r j = 0)) :
    t.siteHi π r = ⊥ := by
  unfold siteHi; split
  · rename_i fits
    have : ∃ i, r.l i = 0 := by
      rcases hr with h|⟨j,hj⟩
      · exact h
      exact ⟨π.symm j, by rwa [fits, Equiv.apply_symm_apply]⟩
    obtain ⟨i,hi⟩ := this
    exact ht.good.pairRect_bot_of (i := i) (by rw [hi, hi_zero, hK])
  · rfl

theorem siteLo_lower {r : Record J} {U}
    (h : ∀ q < r, t.siteHi π q ≤ U) :
    t.siteLo π r ≤ U := by
  by_cases hr : r.Fits π
  · rw [siteLo, ite_eq_left hr]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : r.l j = 0
    · rw [ht.good.pairRect_bot_of (i := j) (by rw [ite_eq_left rfl, hj, lo_zero])]
      exact bot_le
    obtain ⟨a,ha,ea⟩ := t.exists_lower j (π j) hj
    let l i := if i = j then a else r.l i
    have lj : l j = a := ite_eq_left rfl
    have lr : l < r.l := by
      refine lt_of_le_of_ne (fun i => ?_) (fun e => ha.ne (lj.symm.trans (congrFun e j)))
      by_cases e : i = j
      · subst i; rw [lj]; exact ha.le
      · rw [show l i = r.l i from ite_eq_right e]
    refine le_trans ?_ (h _ ((Record.strictMono_fit π lr).trans_eq hr.fit_l))
    rw [siteHi, ite_eq_left (Record.fits_fit π l), Record.l_fit]
    apply ht.good.pairRect_mono
    intro i; dsimp only; split
    · subst i; rw [lj, ea]
    · rw [show l i = r.l i from ite_eq_right ‹_›]
  · rw [siteLo, ite_eq_right hr]; exact bot_le

theorem wingLo_span {D : J → C.Cut} {l}
    (e : ∀ i, t.lo i (π i) (l i) ⊔ D i = t.hi i (π i) (l i)) :
    t.wingLo π l ⊔ t.V.pairRect π D = t.wingHi π l := by
  rw [wingLo_eq_rectLo, pairRect_eq, wingHi, pairRect_eq]
  refine (ht.good.paired π).rectLo_span
    (fun i => Arr.map_mono _ (ht.lo_le_hi ..)) (ht.good.pairCuts_le π _) ?_ _
  funext i
  simp only [Pi.sup_apply, pairCuts]
  rw [← Arr.map_sup, e]

variable [C.Length] [C.ProductLength] [C.PureRects]

theorem len_wing (π : Equiv.Perm J) (l) :
    len (t.wingHi π l) - len (t.wingLo π l) = ∏ i, t.weight i (π i) (l i) := by
  rw [wingHi, pairRect_eq, wingLo_eq_rectLo, (ht.good.paired π).len_sub_rectLo _
    (ht.good.pairCuts_le π _)]
  · refine prod_congr rfl fun i _ => ?_
    rwₒ [pairCuts, pairCuts, (ht.good.pairMul_iso ..).mono.len_map,
        (ht.good.pairMul_iso ..).mono.len_map, weight]
  exact fun i => Arr.map_mono _ (ht.lo_le_hi ..)

theorem len_site (π : Equiv.Perm J) (r) :
    len (t.siteHi π r) - len (t.siteLo π r) = t.mass π r := by
  unfold siteHi siteLo mass
  split
  · exact ht.len_wing ..
  · exact sub_self _

variable [C.Ranked] [C.Biexact]

/-- Assembly rule for a slice into a product of pair layers. -/
theorem assemble_wing {l : J → Fin 3} {M N : C.Weave J} {f g : Finset J → C.Arr}
    (hm : M.Good) (hn : N.Good)
    (hf : M.Hom (t.V.paired π) f) (hg : M.Hom N g)
    (loc : ∀ i, (f {i}).Mono ∧ (g {i}).Epi ∧
      (f {i}).im = (t.V.pairMul i (π i)).map (t.hi i (π i) (l i)) ∧
      (f {i}).map (g {i}).ker = (t.V.pairMul i (π i)).map (t.lo i (π i) (l i))) :
    (f univ).Mono ∧ (g univ).Epi ∧
    (f univ).im = t.wingHi π l ∧
    (f univ).map (g univ).ker = t.wingLo π l := by
  have hp := ht.good.paired π
  refine ⟨hf.mono hm hp (fun i _ => (loc i).1), hg.epi hm hn (fun i _ => (loc i).2.1), ?_, ?_⟩
  · rw [hf.im_eq_rect hm hp, wingHi, pairRect_eq]
    congr 1
    funext i
    exact (loc i).2.2.1
  · have := hg.typed
    rw [hg.ker_eq_rectLo hm hn, hf.map_rectLo hm hp (fun i => by wt) (fun _ => le_rfl),
        wingLo_eq_rectLo]
    congr 1
    · exact funext fun i => (loc i).2.2.2
    · funext i
      rw [← hf.src]
      exact (loc i).2.2.1

end Valid
end Test
end MRP
end OAI.NumberTheory.BSD.RADCOM
