module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.ArcBand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wind

/-!
# Corridors along a packet disk
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY

open Cyc Filter Nub

/-- The raw crossing along a packet y, with lags elsewhere.
Widths are test parameters and do not affect the corridor. -/
structure Stride (p : Nat.Primes) {J : Type} (y : J) where
  k : J → ℤ
  z : Bool → Pt p
  w : Widths

namespace Stride

variable {J : Type} [Fintype J] [DecidableEq J] {y : J} {p : Nat.Primes}
    (d : Stride p y)

def band : ArcBand p where
  z := d.z
  L := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨y⟩)
    (fun j => v (pts y d.k (d.z false) j).val)
  pos := Finset.lt_inf'_iff _ |>.mpr fun j _ => (pts y d.k (d.z false) j).prop.vpos

def mine := d.band.mine

lemma mine_step (j : J) (hj : j ≠ y) :
    d.mine ≤ v (base p (d.k j)) := by
  have hh := Finset.inf'_le (fun j => v (pts y d.k (d.z false) j).val) (Finset.mem_univ j)
  rw [pts_ne _ _ _ hj] at hh
  exact le_trans (show d.band.mine ≤ d.band.L by linarith [d.band.mine_pos, d.band.mine_le]) hh

lemma mine_z (e : Bool) : d.mine < v (d.z e).val := (d.band.fits e).1

variable {I : Type} {U : UFrame I} {D : I → Stride p y}

lemma tendsto_mine
    (h : ∀ e, Distant U y (k ∘ D) (fun i => (D i).z e)) :
    Tendsto (mine ∘ D) U.f atTop := by
  apply ArcBand.tendsto_mine (d := band ∘ D) _ (fun e => (h e).deep)
  refine tendsto_atTop.2 fun a => ?_
  exact (eventually_all.mpr fun j => tendsto_atTop.mp ((h false).points j) a).mono
    fun _ hi => Finset.le_inf' (Finset.univ_nonempty_iff.mpr ⟨y⟩) _ fun j _ => hi j

lemma high (h : Tendsto (mine ∘ D) U.f atTop) (j : J) (hj : j ≠ y) :
    Tendsto (fun i => (D i).k j) U.f atTop := by
  have m : Monotone fun a => v (base p a) := by
    intro a b hab
    simp only [v_base]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (one_lt_p p).le hab) (logpos p).le
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [h.eventually (eventually_gt_atTop (v (base p a)))] with i hi
  exact (m.reflect_lt (hi.trans_le ((D i).mine_step j hj))).le

def Thick : Prop :=
  1 ≤ d.band.b.c ∧ Real.log p ≤ d.band.b.c

lemma thick (h : Tendsto (mine ∘ D) U.f atTop) : ∀ᶠ i in U.f, (D i).Thick :=
  (tendsto_atTop.mp h (max (1 * 2) (Real.log p * 2))).mono fun _ h =>
    ⟨(le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((le_max_left ..).trans h),
      (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((le_max_right ..).trans h)⟩

lemma Thick.high {d : Stride p y} (h : d.Thick) (j) (hj : j ≠ y) :
    Real.log p ≤ v (base p (d.k j)) :=
  h.2.trans ((half_lt_self d.band.mine_pos).le.trans (d.mine_step j hj))

end Stride
end ArcRY

open ArcRY Supply Cyc Nub

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} (y : s.Packet) (X : Col → g.clock.Color)

namespace Config

/-- Moving packet tagged by the disk coordinate; all other legs fixed. -/
def stringsAlong (p : Nat.Primes) (k : s.Packet → ℤ) :
    g.setup.clock.Panel → Motif p :=
  Sum.elim (Sum.elim
    (fun _ => .fixed (Coil.beta p))
    (fun i => if s.pack i = y then .moving 0 else
      .fixed (diskTag ⟨_,good_base p (k (s.pack i))⟩)))
    Fin.elim0

set_option backward.isDefEq.respectTransparency.types false in
lemma strings_guest (k : s.Packet → ℤ) (z : Pt p) (i) :
    Associated ((g.stringsAlong y p k i).tag z.val).α (g.bay y k z i).α := by
  rcases i with ((i|i)|i)
  · rw [bay_low]
    exact Associated.refl _
  · rw [bay_high]
    simp only [stringsAlong, Sum.elim_inl, Sum.elim_inr]
    split
    next h =>
      rw [h,pts_self]
      change Associated (Tag.F 0 _).α _
      rw [Tag.F_zero,tag_α p z.prop.disk]
      exact diskTag_assoc z
    next h => rw [pts_ne _ _ _ h]; exact Associated.refl _
  · exact Fin.elim0 i

set_option backward.isDefEq.respectTransparency.types false in
lemma strings_supports (k : s.Packet → ℤ) {b : ℝ} (hb : b ≤ 1) (i) :
    (g.stringsAlong y p k i).Supports b := by
  rcases i with ((i|i)|i)
  · trivial
  · simp only [stringsAlong, Sum.elim_inl, Sum.elim_inr]
    split
    · exact hb.trans (zpow_zero _).ge
    · trivial
  · exact Fin.elim0 i

end Config

namespace ArcRY.Stride

variable {y} (d : Stride p y)

def t (z : Pt p) := g.coast l y d.k z X

def atlas : ArcBand.Map l (fun _ => g.slot l) where
  base := d.t g l X (d.z false)
  motif _ := g.stringsAlong y p d.k
  venue e := (d.t g l X (d.z e)).venue

abbrev island := d.band.island (d.atlas g l X) d.w

abbrev ves := (d.island g l X).v

lemma guest (z : Pt p) (Z) :
    (d.ves g l X).Guest z Z (d.t g l X z).venue :=
  fun _ _ => g.strings_guest y d.k z

lemma tunes (h : d.Thick) (i) : (d.ves g l X).Tunes i where
  supports := g.strings_supports y d.k ((div_le_one d.band.b.pos).mpr h.1)
  frozen := ⟨∅,(g.slot_ordinary l).concord _,fun _ _ _ hi => False.elim hi⟩

end ArcRY.Stride
end OAI.NumberTheory.Langlands.ArithmeticShtukas
