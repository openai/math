module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Basic

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}
variable {I : Type} [FrameIx I] [Finite I]

variable {J K L : Band}

theorem band_split (h : J.Split K L) (X : b.Orb I) :
    size (band K X) + size (band L X) = size (band J X) := by
  rw [← restrict_band h.left, ← restrict_band h.right]
  exact size_split h _

/-- Truth of the size formula on a band. -/
def Sharp (K : Band) (X : b.Orb I) : Prop :=
  size (band K X) = tally X + 2 * Nat.card I * K.right (sLog k)

/-- Window sufficient for the size formula. -/
def Focused (w : ★ ℝ) (X : b.Orb I) : Prop :=
  ∀ ⦃K : Band⦄, K.Holds (sLog k) w → Sharp K X

variable {A B X Y : b.Orb I} {w v : ★ ℝ}

theorem Sharp.resolved (hx : Sharp K X) (hy : Sharp K Y) (le : X ≤ Y) :
    Resolved K X Y :=
  ⟨le,by rw [hx,hy]; ring⟩

theorem Resolved.sharp (h : Resolved K A B)
    (hx : X ∈ Set.Icc A B) (hy : Y ∈ Set.Icc A B) (f : Sharp K X) : Sharp K Y := by
  unfold Sharp at *
  linarith only [f,h.size_sub hy hx]

theorem Sharp.between (ha : Sharp K A) (hb : Sharp K B) (ax : A ≤ X) (xb : X ≤ B) :
    Sharp K X :=
  (ha.resolved hb (ax.trans xb)).sharp ⟨le_rfl,ax.trans xb⟩ ⟨ax,xb⟩ ha

theorem Sharp.tensor {T : Type} [FrameIx T] [Finite T] {Z : b.Orb T}
    (hx : Sharp K X) (hz : Sharp K Z) : Sharp K (tensor X Z) := by
  rw [Sharp,band_tensor,ht_tensor,size_pair,hx,hz,Nat.card_sum,Nat.cast_add]; ring

theorem Sharp.stack {Z : I → b.Orb Unit} (h : ∀ i, Sharp K (Z i)) : Sharp K (stack Z) := by
  let := Fintype.ofFinite I
  unfold Sharp at *
  rw [ht_stack,band_stack,size_rack]
  simp [h,Nat.card_eq_fintype_card,Finset.sum_add_distrib]
  ring

open RealAPI ComplexAPI

omit [BandRules M] in
theorem two_pos' (j : ★ ℤ) : 0 < (2^j : ★ ℝ) := by
  rw [← rpow_zcast]
  exact rpow_pos_of_pos (by norm_num) _

omit [BandRules M] in
theorem two_ne (j : ★ ℤ) : ((2^j : ★ ℝ) : ★ ℂ) ≠ 0 := by
  rw [Ne,← cnorm_eq_zero,cnorm_of_nonneg (two_pos' j).le]
  exact (two_pos' j).ne'

theorem two_stamp (k : ★ ℝ) (j : ★ ℤ) :
    stamp k (cnorm (2 ^ j : ★ ℝ)) = level (sLog k) j := by
  rw [cnorm_of_nonneg (two_pos' j).le,stamp,← rpow_zcast,log_rpow (by norm_num)]
  rfl

theorem size_scale_two (K : Band) (j : ★ ℤ) (X : b.Orb I) :
    size (band K (scale (2^j : ★ ℝ) X)) = size (band (K.shift j) X) := by
  rw [band_scale_two]
  have g := Band.rise_bij (ixOf I) (Band.len_shift K j).symm
  rw [← size_push_inj g.1, push_pull g.2]

theorem sharp_scale_two (K : Band) (j : ★ ℤ) (X : b.Orb I) :
    Sharp K (scale (2^j : ★ ℝ) X) ↔ Sharp (K.shift j) X := by
  rw [Sharp,Sharp,size_scale_two,ht_scale (two_ne _),two_stamp,Band.right_shift]
  ring_nf

theorem Focused.mono (h : Focused w X) (le : w ≤ v) : Focused v X :=
  fun _ p => h (p.mono le)

theorem Focused.between (ha : Focused w A) (hb : Focused w B) (ax : A ≤ X) (xb : X ≤ B) :
    Focused w X :=
  fun _ p => (ha p).between (hb p) ax xb

theorem Focused.tensor {T : Type} [FrameIx T] [Finite T] {Z : b.Orb T}
    (hx : Focused w X) (hz : Focused w Z) : Focused w (tensor X Z) :=
  fun _ p => (hx p).tensor (hz p)

theorem Focused.stack {Z : I → b.Orb Unit} (h : ∀ i, Focused w (Z i)) : Focused w (stack Z) :=
  fun _ p => Sharp.stack fun i => h i p

theorem Focused.scale {z : ★ ℂ} (hx : Focused w X) (ne : z ≠ 0)
    (le : w + |stamp k (cnorm z)| ≤ v) : Focused v (scale z X) := by
  obtain ⟨j,hj⟩ := exists_level b.huge (stamp k (cnorm z))
  rw [trim_stamp] at hj
  rw [scale_eq ne (two_ne j) (by rw [two_stamp,hj])]
  rintro K ⟨p,q⟩
  rw [sharp_scale_two]
  apply hx
  rw [Band.Holds,Band.left_shift,Band.right_shift,hj]
  constructor
  · linarith [le_abs_self (stamp k (cnorm z))]
  · linarith [neg_le_abs (stamp k (cnorm z))]

open Band in
theorem Focused.cold (h : Focused w X) (le : K.right (sLog k) ≤ -w) : band K X = ⊥ := by
  obtain ⟨L,a,g⟩ := Band.exists_mk (le_max_left K.hi (-K.hi))
  have : K.lo ≤ L.hi := K.le.trans ((le_of_eq a.symm).trans L.le)
  obtain ⟨J,j,q⟩ := Band.exists_mk this
  have lh : L.Holds (sLog k) w := by
    rw [Band.Holds,left,right,a,g,(level_mono b.huge.nonneg).map_max,map_neg]
    exact ⟨le,(show w ≤ -K.right (sLog k) by linarith).trans (le_max_right ..)⟩
  have s : J.Split K L := ⟨j,a.symm,q.symm⟩
  have bs := band_split s X
  have jr : J.right (sLog k) = L.right (sLog k) := by simp [right,q]
  rw [h lh,h (holds_sup b.huge.nonneg lh s.right),jr,add_eq_right] at bs
  exact (eq_of_size_le bot_le (by simp [bs])).symm

open Band in
theorem Focused.hot (h : Focused w X) (le : w ≤ K.left (sLog k)) : band K X = ⊤ := by
  obtain ⟨L,g,a⟩ := Band.exists_mk (min_le_left K.lo (-K.lo))
  have : L.lo ≤ K.hi := L.le.trans (a.le.trans K.le)
  obtain ⟨J,q,j⟩ := Band.exists_mk this
  have lh : L.Holds (sLog k) w := by
    rw [Band.Holds,left,right,a,g,(level_mono b.huge.nonneg).map_min,map_neg]
    exact ⟨(min_le_right ..).trans (neg_le_neg le),le⟩
  have s : J.Split L K := ⟨q,a,j.symm⟩
  have bs := band_split s X
  rw [h lh,h (holds_sup b.huge.nonneg lh s.left),
      show J.right (sLog k) = K.right (sLog k) by simp [right,j],
      show L.right (sLog k) = K.left (sLog k) by simp [right,left,a]] at bs
  refine eq_of_size_le le_top ?_
  rw [size_top,mass_line]
  linarith only [bs]

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
