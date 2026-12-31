module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Motif arithmetic

Reflecting synthesis. We use Euclidean division to identify and enumerate
sites. We prove the arithmetic parts of the grid laws, including the spin sum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Arithmetic

set_option autoImplicit false

public section
noncomputable section

open scoped ZoomCalc.ZRead
open ZoomCalc Angle

section
variable [Zoom]

/-- Properties needed from an (iterated) sum to reindex along an injection. -/
structure Table {A R : Type} [Reps A R] (U : Set A) (S : (A → K) → K) : Prop where
  vanishes {f} : (∀ a ∈ U, f a = 0) → S f = 0
  congr {f g} : Set.EqOn f g U → S f = S g
  single {f a} : a ∈ U → (∀ b ∈ U, b ≠ a → f b = 0) → S f = f a
  swap {B T : Type} [Reps B T] {μ : MeasureZ B} [μ.Finite] {f : A → B → K} :
    LiftsOn (Function.uncurry f) (U ×ˢ μ.set) →
    S (fun a => integralZ μ (f a)) = ∫ᶻ b, S (fun a => f a b) ∂μ

structure Counts {B T : Type} [Reps B T] (μ : MeasureZ B) : Prop where
  diagonal : Patch (μ.set ×ˢ μ.set) (fun p => p.1 = p.2)
  single {f : B → K} {a} : a ∈ μ.set → (∀ b ∈ μ.set, b ≠ a → f b = 0) →
    integralZ μ f = f a

variable {A R B T : Type} [Reps A R] [Reps B T] {U : Set A} {S : (A → K) → K}
  {μ : MeasureZ B} [μ.Finite]

/-- Summing `g` over a table also computes the integral of `f` if `f` is
supported on the image of an injection from the table and equals `g` there.
We ask liftability of `g` and not of the extension by zero. In applications it's a good idea to supply
`g` explicitly. -/
theorem Table.pack (t : Table U S) (c : Counts μ) {f : B → K} {g : A → K}
    (i : A → B) (maps : Set.MapsTo i U μ.set) (inj : Set.InjOn i U) (hi : LiftsOn i U)
    (hg : LiftsOn g U) (agree : ∀ a ∈ U, f (i a) = g a)
    (cov : ∀ b ∈ μ.set, f b ≠ 0 → b ∈ i '' U) :
    integralZ μ f = S g := by
  classical
  let k a b := if i a = b then g a else 0
  have hp : Patch (U ×ˢ μ.set) (fun p => i p.1 = p.2) :=
    c.diagonal.comp ((hi.comp (.fst .id) (fun _ h => h.1)).pair (.snd .id))
      (fun _ h => ⟨maps h.1, h.2⟩)
  have hk : LiftsOn (Function.uncurry k) (U ×ˢ μ.set) :=
    hp.ite (hg.comp (.fst .id) (fun _ h => h.1.1)) (.const _)
  refine (integralZ_congr ?_).trans ((t.swap hk).symm.trans (t.congr ?_))
  · intro b hb
    by_cases h : b ∈ i '' U
    · obtain ⟨a, ha, rfl⟩ := h
      exact ((t.single ha (fun _ ha' n => ite_eq_right (n <| inj ha' ha ·))).trans
        ((ite_eq_left rfl).trans (agree a ha).symm)).symm
    · exact (not_ne_iff.mp (mt (cov _ hb) h)).trans
        (t.vanishes (fun a ha => ite_eq_right (fun e => h ⟨a, ha, e⟩))).symm
  · intro a ha
    exact (c.single (maps ha) (fun _ _ n => ite_eq_right n.symm)).trans (ite_eq_left rfl)

variable [GenericTheory]

theorem Counts.table (c : Counts μ) : Table μ.set (integralZ μ) where
  vanishes h := (integralZ_congr h).trans (integralZ_zero _)
  congr h := integralZ_congr h
  single := c.single
  swap h := integralZ_swap_finite h

theorem Table.snoc (t : Table U S) (c : Counts μ) :
    Table (U ×ˢ μ.set) (fun f => S (fun a => ∫ᶻ b, f (a,b) ∂μ)) where
  vanishes h := t.vanishes fun _ ha => c.table.vanishes (fun _ hb => h _ ⟨ha, hb⟩)
  congr h := t.congr fun _ ha => integralZ_congr (fun _ hb => h ⟨ha, hb⟩)
  single {f} := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩ h
    refine (t.single ha ?_).trans (c.single hb (fun _ hb' n =>
      h _ ⟨ha, hb'⟩ (n <| congrArg Prod.snd ·)))
    exact fun _ ha' n => c.table.vanishes fun _ hb' =>
      h _ ⟨ha', hb'⟩ (n <| congrArg Prod.fst ·)
  swap {D _ _ ν _ f} h := by
    refine (t.congr (fun a ha => integralZ_swap_finite ?_)).trans
      (t.swap (f := fun a d => ∫ᶻ b, f (a,b) d ∂μ) (LiftsOn.integralZ_finite ?_))
    · refine h.comp (f := fun p : B × D => ((a, p.1), p.2)) (by zread []) ?_
      exact fun _ hp => ⟨⟨ha, hp.1⟩, hp.2⟩
    · refine h.comp (f := fun p : (A × D) × B => ((p.1.1, p.2), p.1.2)) (by zread []) ?_
      exact fun _ hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩

end

section
variable [Zoom] {B C x q r : K}

theorem grid_counts [IntegrationTheory] (a b : K) : Counts (gridBoxZ a b) where
  diagonal := Patch.eq (.fst .id) (.snd .id)
    (fun _ h => (mem_gridBoxZ_set_k.mp h.1).1)
    (fun _ h => (mem_gridBoxZ_set_k.mp h.2).1)
  single := gridBoxZ_eq_single

/-! ## Digits

Everything is integer-valued. The most common range is zero-based,
as for a digit.
-/

structure Digit (B r : K) : Prop where
  base : IntK B
  int : IntK r
  nonneg : 0 ≤ r
  lt : r < B

namespace Digit

theorem pos (h : Digit B r) : 0 < B := h.nonneg.trans_lt h.lt

theorem succ (h : Digit B r) : r + 1 ≤ B := h.int.add_one_le h.base h.lt

theorem mem (h : Digit B r) : r ∈ (gridBoxZ 0 (B-1)).set :=
  mem_gridBoxZ_set_k.mpr ⟨h.int, h.nonneg, le_sub_iff_add_le.mpr h.succ⟩

theorem of_mem (hb : IntK B) (h : r ∈ (gridBoxZ 0 (B-1)).set) : Digit B r :=
  let ⟨i, p, l⟩ := mem_gridBoxZ_set_k.mp h
  ⟨hb, i, p, (lt_add_one _).trans_le (le_sub_iff_add_le.mp l)⟩

theorem mono (h : Digit B r) (hc : IntK C) (hle : B ≤ C) : Digit C r :=
  ⟨hc, h.int, h.nonneg, h.lt.trans_le hle⟩

theorem join (h : Digit C q) (k : Digit B r) : Digit (B*C) (B*q+r) where
  base := k.base.mul h.base
  int := (k.base.mul h.int).add k.int

  nonneg := add_nonneg (mul_nonneg k.pos.le h.nonneg) k.nonneg
  lt := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h.succ k.pos.le)
    rw [mul_add_one, add_lt_add_iff_left]
    exact k.lt

end Digit

@[expose] def quot (B x : K) : K := K.floor (x/B)

@[expose] def rem (B x : K) : K := x - B*quot B x

theorem quot_int (B x : K) : IntK (quot B x) := .floor _

theorem quot_lower (hp : 0 < B) (x : K) : quot B x * B ≤ x :=
  (le_div_iff₀ hp).mp (K.floor_le _)

theorem quot_upper (hp : 0 < B) (x : K) : x < (quot B x + 1)*B :=
  (div_lt_iff₀ hp).mp (K.lt_floor_add_one _)

theorem rem_digit (hb : IntK B) (hp : 0 < B) (hx : IntK x) : Digit B (rem B x) where
  base := hb
  int := hx.sub (hb.mul (quot_int ..))
  nonneg := sub_nonneg.mpr <| (mul_comm ..).trans_le (quot_lower hp x)
  lt := by
    rw [rem, sub_lt_iff_lt_add', mul_comm, ← add_one_mul]
    exact quot_upper hp x

theorem quot_digit (hc : IntK C) (hp : 0 < B) (hx : Digit (B*C) x) :
    Digit C (quot B x) where
  base := hc
  int := quot_int ..
  nonneg := IntK.zero.le_floor_iff.mpr (div_nonneg hx.nonneg hp.le)
  lt := lt_of_mul_lt_mul_right
    ((quot_lower hp x).trans_lt (hx.lt.trans_eq (mul_comm ..))) hp.le

theorem quot_rem (B x : K) : B*quot B x + rem B x = x :=
  add_sub_cancel ..

theorem quot_join (hq : IntK q) (h : Digit B r) : quot B (B*q+r) = q := by
  refine le_antisymm (not_lt.mp ?_) (hq.le_floor_iff.mpr ((le_div_iff₀ h.pos).mpr ?_))
  · intro hn
    have le := (mul_le_mul_of_nonneg_right (hq.add_one_le (quot_int ..) hn) h.pos.le).trans
      (quot_lower h.pos _)
    rw [add_one_mul, mul_comm q, add_le_add_iff_left] at le
    exact h.lt.not_ge le
  · exact (mul_comm ..).trans_le (le_add_of_nonneg_right h.nonneg)

theorem rem_join (hq : IntK q) (h : Digit B r) : rem B (B*q+r) = r := by
  rw [rem, quot_join hq h, add_sub_cancel_left]

theorem rem_add (hb : IntK B) (hp : 0 < B) (hx : IntK x) (hq : IntK q) :
    rem B (B*q + x) = rem B x := by
  convert rem_join (hq.add (quot_int B x)) (rem_digit hb hp hx) using 2
  rw [mul_add, add_assoc, quot_rem]

/-! ### Euclidean division lifts -/

open Ultra

theorem reads_quot {m n : Hy ℤ} (hp : 0 < B) (hb : Reads B (↑n)) (hx : Reads x (↑m)) :
    Reads (quot B x) (↑(m/n)) := by
  obtain ⟨j, hj⟩ := quot_int B x
  have h₁ : Reads (quot B x * B) (↑(j*n)) := by
    simp only [Int.cast_mul]; exact hj.mul hb
  have h₂ : Reads ((quot B x+1)*B) (↑((j+1)*n)) := by
    simp only [Int.cast_mul, Int.cast_add, Int.cast_one]
    exact (hj.add .one).mul hb
  have hz : Reads (0 : K) (↑(0 : ℤ)) := by simp only [Int.cast_zero]; exact .zero
  apply hj.congr
  filter_upwards [(h₁.le_int_iff hx).mp (quot_lower hp x),
    (hx.lt_int_iff h₂).mp (quot_upper hp x), (hz.lt_int_iff hb).mp hp] with i l u p
  exact congrArg _ <| le_antisymm ((Int.le_ediv_iff_mul_le p).mpr l)
    (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul p).mpr u))

theorem lifts_quot (hb : IntK B) (hp : 0 < B) : LiftsOn (quot B) {x | IntK x} :=
  let ⟨n, hn⟩ := hb
  ⟨fun x => (↑(round x / n)), fun _ hi _ hx => reads_quot hp hn (round_reads hi hx)⟩

theorem lifts_rem (hb : IntK B) (hp : 0 < B) : LiftsOn (rem B) {x | IntK x} :=
  .sub .id (.mul (.const _) (lifts_quot hb hp))

abbrev rangeZ (n : K) : MeasureZ K := gridBoxZ 0 (n-1)

theorem rem_ident (h : Digit B r) : rem B r = r := by
  simpa only [mul_zero, zero_add] using rem_join .zero h

/-! ### Sums over digits -/

variable [IntegrationTheory] [GenericTheory]

theorem digit_split (hb : IntK B) (hc : IntK C) (hp : 0 < B)
    {f : K → K} (hf : LiftsOn f (rangeZ (B*C)).set) :
    integralZ (rangeZ (B*C)) f = ∫ᶻ q, (∫ᶻ r, f (B*q+r) ∂rangeZ B) ∂rangeZ C := by
  let i (p : K × K) := B*p.1+p.2
  have maps : Set.MapsTo i ((rangeZ C).set ×ˢ (rangeZ B).set) (rangeZ (B*C)).set :=
    fun _ h => ((Digit.of_mem hc h.1).join (Digit.of_mem hb h.2)).mem
  have hi : LiftsOn i ((rangeZ C).set ×ˢ (rangeZ B).set) := by unfold i; zread []
  refine ((grid_counts ..).table.snoc (grid_counts ..)).pack (g := fun p => f (B*p.1+p.2))
    (grid_counts ..) i maps ?_ hi (hf.comp hi maps) (fun _ _ => rfl) ?_
  · refine Set.LeftInvOn.injOn (f₁' := fun x => (quot B x, rem B x)) ?_
    intro p h
    have hq := (Digit.of_mem hc h.1).int
    have hr := Digit.of_mem hb h.2
    exact Prod.ext (quot_join hq hr) (rem_join hq hr)
  · intro x hx _
    have h := Digit.of_mem (hb.mul hc) hx
    exact ⟨(_, _), ⟨(quot_digit hc hp h).mem, (rem_digit hb hp h.int).mem⟩, quot_rem ..⟩

theorem digit_slice {N l u : K} (hn : IntK N) (hl : IntK l) (hb : IntK B)
    (hp : 0 ≤ l) (hs : l+B = u) (hu : u ≤ N) {f g : K → K}
    (hg : LiftsOn g (rangeZ B).set)
    (eq : ∀ r ∈ (rangeZ B).set, l+r ∈ (rangeZ N).set → f (l+r) = g r) :
    (∫ᶻ x, (if l ≤ x ∧ x < u then f x else 0) ∂rangeZ N) = integralZ (rangeZ B) g := by
  subst u
  have maps : Set.MapsTo (fun r => l+r) (rangeZ B).set (rangeZ N).set := fun _ h =>
    let d := Digit.of_mem hb h
    Digit.mem ⟨hn, hl.add d.int, add_nonneg hp d.nonneg,
      ((add_lt_add_iff_left _).mpr d.lt).trans_le hu⟩
  refine (grid_counts ..).table.pack (grid_counts ..) _ maps (add_right_injective _).injOn
    (by zread []) hg ?_ ?_
  · intro r hr
    have d := Digit.of_mem hb hr
    rw [ite_eq_left ⟨le_add_of_nonneg_right d.nonneg, (add_lt_add_iff_left _).mpr d.lt⟩,
      eq r hr (maps hr)]
  · intro x hx h
    split at h
    · rename_i h'
      exact ⟨x-l, Digit.mem ⟨hb, (Digit.of_mem hn hx).int.sub hl,
        sub_nonneg.mpr h'.1, sub_lt_iff_lt_add'.mpr h'.2⟩, add_sub_cancel ..⟩
    · exact (h rfl).elim

end

variable [Request] [Design] [Block]

/-! ## Motif cells -/

section
variable [Loom] {i : Site} {r j : K}

theorem val_pick {x : K} (hi : IntK x) (hp : 0 ≤ x) (hu : x ≤ Loom.N) :
    (Site.pick x : K) = x :=
  congrArg Site.val (Site.pick_val ⟨x,hi,hp,hu⟩)

theorem site_pos (h : i ≠ 0) : 0 < (i : K) :=
  i.nonneg.lt_of_ne' (fun e => h (Site.ext e))

theorem site_digit (h : i ≠ 0) : Digit (2*half*Loom.R) (i-1) := by
  rw [half_mul]
  exact ⟨Loom.N_int, i.int.sub .one, sub_nonneg.mpr
    (zero_add (1:K) ▸ IntK.zero.add_one_le i.int (site_pos h)),
    ((sub_one_lt _).trans_le i.le_N)⟩

theorem local_eq (i : Site) : localCoord i = rem (2*half) (i-1) := by
  rw [localCoord, add_comm, ← sub_sub]
  rfl

theorem copy_mem (h : i ≠ 0) : copy i ∈ copyZ.set :=
  (quot_digit Loom.R_int intra_pos (site_digit h)).mem

theorem local_mem (h : i ≠ 0) : localCoord i ∈ intraZ.set := by
  rw [local_eq]
  exact (rem_digit intra_int intra_pos (site_digit h).int).mem

theorem cell_local (i : Site) : cell (copy i) (localCoord i) = i := by
  rw [cell, localCoord, add_sub_cancel, Site.pick_val]

theorem cell_digit (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    Digit Loom.N (2*half*r + j) :=
  half_mul ▸ (Digit.of_mem Loom.R_int hr).join (Digit.of_mem intra_int hj)

theorem cell_val (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    (cell r j : K) = 2*half*r + 1 + j := by
  rw [cell, add_right_comm]
  have h := cell_digit hr hj
  exact val_pick (h.int.add .one) (add_nonneg h.nonneg zero_le_one) h.succ

theorem cell_ne (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) : cell r j ≠ 0 := by
  apply ne_of_apply_ne Site.val
  rw [Site.coe_zero, cell_val hr hj, add_right_comm]
  exact (add_pos_of_nonneg_of_pos (cell_digit hr hj).nonneg zero_lt_one).ne'

theorem copy_cell (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) : copy (cell r j) = r := by
  rw [copy, cell_val hr hj, add_right_comm, add_sub_cancel_right]
  exact quot_join (mem_copyZ.mp hr).1 (Digit.of_mem intra_int hj)

theorem local_cell (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    localCoord (cell r j) = j := by
  rw [localCoord, copy_cell hr hj, cell_val hr hj, add_sub_cancel_left]

theorem lifts_copy : Lifts copy :=
  (lifts_quot intra_int intra_pos).comp (Site.lifts_val.sub (.const _)) (fun i _ => i.int.sub .one)

theorem lifts_cell : LiftsOn (fun p => cell p.1 p.2) (copyZ.set ×ˢ intraZ.set) := by
  have h : LiftsOn (fun p => 2*half*p.1+1+p.2) (copyZ.set ×ˢ intraZ.set) := by zread []
  have hc := h.congr (fun p hp => (cell_val hp.1 hp.2).symm)
  exact hc

variable [SiteTheory]

theorem site_counts : Counts siteZ where
  diagonal := by
    refine (Patch.eq (f := fun p : Site × Site => p.1) (g := fun p => p.2)
      (by zread [Site.lifts_val]) (by zread [Site.lifts_val])
      (fun _ _ => Site.int _) (fun _ _ => Site.int _)).congr ?_
    exact fun _ _ => Site.coe_injective.eq_iff
  single _ h := siteZ_single _ (fun _ => h _ (Set.mem_univ _))

theorem site_sum [GenericTheory] [IntegrationTheory] {f : Site → K} (hf : Lifts f) :
    integralZ siteZ f = f 0 + ∫ᶻ r, (∫ᶻ j, f (cell r j) ∂intraZ) ∂copyZ := by
  apply sub_eq_iff_eq_add'.mp
  rw [← siteZ_spike 0 (f 0), ← integralZ_sub]
  have a : Counts copyZ := grid_counts ..
  have b : Counts intraZ := grid_counts ..
  refine (a.table.snoc b).pack (g := fun p => f (cell p.1 p.2))
    site_counts _ (Set.mapsTo_univ ..) ?_ lifts_cell
    (hf.comp lifts_cell (Set.mapsTo_univ ..)) ?_ ?_
  · rintro ⟨r,j⟩ ⟨hr,hj⟩ ⟨s,k⟩ ⟨hs,hk⟩ (e : cell r j = cell s k)
    exact Prod.ext ((copy_cell hr hj).symm.trans (e.symm ▸ copy_cell hs hk))
      ((local_cell hr hj).symm.trans (e.symm ▸ local_cell hs hk))
  · intro p hp
    rw [ite_eq_right (cell_ne hp.1 hp.2), sub_zero]
  · intro i _ hn
    have h : i ≠ 0 := by rintro rfl; simp at hn
    exact ⟨(_, _), ⟨copy_mem h, local_mem h⟩, cell_local i⟩

end

/-! ## Reserved slots

Rank the slots and count their total volume within a motif. -/

section

@[expose] def channelNo (m k : K) : K := pitchCount*m+k

@[expose] def channelCount (e : ℝ) : K := pitchCount * (last e + 1)

@[expose] def slotNo (m k : K) (c : Room) : K := 4*channelNo m k + roomCode (some c)

@[expose] def slotCount : K := 4*channelCount a₁

variable {e : ℝ} {m k : K}

theorem channelCount_int (e : ℝ) : IntK (channelCount e) :=
  pitchCount_int.mul ((last_int _).add .one)

theorem channelCount_exact (he : 0 ≤ e) : ExactPrice (-256) (channelCount e) := by
  unfold channelCount
  zprice [last_add_one_exact he, pitchCount_exact]

theorem code_digit (c : Room) : Digit 4 (roomCode (some c)) := by
  refine ⟨intK_num _, roomCode_int _, ?_, ?_⟩ <;> cases c <;> norm_num [roomCode]

theorem pitch_digit (hk : k ∈ pitchZ.set) : Digit pitchCount k :=
  .of_mem pitchCount_int hk

theorem chan_digit (hm : m ∈ (chanZ e).set) : Digit (last e + 1) m :=
  let ⟨i, p, l⟩ := mem_chanZ.mp hm
  ⟨(last_int _).add .one, i, p, l.trans_lt (lt_add_one _)⟩

theorem channel_digit (hm : m ∈ (chanZ e).set) (hk : k ∈ pitchZ.set) :
    Digit (channelCount e) (channelNo m k) :=
  (chan_digit hm).join (pitch_digit hk)

theorem slot_digit (c : Room) (hm : m ∈ (chanZ a₁).set) (hk : k ∈ pitchZ.set) :
    Digit slotCount (slotNo m k c) :=
  (channel_digit hm hk).join (code_digit c)

variable [Loom] {u : K}

@[expose] def reserved : K := 10 * leg * slotCount

theorem reserved_exact : ExactPrice (-Jj + c 65 + c 62 - 256) reserved := by
  unfold reserved slotCount
  zprice [leg_exact, channelCount_exact (e := a₁) (by price [])]

theorem reserved_lt : reserved < half := by
  zprice +sign [half_exact, half_pos, reserved_exact]

theorem slot_coord (c : Room) (hm : m ∈ (chanZ a₁).set) (hk : k ∈ pitchZ.set)
    (hu : u ∈ runZ.set) : Digit reserved (slotLeft m k c + u) :=
  (slot_digit c hm hk).join (Digit.of_mem runLength_int hu)

theorem slot_intra (c : Room) (hm : m ∈ (chanZ a₁).set) (hk : k ∈ pitchZ.set)
    (hu : u ∈ runZ.set) : slotLeft m k c + u ∈ intraZ.set :=
  ((slot_coord c hm hk hu).mono intra_int
    (reserved_lt.le.trans (le_mul_of_one_le_left half_pos.le (by norm_num)))).mem

theorem slot_value (c : Room) {r : K} (hr : r ∈ copyZ.set) (hm : m ∈ (chanZ a₁).set)
    (hk : k ∈ pitchZ.set) (hu : u ∈ runZ.set) :
    (slotSite c r m k u : K) = 2*half*r + 1 + (slotLeft m k c + u) :=
  cell_val hr (slot_intra c hm hk hu)

theorem lifts_slot (c : Room) : LiftsOn (fun p => slotSite c p.1 p.2.1 p.2.2.1 p.2.2.2)
    (copyZ.set ×ˢ (chanZ a₁).set ×ˢ pitchZ.set ×ˢ runZ.set) := by
  unfold slotSite slotLeft
  zread [lifts_cell]
  exact fun _ h => ⟨h.1, slot_intra c h.2.1 h.2.2.1 h.2.2.2⟩

end

abbrev pitchGrid := gridBoxZ 0 (pitchCount - 1)
abbrev spinGrid := gridBoxZ 0 (turnPeriod - 1)

theorem pitchGrid_mul (f : K → K) :
    pitchCount * integralZ pitchZ f = integralZ pitchGrid f := by
  rw [pitchZ, integral_scaleZ_k, mul_inv_cancel_left₀ pitchCount_pos.ne']

theorem spinGrid_mul (f : K → K) :
    turnPeriod * integralZ spinZ f = integralZ spinGrid f := by
  rw [spinZ, integral_scaleZ_k, mul_inv_cancel_left₀ turnPeriod_pos.ne']

section
variable [Loom] [Script] [ScriptOK]
open Script

theorem slot_sum [IntegrationTheory] [GenericTheory] {e : ℝ} (c : Room) {r : K}
    {f : Site → K} (he : e ≤ a₁) (hr : r ∈ copyZ.set)
    (hf : LiftsOn (fun j => f (cell r j)) intraZ.set)
    (supp : ∀ j ∈ intraZ.set, ¬ Selected e c (cell r j) → f (cell r j) = 0) :
    (∫ᶻ j, f (cell r j) ∂intraZ) =
      pitchCount * ∫ᶻ m, (∫ᶻ k, (∫ᶻ u, f (slotSite c r m k u) ∂runZ) ∂pitchZ) ∂chanZ e := by
  have a : Counts (chanZ e) := grid_counts ..
  have b : Counts pitchGrid := grid_counts ..
  have d : Counts runZ := grid_counts ..
  have dest : Counts intraZ := grid_counts ..
  let i (p : (K × K) × K) := slotLeft p.1.1 p.1.2 c + p.2
  let U := ((chanZ e).set ×ˢ pitchGrid.set) ×ˢ runZ.set
  have maps : Set.MapsTo i U intraZ.set :=
    fun _ h => slot_intra c (chanZ_mono he h.1.1) h.1.2 h.2
  have hi : LiftsOn i U := by unfold i slotLeft; zread []
  rw [← integralZ_const_mul]
  simp only [pitchGrid_mul]
  refine ((a.table.snoc b).snoc d).pack (g := fun p => f (slotSite c r p.1.1 p.1.2 p.2))
    dest i maps ?_ hi (hf.comp hi maps) (fun _ _ => rfl) ?_
  · let inv j :=
      let s := cell r j
      ((chan s, node s), run s)
    have hl : Set.LeftInvOn inv i U := by
      rintro ⟨⟨m,k⟩,u⟩ h
      obtain ⟨hu,-,-,-,-,hm,hk,-⟩ :=
        ScriptOK.slot c _ _ _ _ hr (chanZ_mono he h.1.1) h.1.2 h.2
      exact Prod.ext (Prod.ext hm hk) hu
    exact hl.injOn
  · intro j hj hn
    have hs : Selected e c (cell r j) := not_not.mp (mt (supp j hj) hn)
    obtain ⟨-, -, -, -, h⟩ := ScriptOK.of_room _ c hs.1
    rw [copy_cell hr hj] at h
    refine ⟨((_,_),_), ⟨⟨hs.channel, hs.node_mem⟩, hs.run_mem⟩, ?_⟩
    refine (local_cell hr
      (slot_intra c (chanZ_mono he hs.channel) hs.node_mem hs.run_mem)).symm.trans ?_
    exact (congrArg localCoord h).trans (local_cell hr hj)

end

/-! ## Spin

The azimuth index sends any period to a permutation. -/

section
variable {a x : K}

theorem spin_digit (ha : a ∈ spinZ.set) : Digit turnPeriod a :=
  .of_mem turnPeriod_int ha

theorem rem_mem (h : IntK x) : rem turnPeriod x ∈ spinZ.set :=
  (rem_digit turnPeriod_int turnPeriod_pos h).mem

theorem az_rem (x : K) : azIndex x = rem turnPeriod (turnSeed * x) :=
  congrArg _ (mul_comm ..)

theorem az_mem (h : IntK x) : azIndex x ∈ spinZ.set :=
  az_rem x ▸ rem_mem (turnSeed_int.mul h)

theorem lifts_az : LiftsOn azIndex {n | IntK n} :=
  ((lifts_rem turnPeriod_int turnPeriod_pos).comp (.mul (.const turnSeed) .id)
    (fun _ h => turnSeed_int.mul h)).congr (fun _ _ => (az_rem _).symm)

theorem spin_add (a b : K) : spin (a+b) = spin a + spin b := by
  rw [spin, mul_add, add_div]
  rfl

theorem spin_rem (x : K) :
    ∃ z, IntK z ∧ spin (rem turnPeriod x) = spin x + 2*K.pi*z := by
  refine ⟨_, (quot_int turnPeriod x).neg, ?_⟩
  rw [spin, rem, mul_sub, sub_div, mul_left_comm _ turnPeriod,
    mul_div_cancel_left₀ _ turnPeriod_pos.ne', mul_neg]
  exact sub_eq_add_neg ..

theorem spin_az (x : K) :
    ∃ z, IntK z ∧ spin (azIndex x) = turnStep*x + 2*K.pi*z := by
  rw [az_rem, turnStep, div_mul_eq_mul_div, mul_assoc]
  exact spin_rem _

variable [IntegrationTheory] [GenericTheory]

private theorem permute {s t d u : K}
    (hs : IntK s) (ht : IntK t) (hd : IntK d) (hu : IntK u)
    (eq : s*t = 1 + turnPeriod*u)
    {f : K → K} (hf : LiftsOn f spinZ.set) :
    (∫ᶻ a, f (rem turnPeriod (s*(d+a))) ∂spinGrid) = integralZ spinGrid f := by
  let i a := rem turnPeriod (s*(d+a))
  let j a := rem turnPeriod (t*a-d)
  have imap : Set.MapsTo i spinZ.set spinZ.set :=
    fun _ h => rem_mem (hs.mul (hd.add (spin_digit h).int))
  have jmap : Set.MapsTo j spinZ.set spinZ.set :=
    fun _ h => rem_mem ((ht.mul (spin_digit h).int).sub hd)
  have hi : LiftsOn i spinZ.set :=
    (lifts_rem turnPeriod_int turnPeriod_pos).comp (.mul (.const _) (.add (.const _) .id))
      (fun _ h => hs.mul (hd.add (spin_digit h).int))
  have left : Set.LeftInvOn j i spinZ.set := by
    intro a h
    have ha := (spin_digit h).int
    let q := quot turnPeriod (s*(d+a))
    have aux : t*i a-d = turnPeriod*(u*(d+a)-t*q) + a := by
      rw [show i a = s*(d+a)-turnPeriod*q by rfl, mul_sub, ← mul_assoc, mul_comm t s, eq]
      ring
    rw [show j (i a) = rem turnPeriod (t*i a-d) by rfl, aux,
      rem_add turnPeriod_int turnPeriod_pos ha ((hu.mul (hd.add ha)).sub (ht.mul (quot_int ..))),
      rem_ident (spin_digit h)]
  have right : Set.LeftInvOn i j spinZ.set := by
    intro a h
    have ha := (spin_digit h).int
    let q := quot turnPeriod (t*a-d)
    have aux : s*(d+j a) = turnPeriod*(u*a-s*q) + a := by
      rw [show j a = t*a-d-turnPeriod*q by rfl, ← add_sub_assoc, add_sub_cancel, mul_sub,
        ← mul_assoc, eq]
      ring
    rw [show i (j a) = rem turnPeriod (s*(d+j a)) by rfl, aux,
      rem_add turnPeriod_int turnPeriod_pos ha ((hu.mul ha).sub (hs.mul (quot_int ..))),
      rem_ident (spin_digit h)]
  have c : Counts spinGrid := grid_counts ..
  exact (c.table.pack c i imap left.injOn hi (hf.comp hi imap)
    (fun _ _ => rfl) (fun _ h _ => ⟨_, jmap h, right h⟩)).symm

theorem spin_shift (hx : IntK x) {f : K → K} (hf : LiftsOn f spinZ.set) :
    (∫ᶻ a, f (rem turnPeriod (x+a)) ∂spinZ) = integralZ spinZ f := by
  apply mul_left_cancel₀ turnPeriod_pos.ne'
  rw [spinGrid_mul, spinGrid_mul]
  simpa only [one_mul] using permute .one .one hx .zero (by simp) hf

theorem spin_period (hx : IntK x) {f : K → K} (hf : LiftsOn f spinZ.set) :
    (∫ᶻ a, f (azIndex (x+a)) ∂spinGrid) = turnPeriod * integralZ spinZ f := by
  rw [spinGrid_mul]
  simp only [az_rem]
  exact permute turnSeed_int (.neg (intK_num 4)) hx (.neg .one) (by unfold turnPeriod; ring) hf

omit [IntegrationTheory] [GenericTheory] in
theorem lifts_period (hx : IntK x) {f : K → K} (hf : LiftsOn f spinZ.set) (n : K) :
    LiftsOn (fun a => f (azIndex (x+a))) (rangeZ n).set :=
  (hf.comp lifts_az (fun _ h => az_mem h)).comp (.add (.const _) .id)
    (fun _ h => hx.add (mem_gridBoxZ_set_k.mp h).1)

theorem spin_periods (hx : IntK x) {n : K} (hn : IntK n) (hp : 0 ≤ n)
    {f : K → K} (hf : LiftsOn f spinZ.set) :
    (∫ᶻ a, f (azIndex (x+a)) ∂rangeZ (turnPeriod*n)) =
      (turnPeriod*n) * integralZ spinZ f := by
  rw [digit_split turnPeriod_int hn turnPeriod_pos (lifts_period hx hf _)]
  calc
    _ = ∫ᶻ _ : K, turnPeriod * integralZ spinZ f ∂rangeZ n := by
      refine integralZ_congr fun q h => ?_
      simp only [← add_assoc]
      exact spin_period (hx.add (turnPeriod_int.mul (mem_gridBoxZ_set_k.mp h).1)) hf
    _ = _ := by
      rw [integralZ_const, grid_mass_zero hn hp, smul_eq_mul, ← mul_assoc, mul_comm n]

variable [Loom]

theorem spin_sum (c : Room) {r m k a b : K} {f : K → K}
    (hr : r ∈ copyZ.set) (hm : m ∈ (chanZ a₁).set) (hk : k ∈ pitchZ.set)
    (ha : IntK a) (hb : IntK b) (ha' : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ 10)
    (hf : LiftsOn f spinZ.set) :
    (∫ᶻ u, (if a*leg ≤ u ∧ u < b*leg then f (azIndex (slotSite c r m k u)) else 0) ∂runZ) =
      ((b-a)*leg) * integralZ spinZ f := by
  obtain ⟨t, ht, hleg⟩ : ∃ t, IntK t ∧ leg = turnPeriod*t := ⟨_, .floor _, rfl⟩
  let n := (b-a)*t
  have hn : IntK n := (hb.sub ha).mul ht
  have len : (b-a)*leg = turnPeriod*n := by rw [hleg, mul_left_comm]
  have endpt : a*leg + turnPeriod*n = b*leg := by rw [← len, ← add_mul, add_sub_cancel]
  have hp : 0 ≤ n :=
    nonneg_of_mul_nonneg_right (len ▸ mul_nonneg (sub_nonneg.mpr hab) leg_pos.le) turnPeriod_pos
  have hx := (slotSite c r m k 0).int.add (ha.mul leg_int)
  rw [len, ← spin_periods hx hn hp hf]
  refine digit_slice runLength_int (ha.mul leg_int) (turnPeriod_int.mul hn)
    (mul_nonneg ha' leg_pos.le) endpt (mul_le_mul_of_nonneg_right hb' leg_pos.le)
    (lifts_period hx hf _) ?_
  intro v _ h
  rw [slot_value c hr hm hk h, slot_value c hr hm hk zero_runZ, add_zero]
  simp only [add_assoc]

end

/-! ## Donor patch -/

section
open scoped ZoomCalc.KGrow

private abbrev first := K.floor (0.61*pitchCount)
private abbrev top := K.floor (0.63*pitchCount)

private theorem donor_iff (k : K) : donor k = true ↔ first ≤ k ∧ k ≤ top :=
  decide_eq_true_iff

theorem donor_patch : Patch pitchZ.set (fun k => donor k = true) :=
  let h : ∀ k ∈ pitchZ.set, IntK k := fun _ hk => (pitch_digit hk).int
  ((Patch.const_le first .id h).and (Patch.le_const .id h top)).congr
    (fun _ _ => (donor_iff _).symm)

private theorem first_nonneg : 0 ≤ first :=
  IntK.zero.le_floor_iff.mpr (mul_nonneg (by norm_num) pitchCount_pos.le)

private theorem top_lt : top < pitchCount :=
  (K.floor_le _).trans_lt (mul_lt_of_lt_one_left pitchCount_pos (by norm_num))

private theorem first_bound : 0.60*pitchCount ≤ first := by
  unfold first
  have hp : 1000 < pitchCount := by zprice +sign [pitchCount_exact, pitchCount_pos]
  kgrow [hp]

theorem donor_node {k : K} (hk : k ∈ pitchZ.set) (h : donor k = true) :
    vert k = 1 ∧ pitch k ∈ Set.Icc 0.59 0.65 := by
  have hp := pitchCount_pos
  obtain ⟨h₁,h₂⟩ := (donor_iff _).mp h
  have hl := (le_div_iff₀ hp).mpr (first_bound.trans h₁)
  have hu := (div_le_iff₀ hp).mpr (h₂.trans (K.floor_le _))
  have close : |pitch k - k/pitchCount| < 0.01 := by zprice +sign [pitch_close hk]
  refine ⟨ite_eq_right ?_, ?_, ?_⟩
  · kgrow [hp, first_bound.trans h₁]
  · kgrow [hl, close]
  · kgrow [hu, close]

theorem donor_mass [IntegrationTheory] [GenericTheory] :
    (0.01 : K) ≤ ∫ᶻ k, (if donor k then 1 else 0) ∂pitchZ := by
  have d : pitchCount*0.01 ≤ top+1-first := by
    unfold first top
    kgrow [pitchCount_pos]
  have hle : first ≤ top+1 :=
    sub_nonneg.mp ((mul_nonneg pitchCount_pos.le (by norm_num)).trans d)
  refine (mul_le_mul_iff_right₀ pitchCount_pos).mp (d.trans_eq ?_)
  rw [pitchGrid_mul, ← grid_mass (.floor _) (.floor _) hle]
  have c : Counts pitchGrid := grid_counts ..
  symm
  refine (grid_counts first top).table.pack c id ?_ Function.injective_id.injOn
    .id (.const 1) ?_ ?_
  · intro k hk
    obtain ⟨i, h₁,h₂⟩ := mem_gridBoxZ_set_k.mp hk
    exact Digit.mem ⟨pitchCount_int, i, first_nonneg.trans h₁, h₂.trans_lt top_lt⟩
  · exact fun _ hk => ite_eq_left ((donor_iff _).mpr (mem_gridBoxZ_set_k.mp hk).2)
  · intro k hk hn
    refine ⟨_, mem_gridBoxZ_set_k.mpr ⟨(pitch_digit hk).int, (donor_iff _).mp ?_⟩, rfl⟩
    exact not_not.mp (fun e => hn (ite_eq_right e))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Arithmetic
