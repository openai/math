module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMADyeing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldLaws

/-!
# Cutting away the majority

The combat is designed to be cut. Drop fields at majority indices;
against their complements they pair with an equation or, in the
single-leg complement case at stationary frequency, a slot density.
For that last case, use that we made the dropped field *quiet* in
that slot.

Here we implement this trick with a test field in place, assuming
marked fields prepared on the minority side (`BridgeStock.treaty`).
We also give rules for the simple scaling of series by weights on
their letters (`Dial`).

Then we construct both baseline fields and prepared fields by
recursion, using the hard solvers with local band rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc
variable [Zoom] {σ : Type} [Finite σ]

/-! ## A general criterion for erasing terms of an action -/

structure Stock (G : Rest) (l : σ → Label) (b : σ) (g : Series σ MF) : Prop where
  head : g 0 = G.gc
  wear (m) : m ≠ 0 → g m ≠ 0 → Wear (MI.weight l m) (g m)
  short (m) : 0 < m b → g m ≠ 0 → Short (g m)

namespace Stock

variable {G : Rest} {l : σ → Label} {b : σ} {g h : Series σ MF}

theorem mix (hg : Stock G l b g) (hh : Stock G l b h)
    {v : Series σ MF} (hv : ∀ n, v n = g n ∨ v n = h n) :
    Stock G l b v where
  head := (hv 0).elim (·.trans hg.head) (·.trans hh.head)
  wear n := (hv n).elim (fun e => e.symm ▸ hg.wear n) (fun e => e.symm ▸ hh.wear n)
  short n := (hv n).elim (fun e => e.symm ▸ hg.short n) (fun e => e.symm ▸ hh.short n)

variable [CombatTheory] (hG : G.Valid)
    {m : MI σ} (hb : 0 < m b) (hn : Neutral (MI.weight l m))
include hG hb hn

theorem read (hg : Stock G l b g) {i} (hi : m i = 1) :
    pave (G.bill g m) =
      ∑ n ∈ m.box, n i • couple (g n) (G.hit g (m-n)) := by
  have e := (CombatTheory.action hG).euler l g m b i hg.head hg.wear hg.short hn hb
  rwa [hi, one_smul] at e

/-- For a square-free coefficient of the action, delete some
terms of the metric. If at each deletion the complementary box
is unchanged and pairing there gives zero, the readout stays
unchanged. -/
theorem erase
    (hg : Stock G l b g) (hh : Stock G l b h) (sq : ∀ i, m i ≤ 1)
    (ok : ∀ k ≤ m, g k ≠ h k →
      h k = 0 ∧ (∀ n ≤ m-k, g n = h n) ∧ couple (g k) (G.hit h (m-k)) = 0) :
    pave (G.bill g m) = pave (G.bill h m) := by
  classical
  let u (s : Finset (MI σ)) : Series σ MF := ⟨fun n => if n ∈ s then g n else h n⟩
  have stock s : Stock G l b (u s) :=
    hg.mix hh (fun n => by by_cases e : n ∈ s <;> simp [u, e])
  let t := {k ∈ m.box | g k ≠ h k}

  suffices ∀ s ⊆ t, pave (G.bill (u s) m) = pave (G.bill h m) by
    refine Eq.trans (congrArg pave ?_) (this t (by rfl))
    exact G.bill_congr fun n le => by by_cases e : g n = h n <;> simp [u, t, le, e]
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    have : u ∅ = h := Series.ext fun n => by simp [u]
    rw [this]
  | @insert k s hks ih =>
    obtain ⟨lebox,diff⟩ := Finset.mem_filter.mp (hs (Finset.mem_insert_self k s))
    have le := MI.mem_box.mp lebox
    obtain ⟨zero, co, null⟩ := ok k le diff
    have hk : k ≠ 0 := by rintro rfl; exact diff (hg.head.trans hh.head.symm)
    obtain ⟨i, hi⟩ := MI.exists_basis_le hk
    have pos := MI.basis_le_iff.mp hi
    have one : m i = 1 := le_antisymm (sq i) (Nat.le_trans pos (le i))
    have same (n) (ne : n ≠ k) : u (insert k s) n = u s n := by simp [u, ne]
    refine Eq.trans (read hG hb hn (stock _) one) (Eq.trans ?_
      ((read hG hb hn (stock _) one).symm.trans (ih ((Finset.subset_insert ..).trans hs))))
    apply Finset.sum_congr rfl
    intro n _
    by_cases ne : n = k
    · subst n
      have ha : u (insert k s) k = g k := ite_eq_left (Finset.mem_insert_self k s)
      have hb : u s k = 0 := (ite_eq_right hks).trans zero
      rw [hb, couple_zero_left, ha,
        G.hit_congr (v := h) (fun n hn => by simp [u, co n hn]), null]

    · by_cases hz : n i = 0
      · rw [hz, zero_smul, zero_smul]
      rw [same n ne, G.hit_congr]
      intro j hj
      apply same
      rintro rfl
      have : j i ≤ m i - n i := hj i
      omega

end Stock

/-! ## Scaling individual letters -/

namespace Dial

def gain (z : σ → KC) (m : MI σ) : KC :=
  ∏ i ∈ MI.letters σ, z i ^ (m i)

def turn (z : σ → KC) (g : Series σ MF) : Series σ MF :=
  ⟨fun m => gain z m • g m⟩

variable (z : σ → KC)

theorem turn_apply (g : Series σ MF) (m) :
    turn z g m = gain z m • g m := rfl

@[simp] theorem gain_zero : gain z 0 = 1 := by simp [gain]

@[simp] theorem gain_add (m n) : gain z (m+n) = gain z m * gain z n := by
  simp [gain, pow_add, Finset.prod_mul_distrib]

@[simp] theorem gain_basis (i) : gain z (MI.basis i) = z i := by
  classical
  unfold gain
  rw [Finset.prod_eq_single_of_mem i (MI.mem_letters _) (by
    intro j _ h
    simp [MI.basis_apply, h])]
  simp

theorem recipe {f g : Invoice.File σ KC}
    (h : ∀ a m, f a m = gain z m * g a m)
    {m d c x} (r : Invoice.Recipe m d c x) :
    x f = gain z m * x g := by
  induction r with
  | atom => exact h _ _
  | zero | one | half => simp
  | mono _ _ ih => exact ih
  | neg _ ih => simp only [ih, mul_neg]
  | add _ _ ih jh => simp only [ih, jh, mul_add]
  | mul _ _ ih jh =>
      simp only [ih, jh, gain_add]
      exact mul_mul_mul_comm ..

variable [Cal.ZoomTheory]

theorem jet4_smul (c : KC) {u : MF} (hu : Reg u) (X) :
    jet4 (c • u) X = c • jet4 u X := by
  have h := Cal.niceM_zoom.mpr (hu.holAt X)
  funext a
  cases a with
  | v => rfl
  | d k i j => exact congrArg (fun a => a k i j) (EE.Spot.dm_const_smul c h)
  | dd k l i j => exact congrArg (fun a => a k l i j) (EE.Spot.ddm_const_smul c h)

variable (G : Rest) {p q : Series σ KC} (h : ∀ m, p m = gain z m * q m)
    {g : Series σ MF} (hg : ∀ m, Reg (g m))
include h hg

theorem post (X a m) :
    G.post p (turn z g) X a m = gain z m * G.post q g X a m := by
  classical
  cases a with
  | lam => exact h m
  | metric a =>
    change jet4 (gain z m • g m) X a = _
    rw [jet4_smul _ (hg m)]
    rfl
  | _ => by_cases hm : m = 0 <;> simp [Rest.post, Series.C_apply, hm]

theorem scrap (m) :
    G.scrap p (turn z g) m = gain z m • G.scrap q g m := by
  ext X i j : 2
  exact recipe z (post z G h hg X) (Invoice.density m i j)

theorem paper (m) :
    G.paper p (turn z g) m = gain z m • G.paper q g m := by
  funext X
  exact recipe z (post z G h hg X) (Invoice.lagr m)

omit h

omit hg [Cal.ZoomTheory] in
theorem rate (m) : G.rate m = gain z m * G.rate m := by
  classical
  by_cases hm : m = 0 <;> simp [Rest.rate, Series.C_apply, hm]

theorem hit (m) : G.hit (turn z g) m = gain z m • G.hit g m :=
  scrap z G (rate z G) hg m

theorem bill (m) : pave (G.bill (turn z g) m) = gain z m * pave (G.bill g m) := by
  rw [Rest.bill, paper z G (rate z G) hg]
  exact pave_smul _ (gain z m)

end Dial

open Code

variable {ι : Type} [Finite ι]

namespace Dial

variable (z : Option ι → KC)

theorem gain_war : gain z war = ∏ i ∈ MI.letters ι, z (some i) := by
  have aux (s) : gain z (code s) = ∏ i ∈ s, z (some i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ hi ih => rw [code_insert hi, gain_add, ih, leg, gain_basis, Finset.prod_insert hi]
  rw [← code_letters, aux]

theorem rates (G : Rest) (δ : KC) (m) :
    rates G (z none * δ) m = gain z m * rates G δ m := by
  classical
  by_cases hm : m = mark
  · rw [hm, rates_mark, rates_mark, mark, gain_basis]
  · simp only [Det.rates, Series.add_apply, ite_eq_right hm, add_zero]
    exact rate z G m

end Dial

section
variable [Request] [Design] [Forecast] {s : Stage} {B : Battle ι}
    {lo : Code ι → Prop} {g h : Duel ι}

theorem hard_smul {l} {u : MF} (hu : s.hard l u) (z : KC) : s.hard l (z • u) where
  toProfile := hu.toProfile.const_smul z
  within X hx := hu.within X (by
    intro e
    apply hx
    change z • s.centered l.pitch u X = 0
    rw [e, smul_zero])
  hol x t := (hu.hol x t).linear ((LinearMap.lsmul KC KM z).restrictScalars K)

open Dial
variable [Cal.ZoomTheory]

theorem Armistice.turn (a : Armistice s B lo h) (reg : ∀ m, Reg (h m))
    (z : Option ι → KC) :
    Armistice s B lo (Dial.turn z h) where
  head := by simpa [turn_apply] using a.head
  hard m hm e := hard_smul (a.hard m hm e) _
  light m hm e := (a.light m hm e).const_smul (gain z m)
  keeps m hm e hn := a.keeps m hm e (by
    intro hz; apply hn; rw [turn_apply, hz, smul_zero])
  solves m hm hs := by
    rw [hit _ _ reg, keepOff_smul, a.solves _ hm hs, smul_zero]
  solves_mark m hm hs := by
    rw [hit _ _ reg, keepOff_smul, a.solves_mark _ hm hs, smul_zero]

theorem Treaty.turn {H : MF} {δ}
    (a : Treaty s B lo g H 1 δ h) (reg : ∀ m, Reg (h m))
    (r : ι → KC) :
    Treaty s B lo g H r δ (Dial.turn (Option.elim' 1 r) h) where
  toArmistice := a.toArmistice.turn reg _
  test := by rw [turn_apply, a.test, mark, gain_basis]; exact one_smul KC _
  leaf i := by rw [turn_apply, a.leaf, leg, gain_basis, Pi.one_apply, one_smul]; rfl
  leaf_mark i := by
    rw [turn_apply, a.leaf_mark, gain_add, leg, mark, gain_basis, gain_basis,
      Pi.one_apply, one_smul]
    change (r i * 1) • _ = _
    rw [mul_one]
  value hs := by
    rw [bill _ _ reg, a.value hs, gain_war]
    simp
  value_mark := by
    rw [bill _ _ reg, a.value_mark, bout, gain_add, gain_war, mark, gain_basis]
    simp

end

/-! ## Combat with low marks -/

namespace BridgeStock

def mix (g h : Duel ι) : Duel ι :=
  ⟨fun n => if n none = 0 then g n else h n⟩

variable [Request] [Design] [Forecast]

/-- Data to construct on the minority side. -/
structure Thin (s : Stage) (B : Battle ι) (lo : Code ι → Prop)
    (g h : Duel ι) (H : MF) (δ : ι → KC) : Prop extends Armistice s B lo h where
  low (n) : n ≤ war → lo n → g n = h n
  test : h mark = H
  leaf (i) : h (leg i + mark) = B.response H i + δ i • B.X i
  echo (i) : B.Still → listen (B.pin i) (h (leg i + mark)) = B.a H i + δ i
  flag (i) : ∃ z : KC, (¬ B.Still → z = 0) ∧
    keepOff 1 (B.t.G.hit h (leg i + mark)) = z • B.pin i

omit [Finite ι] [Request] [Design] [Forecast] in
theorem mix_mark (g h : Duel ι) (n) :
    mix g h (n+mark) = h (n+mark) := by simp [mix, mark]

omit [Finite ι] [Request] [Design] [Forecast] in
theorem mix_low (g h : Duel ι) {n} (le : n ≤ war) :
    mix g h n = g n := ite_eq_left (none_eq_zero le)

variable {s : Stage} {B : Battle ι} {lo : Code ι → Prop} {g h : Duel ι} {H : MF} {δ : ι → KC}
    (a : Thin s B lo g h H δ) (c : Combat B g) (hw : Wear (-B.topLabel) H)
    (minor : Minority lo) (legal : B.Legal)

omit [Request] [Design] [Forecast] in
include c in
theorem stock_g (i) : Stock B.t.G B.freq (some i) g where
  head := c.head
  wear := c.wear
  short m hm hn := (c.profile m (c.active (by rintro rfl; exact lt_irrefl _ hm) hn).1).short

include a

include hw in
theorem stock_h (i) : Stock B.t.G B.freq (some i) h where
  head := a.head
  wear _ hm _ := a.wears (by rwa [a.test]) hm
  short m hm _ := by
    classical
    exact (a.hard m (by rintro rfl; exact lt_irrefl _ hm)
      (by rintro rfl; simp [mark, MI.basis_apply] at hm)).short

include c

include hw in
theorem stock_mix (i) : Stock B.t.G B.freq (some i) (mix g h) :=
  (stock_g c i).mix (stock_h a hw i) (by intro m; unfold mix; by_cases e : m none = 0 <;> simp [e])

include minor legal

theorem co {n} (le : n ≤ war) (ne : g n ≠ h n) :
    Active n ∧ h n = 0 ∧ ¬ lo n ∧ B.kept lo (war - n) := by
  have high : ¬ lo n := fun l => ne (a.low n le l)
  have nz : n ≠ 0 := by rintro rfl; exact ne (c.head.trans a.head.symm)
  have zero := a.zero le nz (fun hh => high hh.2.2)
  rw [zero] at ne

  obtain ⟨act, live⟩ := c.active nz ne
  exact ⟨act, zero, high, act.co, (legal.co act).mp live,
    not_not.mp (mt (minor.split act).mpr high)⟩

variable [CombatTheory]

include hw in
theorem value (i : ι) (hs : B.Still) :
    pave (B.t.G.bill h war) = B.signal g := by
  rw [Battle.signal, ite_eq_left hs]
  symm
  apply Stock.erase legal.valid (by exact Nat.one_pos)
    (by change Neutral (B.label war); rwa [B.label_war]) (stock_g c i) (stock_h a hw i)
  · rintro (_|_) <;> simp [war]
  intro k le ne
  obtain ⟨act, zero, high, kept⟩ := co a c minor legal le ne
  have same n (hn : n ≤ war-k) : g n = h n :=
    a.low n (hn.trans act.co.le) (minor.down hn kept.2.2)
  refine ⟨zero, same, ?_⟩
  rw [← B.t.G.hit_congr same]
  exact c.null_pair legal hs le act.1 (by rintro j rfl; exact high (minor.leaf j))

include hw in
theorem erase_high (i : ι) :
    pave (B.t.G.bill (mix g h) bout) = pave (B.t.G.bill h bout) := by
  have hn : Neutral (B.label bout) := by
    rw [B.label_bout, neutral_iff]; exact .refl _
  apply Stock.erase legal.valid (by simp [bout_apply]) hn
    (stock_mix a c hw i) (stock_h a hw i) (by simp [bout_apply])
  intro k lk ne
  have le : k ≤ war := (cases_bout lk).resolve_right (by rintro ⟨n,_,rfl⟩; exact ne (mix_mark ..))
  rw [mix_low _ _ le] at ne ⊢
  obtain ⟨act, zero, high, kept⟩ := co a c minor legal le ne
  have oe : bout-k = (war-k)+mark :=
    tsub_eq_of_eq_add ((add_right_comm ..).trans (by rw [tsub_add_cancel_of_le le]; rfl)).symm
  rw [oe]
  refine ⟨zero, ?_, ?_⟩
  · intro n hle
    rw [← oe] at hle
    rcases cases_bout (hle.trans tsub_le_self) with nw | ⟨j,_,rfl⟩
    · rw [mix_low _ _ nw]
      apply a.low n nw
      apply minor.down _ kept.2.2
      classical
      rintro (_|j)
      · rw [none_eq_zero nw]; exact zero_le
      · rw [oe] at hle
        simpa [mark, MI.basis_apply] using hle (some j)
    · exact mix_mark ..

  · rw [pairRules.off (c.light _ act)]
    by_cases many : 2 ≤ (war-k).size
    · rw [a.solves_mark _ kept many, couple_zero_right]
    have hp := MI.size_pos.mpr act.co.1
    obtain ⟨j, e⟩ := eq_leg act.co.le (by omega)
    obtain ⟨z,hz,eq⟩ := a.flag j
    rw [e, eq, couple_smul_right, couple_comm]
    by_cases hs : B.Still
    · have hv := c.quiet j hs
      rw [← e, tsub_tsub_cancel_of_le le] at hv
      rw [hv, mul_zero]
    · rw [hz hs, zero_mul]

omit a c minor legal [CombatTheory] [Request] [Design] [Forecast] in
theorem mark_sum (f : Code ι → KC)
    (van : ∀ n ≤ war, n ≠ 0 → (∀ i, n ≠ leg i) → f (n+mark) = 0) :
    ∑ n ∈ bout.box, n none • f n =
      f mark + ∑ i ∈ MI.letters ι, f (leg i + mark) := by
  classical
  rw [← Finset.add_sum_erase _ _ (MI.mem_box.mpr mark_le_bout),
    show (mark : Code ι) none = 1 from MI.basis_self none, one_smul]
  let e (i : ι) := leg i + mark
  have sub : (MI.letters ι).image e ⊆ bout.box.erase mark := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_erase.mpr ⟨by simp [e,leg], MI.mem_box.mpr
      (add_le_add_left (leg_le_war i) _)⟩
  rw [← Finset.sum_subset sub, Finset.sum_image]
  · simp [e, leg, mark, MI.basis_apply]
  · intro i _ j _ h
    simpa [e, leg] using h
  · intro n hn out
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hn
    rcases cases_bout (MI.mem_box.mp mem) with low | ⟨k,le,rfl⟩
    · rw [none_eq_zero low, zero_smul]
    · rw [van k le (by simpa using ne) (by
        rintro i rfl
        exact out (Finset.mem_image.mpr ⟨i, MI.mem_letters i, rfl⟩)), smul_zero]

include hw in
theorem value_mark (i : ι) :
    pave (B.t.G.bill h bout) =
      B.test g H + (∑ j ∈ MI.letters ι, δ j) * B.signal g := by
  let f (n) := couple (mix g h n) (B.t.G.hit (mix g h) (bout-n))
  have eq (n) :
      f (n+mark) = couple (h (n+mark)) (B.t.G.hit g (war-n)) := by
    have : B.t.G.hit (mix g h) (war-n) = B.t.G.hit g (war-n) :=
      B.t.G.hit_congr (fun _ lk => mix_low g h (lk.trans tsub_le_self))
    unfold f
    rw [mix_mark, bout, add_tsub_add_eq_tsub_right, this]
  have val (j) : f (leg j + mark) = (B.a H j + δ j) * B.signal g := by
    rw [eq,
        pairRules.off (a.light (leg j + mark) (by simp [leg]) (by simp [leg])),
        c.identifies legal j, couple_smul_right, couple_comm]
    by_cases hs : B.Still
    · rw [← a.echo j hs, mul_comm]
      rfl
    · rw [Battle.signal, ite_eq_right hs, zero_mul, mul_zero]
  have val₀ : f mark = couple H (B.t.G.hit g war) := by
    simpa [a.test] using eq 0
  have van (n) (le : n ≤ war) (nz : n ≠ 0) (ny : ∀ j, n ≠ leg j) :
      f (n+mark) = 0 := by
    rw [eq]
    by_cases k : B.kept lo n
    · have hi := minor.compl_size k.1 k.2.2

      have many : 2 ≤ n.size := by
        have hp := MI.size_pos.mpr nz
        by_contra! hs
        obtain ⟨j,e⟩ := eq_leg le (by omega)
        exact ny j e
      have free : B.free (war-n) := ⟨hi, fun _ => by rwa [tsub_tsub_cancel_of_le le]⟩
      rw [pairRules.off (a.light (n+mark) (by simp [nz]) (by simpa)),
        c.solves _ k.1.co ((legal.co k.1).mp k.2.1) free, couple_zero_right]
    · rw [a.zero_mark nz k, couple_zero_left]
  have hn : Neutral (B.label bout) := by rw [B.label_bout, neutral_iff]; exact .refl _
  calc
    _ = pave (B.t.G.bill (mix g h) bout) := (erase_high a c hw minor legal i).symm
    _ = ∑ n ∈ bout.box, n none • f n :=
      Stock.read legal.valid (by simp [bout_apply]) hn (stock_mix a c hw i) (bout_apply none)
    _ = _ := by
      rw [mark_sum _ van, val₀]
      simp only [val, ← Finset.sum_mul, Finset.sum_add_distrib, Battle.test, add_mul, add_assoc]

include hw in
theorem treaty [Cal.ZoomTheory] (reg : Reg B.t.G.gc) (r : ι → KC) :
    ∃ h', Treaty s B lo g H r δ h' := by
  have hh m : Reg (h m) := by
    by_cases hm : m = 0
    · rwa [hm, a.head]
    exact (a.wears (by rwa [a.test]) hm).reg
  have hi : Nonempty ι := Nat.card_pos_iff.mp (by have := legal.size; omega) |>.1
  obtain ⟨i⟩ := hi
  suffices v : Treaty s B lo g H 1 δ h from ⟨_,v.turn hh r⟩
  exact {
    toArmistice := a.toArmistice
    test := a.test
    leaf j := by rw [← a.low _ (leg_le_war j) (minor.leaf j), c.leaf, Pi.one_apply, one_smul]
    leaf_mark j := by rw [a.leaf, Pi.one_apply, one_smul]
    value hs := by simpa using value a c hw minor legal i hs
    value_mark := by simpa using value_mark a c hw minor legal i }

end BridgeStock
end

open ZoomCalc Code
variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {y : K}

/-! ## Building a series recursively -/

namespace Vat

omit [Zoom] [Request] [Design] [Forecast] in
private theorem write {I : Type} [LT I] [WellFoundedLT I] (A : I → Type)
    (P : ∀ i, (∀ j, j < i → A j) → A i → Prop)
    (one : ∀ i a, ∃ x, P i a x) :
    ∃ u : ∀ i, A i, ∀ i, P i (fun j _ => u j) (u i) := by
  choose F hF using one
  refine ⟨wellFounded_lt.fix F, fun i => ?_⟩
  rw [wellFounded_lt.fix_eq F i]
  exact hF _ _

/-- In the series, all fields are dyed, and the head is given. -/
def Base (s : Stage) (y : K) (G : Rest) {σ : Type} [Finite σ] (l : σ → Label) (m : MI σ) :=
  {u : MF // Dyed s y (MI.weight l m) u ∧ (m = 0 → u = G.gc)}

variable [Cal.ZoomTheory]

/-- To get fields satisfying a predicate of the degree, field
coefficient and density coefficient, solve for a single field
with given nonlinear source. -/
theorem build {G} (v : Vat s y G) {σ : Type} [Finite σ] (l : σ → Label)
    (P : MI σ → MF → MF → Prop)
    (step : ∀ m, m ≠ 0 → ∀ f, Dyed s y (MI.weight l m) f →
      ∃ u, Dyed s y (MI.weight l m) u ∧ P m u (G.L u + f)) :
    ∃ g : Series σ MF, g 0 = G.gc ∧
      (∀ m, Dyed s y (MI.weight l m) (g m)) ∧
      ∀ m, m ≠ 0 → P m (g m) (G.hit g m) := by
  classical
  let B := Base s y G l
  let low (m) (a : ∀ n, n < m → B n) : Series σ MF :=
    ⟨fun n => if h : n < m then (a n h).1 else 0⟩
  have localStep (m) (a : ∀ n, n < m → B n) :
      ∃ u : B m, m ≠ 0 → P m u.1 (G.L u.1 + G.hit (low m a) m) := by
    by_cases h : m = 0
    · subst m
      exact ⟨⟨_, by rw [MI.weight_zero]; exact v.head, fun _ => rfl⟩,
        fun ne => (ne rfl).elim⟩
    have hd : low m a 0 = G.gc := (dite_eq_left (pos_iff_ne_zero.mpr h)).trans ((a 0 _).2.2 rfl)
    have dyed n : Dyed s y (MI.weight l n) (low m a n) := by
      by_cases e : n < m
      · simpa [low, e] using (a n e).2.1
      · simp [low, e, Dyed.zero]
    obtain ⟨u, hu, p⟩ := step m h _ (v.hit hd dyed m)
    exact ⟨⟨u, hu, (h · |>.elim)⟩, fun _ => p⟩
  obtain ⟨u, ok⟩ := write B
    (fun m a u => m ≠ 0 → P m u.1 (G.L u.1 + G.hit (low m a) m)) localStep
  let g : Series σ MF := ⟨fun m => (u m).1⟩
  have head : g 0 = G.gc := (u 0).2.2 rfl
  refine ⟨g, head, fun m => (u m).2.1, fun m hn => ?_⟩
  have hz : low m (fun n _ => u n) m = 0 := dite_eq_right (lt_irrefl m)
  have sub := v.valid.hit_sub head hn (v := low m (fun n _ => u n))
    (fun n hn => by symm; exact dite_eq_left hn)
    (u m).2.1.reg (by rw [hz]; exact .zero)
  rw [hz, sub_zero, sub_eq_iff_eq_add] at sub
  rw [sub]
  exact ok m hn

end Vat

theorem hard_zero (l : Label) : s.hard l (0 : MF) where
  toProfile := .zero
  within _ hn := (hn rfl).elim
  hol _ _ := .const _

theorem Dyer.vacant_top {t : Keyboard} (d : Dyer s y t)
    {l} (tk : Ticket s y l) (gap : s.Gap l (s.fy 0.1)) :
    t.G.Pass l 0 (s.hard l) (s.fy 0.1 + s.overhead) := by
  have := s.weight_pos
  exact d.hard.vacant tk.toAudible (by unfold Params.fy; positivity) le_rfl gap

theorem Dyer.free_step {t : Keyboard} (d : Dyer s y t)
    {l} (tk : Ticket s y l) (gap : s.Gap l (s.fy 0.1)) {f} (hf : Dyed s y l f) :
    ∃ u, Dyed s y l u ∧ Light u ∧ keepOff 1 (t.G.L u + f) = 0 := by
  obtain ⟨h,c⟩ := d.solve tk (d.vacant_top tk gap) hf (fun _ => rfl)
  exact ⟨_, h, c.light, c.eqn.trans (smul_zero _)⟩

variable {ι : Type} [Finite ι]

namespace Battle

omit [Request] [Design] [Forecast] in
theorem Duty.size_co {B : Battle ι} (r : B.Duty) (i : ι) :
    2 ≤ (war - leg i).size := by
  have := congrArg MI.size (tsub_add_cancel_of_le (leg_le_war i))
  rw [MI.size_add, leg, MI.size_basis, size_war] at this
  have := r.size
  rw [leg]
  omega

structure Team (B : Battle ι) (s : Stage) (y : K) : Prop extends B.Ready s where
  near : B.Near y
  dye : Dyer s y B.t

theorem Ready.dye [DyeTheory] [ModeTheory] [WF.HardTheory]
    {B : Battle ι} (r : B.Ready s) (hy : Place s y) : Dyer s y B.t := by
  obtain ⟨G,hG,e⟩ := r.keys
  rw [e]
  exact Dyer.keys r.valid hG hy

theorem Ready.team [DyeTheory] [ModeTheory] [WF.HardTheory]
    {B : Battle ι} (r : B.Ready s) (near : B.Near y) : B.Team s y := by
  have : Nonempty ι := Nat.card_pos_iff.mp (by have := r.size; omega) |>.1
  obtain ⟨i⟩ := this
  have tk : Ticket s y (B.n i).lab := ⟨(r.tuned i).audible, near.leaf r.toDuty i⟩
  exact ⟨r, near, r.dye tk.place⟩

omit [Finite ι] in
theorem Duty.legal {B : Battle ι} (r : B.Duty) (tuned : ∀ i, s.Tuned (B.n i))
    (d : Dyer s y B.t) : B.Legal :=
  ⟨r, d.valid, fun i => (d.playing (tuned i)).clean.slot,
   fun i => (d.playing (tuned i)).clean.toSolution⟩

namespace Team
variable {B : Battle ι} (t : B.Team s y)
include t

theorem ticket {m} (a : Active m) (b : B.live m) : Ticket s y (B.label m) :=
  ⟨t.audible _ a b, t.near _ a b⟩

theorem legal : B.Legal := t.toDuty.legal t.tuned t.dye

theorem pitch (i) : Price 0 ((B.n i).pitch - y) :=
  t.near.leaf t.toDuty i

theorem X (i) : Dyed s y (B.n i).lab (B.X i) :=
  t.dye.dyed_X (t.tuned i) (t.pitch i)

theorem pin_co (i) (hs : B.Still) :
    B.t.G.Pass (B.label (war-leg i)) (bar (B.pin i))
      (s.hard (B.label (war-leg i))) s.pinLoss := by
  have p := t.dye.playing (t.tuned i)
  unfold Battle.pin
  rw [← p.pin_opp]
  apply t.dye.pinned_syn p.opp
  rw [Note.lab_opp, B.label_compl (leg_le_war i), B.label_leg, sub_eq_add_neg]
  simpa using (neutral_iff.mp hs).symm.add (.refl (-(B.n i).lab))

/-! ## The baseline combat -/

structure Line (B : Battle ι) (m : Code ι) (u f : MF) : Prop where
  light : Light u
  off : ¬ (Active m ∧ B.live m) → u = 0
  leaf (i) : m = leg i → u = B.X i
  co (i) : B.Still → m = war - leg i →
    couple (B.pin i) u = 0 ∧ ∃ z : KC, keepOff 1 f = z • bar (B.pin i)
  solves : Active m → B.live m → B.free m → keepOff 1 f = 0

theorem not_leaf (i j : ι) : war - leg i ≠ leg j := by
  intro e
  have := t.size_co i
  rw [e, leg, MI.size_basis] at this
  omega

omit t [Request] [Design] [Forecast] in
theorem not_free_leaf {B : Battle ι} (i : ι) : ¬ B.free (leg i) := by
  simp [free, leg]

omit t [Request] [Design] [Forecast] in
theorem not_free_co {B : Battle ι} (i : ι) (hs : B.Still) : ¬ B.free (war - leg i) := by
  intro h
  have := h.2 hs
  rw [tsub_tsub_cancel_of_le (leg_le_war i), leg, MI.size_basis] at this
  omega

theorem line (m) {f} (hf : Dyed s y (B.label m) f) :
    ∃ u, Dyed s y (B.label m) u ∧ Line B m u (B.t.G.L u + f) := by
  by_cases h : Active m ∧ B.live m
  swap
  · refine ⟨0, .zero, .zero, fun _ => rfl, ?_, ?_, fun a b => (h ⟨a,b⟩).elim⟩
    · rintro i rfl; exact (h ⟨t.leaf i,t.lives i⟩).elim
    · rintro i _ rfl
      exact (h ⟨(t.leaf i).co, (t.co (t.leaf i)).mp (t.lives i)⟩).elim

  have tk := t.ticket h.1 h.2
  rcases B.cases_active h.1 with ⟨i,rfl⟩|⟨hs,i,rfl⟩|free
  · refine ⟨B.X i, by rw [B.label_leg]; exact t.X i, (t.legal.solves i).light,
      fun n => (n h).elim, ?_, fun j _ e => (t.not_leaf j i e.symm).elim,
      fun _ _ free => (not_free_leaf i free).elim⟩
    intro j e
    rw [show i = j by simpa [leg] using e]

  · obtain ⟨du,c⟩ := t.dye.solve tk (t.pin_co i hs) hf (fun _ => rfl)
    refine ⟨_, du, c.light, fun n => (n h).elim, fun j e => (t.not_leaf i j e).elim,
      ?_, fun _ _ free => (not_free_co i hs free).elim⟩
    intro j _ e
    have a := congrArg (war - ·) e
    rw [tsub_tsub_cancel_of_le (leg_le_war i), tsub_tsub_cancel_of_le (leg_le_war j)] at a
    obtain rfl : i = j := by simpa [leg] using a
    exact ⟨by simpa [listen, bar_bar] using c.obs, _, c.eqn⟩

  · obtain ⟨u,du,light,z⟩ := t.dye.free_step tk (t.gap _ h.1 h.2 free) hf
    refine ⟨u, du, light, fun n => (n h).elim, ?_, ?_, fun _ _ _ => z⟩
    · rintro i rfl; exact (not_free_leaf i free).elim
    · rintro i hs rfl; exact (not_free_co i hs free).elim

theorem combat [Cal.ZoomTheory] : ∃ g, HardCombat s B g := by
  obtain ⟨g,head,dyed,ok⟩ := t.dye.build B.freq (Line B) (fun m _ _ => t.line m)
  have hard m (a : Active m) : s.hard (B.label m) (g m) := by
    by_cases h : B.live m
    · exact t.dye.read (t.ticket a h) (dyed m)
    · rw [(ok m a.1).off (fun p => h p.2)]
      exact hard_zero _
  exact ⟨g, {
    head := head
    profile m a := (hard m a).toProfile
    hard := hard
    light m a := (ok m a.1).light
    forget m hn := (ok m hn).off
    leaf i := (ok _ (t.leaf i).1).leaf i rfl
    quiet i hs := ((ok _ (t.leaf i).co.1).co i hs rfl).1
    flag i hs := ((ok _ (t.leaf i).co.1).co i hs rfl).2
    solves m a := (ok m a.1).solves a }⟩

theorem marked_ticket {m} (a : Active m) (b : B.live m) : Ticket s y (B.label (m+mark)) := by
  rw [B.label_mark_eq a.le]
  exact (t.ticket a.co ((t.co a).mp b)).neg

theorem marked_gap {m} (a : Active m) (b : B.live m) (free : B.free (war-m)) :
    s.Gap (B.label (m+mark)) (s.fy 0.1) := by
  rw [B.label_mark_eq a.le]
  exact gap_neg (t.gap _ a.co ((t.co a).mp b) free)

end Team
end Battle

/-! ## Leaf responses -/

namespace BridgeStock

def tipped (B : Battle ι) (H : MF) (δ : ι → KC) (i) :=
  B.response H i + δ i • B.X i

structure Tip (B : Battle ι) (H : MF) (δ : ι → KC) (i) (u : MF) : Prop where
  light : Light u
  echo : B.Still → listen (B.pin i) u = B.a H i + δ i
  flag : ∃ z : KC, (¬ B.Still → z = 0) ∧
    keepOff 1 (B.t.G.L u + B.t.G.D2 H (B.X i)) = z • B.pin i

omit [Request] [Design] [Forecast] in
theorem still_tip {B : Battle ι} (law : B.t.G.HessLaw) (legal : B.Legal)
    (hs : B.Still) (H : MF) (δ : ι → KC) (i) {u z}
    (c : B.t.G.Solution (B.n i).lab (B.pin i) (B.t.G.D2 H (B.X i)) (B.a H i) u z) :
    Tip B H δ i (u + δ i • B.X i) where
  light := c.light.add ((legal.solves i).light.const_smul _)
  echo _ := by
    have x := (legal.solves i).obs
    have a := c.obs
    unfold listen at *
    rw [couple_add_right, couple_smul_right, a, x, mul_one]
  flag := by
    have x := legal.solves i
    have e := x.eqn
    rw [add_zero] at e
    refine ⟨z + δ i * (B.d i : KC), fun n => (n hs).elim, ?_⟩
    rw [law.L_add c.profile.reg (x.profile.reg.const_smul _), law.L_smul x.profile.reg,
      add_right_comm, keepOff_add, keepOff_smul, c.eqn, e, smul_smul, add_smul]

variable {B : Battle ι} {H : MF} {δ : ι → KC} (t : B.Team s y)
    (hH : Dyed s y (-B.topLabel) H) (hδ : ¬ B.Still → δ = 0)
include t hH hδ

theorem tips (law : B.t.G.HessLaw) (i) :
    Dyed s y (B.label (leg i + mark)) (tipped B H δ i) ∧ Tip B H δ i (tipped B H δ i) := by
  have e : B.label (leg i + mark) = -B.topLabel + (B.n i).lab := by simp [add_comm]
  rw [e, tipped, Battle.response]
  split
  next hs =>
    have hn : (-B.topLabel).Syn 0 := by simpa using (neutral_iff.mp hs).neg
    obtain ⟨d,c⟩ := t.dye.XVar (t.tuned i) (t.pitch i) (hH.syn hn)
    refine ⟨(d.add ((t.X i).smul _)).syn ?_, still_tip law t.legal hs H δ i c.toSolution⟩
    simpa using hn.symm.add (.refl (B.n i).lab)
  next hs =>
    rw [hδ hs, Pi.zero_apply, zero_smul, add_zero]
    have free : B.free (war-leg i) := ⟨t.size_co i, fun h => (hs h).elim⟩
    have tk := t.marked_ticket (t.leaf i) (t.lives i)
    have gap := t.marked_gap (t.leaf i) (t.lives i) free
    rw [e] at tk gap
    obtain ⟨d,c⟩ := t.dye.XBeat (t.tuned i) (t.pitch i) hH tk (t.dye.vacant_top tk gap)
    exact ⟨d, c.light, fun h => (hs h).elim, 0, fun _ => rfl, by simpa using c.eqn⟩

end BridgeStock

/-! ## Preparing the minority -/

namespace BridgeStock

/-- The specifications at one nonzero multi-index, for a series h with
`h m = u` and with density f at m. -/
structure ThinSlip (B : Battle ι) (lo : Code ι → Prop) (g : Duel ι) (H : MF) (δ : ι → KC)
    (m : Code ι) (u f : MF) : Prop where
  light : m ≠ mark → Light u
  keeps : m ≠ mark → u ≠ 0 → B.kept lo m ∨ ∃ k, B.kept lo k ∧ m = k + mark
  low : m ≤ war → lo m → g m = u
  mark : m = mark → u = H
  leaf (i) : m = leg i + Det.mark → u = tipped B H δ i
  solves (k) : m = k + Det.mark → B.kept lo k → 2 ≤ k.size → keepOff 1 f = 0

omit [Zoom] [Request] [Design] [Forecast] [Finite ι] in
private theorem not_le_war (k : Code ι) : ¬ k + mark ≤ war := by
  intro h; have := none_eq_zero h; simp [mark] at this

variable {B : Battle ι} {H : MF} {δ : ι → KC}
    {lo : Code ι → Prop} {g : Duel ι}

omit [Request] [Design] [Forecast] in
theorem slip_mark (f) : ThinSlip B lo g H δ mark H f where
  light ne := (ne rfl).elim
  keeps ne := (ne rfl).elim
  low le := (not_le_war (0 : Code ι) (by rw [zero_add]; exact le)).elim
  mark _ := rfl
  leaf _ := by simp [leg]
  solves k e hk := (hk.1.1 (by simpa using e.symm)).elim

variable (t : B.Team s y) (minor : Minority lo) (c : HardCombat s B g)
    (hH : Dyed s y (-B.topLabel) H)

include t minor in
theorem keeps_leg (i) : B.kept lo (leg i) :=
  ⟨t.leaf i, t.lives i, minor.leaf i⟩

include t minor c hH in
theorem slip (leaf : ∀ i, Dyed s y (B.label (leg i + mark)) (tipped B H δ i) ∧
      Tip B H δ i (tipped B H δ i))
    (m) (hn : m ≠ 0) (f) (hf : Dyed s y (B.label m) f) :
    ∃ u, Dyed s y (B.label m) u ∧ ThinSlip B lo g H δ m u (B.t.G.L u + f) := by
  by_cases hm : m = mark
  · subst m; exact ⟨H, by rwa [B.label_mark], slip_mark _⟩

  -- unmarked, kept
  by_cases hk : B.kept lo m
  · have light := c.light m hk.1
    refine ⟨_, t.dye.dip (t.ticket hk.1 hk.2.1) (c.hard m hk.1) light.sym, fun _ => light,
      fun _ _ => .inl hk, fun _ _ => rfl, fun e => (hm e).elim, ?_, ?_⟩
    · rintro i rfl; exact (not_le_war _ hk.1.le).elim
    · rintro j rfl; exact (not_le_war _ hk.1.le).elim

  -- marked leaf
  by_cases hl : ∃ i, m = leg i + mark
  · obtain ⟨i,rfl⟩ := hl
    refine ⟨_, (leaf i).1, fun _ => (leaf i).2.light,
      fun _ _ => .inr ⟨_, keeps_leg t minor i, rfl⟩, fun e => (not_le_war _ e).elim,
      fun e => (hm e).elim, ?_, ?_⟩
    · intro j e; rw [show i = j by simpa [leg] using e]
    · intro k e _ many
      rw [← add_right_cancel e, leg, MI.size_basis] at many
      omega

  push Not at hl
  by_cases marked : ∃ k, B.kept lo k ∧ m = k+mark
  · obtain ⟨k, ⟨a,b,l⟩,rfl⟩ := marked
    have many : 2 ≤ k.size := by
      have := MI.size_pos.mpr a.1
      by_contra! h
      obtain ⟨i,rfl⟩ := eq_leg a.le (by omega)
      exact hl i rfl
    have free : B.free (war-k) :=
      ⟨minor.compl_size a l, fun _ => by rwa [tsub_tsub_cancel_of_le a.le]⟩
    obtain ⟨u,du,light,z⟩ := t.dye.free_step (t.marked_ticket a b) (t.marked_gap a b free) hf
    exact ⟨_, du, fun _ => light, fun _ _ => .inr ⟨_, ⟨a,b,l⟩, rfl⟩,
      fun e => (not_le_war _ e).elim, fun e => (hm e).elim,
      fun i e => (hl i e).elim, fun _ _ _ _ => z⟩

  -- off
  refine ⟨0, .zero, fun _ => .zero, fun _ e => (e rfl).elim, ?_,
    fun e => (hm e).elim, fun i e => (hl i e).elim, fun k e h => (marked ⟨k,h,e⟩).elim⟩
  intro _ l
  exact c.forget m hn fun a => hk ⟨a.1,a.2,l⟩

include t minor c hH in
theorem thin [Cal.ZoomTheory] (law : B.t.G.HessLaw) (hδ : ¬ B.Still → δ = 0) :
    ∃ h, Thin s B lo g h H δ := by
  have leaf := tips t hH hδ law
  obtain ⟨h,hd,dyed,ok⟩ := t.dye.build B.freq (ThinSlip B lo g H δ)
    (slip t minor c hH leaf)
  have low m (le : m ≤ war) (l : lo m) : g m = h m := by
    by_cases hm : m = 0
    · rw [hm, c.head, hd]
    · exact (ok m hm).low le l
  have test : h mark = H := (ok _ (MI.basis_ne_zero _)).mark rfl
  have tip i : h (leg i + mark) = tipped B H δ i := (ok _ (by simp [leg])).leaf i rfl

  refine ⟨h, {
    head := hd
    hard := ?_
    light m hn := (ok m hn).light
    keeps m hn := (ok m hn).keeps
    solves := ?_
    solves_mark m := (ok _ (by simp [mark])).solves m rfl
    low := low
    test := test
    leaf := tip
    echo i := by rw [tip]; exact (leaf i).2.echo
    flag := ?_
  }⟩
  · intro m hn ne
    by_cases hz : h m = 0
    · rw [hz]; exact hard_zero _
    refine t.dye.read ?_ (dyed m)
    rcases (ok m hn).keeps ne hz with ⟨a,b,_⟩ | ⟨k,⟨a,b,_⟩,rfl⟩
    · exact t.ticket a b
    · exact t.marked_ticket a b
  · rintro m ⟨a,b,l⟩ many
    have e : ∀ j ≤ m, g j = h j :=
      fun j le => low j (le.trans a.le) (minor.down le l)
    rw [← B.t.G.hit_congr e]
    exact c.solves m a b ⟨many, fun _ => minor.compl_size a l⟩
  · intro i
    rw [add_comm (leg i), t.legal.valid.hit_pair hd (by simp), add_comm mark, test,
      ← low _ (leg_le_war i) (minor.leaf i), c.leaf, tip]
    exact (leaf i).2.flag

end BridgeStock

variable [DyeTheory] [ModeTheory] [WF.HardTheory] [CombatTheory] [Cal.ZoomTheory]

theorem Battle.Ready.majority {B : Battle ι} (r : B.Ready s) (law : B.t.G.HessLaw) :
    MajorityRules s B where
  legal := r.toDuty.legal r.tuned (r.dye (y := 0) (by exact .zero))
  combat near := (r.team near).combat
  cut c minor near tint r' _ hδ := by
    have t := r.team near
    obtain ⟨_,a⟩ := BridgeStock.thin t minor c tint.dyed law hδ
    exact BridgeStock.treaty a c.toCombat tint.toWear minor t.legal t.dye.head.reg r'

omit [Zoom] [Request] [Design] [Forecast] in
theorem majorityOfFields (fields : ∀ [Zoom] {G : Rest}, G.Valid → G.FieldLaws) :
    MajorityTheory where
  rules r := r.majority (fields (r.dye (y := 0) (by exact .zero)).valid).toHessLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
