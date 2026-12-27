module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Normal

/-!
# A seat's timeline

A fresh likelihood test for each candidate. We work with
certificates: only accept paths within allowance and with
small overshoots. A tape is an arbitrary word of pre-factor states.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob

open MeasureTheory Real Set

structure Drum (n m : ℕ) where
  /-- Information, or price parameter of the seat. -/
  info : ℝ
  step : ℝ
  target : ℝ
  quota : ℕ
  pos : 0 < step
  nonneg : 0 ≤ target

namespace Drum

abbrev State (m : ℕ) := Option (Fin m)
abbrev Tape (n m : ℕ) := Fin n → State m
abbrev Time (n : ℕ) := Fin (n+1)
abbrev Room (n : ℕ) := Fin n → ℝ

variable {n m : ℕ}

/-- Factors elapsed at time t. -/
def span (t : Time n) := Finset.univ.filter fun j : Fin n => j.castSucc < t

@[simp] lemma mem_span {t : Time n} {j} : j ∈ span t ↔ j.castSucc < t := by
  simp [span]

lemma span_mono : Monotone (span (n := n)) :=
  fun _ _ h _ hj => mem_span.mpr ((mem_span.mp hj).trans_le h)


@[simp] lemma span_zero : span (n := n) 0 = ∅ := by ext; simp
@[simp] lemma span_last : span (Fin.last n) = Finset.univ := by
  ext
  rw [mem_span]
  simp

lemma span_succ (i : Fin n) :
    span i.succ = insert i (span i.castSucc) := by
  ext
  simp only [mem_span, Finset.mem_insert]
  rename_i j
  change j.val < i.val+1 ↔ j = i ∨ j.val < i.val
  omega

structure Heard (t : Time n) (A : Set (Room n)) : Prop where
  meas : MeasurableSet A
  dep : DependsOn (· ∈ A) (span t : Set _)

namespace Heard
variable {t : Time n} {A B : Set (Room n)}

lemma mono (h : Heard t A) {u} (le : t ≤ u) : Heard u A :=
  ⟨h.meas,h.dep.mono (fun _ hj => span_mono le hj)⟩

lemma inter (h : Heard t A) (k : Heard t B) : Heard t (A ∩ B) where
  meas := h.meas.inter k.meas
  dep := by intro x y e; simp only [mem_inter_iff, h.dep e, k.dep e]

lemma fixed (c : Prop) : Heard (n := n) t {_x | c} :=
  ⟨MeasurableSet.const _, fun _ _ _ => rfl⟩

lemma iInter {ι : Sort*} [Countable ι] {f : ι → Set (Room n)}
    (h : ∀ i, Heard t (f i)) : Heard t (⋂ i, f i) where
  meas := MeasurableSet.iInter fun i => (h i).meas
  dep := by intro x y e; simp only [mem_iInter,(h _).dep e]

lemma compl (h : Heard t A) : Heard t Aᶜ where
  meas := h.meas.compl
  dep := by intro x y e; simp only [mem_compl_iff,h.dep e]

lemma union {ι : Sort*} [Countable ι] {f : ι → Set (Room n)}
    (h : ∀ i, Heard t (f i)) : Heard t (⋃ i, f i) where
  meas := MeasurableSet.iUnion fun i => (h i).meas
  dep := by intro x y e; simp only [mem_iUnion,(h _).dep e]

end Heard

variable (d : Drum n m)

def drift := d.info / n

lemma card_span (a : Time n) : (span a).card = a := by
  induction a using Fin.induction with
  | zero => simp
  | succ i ih => rw [span_succ,Finset.card_insert_of_notMem (by simp), ih]; rfl

/-- Range of factors between two times. -/
def run (a b : Time n) := span b \ span a

lemma card_run {a b : Time n} (h : a ≤ b) :
    (run a b).card = b.val - a.val := by
  rw [run,Finset.card_sdiff_of_subset (span_mono h),card_span,card_span]

lemma run_succ {a : Time n} {i : Fin n} (h : a ≤ i.castSucc) :
    run a i.succ = insert i (run a i.castSucc) := by
  ext j
  rw [run,run,span_succ]
  by_cases e : j = i
  · simp [e,h]
  · simp [e]

def gain (s : Finset (Fin n)) (x : Room n) :=
  ∑ j ∈ s, (x j - d.drift)

lemma gain_run {a b : Time n} (h : a ≤ b) (x) :
    d.gain (run a b) x = d.gain (span b) x - d.gain (span a) x :=
  Finset.sum_sdiff_eq_sub (span_mono h)

lemma heard_gain (a b : Time n) {s} (hs : MeasurableSet s) :
    Heard b {x | d.gain (run a b) x ∈ s} where
  meas := hs.preimage (by unfold gain; fun_prop)
  dep := by
    intro x y e
    have h : d.gain (run a b) x = d.gain (run a b) y :=
      Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_sdiff.mp hj).1]
    simp only [_root_.Set.mem_ofPred,h]

def Fits (a : Time n) : Prop := a.val + d.quota ≤ n

def inside := Ioo (-d.step) d.target

def band : Bool → Set ℝ
  | false => Icc (-(d.step+d.step^3)) (-d.step)
  | true => Icc d.target (d.target+d.step^3)

def live (a t : Time n) := {x | ∀ c, a ≤ c → c ≤ t → d.gain (run a c) x ∈ d.inside}

lemma heard_live (a t) : Heard t (d.live a t) := by
  simp only [live,_root_.Set.ofPred_forall]
  exact .iInter fun c => .iInter fun _ => .iInter fun h =>
    (d.heard_gain a c measurableSet_Ioo).mono h

/-- Certified finish (drop or select) of one test. -/
def beat (k : Bool) (a b : Time n) :=
  {x | (a < b ∧ b.val ≤ a.val+d.quota) ∧
    (∀ c, a ≤ c → c < b → d.gain (run a c) x ∈ d.inside) ∧
    d.gain (run a b) x ∈ d.band k}

lemma heard_beat (k a b) : Heard b (d.beat k a b) := by
  rw [beat,_root_.Set.ofPred_and,_root_.Set.ofPred_and (p := fun x => ∀ c, a ≤ c → c < b → d.gain (run a c) x ∈ d.inside)]
  apply (Heard.fixed _).inter
  apply Heard.inter
  · simp only [_root_.Set.ofPred_forall]
    exact .iInter fun c => .iInter fun _ => .iInter fun h =>
      (d.heard_gain a c measurableSet_Ioo).mono h.le
  · exact d.heard_gain a b (by cases k <;> exact measurableSet_Icc)

variable {d} {a b b' : Time n} {k k' : Bool} {x : Room n}

lemma stops (h : x ∈ d.beat k a b) : d.gain (run a b) x ∉ d.inside := by
  cases k
  · exact fun g => g.1.not_ge h.2.2.2
  · exact fun g => g.2.not_ge h.2.2.1

lemma unique_end (h : x ∈ d.beat k a b) (g : x ∈ d.beat k' a b') : b = b' :=
  le_antisymm
    (le_of_not_gt fun lt => stops g (h.2.1 b' g.1.1.le lt))
    (le_of_not_gt fun lt => stops h (g.2.1 b h.1.1.le lt))

private lemma clash (h : x ∈ d.beat false a b) (g : x ∈ d.beat true a b') : False := by
  obtain rfl := unique_end h g
  have : d.target ≤ -d.step := g.2.2.1.trans h.2.2.2
  linarith only [this,d.pos,d.nonneg]

private lemma live_iff (h : x ∈ d.beat k a b) (t) :
    x ∈ d.live a t ↔ t < b :=
  ⟨fun g => lt_of_not_ge fun le => stops h (g b h.1.1.le le),
    fun lt c u v => h.2.1 c u (v.trans_lt lt)⟩

variable (d)

/-- At the start of the next bid's trial, after j successful drops. -/
def offer : ℕ → Time n → Set (Room n)
  | 0, a => {_x | d.Fits a ∧ a = 0}
  | j+1, b => {x | d.Fits b ∧ ∃ a, ∃ _h : a < b, x ∈ offer j a ∧ x ∈ d.beat false a b}

lemma heard_offer (j a) : Heard a (d.offer j a) := by
  induction j generalizing a with
  | zero => rw [offer]; exact .fixed _
  | succ j ih =>
    simp only [offer,_root_.Set.ofPred_and,_root_.Set.ofPred_exists,_root_.Set.ofPred_mem_eq]
    exact (Heard.fixed _).inter (.union fun b => .union fun lt =>
      ((ih b).mono lt.le).inter (d.heard_beat ..))

variable {d} {i j : ℕ}

lemma fit (h : x ∈ d.offer i a) : d.Fits a := by
  cases i <;> rw [offer] at h <;> exact h.1

lemma unique_offer (h : x ∈ d.offer i a) (g : x ∈ d.offer i b) : a = b := by
  induction i generalizing a b with
  | zero => rw [offer] at h g; exact h.2.trans g.2.symm
  | succ i ih =>
    rw [offer] at h g
    obtain ⟨_,_,h,v⟩ := h.2
    obtain ⟨_,_,g,w⟩ := g.2
    obtain rfl := ih h g
    exact unique_end v w

private lemma earlier (h : x ∈ d.offer i a) (g : x ∈ d.offer j b) (lt : i < j) :
    ∃ t ≤ b, x ∈ d.beat false a t := by
  induction j generalizing b with
  | zero => omega
  | succ j ih =>
    rw [offer] at g
    obtain ⟨c,hc,g,v⟩ := g.2
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|lt
    · subst j
      obtain rfl := unique_offer h g
      exact ⟨_,le_rfl,v⟩
    · obtain ⟨t,ht,w⟩ := ih g lt
      exact ⟨t,ht.trans hc.le,w⟩

variable (d)

/-- The bid was offered and beat at b (k=true: selected). -/
def result (j : ℕ) (k : Bool) (a b : Time n) :=
  d.offer j a ∩ d.beat k a b

lemma heard_result (j k a b) : Heard b (d.result j k a b) := by
  by_cases h : a ≤ b
  · exact ((d.heard_offer j a).mono h).inter (d.heard_beat ..)
  · have : d.result j k a b = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => h hx.2.1.1.le
    rw [this]
    exact Heard.fixed False

def finish : State m → Set (Room n)
  | none => ⋃ a, d.offer m a
  | some w => ⋃ a, ⋃ b, d.result w true a b

lemma heard_finish (w) : Heard (Fin.last n) (d.finish w) := by
  cases w with
  | none => exact .union fun a => (d.heard_offer m a).mono (Fin.le_last _)
  | some w => exact .union fun a => .union fun b => (d.heard_result w true a b).mono (Fin.le_last _)

private lemma maximal {d : Drum n m} {w : Fin m}
    (h : x ∈ d.finish (some w)) (g : x ∈ d.offer j a) :
    j ≤ w.val := by
  obtain ⟨_,_,hw⟩ := mem_iUnion₂.mp h
  by_contra! k
  obtain ⟨_,_,v⟩ := earlier hw.1 g k
  exact clash v hw.2

lemma finish_unique {w w'} (h : x ∈ d.finish w) (g : x ∈ d.finish w') : w = w' := by
  cases w <;> cases w'
  · rfl
  · obtain ⟨_,h⟩ := mem_iUnion.mp h
    have := maximal g h; omega
  · obtain ⟨_,g⟩ := mem_iUnion.mp g
    have := maximal h g; omega
  · obtain ⟨_,_,u⟩ := mem_iUnion₂.mp h
    obtain ⟨_,_,v⟩ := mem_iUnion₂.mp g
    exact congrArg some (Fin.ext ((maximal g u.1).antisymm (maximal h v.1)))

/-- Certified active. Only needs information at t.
Used on paths with certified finishes. -/
def playing (t : Time n) (w : Fin m) :=
  ⋃ a ≤ t, d.offer w a ∩ d.live a t

lemma heard_playing (t w) : Heard t (d.playing t w) :=
  .union fun a => .union fun le =>
    ((d.heard_offer w a).mono le).inter (d.heard_live a t)

private lemma playing_le {t w w'} (h : x ∈ d.playing t w) (g : x ∈ d.playing t w') :
    w' ≤ w := by
  obtain ⟨_,_,h⟩ := mem_iUnion₂.mp h
  obtain ⟨_,le,g⟩ := mem_iUnion₂.mp g
  by_contra! lt
  obtain ⟨_,u,v⟩ := earlier h.1 g.1 lt
  exact ((live_iff v t).mp h.2).not_ge (u.trans le)

open scoped Classical in
def bid (t : Time n) (x : Room n) : State m :=
  if h : ∃ w, x ∈ d.playing t w then some h.choose else none

lemma bid_some {t} (w) : d.bid t x = some w ↔ x ∈ d.playing t w := by
  rw [bid]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,
      fun g => (d.playing_le g h.choose_spec).antisymm (d.playing_le h.choose_spec g)⟩
  · rename_i h
    exact ⟨by simp,fun g => (h ⟨w,g⟩).elim⟩

lemma heard_bid (t : Time n) (w : State m) :
    Heard t {x | d.bid t x = w} := by
  cases w with
  | some w =>
    simp only [bid_some,_root_.Set.ofPred_mem_eq]
    exact d.heard_playing ..
  | none =>
    have : {x | d.bid t x = none} = (⋃ w, d.playing t w)ᶜ := by
      ext; simp [bid]
    rw [this]
    exact (Heard.union (d.heard_playing t)).compl

def event (w : State m) (p : Tape n m) :=
  d.finish w ∩ {x | ∀ j : Fin n, d.bid j.castSucc x = p j}

lemma meas_finish (w) : MeasurableSet (d.finish w) :=
  (d.heard_finish _).meas

lemma meas_event (w p) : MeasurableSet (d.event w p) := by
  apply (d.meas_finish w).inter
  rw [_root_.Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => (d.heard_bid _ _).meas

lemma finish_cover (w) : d.finish w ⊆ ⋃ p, d.event w p :=
  fun _ hx => mem_iUnion.mpr ⟨_,hx,fun _ => rfl⟩

/-- Factors playing the eventual winner. -/
def active (w : State m) (p : Tape n m) :=
  Finset.univ.filter fun j => w ≠ none ∧ p j = w

lemma active_none (p : Tape n m) : active none p = ∅ := by simp [active]

lemma active_run {w : Fin m} {p} (h : x ∈ d.result w true a b)
    (g : x ∈ d.event (some w) p) :
    active (some w) p = run a b := by
  ext j
  simp [active,← g.2 j,bid_some,run]
  constructor
  · intro k
    obtain ⟨_,le,k⟩ := mem_iUnion₂.mp k
    obtain rfl := unique_offer h.1 k.1
    exact ⟨(live_iff h.2 _).mp k.2, le⟩
  · rintro ⟨lt,le⟩
    exact mem_iUnion₂.mpr ⟨a,le,h.1,(live_iff h.2 _).mpr lt⟩

lemma selected {w : Fin m} {p} (h : x ∈ d.event (some w) p) :
    (active (some w) p).card ≤ d.quota ∧
    d.gain (active (some w) p) x ∈ Icc d.target (d.target + d.step^3) := by
  obtain ⟨a,b,g⟩ := mem_iUnion₂.mp h.1
  rw [d.active_run g h,card_run g.2.1.1.le]
  exact ⟨by have := g.2.1.2; omega,g.2.2.2⟩

/-- Small steps and out of range by quota: then a beat occurs. -/
lemma beat_exists (pos : 0 < d.target)
    {a b} (hab : a ≤ b) (hb : b.val ≤ a.val+d.quota)
    (far : d.gain (run a b) x ∉ d.inside)
    (jump : ∀ i, |x i - d.drift| ≤ d.step^3) :
    ∃ k c, x ∈ d.beat k a c := by
  classical
  let S := Finset.univ.filter fun c => a ≤ c ∧ d.gain (run a c) x ∉ d.inside
  have sb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,far⟩
  obtain ⟨c,hc,min⟩ := S.exists_min_image id ⟨b,sb⟩
  obtain ⟨ac,out⟩ := (Finset.mem_filter.mp hc).2
  have bound : c.val ≤ a.val + d.quota := Nat.le_trans (min _ sb) hb
  have inb : ∀ t, a ≤ t → t < c → d.gain (run a t) x ∈ d.inside := by
    intro t le lt
    by_contra g
    exact lt.not_ge (min t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le,g⟩))
  have lt : a < c := lt_of_le_of_ne ac (by
    rintro rfl
    rw [d.gain_run le_rfl,sub_self] at out
    exact out ⟨neg_lt_zero.mpr d.pos,pos⟩)
  cases c using Fin.cases with
  | zero => exact (lt.not_ge (Fin.zero_le _)).elim
  | succ i =>
    have le : a ≤ i.castSucc := Nat.le_of_lt_succ lt
    have eq : d.gain (run a i.succ) x =
        (x i - d.drift) + d.gain (run a i.castSucc) x := by
      rw [run_succ le,gain,Finset.sum_insert (by simp [run])]
      rfl
    obtain ⟨lo,hi⟩ := inb _ le Fin.castSucc_lt_succ
    by_cases low : d.gain (run a i.succ) x ≤ -d.step
    · exact ⟨false,i.succ,⟨lt,bound⟩,inb,by linarith only [eq,lo,abs_le.mp (jump i)],low⟩
    · exact ⟨true,i.succ,⟨lt,bound⟩,inb,
        le_of_not_gt (fun g => out ⟨lt_of_not_ge low,g⟩),
        by linarith only [eq,hi,abs_le.mp (jump i)]⟩

end Drum
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob
