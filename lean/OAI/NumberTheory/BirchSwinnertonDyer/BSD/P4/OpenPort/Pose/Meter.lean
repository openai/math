module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoxSector

/-!
# A spoke slot, clocks and carry
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.OpenPort.Pose

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

variable {P : Probe} [P.Saturated]
local notation "H" => PropCat.complexify P

/-- One spoke of one star. -/
structure Slot (P : Probe) [P.Saturated] where
  domain : Aster ℝ Unit → Prop
  labels : Type
  window : labels → Window
  pond : Pond domain window (PropCat (Ban ℝ P))
  keeps : pond.KeepsTime
  test : Test domain
  socket : test.Socket
  q : Aim
  timing : ∀ t ∈ test.times, t socket.j - t test.center ∈ q.domain

namespace Slot

variable (S : Slot P)

abbrev X := S.pond.obj S.test
abbrev Y := (H).obj S.X
abbrev spoke := S.keeps.clock S.socket
def lag (t : ℝ → ℝ) := t S.socket.j - t S.test.center
def cut (u : Set ℝ) : S.X ⟶ S.X := S.pond.cut S.test (S.lag ⁻¹' u)
def cap (u : Set ℝ) : S.Y ⟶ S.Y := (H).map (S.cut u)

def Reads (u : Set ℝ) := IsSector S.test.face (S.lag ⁻¹' u)

lemma rect {u : Set ℝ} (h : u.OrdConnected) :
    RectSector S.test.face (S.lag ⁻¹' u) :=
  .interval S.socket.mem S.test.mem h

variable {u v : Set ℝ}

lemma Reads.interval {S : Slot P} (h : u.OrdConnected) : S.Reads u := (S.rect h).isSector
lemma Reads.univ {S : Slot P} : S.Reads Set.univ := IsSector.univ

lemma cut_univ : S.cut Set.univ = 𝟙 _ := S.keeps.cut_univ S.test

lemma cap_univ : S.cap Set.univ = 𝟙 _ := by
  rw [cap, cut_univ, (H).map_id]

variable {S}

lemma Reads.inter (h : S.Reads u) (k : S.Reads v) : S.Reads (u ∩ v) :=
  IsSector.inter h k
lemma Reads.compl (h : S.Reads u) : S.Reads uᶜ := IsSector.compl h
lemma Reads.biUnion {α : Type*} {a : Finset α} {f : α → Set ℝ}
    (h : ∀ i ∈ a, S.Reads (f i)) : S.Reads (⋃ i ∈ a, f i) := by
  rw [Reads, Set.preimage_iUnion₂]
  exact .biUnion h

lemma Reads.point (h : S.Reads u) (hne : S.cut u ≠ 0) :
    ∃ t ∈ S.test.times, S.lag t ∈ u :=
  S.keeps.exists_time h hne

lemma cut_inter (h : S.Reads u) (k : S.Reads v) :
    S.cut (u ∩ v) = S.cut u ≫ S.cut v :=
  S.keeps.cut_inter h k

lemma cut_compl (h : S.Reads u) :
    S.cut uᶜ = 𝟙 _ - S.cut u :=
  S.keeps.cut_compl h

lemma cut_biUnion {α : Type*} {a : Finset α} {f : α → Set ℝ}
    (h : ∀ i ∈ a, S.Reads (f i)) (disj : Pairwise (Function.onFun Disjoint f)) :
    S.cut (⋃ i ∈ a, f i) = ∑ i ∈ a, S.cut (f i) := by
  rw [cut, Set.preimage_iUnion₂]
  exact (S.keeps.proj S.test).biUnion h
    (fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ hx => Set.disjoint_left.mp (disj ne) hx)

lemma cap_biUnion {α : Type*} {a : Finset α} {f : α → Set ℝ}
    (h : ∀ i ∈ a, S.Reads (f i)) (disj : Pairwise (Function.onFun Disjoint f)) :
    S.cap (⋃ i ∈ a, f i) = ∑ i ∈ a, S.cap (f i) := by
  unfold cap
  rw [cut_biUnion h disj, Functor.map_sum]

lemma cap_inter (h : S.Reads u) (k : S.Reads v) :
    S.cap (u ∩ v) = S.cap u ≫ S.cap v := by
  unfold cap
  rw [cut_inter h k, Functor.map_comp]

lemma cap_compl (h : S.Reads u) :
    S.cap uᶜ = 𝟙 _ - S.cap u := by
  unfold cap
  rw [cut_compl h, Functor.map_sub, (H).map_id]

lemma cut_congr (h : S.Reads u) (k : S.Reads v)
    (e : ∀ s ∈ S.q.domain, s ∈ u ↔ s ∈ v) :
    S.cut u = S.cut v :=
  S.keeps.cut_congr h k (fun t ht => e _ (S.timing t ht))

lemma cap_congr (h : S.Reads u) (k : S.Reads v)
    (e : ∀ s ∈ S.q.domain, s ∈ u ↔ s ∈ v) :
    S.cap u = S.cap v :=
  congrArg (H).map (cut_congr h k e)

lemma cap_zero (h : S.Reads u) (he : ∀ s ∈ S.q.domain, s ∉ u) :
    S.cap u = 0 := by
  have : S.cut u = 0 := by
    by_contra hn
    obtain ⟨t, ht, hu⟩ := h.point hn
    exact he _ (S.timing t ht) hu
  rw [cap, this, Functor.map_zero]

lemma cap_all (h : S.Reads u) (he : ∀ s ∈ S.q.domain, s ∈ u) :
    S.cap u = 𝟙 _ :=
  (cap_congr h .univ (fun s hs => iff_of_true (he s hs) trivial)).trans (S.cap_univ)

lemma cap_sum {α : Type*} {a : Finset α} {f : α → Set ℝ}
    (hu : S.Reads u) (h : ∀ i ∈ a, S.Reads (f i)) (disj : Pairwise (Function.onFun Disjoint f))
    (he : ∀ s ∈ S.q.domain, s ∈ u ↔ ∃ i ∈ a, s ∈ f i) :
    S.cap u = ∑ i ∈ a, S.cap (f i) := by
  rw [← cap_biUnion h disj]
  exact cap_congr hu (.biUnion h) (fun s hs => by simp [he s hs])

end Slot
end BSD.P4.OpenPort.Pose

namespace BSD.P4.OpenPort.Pose

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

variable {P : Probe} [P.Saturated]
local notation "H" => PropCat.complexify P

namespace Slot

/-- A digit clock blueprint on the spoke (before checking tameness). -/
structure Meter (S : Slot P) where
  value : ℝ → ℝ
  face : ClockFace
  stripe : ℕ → Set ℝ
  reads (n) : S.Reads (stripe n)
  fits : ∀ t ∈ S.test.times, value (S.lag t) ∈ face.frame
  mem (n) : ∀ t ∈ S.test.times,
    S.lag t ∈ stripe n ↔ face.digit n (value (S.lag t)) = true

namespace Meter

variable {S : Slot P} (x : S.Meter)

def bits : Bit S.X where
  bit n := S.cut (x.stripe n)
  idem _ := S.keeps.cut_idem (x.reads _)
  commute _ _ := S.keeps.cut_comm (x.reads _) (x.reads _)

def word : {n : ℕ} → (Fin n → Bool) → Set ℝ
  | 0, _ => Set.univ
  | n+1, u =>
    (if u (Fin.last n) then x.stripe n else (x.stripe n)ᶜ)
      ∩ word (fun i => u i.castSucc)

lemma read_word {n : ℕ} (u : Fin n → Bool) : S.Reads (x.word u) := by
  induction n with
  | zero => rw [word]; exact .univ
  | succ n ih =>
    rw [word]
    refine .inter ?_ (ih _)
    split
    · exact x.reads _
    · exact (x.reads _).compl

lemma box {n} {u : Fin n → Bool} {t} (ht : t ∈ S.test.times) (hu : S.lag t ∈ x.word u) :
    x.value (S.lag t) ∈ x.face.box u := by
  refine x.face.cell_box u (x.face.mem_cell.mpr ⟨x.fits _ ht, ?_⟩)
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    rw [word] at hu
    rw [Fin.forall_fin_succ']
    refine ⟨ih hu.2, ?_⟩
    have h := hu.1
    cases hz : u (Fin.last n) <;> simpa [hz, x.mem _ _ ht] using h

end Meter

structure Watch (S : Slot P) extends Meter S where
  tame : Clock.Tame toMeter.bits

namespace Watch

variable {S : Slot P} (x y z : S.Watch) {a : Set ℝ}

def clock : Clock S.X := ⟨x.face, x.bits, x.tame⟩

lemma cell {n : ℕ} (u : Fin n → Bool) :
    x.clock.cell u = S.cut (x.word u) := by
  change (x.bits.cell u).asHom = _
  induction n with
  | zero => rw [Meter.word, cut_univ, Bit.cell_zero]; rfl
  | succ n ih =>
    rw [Bit.cell_succ, Meter.word]
    change (x.bits.digit n (u (Fin.last n))).asHom ≫
      (x.bits.cell _).asHom = _
    rw [ih]
    cases u (Fin.last n)
    · rw [_root_.ite_eq_right (by decide), cut_inter (x.reads _).compl (x.read_word _),
        cut_compl (x.reads _)]
      rfl
    · rw [_root_.ite_eq_left rfl, cut_inter (x.reads _) (x.read_word _)]
      rfl

lemma add_time (h : ∀ s ∈ S.q.domain, x.value s + y.value s = z.value s) :
    x.clock.time + y.clock.time = z.clock.time := by
  have k : x.clock.Carries (𝟙 _) z.clock y.clock 0 := by
    intro _ _ _ i j k he
    rw [cell, cell, cell, Category.id_comp,
      ← cut_inter (z.read_word _) (y.read_word _),
      ← cut_inter (x.read_word _) ((z.read_word _).inter (y.read_word _))] at he
    obtain ⟨t, ht, hi,hj,hk⟩ := ((x.read_word _).inter ((z.read_word _).inter
      (y.read_word _))).point he
    exact ⟨_, x.box ht hi, _, z.box ht hj, _, y.box ht hk, by
      linarith [h (S.lag t) (S.timing t ht)]⟩
  have := k.time
  rw [Category.comp_id, Category.id_comp, Category.id_comp, zero_smul ℝ (𝟙 S.X), add_zero] at this
  exact this

lemma congr_time (h : ∀ s ∈ S.q.domain, x.value s = y.value s) :
    x.clock.time = y.clock.time := by
  have k : x.clock.Tracks (𝟙 _) y.clock := by
    intro _ _ i j he
    rw [cell, cell, Category.id_comp,
      ← cut_inter (x.read_word _) (y.read_word _)] at he
    obtain ⟨t, ht, hi,hj⟩ := ((x.read_word _).inter (y.read_word _)).point he
    exact ⟨_, x.box ht hi, h _ (S.timing t ht) ▸ y.box ht hj⟩
  have := k.time
  rw [Category.comp_id, Category.id_comp] at this
  exact this

lemma wheel_cap (ha : S.Reads a) (z : ℂ) :
    x.clock.wheel z ≫ S.cap a = S.cap a ≫ x.clock.wheel z :=
  x.clock.wheel_square _ rfl (fun n => S.keeps.cut_comm (x.reads n) ha) _

lemma translate (ha : S.Reads a) (c : ℝ)
    (h : ∀ s ∈ S.q.domain, s ∈ a → x.value s = y.value s + c) (w : ℂ) :
    S.cap a ≫ x.clock.wheel w =
      Complex.exp (-c*w) • (S.cap a ≫ y.clock.wheel w) := by
  have k : x.clock.Carries (S.cut a) y.clock (.const S.X 0) c := by
    intro _ _ _ i j k he
    have hk : (Clock.const S.X 0).cell k ≠ 0 := by
      intro hk
      exact he (by simp [hk])
    rw [cell, cell,
      ← Category.assoc (S.cut a),
      ← cut_inter ha (y.read_word _),
      ← Category.assoc,
      ← cut_inter (x.read_word _) (ha.inter (y.read_word _))] at he
    obtain ⟨t, ht, hi,ha',hj⟩ := ((x.read_word i).inter (ha.inter (y.read_word j))).point
      (fun hz => he (by rw [hz, Limits.zero_comp]))
    exact ⟨_, x.box ht hi, _, y.box ht hj, _, Clock.const_cell hk, by
      linarith [h (S.lag t) (S.timing t ht) ha']⟩
  have e := k.wheel (Clock.sync_const _ _) w
  rw [Clock.wheel_const, Clock.wheel_const, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_smul, Category.comp_id, Linear.comp_smul,
    Category.comp_id, Linear.comp_smul] at e
  rw [← x.wheel_cap ha]; exact e

end Watch

variable (S : Slot P)

def native : S.Watch where
  value := id
  face := S.socket.frame
  stripe n := {s | s ∈ S.socket.frame.frame ∧ S.socket.frame.digit n s = true}
  reads n := S.socket.stripe_sector n
  fits := S.socket.fits
  mem _ _ ht := and_iff_right (S.socket.fits _ ht)
  tame := S.spoke.tame

/-! ## Affine meters -/

def strobe (f : Aff) : Set ℝ :=
  {s | s ∈ S.q.domain ∧ Odd ⌊f s⌋}

def unitCell (f : Aff) (k : ℤ) : Set ℝ := {s | ⌊f s⌋ = k}

lemma unit_interval (f : Aff) (k : ℤ) : (unitCell f k).OrdConnected :=
  f.pre (Set.ordConnected_singleton.preimage_mono Int.floor_mono)

lemma unit_disjoint (f : Aff) {k l : ℤ} (hne : k ≠ l) :
    Disjoint (unitCell f k) (unitCell f l) :=
  Set.disjoint_left.mpr fun _ (hs : _ = _) ht => hne (hs.symm.trans ht)

def bins (f : Aff) : Finset ℤ :=
  Finset.Icc ⌊f.low S.q.l S.q.r⌋ ⌊f.high S.q.l S.q.r⌋

lemma mem_bins (f : Aff) {s : ℝ} (h : s ∈ S.q.domain) : ⌊f s⌋ ∈ S.bins f :=
  Finset.mem_Icc.mpr ⟨Int.floor_mono (f.range h).1, Int.floor_mono (f.range h).2⟩

lemma read_strobe (f : Aff) : S.Reads (S.strobe f) := by
  classical
  have : S.strobe f =
      S.q.domain ∩ ⋃ k ∈ (S.bins f).filter Odd, unitCell f k := by
    ext s
    simp [strobe,unitCell]
    exact fun hl hr _ => S.mem_bins f ⟨hl, hr⟩
  rw [this]
  exact .inter (.interval Set.ordConnected_Icc) (.biUnion (fun _ _ => .interval (unit_interval ..)))

def span (f : Aff) := ClockFace.cover (f.low S.q.l S.q.r) (f.high S.q.l S.q.r)

def zoom (f : Aff) (n : ℕ) : Aff :=
  ⟨f.slope / (S.span f).step (n+1), (f.base - (S.span f).lo) / (S.span f).step (n+1)⟩

def whole (f : Aff) : S.Meter where
  value := f
  face := S.span f
  stripe n := S.strobe (S.zoom f n)
  reads _ := S.read_strobe _
  fits t ht := ClockFace.subset_cover _ _ (f.range (S.timing t ht))
  mem n t ht := by
    have e : (S.zoom f n) (S.lag t) =
        (f (S.lag t) - (S.span f).lo) / (S.span f).step (n+1) := by
      simp only [Aff.apply, zoom]
      ring
    rw [ClockFace.digit_eq_true, ← e]
    exact and_iff_right (S.timing t ht)

private lemma digit_frac (n : ℕ) (x : ℝ) :
    (ClockFace.unit 0).digit n (Int.fract x) = true ↔ Odd ⌊2^(n+1) * x⌋ := by
  rw [ClockFace.digit_eq_true, ClockFace.step, ClockFace.unit_width,
    ClockFace.unit_lo, sub_zero, div_div_eq_mul_div, div_one, mul_comm _ (2^(n+1):ℝ)]
  have : 2^(n+1)*Int.fract x =
      2^(n+1)*x - (↑(2*(2^n*⌊x⌋) : ℤ) : ℝ) := by
    push_cast
    rw [Int.fract, pow_succ]
    ring
  rw [this, Int.floor_sub_intCast]
  rw [Int.odd_iff, Int.odd_iff]
  omega

def frac (f : Aff) : S.Meter where
  value s := Int.fract (f s)
  face := .unit 0
  stripe n := S.strobe (f.scale (2^(n+1)))
  reads _ := S.read_strobe _
  fits _ _ := by
    rw [ClockFace.frame, ClockFace.unit_lo, ClockFace.unit_hi, zero_add]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  mem n t ht := by
    rw [digit_frac, ← f.scale_apply]
    exact and_iff_right (S.timing t ht)

end Slot
end BSD.P4.OpenPort.Pose

end OAI.NumberTheory.BirchSwinnertonDyer
