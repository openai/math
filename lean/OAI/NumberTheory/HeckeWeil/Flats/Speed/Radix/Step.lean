module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Local
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Repair
import OAI.Logic.Equiv.ApplyEq

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

@[oom_inline] abbrev Slots (B b : ℕ) := Fin B × Fin b

/-- Slot layout and mixer. -/
structure Frame (t b B m n : ℕ) where
  /-- Address interpreted as digit (bucket) plus sub-address. -/
  split : Fin n ≃ Slots t m
  high : Monotone fun i => (split i).1
  /-- Reading the split: free for binary arities. -/
  split_cost : Gates (fun i => split i) 0
  /-- Interpret row slots as bucket slots. -/
  place : Slots B b ≃ Slots t m
  /-- Which bucket for each index in row. -/
  color : Fin b → Fin t
  sorted : Monotone color
  place_color (p) : (place p).1 = color p.2
  /-- Fixed mixing permutation between sorts (pullback). -/
  weave : Equiv.Perm (Slots B b)
  mixing : Mixer t weave

variable {t b B m n w : ℕ}

private lemma high_split (t m : ℕ) :
    Monotone (fun i : Fin (t * m) => (finProdFinEquiv.symm i).1) := by
  intro i j h
  exact Nat.div_le_div_right h

private lemma split_cost (t m : ℕ) (pm : 0 < m) (hm : Binary m) :
    Gates (fun i : Fin (t * m) => finProdFinEquiv.symm i) 0 := by
  obtain ⟨k, rfl⟩ := hm.resolve_left pm.ne'
  change Gates (fun i : Fin (t * 2 ^ k) =>
    ((⟨i.val / 2 ^ k, i.divNat.isLt⟩ : Fin t), (⟨i.val % 2 ^ k, i.modNat.isLt⟩ : Fin (2 ^ k)))) _
  wire; oom

/-- Row layout: `s` consecutive slots per bucket. -/
lemma frame {s : ℕ} (ht : 256 ≤ t) (hb : b = t ^ 128) (pb : b = t * s)
    (hB : 0 < B) (hm : m = B * s) (bm : Binary m) (hn : n = t * m) :
    Nonempty (Frame t b B m n) := by
  subst n; subst m
  rw [pb] at hb ⊢
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  obtain ⟨σ, hσ⟩ := mixer (I := Fin B) ht hb
  let swap : (Fin B × Slots t s) ≃ (Fin t × Slots B s) :=
    ⟨(fun x => (x.2.1, x.1, x.2.2)), (fun x => (x.2.1, x.1, x.2.2)), fun _ => rfl, fun _ => rfl⟩
  exact ⟨{
    split := finProdFinEquiv.symm
    high := high_split _ _
    split_cost := split_cost _ _ (by oom [hb]) bm
    place := (Equiv.prodCongr (.refl _) finProdFinEquiv.symm).trans
      (swap.trans (Equiv.prodCongr (.refl _) finProdFinEquiv))
    color := fun i => (finProdFinEquiv.symm i).1
    sorted := high_split _ _
    place_color := fun _ => rfl
    weave := σ
    mixing := hσ }⟩

namespace Frame
variable (f : Frame t b B m n)

def readKey (x : Fin n) := f.split x

@[wire_rule] lemma read_gates : Gates f.readKey 0 := f.split_cost

/-- Bucket from a record's address field. -/
@[wire_rule] def key (x : Rec n w) := (f.readKey x.1).1

/-- Source records in row layout. -/
@[wire_rule] def input (c : Call n w) : Rows B b n w :=
  fun p =>
    let i := f.split.symm (f.place p)
    (c.dst i, c.src i)

/-- Required records in bucket layout. -/
def target (c : Call n w) : Slots t m → Rec n w :=
  fun p => (f.split.symm p, c.tgt (f.split.symm p))

/-- Validity as equality of record bags. -/
lemma valid_iff (c : Call n w) : c.Valid ↔ Same (f.input c) (f.target c) := by
  suffices h : c.Valid ↔ Same (fun i => (c.dst i, c.src i)) (fun i => (i, c.tgt i)) by
    have inEq : Same (f.input c) _ := Same.pull (fun i => (c.dst i, c.src i))
      (f.place.trans f.split.symm)
    have targEq : Same (f.target c) _ := Same.pull (fun i => (i, c.tgt i)) f.split.symm
    exact h.trans ⟨fun s => inEq.trans (s.trans targEq.symm), fun s =>
      inEq.symm.trans (s.trans targEq)⟩
  constructor
  · exact fun v => ⟨Equiv.ofBijective _ v.1, fun i => Prod.ext rfl (v.2 i).symm⟩
  · rintro ⟨e, g⟩
    have d : c.dst = ⇑e := funext fun i => congrArg Prod.fst (g i)
    unfold Call.Valid; rw [d]
    exact ⟨e.bijective, fun i => congrArg Prod.snd (g i).symm⟩

lemma key_target (c : Call n w) (p) : f.key (f.target c p) = p.1 :=
  congrArg Prod.fst (f.split.apply_symm_apply p)

lemma want_same (c : Call n w) :
    Same (fun p => f.key (f.target c p)) (fun p : Slots B b => f.color p.2) :=
  Same.symm ⟨f.place, fun p => (f.place_color p).symm.trans (f.key_target c _).symm⟩

section Child
variable (c : Call n w) (z : Slots t m → Rec n w)

/-- One child call for each leading digit. -/
@[wire_rule] def child (i : Fin t) : Call m w :=
  ⟨(fun j => (f.readKey (z (i, j)).1).2),
    (fun j => (z (i, j)).2),
    (fun j => c.tgt (f.split.symm (i, j)))⟩

/-- Bucket check. -/
@[wire_rule] def buck := ∀ p, f.key (z p) = p.1

/-- If buckets check out, child validity means the right records are present. -/
lemma child_iff (ok : f.buck z) :
    (∀ i, (f.child c z i).Valid) ↔ Same z (f.target c) := by
  let d i := (f.child c z i).dst
  constructor
  · intro good
    refine Same.row (fun i => ⟨Equiv.ofBijective (d i) (good i).1, fun j => Prod.ext ?_ ?_⟩)
    · change (z (i, j)).1 = f.split.symm (i, d i j)
      exact f.split.apply_eq_iff_eq_symm.mp (Prod.ext (ok _) rfl)
    · exact ((good i).2 j).symm
  · rintro ⟨e, r⟩
    intro i
    have eij j : e (i, j) = (i, d i j) := by
      suffices e (i, j) = f.split (z (i, j)).1 from this.trans (Prod.ext (ok _) rfl)
      rw [r]; exact (f.split.apply_symm_apply _).symm
    constructor
    · refine Finite.injective_iff_bijective.mp (fun j k eq => ?_)
      change d i j = d i k at eq
      have g : e (i, j) = e (i, k) := by rw [eij, eij, eq]
      exact congrArg Prod.snd (e.injective g)
    · intro j
      have h := r (i, j)
      rw [eij] at h
      exact congrArg Prod.snd h.symm

end Child

/-- Two tables for the two row sorts. -/
@[oom_inline] abbrev Witness (B b n w : ℕ) :=
  Table B b n w × Table B b n w

/-- Apply mixing permutation. -/
@[wire_rule] def woven (s : Table B b n w) (p : Slots B b) :=
  s.1 (f.weave p)

def first (c : Call n w) := Local.sort (f.input c)

def second (c : Call n w) := Local.sort (f.woven (f.first c))

/-- True tables. -/
def witness (c : Call n w) : Witness B b n w := (f.first c, f.second c)

lemma second_same (c : Call n w) : Same (f.second c).1 (f.input c) :=
  (Local.same _).trans
    ((Same.pull (f.first c).1 f.weave).trans (Local.same _))

lemma sorted_key (x : Rows B b n w) :
    Sorted (fun p => f.key ((Local.sort x).1 p)) :=
  fun i => f.high.comp (Local.sorted x i)

/-- Repair sparse bucket mistakes and read out buckets. -/
def correct (y : Rows B b n w) : Slots t m → Rec n w :=
  let z := repair (Nat.card (Slots B b) / t ^ 8)
    (fun p => f.color p.2) (fun p => f.key (y p)) y
  fun p => z (f.place.symm p)

lemma correct_same (y : Rows B b n w) : Same (f.correct y) y :=
  (Same.pull _ f.place.symm).trans
    (repair_same (Nat.card (Slots B b) / t ^ 8)
      (fun p : Slots B b => f.color p.2) (fun p => f.key (y p)) y)

/-- For valid call, bucket populations are correct and the mixer
gives sparse mistakes, so repair works. -/
lemma buck_correct (c : Call n w) (h : c.Valid) :
    f.buck (f.correct (f.second c).1) := by
  have s := (((f.second_same c).trans ((f.valid_iff _).mp h)).map f.key).trans (f.want_same c)
  have err : pop (fun p => f.key ((f.second c).1 p) ≠ f.color p.2) ≤
      Nat.card (Slots B b) / t ^ 8 :=
    f.mixing (f.sorted_key (f.input c)) (f.sorted_key _) f.sorted
      (fun i => (Local.row (f.woven (f.first c)) i).map f.key) s
  intro p
  exact (repair_ok _ _ _ _ s err (f.place.symm p)).trans
    ((f.place_color _).symm.trans (congrArg Prod.fst (f.place.apply_symm_apply p)))

/-- Having used correct tables, it remains to check buckets and child calls. -/
lemma buckets_iff (c : Call n w) :
    let z := f.correct (f.second c).1
    f.buck z ∧ (∀ i, (f.child c z i).Valid) ↔ c.Valid := by
  have s := (f.correct_same _).trans (f.second_same c)
  constructor
  · rintro ⟨b, v⟩
    exact (f.valid_iff c).mpr (s.symm.trans ((f.child_iff _ _ b).mp v))
  · intro v
    have b := f.buck_correct c v
    exact ⟨b, (f.child_iff _ _ b).mpr (s.trans ((f.valid_iff c).mp v))⟩

end Frame

section Join
variable {α : Type}

def concat (x : Fin n → α) (y : Fin m → α) : Fin (n + m) → α :=
  fun i => if h : i.val < n then x ⟨_, h⟩ else y ⟨i.val - n, by omega⟩

@[wire_rule] lemma concat_gates [Bus α] :
    Gates (fun p : (Fin n → α) × (Fin m → α) => concat p.1 p.2) 0 := by
  wire [concat]; oom

lemma concat_all {P : α → Prop} (x : Fin n → α) (y : Fin m → α) :
    (∀ i, P (concat x y i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (y i) := by
  unfold concat
  constructor
  · intro h
    constructor
    · intro i; simpa using h ⟨i, by omega⟩
    · intro i; simpa using h ⟨n + i, by omega⟩
  · rintro ⟨hx, hy⟩ i
    split
    · exact hx _
    · exact hy _

end Join

namespace Frame
variable (f : Frame t b B m n)

/-- Output ordinary check, sort calls, recursive calls. -/
def run (c : Call n w) (u : Witness B b n w) :
    Prop × (Fin (B + B) → Call b (4 * w)) × (Fin t → Call m w) :=
  let z := f.correct u.2.1
  (Local.check u.1 ∧ Local.check u.2 ∧ f.buck z,
    concat (Local.socket (f.input c) u.1) (Local.socket (f.woven u.1) u.2),
    f.child c z)

lemma run_verify (h : Nat.clog 2 n ≤ w) (c : Call n w) (u : Witness B b n w) :
    ((f.run c u).1 ∧ (∀ i, ((f.run c u).2.1 i).Valid) ∧ (∀ i, ((f.run c u).2.2 i).Valid))
      ↔ u = f.witness c ∧ c.Valid := by
  simp only [run, concat_all]
  constructor
  · obtain ⟨a, b⟩ := u
    rintro ⟨⟨h1, h2, ok⟩, ⟨v1, v2⟩, v⟩
    have ea : a = f.first c := (Local.verify _ _ h).mp ⟨h1, v1⟩
    subst a
    have eb : b = f.second c := (Local.verify _ _ h).mp ⟨h2, v2⟩
    subst b
    exact ⟨rfl, (f.buckets_iff c).mp ⟨ok, v⟩⟩
  · rintro ⟨rfl, v⟩
    obtain ⟨h1, v1⟩ := (Local.verify (f.input c) _ h).mpr rfl
    obtain ⟨h2, v2⟩ := (Local.verify (f.woven (f.first c)) _ h).mpr rfl
    obtain ⟨ok, g⟩ := (f.buckets_iff c).mpr v
    exact ⟨⟨h1, h2, ok⟩, ⟨v1, v2⟩, g⟩

private lemma correct_gates (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b)
    (hw : Nat.clog 2 n ≤ w) :
    Gates (fun y : Rows B b n w => f.correct y) (2 ^ shield 1001000 * n * w) := by
  wire [correct]
  have hc : Nat.card (Fin B × Fin b) = n := by oom
  have tn : t ≤ n := by oom
  oom [prefix_size]

lemma run_gates (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b) (hm : n = t * m) (hw : Nat.clog 2 n ≤ w) :
    Gates (fun p : Call n w × Witness B b n w => f.run p.1 p.2) (2 ^ shield 1002000 * n * w) := by
  have bn : b ≤ n := by oom
  have tn : t ≤ n := by oom
  wire [run, f.correct_gates ht hb hB hn hw]
  oom

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Frame
