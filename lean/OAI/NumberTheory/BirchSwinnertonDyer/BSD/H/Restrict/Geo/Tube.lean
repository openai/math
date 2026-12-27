module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Masks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Tiles

/-!
# Combinatorics of piles and keys
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

namespace Mesh

variable [LinearOrder ι] [Fintype ι]

/-- A pile of sites, tagged by low labels. Its join will appear
at an intermediate stage of scheduling. We fill each line (label
and column) in age order. -/
abbrev Pile (M : Mesh r) (i : WithBot ι) := Finset (Label r i × M.Site i)

/-- A single step during normal (non-bypass) operation is specified
by a key and a site. -/
structure Key (M : Mesh r) (i : WithBot ι) where
  label : Label r i
  before : M.Pile i

/-- Command at a site: active key or `none` for bypass. -/
abbrev Cmd (M : Mesh r) (i : WithBot ι) := Option (M.Key i)

variable {M : Mesh r} {i : WithBot ι}

/-- Tag a set of sites. -/
def tag (l : Label r i) (T : Finset (M.Site i)) : M.Pile i := {l} ×ˢ T

lemma mem_tag {l l' : Label r i} {T : Finset (M.Site i)} {z} :
    (l',z) ∈ tag l T ↔ l' = l ∧ z ∈ T := by simp only [tag,mem_product,mem_singleton]

lemma tag_ne {l l' : Label r i} {T T' : Finset (M.Site i)} (h : l ≠ l') :
    Disjoint (tag l T) (tag l' T') := by
  rw [disjoint_left]
  rintro ⟨_,_⟩ ha hb
  exact h ((mem_tag.mp ha).1.symm.trans (mem_tag.mp hb).1)

lemma tag_subset {T T' : Finset (M.Site i)} (l) (h : T ⊆ T') :
    tag l T ⊆ tag l T' := by
  rintro ⟨_,_⟩ hx
  rw [mem_tag] at hx ⊢
  exact ⟨hx.1,h hx.2⟩

/-- Earlier by age in the same column. -/
def First (z z' : M.Site i) : Prop := z.1 = z'.1 ∧ z.2 < z'.2

/-- Closed toward younger ages. -/
def Early (T : Finset (M.Site i)) : Prop := ∀ ⦃z z'⦄, z' ∈ T → First z z' → z ∈ T

lemma early_univ : Early (univ : Finset (M.Site i)) :=
  fun _ _ _ _ ↦ mem_univ _

lemma First.ne {z z' : M.Site i} (h : First z z') : z ≠ z' :=
  fun e ↦ h.2.ne (congrArg Prod.snd e)

namespace Pile

def Down (P : M.Pile i) : Prop :=
  ∀ ⦃l z z'⦄, (l,z') ∈ P → First z z' → (l,z) ∈ P

def mass (P : M.Pile i) (s : Stage r) := M.area s i * P.card

structure OK (P : M.Pile i) (s : Stage r) : Prop where
  down : P.Down
  mass : P.mass s ≤ 1

variable {P Q : M.Pile i}

lemma Down.union (h : P.Down) (k : Q.Down) :
    Down (P ∪ Q) := by
  intro l z z' hx f; rw [mem_union] at hx ⊢
  exact hx.imp (h · f) (k · f)

lemma down_tag {T : Finset (M.Site i)} (l) (h : Early T) :
    (tag l T).Down := by
  intro _ _ _ hx f; rw [mem_tag] at hx ⊢; exact ⟨hx.1,h hx.2 f⟩

lemma down_biUnion {α : Type} {F : Finset α} {A : α → M.Pile i}
    (h : ∀ x ∈ F, (A x).Down) : Down (F.biUnion A) := by
  intro _ _ _ hx f
  obtain ⟨x,m,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨x,m,h x m hx f⟩

variable (s : Stage r)

lemma mass_mono (h : P ⊆ Q) : P.mass s ≤ Q.mass s :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h)) (M.area_pos ..).le

lemma mass_tag (T : Finset (M.Site i)) (l) :
    (tag l T).mass s = M.area s i * T.card := by
  simp only [mass,tag,card_product,card_singleton,one_mul]

lemma mass_union (h : Disjoint P Q) :
    mass (P ∪ Q) s = P.mass s + Q.mass s := by
  simp only [mass, card_union_of_disjoint h,Nat.cast_add,mul_add]

lemma mass_union_le (P Q : M.Pile i) :
    mass (P ∪ Q) s ≤ P.mass s + Q.mass s := by
  rw [mass,mass,mass,← mul_add, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_union_le ..)) (M.area_pos ..).le

lemma mass_biUnion {α : Type} {F : Finset α} {A : α → M.Pile i}
    (h : (F : Set α).PairwiseDisjoint A) :
    mass (F.biUnion A) s = ∑ x ∈ F, (A x).mass s := by
  simp [mass, card_biUnion h,mul_sum]

lemma OK.sub {s} (h : P.OK s) (le : Q ⊆ P) (d : Q.Down) : Q.OK s :=
  ⟨d,(mass_mono s le).trans h.mass⟩

end Pile

namespace Key

def through (k : M.Key i) (z : M.Site i) : M.Pile i :=
  insert (k.label,z) k.before

structure OK (k : M.Key i) (s : Stage r) (z : M.Site i) : Prop where
  down : k.before.Down
  first (w : M.Site i) : First w z → (k.label,w) ∈ k.before
  new : (k.label,z) ∉ k.before
  fits : (k.through z).mass s ≤ 1

lemma through_sub {k : M.Key i} {P : M.Pile i} {z}
    (h : k.before ⊆ P) (hz : (k.label,z) ∈ P) : k.through z ⊆ P :=
  insert_subset hz h

variable {k : M.Key i} {s : Stage r} {z}

lemma OK.through (h : k.OK s z) : (k.through z).OK s := by
  refine ⟨?_,h.fits⟩
  intro l w w' m f
  rw [Key.through,mem_insert] at m ⊢
  right
  rcases m with eq|m
  · cases eq; exact h.first _ f
  exact h.down m f

lemma OK.before (h : k.OK s z) : k.before.OK s :=
  h.through.sub (subset_insert ..) h.down

lemma OK.mass (h : k.OK s z) :
    (k.through z).mass s = k.before.mass s + M.area s i := by
  rw [Key.through, Pile.mass, Pile.mass,card_insert_of_notMem h.new]
  push_cast
  ring

end Key

namespace Cmd

def OK (c : M.Cmd i) (s : Stage r) (z : M.Site i) : Prop :=
  c.elim (i ≠ ⊥) (fun k ↦ k.OK s z)

/-- Separation of steps in a common schedule. -/
def Apart (c c' : M.Cmd i) (z z' : M.Site i) : Prop :=
  match c,c' with
  | none, none => z ≠ z'
  | some k, some k' =>
    k.through z ⊆ k'.before ∨ k'.through z' ⊆ k.before
  | _,_ => False

lemma Apart.symm {c c' : M.Cmd i} {z z'} (h : Apart c c' z z') : Apart c' c z' z := by
  cases c <;> cases c'
  · exact Ne.symm h
  · exact h
  · exact h
  · exact Or.symm h

end Cmd

/-! ## Age ranges

We work in relative arithmetic depth, and actual positive
depth (reversed for bypass). -/

/-- Scale converting normalized ages to depth values. -/
def extent (s : Stage r) : WithBot ι → ℝ :=
  WithBot.recBotCoe 1 (fun i ↦ s.v i)

variable (M)

omit [LinearOrder ι] [Fintype ι] in
lemma extent_bot (s : Stage r) : extent s ⊥ = 1 := rfl

omit [LinearOrder ι] [Fintype ι] in
lemma extent_coe (s : Stage r) (i : ι) : extent s i = s.v i := rfl

include M in
lemma extent_pos (s : Stage r) (i) : 0 < extent s i := by
  cases i
  · exact zero_lt_one
  · rw [extent_coe]; exact M.ok.v_pos ..

include M in
lemma extent_le (s : Stage r) (i) : extent s i ≤ 1 := by
  cases i
  · exact le_rfl
  · rw [extent_coe]; exact (M.ok.v_le ..).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)

variable {M}
namespace Cmd

def lo (c : M.Cmd i) (s : Stage r) (z : M.Site i) :=
  c.elim (1 - M.upper z.2 * extent s i) (fun _ ↦ M.lower z.2 * extent s i)

def hi (c : M.Cmd i) (s : Stage r) (z : M.Site i) :=
  c.elim (1 - M.lower z.2 * extent s i) (fun _ ↦ M.upper z.2 * extent s i)

variable (c : M.Cmd i) (s : Stage r) (z : M.Site i)

lemma diff : c.hi s z - c.lo s z = M.step * extent s i := by
  cases c <;> simp only [hi,lo,Option.elim_none,Option.elim_some,upper] <;> ring

lemma le : c.lo s z ≤ c.hi s z := by
  rw [← sub_nonneg,diff]
  exact mul_nonneg M.step_pos.le (M.extent_pos ..).le

lemma nonneg : 0 ≤ c.lo s z := by
  cases c
  · exact sub_nonneg.mpr
      ((mul_le_of_le_one_left (M.extent_pos ..).le (M.upper_le _)).trans (M.extent_le ..))
  · exact mul_nonneg (M.lower_nonneg _) (M.extent_pos ..).le

lemma unit : c.hi s z ≤ 1 := by
  cases c
  · exact sub_le_self _ (mul_nonneg (M.lower_nonneg _) (M.extent_pos ..).le)
  · exact (mul_le_of_le_one_left (M.extent_pos ..).le (M.upper_le _)).trans (M.extent_le ..)

end Cmd
end Mesh
end BSD.H.Restrict.Geo

/-!
# Actual column boxes
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-- Horizontal span `S` around a nominal position in specified width
units `w`, and actual depth `d`. Totalized. -/
def tube (r : Round ι) (a : Label r ⊥) (S : Span) (d w : ℝ) : FreqBox :=
  let x := r.nominal a + S.lo * w
  let y := r.nominal a + S.hi * w
  if h : x < y ∧ y-x ≤ 0.54 ∧ 0 < d then ⟨x,y,d,h.1,h.2.1,h.2.2⟩ else dummy

lemma tube_congr (a : Label r ⊥) {S T : Span} {d d' w w' : ℝ}
    (l : S.lo * w = T.lo * w') (h : S.hi * w = T.hi * w') (e : d = d') :
    tube r a S d w = tube r a T d' w' := by
  simp only [tube,l,h,e]

def region (s : Stage r) (a : Label r ⊥) (S : Span) (t : ℝ) :=
  tube r a S (s.h*t) s.ℓ

/-! ## Valid normalized shapes -/

structure Fits (S : Span) : Prop where
  left : -1 ≤ S.lo
  right : S.hi ≤ 1
  len : 0 < S.len

variable [LinearOrder ι] [Fintype ι] (M : Mesh r)
namespace Mesh

lemma Valid.fits {M : Mesh r} {S} (h : M.Valid S) (hl : 0 < S.len) : Fits S :=
  ⟨h.left,h.right,hl⟩

lemma slot_fits (c) : Fits (M.slot c) :=
  ⟨M.slot_left c,M.slot_right c, by rw [Span.len,M.slot_len]; exact M.step_pos⟩

variable (s : Stage r)

/-- Column of a site. -/
def column (a : Label r ⊥) (c : M.Col ⊥) := region s a (M.slot c) 1

/-- Box of a sampled witness. -/
def band (s : Stage r) (a : Label r ⊥) (b : r.Bin) (c : r.Cell) :=
  region s a (strip r b c) 1

/-- Physical placement and usability. -/
structure Placed (s : Stage r) (a : Label r ⊥) (B : FreqBox) (S : Span) (t : ℝ) : Prop where
  x : B.x = r.nominal a + S.lo * s.ℓ
  y : B.y = r.nominal a + S.hi * s.ℓ
  h : B.h = s.h * t
  usable : B.μ ≤ r.W

include M in
lemma region_placed (a : Label r ⊥) {S} (hs : Fits S) {t} (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    Placed s a (region s a S t) S t := by
  have pos := mul_pos s.h_pos ht.1
  have lenpos := mul_pos hs.len s.ℓ_pos
  have max := mul_le_mul_of_nonneg_right (show S.len ≤ 2 by
    unfold Span.len; linarith [hs.left,hs.right]) s.ℓ_pos.le
  have len : (r.nominal a + S.hi*s.ℓ) - (r.nominal a + S.lo*s.ℓ) = S.len*s.ℓ := by
    unfold Span.len; ring
  dsimp only [region,tube]
  rw [_root_.dite_eq_left ⟨by linarith,by linarith [M.ok.ℓ_small s],pos⟩]
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [FreqBox.μ,FreqBox.len,len]
  exact (mul_le_mul (mul_le_of_le_one_right s.h_pos.le ht.2) max lenpos.le s.h_pos.le).trans
    (M.ok.h_mul s)

lemma column_placed (a c) : Placed s a (M.column s a c) (M.slot c) 1 :=
  M.region_placed s a (M.slot_fits c) ⟨zero_lt_one,le_rfl⟩

include M in
lemma band_placed (a b c) : Placed s a (band s a b c) (strip r b c) 1 :=
  M.region_placed s a ((M.strip_valid b c).fits (by rw [strip_len]; norm_num))
    ⟨zero_lt_one,le_rfl⟩

omit [LinearOrder ι] [Fintype ι] in
lemma Placed.len {s : Stage r} {a B S t} (h : Placed s a B S t) :
    B.len = S.len * s.ℓ := by
  rw [FreqBox.len,h.x,h.y,Span.len]
  ring

omit [LinearOrder ι] [Fintype ι] in
lemma Placed.le {s : Stage r} {a B B' S T t t'}
    (h : Placed s a B S t) (h' : Placed s a B' T t') (hS : S ≤ T) (ht : t ≤ t') :
    B ≤ B' := by
  rw [FreqBox.le_iff, FreqBox.band_subset, h.x,h.y,h.h,h'.x,h'.y,h'.h]
  exact ⟨⟨by gcongr; exact s.ℓ_pos.le; exact hS.1,
          by gcongr; exact s.ℓ_pos.le; exact hS.2⟩,
         mul_le_mul_of_nonneg_left ht s.h_pos.le⟩

omit [LinearOrder ι] [Fintype ι] in
lemma Placed.μ {s : Stage r} {a B S t} (h : Placed s a B S t) :
    B.μ * r.tint / r.W = s.v ⊥ * S.len * t := by
  rw [FreqBox.μ,h.h,h.len,s.v_bot]
  ring

lemma column_μ (a c) :
    (M.column s a c).μ * r.tint / r.W = s.v ⊥ * M.step := by
  rw [(M.column_placed s a c).μ, Span.len,M.slot_len,mul_one]

lemma column_band {z b c} (a) (hz : z ∈ M.cols ⊥ (strip r b c)) :
    M.column s a z ≤ band s a b c :=
  (M.column_placed s a z).le (M.band_placed ..) (M.mem_cols.mp hz) le_rfl

lemma column_disjoint :
    Pairwise (fun x y : Label r ⊥ × M.Col ⊥ ↦
      Disjoint (M.column s x.1 x.2).band (M.column s y.1 y.2).band) := by
  have key {a a' : Label r ⊥} {c c'}
      (h : a < a' ∨ (a = a' ∧ c < c')) :
      (M.column s a c).y ≤ (M.column s a' c').x := by
    rw [(M.column_placed ..).x,(M.column_placed ..).y]
    rcases h with h|⟨rfl,h⟩
    · have lo := mul_le_mul_of_nonneg_right (M.slot_left c') s.ℓ_pos.le
      have hi := mul_le_mul_of_nonneg_right (M.slot_right c) s.ℓ_pos.le
      linarith [r.nominal_sep h, M.ok.ℓ_small s]
    · gcongr
      · exact s.ℓ_pos.le
      · exact M.slot_sep h
  rintro ⟨a,c⟩ ⟨a',c'⟩ h
  rw [FreqBox.band_disjoint]
  rcases lt_trichotomy a a' with h|rfl|h
  · exact Or.inl (key (.inl h))
  · have ne : c ≠ c' := fun e ↦ h (Prod.ext rfl e)
    exact (lt_or_gt_of_ne ne).imp (fun l ↦ key (.inr ⟨rfl,l⟩)) (fun l ↦ key (.inr ⟨rfl,l⟩))
  · exact Or.inr (key (.inl h))

omit [LinearOrder ι] [Fintype ι] in
lemma mini_region (a j t) :
    region s a (mini s j) (probeDepth s ⊥ j t) =
      tube r a (window r j.bin) (j.depth ⊥ t) j.width := by
  apply tube_congr
  · simp [mini,mul_assoc,s.ℓ_pos.ne']
  · simp [mini,mul_assoc,s.ℓ_pos.ne']
  · rw [show probeDepth s ⊥ j t = j.depth ⊥ t / s.h from rfl,
      mul_div_cancel₀ _ s.h_pos.ne']

lemma column_congr {t : Stage r} (h : s.face ⊥ = t.face ⊥) :
    M.column s = M.column t := by
  unfold column region Stage.h Stage.ℓ Stage.depth Stage.turn
  rw [h]

end Mesh
end BSD.H.Restrict.Geo

/-!
# Stacking prefixes at a positive axis
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

variable [LinearOrder ι] [Fintype ι] {I : Ink ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Venue r I X}

namespace Slab.Good
variable {S : Slab I X} (hS : S.Good V) {i : ι}
include hS

/-- If a stack of prefixes fills the axis, their join is the roof. -/
lemma fill (hb : S.frame.Blank i)
    (d : Option (Label r i) → ℝ)
    (hd : ∀ a, d a ∈ Set.Icc (0:ℝ) 1) (full : ∑ a, d a = 1) :
    (⨆ a, S.frame.cut V i a (d a)) = S.frame.roof V := by
  apply eq_of_le_of_size_eq (iSup_le (fun a ↦ hS.frame.cut_le hb a (hd a)))
  let F a := S.frame.step V i a 0 (d a)
  have hF (a) : (F a).Good V := hS.frame.step i a le_rfl (hd a).1 (hd a).2
  have hi (a) : (F a).hi i = d a := Function.update_self ..
  have pa (a) : (F a).P i = V.paint i a := Function.update_self ..
  have h := V.good.jacket_axis_indep V.tint hS.frame.usable i univ
    (fun a ↦ (F a).P) (fun a ↦ (F a).hi)
    (fun a _ ↦ (hF a).high)
    (fun c hc ↦ by simp only [pa]; exact (V.inj hc i).injOn)
    (by simp only [hi]; exact full.le)
  change size (⨆ a ∈ univ, S.frame.cut V i a (d a)) = ∑ a, size (S.frame.cut V i a (d a)) at h
  simp only [mem_univ, iSup_true] at h
  rw [h, sum_congr rfl (fun a _ ↦ hS.frame.cut_size hb a (hd a)), ← mul_sum, full, mul_one]

lemma cut_one (hb : S.frame.Blank i) (a) :
    S.frame.cut V i a 1 = S.frame.roof V :=
  eq_of_le_of_size_eq (hS.frame.cut_le hb a ⟨zero_le_one,le_rfl⟩)
    ((hS.frame.cut_size hb a ⟨zero_le_one,le_rfl⟩).trans (mul_one _))

variable [CompleteSpace X]

/-- Adding one prefix, if the rim is absorbed, costs at most
the slice volume. -/
lemma cost (hb : S.frame.Blank i) (a) {l u} (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1)
    {x} (hx : S.base ≤ x) (hc : S.frame.cut V i a l ≤ x) :
    size (x ⊔ S.frame.cut V i a u) - size x ≤ S.len * (u-l) := by
  have f := hS.frame.step i a hl h hu
  have b : (S.frame.step V i a l u).rim V ≤ x ⊓ S.frame.cut V i a u :=
    le_inf ((hS.frame.rim_step hb a hl h hu).trans (sup_le (hS.rim.trans hx) hc))
      f.rim_le
  have e := f.volume
  rw [Frame.step_roof, Frame.step_vol hb] at e
  rw [hS.len]
  linarith [size_inf_add_size_sup x (S.frame.cut V i a u), size_mono b]

lemma cost_one (hb : S.frame.Blank i) (a) {u} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {x} (hx : S.base ≤ x) :
    size (x ⊔ S.frame.cut V i a u) - size x ≤ S.len * u := by
  simpa using hS.cost hb a le_rfl hu.1 hu.2 hx (by rw [hS.frame.cut_zero]; exact bot_le)

/-- Exact growth from a single prefix after projection. -/
lemma single (hb : S.frame.Blank i) (a) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    size (S.base ⊔ S.frame.cut V i a u) - size S.base = S.len * u := by
  have low := hS.cost hb a hu.1 hu.2 le_rfl le_sup_left le_sup_right
  rw [hS.cut_one hb, sup_assoc, sup_eq_right.mpr (hS.frame.cut_le hb a hu), ← hS.tip] at low
  apply le_antisymm (hS.cost_one hb a hu le_rfl)
  have : S.len = size S.tip - size S.base := rfl
  linarith

lemma cost_sum (hb : S.frame.Blank i)
    (d : Label r i → ℝ) (hd : ∀ a, d a ∈ Set.Icc (0:ℝ) 1)
    (s : Finset (Label r i)) :
    size (S.base ⊔ ⨆ a ∈ s, S.frame.cut V i (some a) (d a)) - size S.base ≤
      S.len * ∑ a ∈ s, d a := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [← Finset.sup_eq_iSup, Finset.sup_insert, Finset.sup_eq_iSup,
      sup_comm (S.frame.cut ..), ← sup_assoc, sum_insert ha]
    linarith [hS.cost_one hb (some a) (hd a) (le_sup_left (b:=
      ⨆ b ∈ s, S.frame.cut V i (some b) (d b)))]

/-- Exact growth from stacking prefixes on distinct low labels.
We complete the stack using the high paint. -/
lemma stack (hb : S.frame.Blank i)
    (d : Label r i → ℝ) (hd : ∀ a, d a ∈ Set.Icc (0:ℝ) 1)
    (le : ∑ a, d a ≤ 1) :
    size (S.base ⊔ ⨆ a, S.frame.cut V i (some a) (d a)) - size S.base =
      S.len * ∑ a, d a := by
  apply le_antisymm
  · simpa using hS.cost_sum hb d hd univ
  let t := 1 - ∑ a, d a
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr le, sub_le_self _ (sum_nonneg fun a _ ↦ (hd a).1)⟩
  have f := hS.fill hb (fun a ↦ a.elim t d)
    (by rintro (_|a); exact ht; exact hd a)
    (by rw [Fintype.sum_option]; exact sub_add_cancel ..)
  rw [iSup_option] at f
  have x := hS.cost_one hb none ht
    (le_sup_left (b:= ⨆ a, S.frame.cut V i (some a) (d a)))
  simp only [Option.elim_none,Option.elim_some] at f
  rw [sup_assoc, sup_comm _ (S.frame.cut V i none t), f, ← hS.tip] at x
  unfold t at x
  have : S.len = size S.tip - size S.base := rfl
  linarith

end Slab.Good

/-! ## Prefixes at the arithmetic axis -/
namespace Venue
variable (V : Venue r I X)

/-- Starting a frame from a column. -/
def baseFrame (B : FreqBox) (l u : ℝ) : Frame I :=
  (Frame.full B (fun i ↦ V.paint i none)).slice ⊥ l u

/-- Column prefix at relative depth. -/
def ray (B : FreqBox) (u : ℝ) : X :=
  (V.baseFrame B 0 u).roof V

lemma baseFrame_vol (B l u) :
    (V.baseFrame B l u).vol V = size (V.g.pad V.tint B) * (u-l) := by
  rw [baseFrame,Frame.slice_vol (by exact ⟨rfl,rfl⟩), Frame.full_vol]

variable {B : FreqBox}

lemma baseFrame_good (hB : B.μ ≤ r.W) {l u} (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1) :
    (V.baseFrame B l u).Good V :=
  (Frame.full_good hB).slice ⊥ hl h hu

lemma baseFrame_lower (B l u) : (V.baseFrame B l u).lower V ⊥ = V.ray B l := by
  simp [Frame.lower,Frame.edge,baseFrame,ray,Frame.slice,Frame.roof]

lemma baseFrame_rim (hB : B.μ ≤ r.W) {l u} (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1) :
    (V.baseFrame B l u).rim V ≤ V.ray B l := by
  apply iSup_le; intro i
  obtain rfl|ne := eq_or_ne i ⊥
  · rw [V.baseFrame_lower]
  · rw [(V.baseFrame_good hB hl h hu).lower_zero (Function.update_of_ne ne _ _)]
    exact bot_le

lemma ray_mono (hB : B.μ ≤ r.W) {l u} (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1) :
    V.ray B l ≤ V.ray B u :=
  V.good.jacket_le (by rfl) le_rfl hB
    (V.baseFrame_good hB le_rfl hl (h.trans hu)).high.1 (Function.update_mono h)
    (V.baseFrame_good hB le_rfl (hl.trans h) hu).one (by intro; intros; rfl)

lemma ray_zero (hB : B.μ ≤ r.W) : V.ray B 0 = ⊥ := by
  rw [← V.baseFrame_lower B 0 0]
  exact (V.baseFrame_good hB le_rfl le_rfl zero_le_one).lower_zero (by simp [baseFrame,Frame.slice])

lemma ray_of_pos (hB : B.μ ≤ r.W) {u} (hp : 0 < u) (hu : u ≤ 1) :
    V.ray B u = V.g.pad V.tint (B.resize (B.h * u) (mul_pos B.pos hp)) := by
  have h : 0 < (V.baseFrame B 0 u).hi ⊥ := by simpa [baseFrame,Frame.slice]
  rw [ray, Frame.roof, V.g.jacket_of_pos _ _ _ h]
  simp only [baseFrame, Frame.slice, Frame.full, Function.update_self,
    Function.update_of_ne WithBot.coe_ne_bot]
  exact V.good.patch_one _ ((FreqBox.μ_mono ((B.resize_le_self _).mpr
    (mul_le_of_le_one_right B.pos.le hu))).trans hB) _

private lemma capsule (hB : B.μ ≤ r.W) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ t, ∃ A : FreqBox, A ≤ B ∧ V.ray B u = V.g.pad t A ∧
      A.μ * I.frac t = B.μ * r.tint * u := by
  obtain e|hp := hu.1.eq_or_lt
  · subst u
    exact ⟨∅,B,le_rfl, by simp [Layout.pad,V.ray_zero hB], by simp [Ink.frac]⟩
  · refine ⟨_,_,?_,V.ray_of_pos hB hp hu.2,?_⟩
    · exact (B.resize_le_self _).mpr (mul_le_of_le_one_right B.pos.le hu.2)
    · simp only [FreqBox.μ,FreqBox.resize_h,FreqBox.resize_len,V.tint_eq]
      ring

lemma ray_stack {J : Type} [Fintype J] (C : J → FreqBox) (u : J → ℝ)
    (hC : ∀ j, (C j).μ ≤ r.W)
    (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1)
    (hd : Pairwise (fun i j ↦ Disjoint (C i).band (C j).band))
    (le : (∑ j, (C j).μ * r.tint * u j / r.W) ≤ 1) :
    size (⨆ j, V.ray (C j) (u j)) =
      size (⊤:X) * ∑ j, (C j).μ * r.tint * u j / r.W := by
  choose t A sub eq ar using fun j ↦ V.capsule (hC j) (hu j)
  have use (j) := (FreqBox.μ_mono (sub j)).trans (hC j)
  rw [← Finset.sum_div, div_le_one V.good.pos] at le
  have indep := V.good.pad_indep univ t A (fun j _ ↦ use j)
    (fun i _ j _ h ↦ (hd h).mono (sub i).1 (sub j).1)
    (by simpa only [ar])
  simp only [mem_univ,iSup_true] at indep
  simp_rw [eq]
  rw [indep,mul_sum]
  apply sum_congr rfl; intro j _
  rw [V.good.pad_size _ (use j),ar]
  ring

end Venue
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
