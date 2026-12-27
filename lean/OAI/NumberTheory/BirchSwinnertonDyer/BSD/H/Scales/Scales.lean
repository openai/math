module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeskDefs
public import Mathlib.Logic.Function.DependsOn

/-!
# Cutting the ordered scales

`splice b s t` uses `s` below `b`, `t` from there on. `lex` decomposes
exactly as splicing two fresh lex streams (inner early).

`drop k` gives the stream beginning at slot `k`, `pad k` appends
k initial zeroes. Dropping preserves `lex` on finite-coordinate tests.

All `Eventually` statements here concern exact ultrafilters; also see
`Iterates` for passing through iterated limits either way.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Scales
open Filter Set
open scoped Topology NNReal

variable {X Y Z : Type*}

/-- `l` obtained by Fubini iteration, `inner` inside `outer`. -/
def Iterates (l : Filter X) (outer : Filter Y) (inner : Filter Z) (mk : Y → Z → X) : Prop :=
  ∀ p : X → Prop, (∀ᶠ x in l, p x) ↔ ∀ᶠ y in outer, ∀ᶠ z in inner, p (mk y z)

namespace Iterates
variable {l : Filter X} {ly : Filter Y} {lz : Filter Z} {mk : Y → Z → X}
    {W : Type*} [TopologicalSpace W] {f : X → W} {g : Y → W} {w : W}

lemma combine (h : Iterates l ly lz mk)
    (hin : ∀ᶠ y in ly, Tendsto (fun z => f (mk y z)) lz (𝓝 (g y)))
    (hout : Tendsto g ly (𝓝 w)) :
    Tendsto f l (𝓝 w) := by
  intro U hU
  apply (h _).mpr
  filter_upwards [hin, hout.eventually (eventually_mem_nhds_iff.mpr hU)] with y hy hy'
  exact hy hy'

lemma outer [RegularSpace W] [lz.NeBot] (h : Iterates l ly lz mk)
    (hall : Tendsto f l (𝓝 w))
    (hin : ∀ᶠ y in ly, Tendsto (fun z => f (mk y z)) lz (𝓝 (g y))) :
    Tendsto g ly (𝓝 w) := by
  intro U hU
  obtain ⟨T,hT,c,sub⟩ := exists_mem_nhds_isClosed_subset hU
  change ∀ᶠ y in ly, g y ∈ U
  filter_upwards [hin, (h _).mp (hall.eventually hT)] with y hy hy'
  exact sub (c.mem_of_tendsto hy hy')
end Iterates

variable {b n : ℕ}

lemma part_succ (b) :
    Iterates (part (b+1)) high (part b) (fun (r : ℝ≥0) (s : Scales) => s + Pi.single b r) := by
  intro p
  rw [part]
  rfl

lemma lex_def {p : Scales → Prop} :
    (∀ᶠ s in (lex : Filter Scales), p s) ↔
      ∀ᶠ n in (Ultrafilter.of (atTop (α := ℕ)) : Filter ℕ), ∀ᶠ s in (part n : Filter Scales), p s := Iff.rfl

/-- Filter form of `part`. -/
abbrev early (n : ℕ) : Filter Scales := part n
/-- Filter form of `lex`. -/
abbrev stream : Filter Scales := lex

/-- Scale sequence supported on first b slots. -/
def First (b : ℕ) (s : Scales) : Prop := ∀ i, b ≤ i → s i = 0

lemma zero_first (b) : First b 0 := fun _ _ => rfl

lemma First.add {s t : Scales} (h : First b s) (h' : First b t) : First b (s+t) :=
  fun i hi => by simp [h _ hi,h' _ hi]

lemma First.mono {s} (h : First b s) (le : b ≤ n) : First n s := fun i hi => h i (le.trans hi)

lemma single_first {i} (h : i < b) (x) : First b (Pi.single i x) := by
  intro j hj
  have : j ≠ i := by omega
  simp [this]

lemma eventually_first (b) : ∀ᶠ s in early b, First b s := by
  induction b with
  | zero =>
    rw [early, part]
    exact zero_first _
  | succ b ih =>
    exact (part_succ b _).mpr (.of_forall fun _ =>
      ih.mono fun _ h => (h.mono (Nat.le_succ _)).add (single_first (Nat.lt_succ_self _) _))

def drop (b : ℕ) (s : Scales) : Scales := fun i => s (b+i)

def pad (b : ℕ) (s : Scales) : Scales := fun i => if i < b then 0 else s (i-b)

def splice (b : ℕ) (s t : Scales) : Scales := fun i => if i < b then s i else t i

def clip (b : ℕ) (s : Scales) : Scales := splice b s 0

lemma clip_first (b s) : First b (clip b s) := fun _ hi => _root_.ite_eq_right (not_lt.mpr hi)

lemma First.clip {s} (h : First b s) : clip b s = s := by
  funext i; dsimp [Scales.clip, splice]
  split; rfl; exact (h _ (by omega)).symm

lemma First.drop {s} (h : First b s) : drop b s = 0 :=
  funext fun i => h (b+i) (by omega)

@[simp] lemma drop_pad (b s) : drop b (pad b s) = s := by
  funext i
  simp [drop,pad]

lemma clip_add (b s t) : clip b (s+t) = clip b s + clip b t := by
  funext i; dsimp [clip,splice]; split <;> simp

@[simp] lemma clip_pad (b s) : clip b (pad b s) = 0 := by
  funext i; dsimp [clip,splice,pad]; split <;> rfl

@[simp] lemma drop_add (b s t) : drop b (s+t) = drop b s + drop b t := rfl

@[simp] lemma pad_zero (b) : pad b 0 = 0 := by funext; simp [pad]

lemma pad_add (b s t) : pad b (s+t) = pad b s + pad b t := by
  funext i; dsimp [pad]; split <;> simp

lemma pad_single (b i x) : pad b (Pi.single i x) = Pi.single (b+i) x := by
  funext j
  rcases lt_or_ge j b with h|h
  · have : j ≠ b + i := by omega
    simp [pad,h,this]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  simp [pad,Pi.single_apply]

lemma splice_eq (b s t) : splice b s t = clip b s + pad b (drop b t) := by
  funext i
  dsimp [clip,splice,pad,drop]
  split
  · simp
  · simp [show b + (i-b) = i by omega]

lemma clip_eq (s : Scales) {i} (hi : i < b) : clip b s i = s i := _root_.ite_eq_left hi

/-! ## Fubini -/

lemma part_add (b n) :
    Iterates (early (b+n)) (early n) (early b) (fun t s => s + pad b t) := by
  induction n with
  | zero =>
    intro p
    change _ ↔ ∀ᶠ t in (part 0 : Filter Scales), _
    rw [part]
    change (∀ᶠ s in early b, p s) ↔ ∀ᶠ s in early b, p (s + pad b 0)
    simp
  | succ n ih =>
    intro p
    rw [← Nat.add_assoc, part_succ (b+n), part_succ n]
    simp_rw [pad_add,pad_single,← add_assoc]
    exact eventually_congr (.of_forall fun r => ih _)

lemma part_drop (b n) : Tendsto (drop b) (early (b+n)) (early n) := by
  intro p hp
  exact (part_add b n _).mpr ((show ∀ᶠ t in early n, t ∈ p from hp).mono fun t ht =>
    (eventually_first b).mono fun s hs => show drop b _ ∈ p by simpa [hs.drop])

lemma part_clip (h : b ≤ n) : Tendsto (clip b) (early n) (early b) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  intro p hp
  apply (part_add b m _).mpr (.of_forall fun t => ?_)
  change ∀ᶠ s in early b, s ∈ p at hp
  filter_upwards [eventually_first b, hp] with s hs hp'
  show clip b _ ∈ p
  simpa [clip_add,hs.clip]

lemma lex_of_large (b : ℕ) {p : Scales → Prop}
    (h : ∀ n ≥ b, ∀ᶠ s in early n, p s) :
    ∀ᶠ s in stream, p s :=
  lex_def.mpr (Ultrafilter.of_le _ ((eventually_ge_atTop b).mono h))

lemma lex_clip (b) : Tendsto (clip b) stream (early b) := by
  intro p hp
  exact lex_of_large b fun _ hn => part_clip hn hp

lemma drop_clip (b k) : Tendsto (fun s => clip b (drop k s)) stream (early b) := by
  intro p hp
  apply lex_of_large (k+b)
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  exact ((part_clip (show b ≤ m by omega)).comp (part_drop k m)) hp

lemma marginal {l : Ultrafilter X} {r : Ultrafilter Y} {f : X → Y}
    (h : Tendsto f l r) {p : Y → Prop} :
    (∀ᶠ x in (l : Filter X), p (f x)) ↔ ∀ᶠ y in (r : Filter Y), p y := by
  have : l.map f = r := Ultrafilter.coe_le_coe.mp h
  rw [← this]
  rfl

lemma eventual_dep {p : Scales → Prop} (h : DependsOn p (Iio b)) :
    (∀ᶠ s in stream, p s) ↔ ∀ᶠ s in early b, p s := by
  rw [← marginal (lex_clip b)]
  exact eventually_congr (.of_forall fun s => (h (fun _ hi => clip_eq s hi)).symm.to_iff)

lemma tendsto_dep {f : Scales → X} (h : DependsOn f (Iio b)) {l : Filter X} :
    Tendsto f stream l ↔ Tendsto f (early b) l := by
  rw [tendsto_iff_forall_eventually_mem, tendsto_iff_forall_eventually_mem]
  exact forall_congr' fun p => forall_congr' fun _ =>
    eventual_dep (b := b) (fun s t g => by rw [h g])

lemma eventual_drop {p : Scales → Prop} (h : DependsOn p (Iio b)) (k) :
    (∀ᶠ s in stream, p (drop k s)) ↔ ∀ᶠ s in stream, p s := by
  rw [eventual_dep h, ← marginal (drop_clip b k)]
  exact eventually_congr (.of_forall fun s => (h (fun _ hi => clip_eq (drop k s) hi)).symm.to_iff)

lemma tendsto_drop {f : Scales → X} (h : DependsOn f (Iio b)) (k) {l : Filter X} :
    Tendsto (fun s => f (drop k s)) stream l ↔ Tendsto f stream l := by
  rw [tendsto_iff_forall_eventually_mem, tendsto_iff_forall_eventually_mem]
  exact forall_congr' fun p => forall_congr' fun _ =>
    eventual_drop (p := fun s => f s ∈ p) (b := b) (fun s t g => by simp only [h g]) k

lemma lex_splice (b) : Iterates stream stream stream (fun t s => splice b s t) := by
  intro p
  rw [lex_def, lex_def (p := fun t => ∀ᶠ s in stream, p (splice b s t))]
  refine eventually_congr (((eventually_ge_atTop b).filter_mono (Ultrafilter.of_le _)).mono ?_)
  rintro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp_rw [splice_eq]
  rw [part_add b m, ← marginal (part_drop b m)]
  exact eventually_congr (.of_forall fun t => (marginal (lex_clip b)).symm)

/-! ## Single coordinates -/

lemma part_proj_last (b) : Tendsto (fun s : Scales => s b) (early (b+1)) high := by
  intro p hp
  apply (part_succ b _).mpr
  filter_upwards [show ∀ᶠ r in (high : Filter ℝ≥0), r ∈ p from hp] with r hr
  filter_upwards [eventually_first b] with s hs
  simpa [hs b le_rfl]

lemma part_proj {i : ℕ} (h : i < b) :
    Tendsto (fun s : Scales => s i) (early b) high :=
  ((part_proj_last i).comp (part_clip h)).congr (fun s => clip_eq s (Nat.lt_succ_self _))

lemma lex_proj (i : ℕ) : Tendsto (fun s : Scales => s i) stream high :=
  fun _ hp => lex_of_large (i+1) fun _ h => part_proj h hp

lemma lex_atTop (i : ℕ) : Tendsto (fun s : Scales => s i) stream atTop :=
  (lex_proj i).mono_right high_le

lemma part_large {x : Scales} (hx : First b x) :
    ∀ᶠ s in early b, x ≤ s := by
  have : ∀ᶠ s in early b, ∀ i : Fin b, x i ≤ s i :=
    eventually_all.mpr fun i => ((part_proj i.isLt).mono_right high_le).eventually
      (eventually_ge_atTop _)
  refine this.mono fun s hs i => ?_
  rcases lt_or_ge i b with h|h
  · exact hs ⟨i,h⟩
  rw [hx i h]
  exact zero_le

/-! ## Separating slot zero -/

def cons (r : ℝ≥0) (s : Scales) : Scales := (Nat.casesOn · r s)

@[simp] lemma cons_zero (r s) : cons r s 0 = r := rfl
@[simp] lemma cons_succ (r s i) : cons r s (i+1) = s i := rfl

@[simp] lemma drop_one_cons (r s) : drop 1 (cons r s) = s := by
  funext i
  rw [drop, add_comm]
  rfl

@[simp] lemma cons_drop (s : Scales) : cons (s 0) (drop 1 s) = s := by
  funext i
  cases i
  · rfl
  simp [drop, add_comm]

lemma cons_eq (r s) : cons r s = Pi.single 0 r + pad 1 s := by
  funext i; cases i <;> simp [pad]

lemma cons_add (r t s u) : cons (r+t) (s+u) = cons r s + cons t u := by
  funext i; cases i <;> rfl

lemma cons_smul (c r : ℝ≥0) (s) : cons (c*r) (c • s) = c • cons r s := by
  funext i; cases i <;> rfl

lemma First.drop_left {k n} {s} (h : First (k+n) s) : First n (Scales.drop k s) :=
  fun i hi => h (k+i) (by omega)

lemma part_one {p : Scales → Prop} :
    (∀ᶠ s in early 1, p s) ↔ ∀ᶠ r in (high : Filter ℝ≥0), p (Pi.single 0 r) := by
  rw [part_succ 0]
  exact eventually_congr (.of_forall fun r => by
    rw [part]; change p _ ↔ _; simp)

lemma part_cons (n) : Iterates (early (n+1)) (early n) high (fun s r => cons r s) := by
  rw [Nat.add_comm]
  intro p
  simp_rw [cons_eq]
  rw [part_add 1 n]
  exact eventually_congr (.of_forall fun s => part_one)

/-! ## Convenience for an extension -/

lemma splice_left {f : Scales → X} (h : DependsOn f (Iio b)) (s t) :
    f (splice b s t) = f s :=
  h fun _ hi => _root_.ite_eq_left hi

lemma splice_right {f : Scales → X} (h : DependsOn f (Ici b)) (s t) :
    f (splice b s t) = f t :=
  h fun _ hi => _root_.ite_eq_right (not_lt.mpr hi)

@[simp] lemma splice_here (b s t) : splice b s t b = t b := _root_.ite_eq_right (lt_irrefl b)

lemma tendsto_marginal {l : Ultrafilter X} {r : Ultrafilter Y} {f : X → Y}
    (h : Tendsto f l r) (g : Y → Z) (k : Filter Z) :
    Tendsto (fun x => g (f x)) l k ↔ Tendsto g r k := by
  have : l.map f = r := Ultrafilter.coe_le_coe.mp h
  rw [← this, Ultrafilter.coe_map, tendsto_map'_iff]
  rfl

lemma tendsto_fresh [TopologicalSpace X] [RegularSpace X] (b : ℕ)
    {f : Scales → X} {x} (h : Tendsto f stream (𝓝 x)) (g : ℝ≥0 → X)
    (hg : ∀ t, Tendsto (fun s => f (splice b s t)) stream (𝓝 (g (t b)))) :
    Tendsto g high (𝓝 x) :=
  (tendsto_marginal (lex_proj b) ..).mp ((lex_splice b).outer h (.of_forall hg))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Scales
