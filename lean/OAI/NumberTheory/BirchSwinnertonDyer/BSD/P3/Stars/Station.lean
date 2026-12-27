module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Join
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Dominate

/-!
# Station: coherence data for a class of string joins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

/-- Two nested compact intervals. -/
structure SwatchBand where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  margin : ℝ
  margin_pos : 0 < margin

def SwatchBand.inner (r : SwatchBand) := Set.Icc r.lo r.hi
def SwatchBand.outer (r : SwatchBand) := Set.Ioo (r.lo - r.margin) (r.hi + r.margin)

lemma SwatchBand.nest (r : SwatchBand) : r.inner ⊆ r.outer :=
  Set.Icc_subset_Ioo (by linarith [r.margin_pos]) (by linarith [r.margin_pos])

/-- Support patch (for equivariant shrinking). -/
structure Swatch (ι : Type) where
  keys : Finset ι
  band : ι → SwatchBand

def Swatch.On (s : Swatch ι) (A : Aster ι G) : Prop :=
  ∀ i ∈ s.keys, A.Leaf i

def Swatch.Inside (s : Swatch ι) (A : Aster ι G) : Prop :=
  ∀ i ∈ s.keys, ∀ g t, 0 < A.wind i g t → t ∈ (s.band i).inner

def Swatch.Miss (s : Swatch ι) (A : Aster ι G) : Prop :=
  ∃ i ∈ s.keys, ∀ g t, 0 < A.wind i g t → t ∉ (s.band i).outer

namespace Thread

/-- A synchronized shrinking with room at each overlap for a swatch.
On fine trims that do not miss the swatch, that overlap sends directly. -/
structure Fade (t u : Thread p) : Prop where
  len : t.len = u.len
  piece i : Trim (t.piece i).val (u.piece (i.cast (congrArg Nat.succ len))).val
  overlap i : Trim (t.overlap i).val (u.overlap (i.cast len)).val
  left (i : Fin u.len) : Trim (u.piece i.castSucc).val (u.overlap i).val
  right (i : Fin u.len) : Trim (u.piece i.succ).val (u.overlap i).val
  patch i : ∃ s : Swatch ι,
    s.On (t.overlap i).val ∧ s.Inside (u.overlap (i.cast len)).val ∧
    ∃ d > (0:ℝ), ∀ k (A : Aster ι G), Trim (u.piece k).val A →
      (∀ a, A.Leaf a → ShortWind d (A.wind a)) →
      Trim (t.overlap i).val A ∨ s.Miss A

lemma Fade.le {t u : Thread p} (h : t.Fade u) : t ≤ u :=
  le_direct fun i => ⟨_, (h.piece (i.cast (congrArg Nat.succ h.len.symm))).le⟩

end Thread

variable [LinearOrder ι]

namespace Join

variable {A B : Sample p} (j : Join A B)

/-- Faded transition. -/
def Fade (j' : Join A B) : Prop :=
  ∀ a s, ((j.tape a).thread s).Fade ((j'.tape a).thread s)

/-- Transition (source and target fixed). -/
def Step (j' : Join A B) : Prop := j.art ≤ j'.art

lemma Fade.step {j j' : Join A B} (h : j.Fade j') : j.Step j' := by
  intro x
  induction x using casesMix with
  | source _ => rw [art_source,art_source]
  | row a s => rw [art_row,art_row]; exact (h a s).le

lemma Step.arrow {j j' : Join A B} (h : j.Step j') : j.Arrow j' :=
  ⟨Sample.arrow le_rfl,Sample.arrow le_rfl,h⟩

/-- First crossing delay. -/
def Forward (d : ℝ) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → x.tgt = ∅ → y.tgt ≠ ∅ → Thread.Delay d (j.art x) (j.art y)

lemma source_root {x} (e : x.tgt = ∅) (s : FaceIx A.block) (h : x.src = s.val) :
    (j.art x).root = (A.stars.obj s).val.root := by
  rw [show x = Mix.source _ _ s from Mix.ext h e, art_source]
  rfl

lemma target_root {x} (a : FaceIx B.block) (h : x.tgt = a.val) :
    (j.art x).root = (B.stars.obj a).val.root := by
  obtain ⟨s,rfl⟩ := (Mix.mem_range_row _ _).mpr h
  rw [art_row]
  rfl

lemma target_mask {x} (a : FaceIx B.block) (h : x.tgt = a.val) :
    (j.art x).mask ⊆ (B.stars.obj a).val.mask := by
  have l : Mix.target _ _ a ≤ x := Mix.le_def.mpr ⟨Finset.empty_subset _,h.ge⟩
  have k := Thread.mask_mono (j.mono l)
  rw [art_target] at k
  exact fun _ hz => (k hz).choose_spec

lemma delay_source {r H} (b : A.test.val.Bounded r H)
    {x y} (h : x ≤ y) (e : y.tgt = ∅) :
    Thread.Delay (-r) (j.art x) (j.art y) := by
  obtain ⟨t,rfl⟩ := Mix.mem_range_source.mpr e
  obtain ⟨s,rfl⟩ := Mix.lower_source h ⟨t,rfl⟩
  rw [art_source,art_source]
  rintro z ⟨_,hz⟩
  have k := (A.test.val.mono (show s ≤ t from h.1)).1 (A.stars.obj s).val.root_mem
  exact neg_le_of_abs_le ((b t z hz).1 _ k _ (A.stars.obj t).val.root_mem)

lemma delay_target {r H} (b : B.test.val.Bounded r H)
    {x y} (h : x ≤ y) (e : x.tgt ≠ ∅) :
    Thread.Delay (-r) (j.art x) (j.art y) := by
  have n := Finset.nonempty_iff_ne_empty.mpr e
  let s : FaceIx B.block := ⟨_,x.tgt_sub,n⟩
  let t : FaceIx B.block := ⟨_,y.tgt_sub,n.mono h.2⟩
  intro z hz
  rw [j.target_root s rfl,j.target_root t rfl]
  have k := (B.test.val.mono (show s ≤ t from h.2)).1 (B.stars.obj s).val.root_mem
  exact neg_le_of_abs_le ((b t z (j.target_mask t rfl hz)).1 _ k _ (B.stars.obj t).val.root_mem)

lemma root_row {x y} (e : x.tgt ≠ ∅) (h : x.tgt = y.tgt) :
    (j.art x).root = (j.art y).root := by
  let a : FaceIx B.block := ⟨_,x.tgt_sub,Finset.nonempty_iff_ne_empty.mpr e⟩
  rw [j.target_root a rfl,j.target_root a h.symm]

lemma root_eq (j' : Join A B) (x) : (j.art x).root = (j'.art x).root := by
  induction x using casesMix with
  | source _ => rw [art_source,art_source]
  | row _ _ => rw [art_row,art_row]; rfl

/-- One piece of each mixed edge receives a restriction from the ordinary
edge in the original sample. -/
def Aligned (j : Join A A) : Prop :=
  ∀ (a : FaceIx A.block) (s : Subsets (A.block \ a.val)),
    a.val.card = 1 → s.val.card = 1 →
    ∃ i, A.stars.obj (Mix.fold le_rfl le_rfl (Mix.row _ a s)) ≤
      ((j.tape a).thread s).piece i

end Join

/-- Geometric inputs to the transfer theorem.

The preferred joins represent the transfer class. Comparison uses a larger
join mapping to both joins to be compared. We also provide finite towers as
needed for delayed equivariant representatives, and an aligned variant
for the bottom degree. -/
structure Station (A : Sample p) (ℓ : ℝ) (bw : ι → ℝ) where
  likes {B : Sample p} : Join A B → Prop
  large {B} {j : Join A B} : likes j → j.Large ℓ bw
  compare {B} {j j' : Join A B} (h : likes j) (h' : likes j') :
    ∃ k : Join A B, k.Large ℓ bw ∧ k.Arrow j ∧ k.Arrow j'
  bridge {B B'} (f : B ≤ B') :
    ∃ (j : Join A B) (j' : Join A B') (k : Join A B),
      likes j ∧ likes j' ∧ k.Large ℓ bw ∧ k.Arrow j ∧ k.Arrow j'
  aligned :
    ∃ j k : Join A A, likes j ∧ k.Large ℓ bw ∧ k.Arrow j ∧ k.Aligned
  sent (B : Sample p) (d : ℝ) (N : ℕ) :
    ∃ j : ℕ → Join A B, likes (j N) ∧ (∀ i, (j i).Large ℓ bw) ∧
      (∀ i, (j i).Forward d) ∧ ∀ i < N, (j i).Fade (j (i+1))

namespace Station

variable {A : Sample p} {ℓ : ℝ} {bw : ι → ℝ}
variable (σ : Station A ℓ bw)

lemma exists_forward (B : Sample p) (d : ℝ) :
    ∃ j : Join A B, σ.likes j ∧ j.Forward d :=
  let ⟨j,m,_,f,_⟩ := σ.sent B d 0
  ⟨j 0,m,f 0⟩

def choice (B : Sample p) : Join A B := (σ.exists_forward B 0).choose

lemma likes_choice (B : Sample p) : σ.likes (σ.choice B) :=
  (σ.exists_forward B 0).choose_spec.1

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
