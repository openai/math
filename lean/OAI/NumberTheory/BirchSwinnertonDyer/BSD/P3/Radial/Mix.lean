module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Steps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# Mixing triangularities

An operator triangular for two forms and having bounded output is triangular
for their sum. This allows us to derive the needed control of linear tests on
graded bounded elements; it also converts pair-sum triangularity to total.
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory SharedCat FM Filter

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type} {L : C}
open CategoryTheory.Limits

namespace Cuts

/-- Operator with range in a bounded piece. -/
def CompactOut (S : Cuts ι L) (w : L ⟶ L) : Prop :=
  ∃ s : Zone ι, s.Bdd ∧ ∀ u, ∀ᶠ x in S.supp (ap w u), x ∈ s

variable {S : Cuts ι L} {f g : Form ι} {w : L ⟶ L}

lemma compactOut (S : Cuts ι L) (w) {s : Zone ι} (hs : s.Bdd) :
    S.CompactOut (w ≫ S.P s) := ⟨s, hs, fun _ => by rw [ap_comp]; exact S.cut ..⟩

lemma CompactOut.comp (h : S.CompactOut w) (v) : S.CompactOut (v ≫ w) :=
  let ⟨s, hs, h⟩ := h; ⟨s, hs, fun _ => by rw [ap_comp]; exact h _⟩

lemma CompactOut.bdd (h : S.CompactOut w) (u) : S.Bdd (ap w u) :=
  let ⟨_, hs, h⟩ := h; ⟨_, hs, h u⟩

section

variable [LengthInf C]

lemma esize_piece (S : Cuts ι L) (s) : esize (S.piece s) = erk (S.P s) :=
  esize_imageSubobject _

lemma Regular.close (hr : S.Regular) (hc : S.CompactOut w) {a : ℝ}
    (h : ∀ b < a, ∀ u, ∀ᶠ x in S.supp (ap w u), b ≤ f x) (u) :
    ∀ᶠ x in S.supp (ap w u), a ≤ f x := by
  obtain ⟨s, hs, hw⟩ := hc
  let t := (high f a)ᶜ
  have : w ≫ S.P t = 0 := by
    rw [← erk_eq_zero]
    by_contra! hn
    obtain ⟨b, hb, k⟩ := hr.cont s hs f a _ (pos_iff_ne_zero.mpr hn)
    apply k.not_ge
    rw [← esize_imageSubobject, ← S.esize_piece]
    apply esize_mono
    rw [FM.le_iff]; intro v hv
    obtain ⟨z,rfl⟩ := (FM.mem_imageSubobject ..).mp hv
    rw [ap_comp, S.mem_piece, S.cut_iff]
    filter_upwards [hw z, h b hb z] with x hs hx hxa
    exact ⟨hs, ⟨hx, hxa⟩⟩
  have hv := ap_congr this u
  unfold t at hv
  rw [ap_zero, ap_comp, S.ap_compl, sub_eq_zero] at hv
  exact S.high_iff.mpr hv.symm

variable [Fintype ι]

lemma Raises.add (hf : S.Raises w f) (hg : S.Raises w g) (hr : S.Regular)
    (hc : S.CompactOut w) : S.Raises w (f + g) := by
  intro u a h
  rw [← S.high_iff.mp h, ← ap_comp]
  apply hr.close (hc.comp _)
  intro b hb y; rw [ap_comp]
  -- Input high for f+g. Narrow output f; then split input at band endpoint.
  generalize hv : ap (S.P (high (f + g) a)) y = v
  have k : ∀ᶠ x in S.supp v, a ≤ f x + g x := hv ▸ S.cut_high (f+g) a y
  apply S.narrow ((hc.bdd v).tight f) (sub_pos.mpr hb)
    (q := fun z => ∀ᶠ x in S.supp z, b ≤ (f+g) x)
    S.ev_zero (fun _ _ => S.ev_add)
  intro I hw
  rw [S.cut_iff]
  rw [← S.split (high f I.hi) v, map_add]
  apply S.ev_add
  · filter_upwards [hf (S.cut_high f I.hi v)] with x hx hi
    exact False.elim ((Band.mem.mp (Band.mem_cut.mp hi)).2.not_ge hx)
  · have : ∀ᶠ x in S.supp (ap (S.P (high f I.hi)ᶜ) v), b - I.lo ≤ g x := by
      filter_upwards [S.ev_cut _ k, S.cut_low f I.hi v] with x hx hi
      unfold Band.hi at hi; linarith
    filter_upwards [hg this] with x hx hi
    have := (Band.mem.mp (Band.mem_cut.mp hi)).1
    change b ≤ f x + g x
    linarith

lemma Level.add (hf : S.Level w f) (hg : S.Level w g) (hr : S.Regular)
    (hc : S.CompactOut w) : S.Level w (f + g) := by
  apply level_of_raises (hf.raises.add hg.raises hr hc)
  rw [neg_add]; exact hf.neg.raises.add hg.neg.raises hr hc

lemma level_of_coeff (hr : S.Regular) (hc : S.CompactOut w)
    (h : ∀ i, coeff f i ≠ 0 → S.Level w (ax i)) : S.Level w f :=
  of_coeff (S.level_zero _) (fun _ _ hf hg => hf.add hg hr hc) (fun i hi => (h i hi).smul _)

variable {e : Edge ι}

lemma level_balance (hr : S.Regular) (hc : S.CompactOut w)
    (hs : ∀ k, e.Away k → S.Level w (ax k))
    (ht : S.Level w total) (hf : coeff f e.i = coeff f e.j) :
    S.Level w f := by
  let g := coeff f e.i • total (ι := ι)
  have k : S.Level w (f - g) := by
    apply level_of_coeff hr hc; intro k hk
    rcases e.trichotomy k with rfl|rfl|ha
    · simp [g] at hk
    · simp [g,hf] at hk
    · exact hs _ ha
  rw [← sub_add_cancel f g]
  exact k.add (ht.smul _) hr hc

lemma level_diff (hr : S.Regular) (hc : S.CompactOut w)
    (hs : ∀ k, e.Away k → S.Level w (ax k)) :
    S.Level w (total - e.pair) := by
  apply level_of_coeff hr hc; intro k hk
  rcases e.trichotomy k with rfl|rfl|ha
  · simp at hk
  · simp at hk
  · exact hs _ ha

end

/-- Bounded pieces jointly detect equality of arrows. This will hold before
grading. Note this is *not* separation of individual Freyd-Mitchell elements. -/
def Detects (S : Cuts ι L) : Prop :=
  ∀ ⦃A : C⦄ (d : A ⟶ L), (∀ (s : Zone ι), s.Bdd → d ≫ S.P s = 0) → d = 0

lemma Detects.ext (hd : S.Detects) {A : C} {d d' : A ⟶ L}
    (h : ∀ (s : Zone ι), s.Bdd → d ≫ S.P s = d' ≫ S.P s) : d = d' := by
  rw [← sub_eq_zero]
  apply hd; intro s hs
  rw [Preadditive.sub_comp, sub_eq_zero]
  exact h s hs

lemma Detects.raises (hd : S.Detects)
    (h : ∀ (s : Zone ι), s.Bdd → S.Raises (w ≫ S.P s) f) : S.Raises w f := by
  rw [raises_iff]; intro a; apply hd.ext; intro s hs
  have k := raises_iff.mp (h s hs) a
  rw [Category.assoc, Category.assoc, S.comm, ← Category.assoc w, k, Category.assoc]

lemma Detects.raises_iff_pair [Fintype ι] [LengthInf C] (hd : S.Detects) (hr : S.Regular)
    {e : Edge ι} (hs : ∀ k, e.Away k → S.Level w (ax k)) :
    S.Raises w total ↔ S.Raises w e.pair := by
  have k (s : Zone ι) (b : s.Bdd) : S.Level (w ≫ S.P s) (total - e.pair) :=
    level_diff hr (S.compactOut _ b) fun i hi => (hs i hi).crop s
  constructor
  · intro h; apply hd.raises; intro s b
    simpa using (k s b).neg.raises.add (h.crop _) hr (S.compactOut _ b)
  · intro h; apply hd.raises; intro s b
    simpa using (k s b).raises.add (h.crop _) hr (S.compactOut _ b)

lemma levelAt_crop
    (h : ∀ (s : Zone ι), s.Bdd → S.Level (w ≫ S.P s) f)
    (hb : ∀ u, S.Bdd u → S.Bdd (ap w u)) {u} (hu : S.Bdd u) :
    S.LevelAt w f u := by
  intro a
  obtain ⟨s, hs, k⟩ := (hb _ (hu.cut (high f a))).sub ((hb _ hu).cut (high f a))
  rw [← sub_eq_zero, ← S.zone.mp k, map_sub, S.ap_comm (high f a),
    ← ap_comp, h s hs, ap_comp, sub_self]

end Cuts

namespace Steps

variable [Fintype ι] [LengthInf C] {R : Steps ι L} {f : Form ι} {u : El L}

lemma Graded.level (h : R.Graded) (hr : R.Regular) (e I)
    (hf : coeff f e.i = coeff f e.j) (hu : R.Bdd u) :
    R.LevelAt (R.W e I) f u :=
  Cuts.levelAt_crop
    (fun _ hs => Cuts.level_balance hr (R.compactOut _ hs)
      (fun _ ha => (R.level_spec ha).crop _) ((h.level_total _ _).crop _) hf)
    (fun _ => h.bdd e I) hu

lemma Graded.level_pair (h : R.Graded) (hr : R.Regular) (e : Edge ι) (I)
    (hu : R.Bdd u) : R.LevelAt (R.W e I) e.pair u :=
  h.level hr _ _ (by simp) hu

lemma Graded.level_pre (h : R.Graded) (hr : R.Regular) (e I)
    (hf : coeff f e.i = coeff f e.j) {s : Zone ι} (hs : s.Bdd) :
    R.Level (R.P s ≫ R.W e I) f := by
  intro u a
  rw [ap_comp, ap_comp, R.toCuts.ap_comm, h.level hr e I hf (R.bdd_cut hs u)]

lemma raises_pair (hr : R.Regular) (hd : R.Detects) (e I) :
    R.Raises (R.W e I) e.pair :=
  (hd.raises_iff_pair hr (fun _ ha => R.level_spec ha)).mp (R.raises_total _ _)

end Steps

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
