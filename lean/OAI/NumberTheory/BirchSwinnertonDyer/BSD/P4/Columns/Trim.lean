module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Band

/-!
# Trimming a slot prefix

Suppose we have a stream and a wire lift for a wide band but have
vanishing through a slot prefix, on both sides. We will be able to
crop the stream, and lower the pole of the wire, compatibly.

Trimming crops need not commute with sector masks. We reason via
the forward (split monic) moves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3
open _root_.CategoryTheory CategoryTheory Limits

variable {D : Type*} [Category* D] [Preadditive D]

namespace Congruent

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {m : ℕ} {x y : A}

lemma refl : Congruent m x x := ⟨0,by simp⟩

lemma map (h : Congruent m x y) (f : A →+ B) : Congruent m (f x) (f y) := by
  obtain ⟨z,e⟩ := h
  exact ⟨f z,by rw [← map_sub, e, map_nsmul]⟩

lemma add (h : Congruent m x y) {z w : A} (h' : Congruent m z w) :
    Congruent m (x+z) (y+w) := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,f⟩ := h'
  exact ⟨a+b,by rw [smul_add, ← e, ← f]; abel⟩


lemma zsmul (h : Congruent m x y) (z : ℤ) : Congruent m (z • x) (z • y) := by
  obtain ⟨a,e⟩ := h
  exact ⟨z • a,by rw [← smul_sub, e, smul_comm]⟩

lemma sum {ι : Type*} [Fintype ι] {f g : ι → A}
    (h : ∀ i, Congruent m (f i) (g i)) :
    Congruent m (∑ i, f i) (∑ i, g i) := by
  choose a e using h
  exact ⟨∑ i, a i,by rw [Finset.smul_sum, ← Finset.sum_sub_distrib]; simp_rw [e]⟩

lemma comp {X Y Z : D} {f g : X ⟶ Y} (h : Congruent m f g) (k : Y ⟶ Z) :
    Congruent m (f ≫ k) (g ≫ k) := by
  obtain ⟨a,e⟩ := h
  exact ⟨a ≫ k,by rw [← Preadditive.sub_comp, e, Preadditive.nsmul_comp]⟩

end Congruent

variable {v : Place ℚ} {W : Pole ⥤ D} (hW : Rect.Binary 0 W) {r s t : ℝ}

include hW

lemma move_crop (v : Place ℚ) (h : r ≤ s) (t) :
    (Pane.band v s t).move (Pane.band v r t) W ≫ Pane.crop v W r t s t = 𝟙 _ := by
  rw [← Pane.crop_move v hW h,
    Pane.crop_comp v hW (Set.inter_subset_left.trans (Set.Ico_subset_Ico h le_rfl)),
    Pane.crop_id v hW]


omit hW

/-- Arch or finite pole matches. -/
def High (v : Place ℚ) (r : ℝ) (Z : Pole) : Prop :=
  ∀ x : PlaceOver v, Z x.lab = -r

lemma High.matches {Z : Pole} (h : High v r Z) (t) : (Pane.band v r t).Matches Z :=
  fun x _ => by simpa using h x

lemma High.below {Z : Pole} (h : High v r Z) (t) : (Pane.band v r t).Below Z :=
  fun x _ => by simpa using (h x).le

include hW

lemma lower_go_read {X : D} {Y Z : Pole} (hle : Z ≤ Y)
    {f : X ⟶ W.obj Y} {g : X ⟶ W.obj Z} (he : g ≫ W.go hle = f)
    (hy : High v r Y) (hz : High v s Z) (h : r ≤ s) (t) :
    g ≫ (Pane.band v s t).read W Z ≫ (Pane.band v s t).move (Pane.band v r t) W =
      f ≫ (Pane.band v r t).read W Y := by
  rw [← he, Category.assoc, Pane.go_read hW (hy.below _).fits,
    Pane.read_move hW (Pane.canMove_band v h le_rfl) (hz.below _)]

lemma lower_wire {X : D} {Y Z : Pole} (hle : Z ≤ Y)
    (hy : High v r Y) (hz : High v s Z) (h : r ≤ s) (ht : s ≤ t)
    (hw : 0 ≤ Z.width) (hd : Y = Z + (s-r) • Pole.atBase v)
    (f : X ⟶ W.obj Y) (out : X ⟶ (Pane.band v s t).obj W)
    (hf : f ≫ (Pane.band v r t).read W Y =
      out ≫ (Pane.band v s t).move (Pane.band v r t) W) :

    ∃ g : X ⟶ W.obj Z, g ≫ W.go hle = f ∧ g ≫ (Pane.band v s t).read W Z = out := by
  have van : f ≫ (Pane.band v r s).read W Y = 0 := by
    rw [← Pane.read_move hW (Pane.canMove_band v le_rfl ht) (hy.below _),
      ← Category.assoc, hf, Category.assoc,
      Pane.move_move hW (Pane.canMove_band v h le_rfl) (Pane.canMove_band v le_rfl ht),
      Pane.move, Pane.read_zero hW (Pane.blind_band v le_rfl h), comp_zero]
  have depth : Y - (Pane.band v r s).depth = Z := by
    rw [Pane.band_depth, posPart_eq_self.mpr (sub_nonneg.mpr h), hd, add_sub_cancel_right]
  have split : Rect.Ses (W.go hle) ((Pane.band v r s).read W Y) := by
    have w : (Pane.band v r s).depth.width ≤ Y.width := by
      rwa [← sub_nonneg, ← Pole.width_sub, depth]
    -- subst Z by equality with kernel pole
    clear hd
    subst Z
    exact Lens.read_ses hW (hy.matches s).lens w
  obtain ⟨i,p,hp⟩ := split
  let g := f ≫ p
  have hg : g ≫ W.go hle = f := by
    have e := congrArg (f ≫ ·) hp.total
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc f (Pane.read ..),
      van, zero_comp, add_zero, Category.comp_id] at e
    exact e
  refine ⟨g,hg,?_⟩
  clear_value g
  rw [← Category.comp_id out, ← move_crop hW v h t,
    ← Category.assoc out, ← hf, ← lower_go_read hW hle hg hy hz h t,
    Category.assoc, Category.assoc, move_crop hW v h t, Category.comp_id]

namespace Stream

variable {C : SectorRep} {X : D} (f : Stream C W X r)

/-- Trim at the beginning. -/
def trim (hW : Rect.Binary 0 W) (f : Stream C W X r) (s : ℝ) : Stream C W X s where
  entry i z := f.entry i z ≫ Pane.crop arch W r z s z
  shorten i z z' h := by
    rw [Category.assoc, ← Pane.crop_move arch hW le_rfl,
      Pane.crop_comp arch hW (Set.inter_subset_right.trans (Set.Ico_subset_Ico le_rfl h)),
      ← f.shorten i h, Category.assoc, ← Pane.crop_move arch hW le_rfl]
    congr 1
    symm
    apply Pane.crop_comp arch hW
    rintro x ⟨⟨l,_⟩,⟨_,u⟩⟩
    exact ⟨l,u⟩

lemma trim_entry {i : C.ι} {s} (h : r ≤ s) {out : X ⟶ (archBand s t).obj W}
    (hf : f.entry i t = out ≫ (archBand s t).move (archBand r t) W) :
    (f.trim hW s).entry i t = out := by
  change f.entry i t ≫ _ = _
  rw [hf, Category.assoc, move_crop hW arch h t, Category.comp_id]


/-- Vanishing through s. -/
def Delayed (f : Stream C W X r) (s : ℝ) : Prop := ∀ i, f.entry i s = 0

lemma delayed_self : f.Delayed r :=
  fun _ => (Pane.isZero_band arch hW le_rfl).eq_of_tgt _ _

lemma delayed_of {s} (h : r ≤ s) (ht : s ≤ t)
    {out : C.ι → (X ⟶ (archBand s t).obj W)}
    (hf : ∀ i, f.entry i t = out i ≫ (archBand s t).move (archBand r t) W) :
    f.Delayed s := by
  intro i
  rw [← f.shorten i ht, hf, Category.assoc,
    Pane.move_move hW (Pane.canMove_band arch h le_rfl) (Pane.canMove_band arch le_rfl ht),
    Pane.move, Pane.read_zero hW (Pane.blind_band arch le_rfl h), comp_zero]

lemma trim_move (h : r ≤ s) (hf : f.Delayed s) (i) (t) :
    (f.trim hW s).entry i t ≫ (archBand s t).move (archBand r t) W = f.entry i t := by
  rcases le_total t s with ht|ht
  · rw [(Pane.isZero_band arch hW ht).eq_of_tgt ((f.trim hW s).entry i t) 0, zero_comp,
      ← f.shorten i ht, hf i, zero_comp]
  · have e := congrArg (f.entry i t ≫ ·) (Pane.crop_cut arch hW h ht)
    rw [Pane.crop_move arch hW le_rfl, Preadditive.comp_add,
      ← Category.assoc, f.shorten i ht, hf i, zero_comp, zero_add, Category.comp_id,
      ← Category.assoc, Pane.crop_move arch hW h] at e
    exact e


lemma lift_trim (h : r ≤ s) (hf : f.Delayed s)
    {p : Nat.Primes} {n : ℕ} {Y Z : Pole} (hle : Z ≤ Y)
    (hy : High arch r Y) (hz : High arch s Z)
    {wide : C.ι → (X ⟶ W.obj Y)} {narrow : C.ι → (X ⟶ W.obj Z)}
    (he : ∀ i, narrow i ≫ W.go hle = wide i)
    (hw : f.Lift Y p n wide) :
    (f.trim hW s).Lift Z p n narrow := by
  intro t U M hM i
  have hmove : (archBand s t).CanMove 0 (archBand r t) :=
    Pane.canMove_band arch h le_rfl
  have adj (g : X ⟶ (archBand s t).obj W) (k)
      (hk : g ≫ (archBand s t).move (archBand r t) W = k) :
      (k ≫ (archBand r t).mask W U) ≫ Pane.crop arch W r t s t =
        g ≫ (archBand s t).mask W U := by
    rw [← hk, Category.assoc g, Pane.move_mask hW hmove, Category.assoc, Category.assoc,
      move_crop hW arch h t, Category.comp_id]
  have atom j :
      (wide j ≫ (archBand r t).read W Y ≫ (archBand r t).mask W U) ≫
          Pane.crop arch W r t s t =
        narrow j ≫ (archBand s t).read W Z ≫ (archBand s t).mask W U := by
    rw [← Category.assoc, ← Category.assoc (narrow j)]
    apply adj
    rw [Category.assoc]
    exact lower_go_read hW hle (he j) hy hz h t

  have hc := (hw t U M hM i).comp (Pane.crop arch W r t s t)
  rw [adj _ _ (f.trim_move hW h hf i t)] at hc
  simpa only [Preadditive.sum_comp, Preadditive.zsmul_comp, atom] using hc

omit hW


def null (C : SectorRep) (W : Pole ⥤ D) (X : D) (r : ℝ) : Stream C W X r where
  entry _ _ := 0
  shorten _ _ _ _ := zero_comp ..

variable {ι : Type*} [Fintype ι] (F : ι → Stream C W X r)

/-- Sum of pieces. -/
def combine : Stream C W X r where
  entry i t := ∑ a, (F a).entry i t
  shorten i _ _ h := by rw [Preadditive.sum_comp]; simp_rw [shorten _ i h]

lemma combine_entry (i t) : (combine F).entry i t = ∑ a, (F a).entry i t := rfl

lemma combine_lift {p : Nat.Primes} {n : ℕ} {Y : Pole}
    {wire : ι → C.ι → (X ⟶ W.obj Y)}
    (h : ∀ a, (F a).Lift Y p n (wire a)) :
    (combine F).Lift Y p n (fun i => ∑ a, wire a i) := by
  intro t U M hM i
  rw [combine_entry, Preadditive.sum_comp]
  simp only [Preadditive.sum_comp, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Congruent.sum fun a => h a t U M hM i

end Stream

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
