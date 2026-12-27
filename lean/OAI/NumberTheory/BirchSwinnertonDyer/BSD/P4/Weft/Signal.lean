module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Rates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Beacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face

/-!
# Combining the two winding operations

With static prefix readings of a star system by a ledger, bin marks on
the ledger's page give those on entire stars. Suppose that these star
marks also intertwine the quiet steps used in the recurrence. Then
this gives a Sweep. Winding the page and winding the system, the prefix
readings are still compatible, with no change to the read maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open P5.Delta P3.Stars Rope

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
  {C : Type*} [Category* C] [Preadditive C] {L : Ledger k C}
  {P : Config} {t : Track k} {Y : Test P ⥤ C} {p : Page L}

/-! Marks from prefix readings. -/
namespace Threaded

variable (h : Threaded p) (v : Beacon L t Y)
include h v

lemma exists_cut (a : Test P) (x) :
    ∃ g : Y.obj a ⟶ Y.obj a,
      ∀ n, g ≫ v.read a n = v.read a n ≫ (rootMark p _).cut x := by
  refine v.realize _ (fun m n e => ?_)
  rw [Category.assoc, (h.fixed e rfl).comm, ← Category.assoc, v.square (𝟙 a) e,
    Y.map_id, Category.id_comp]

def cut (a : Test P) (x : k.Bin) := (h.exists_cut v a x).choose

@[reassoc]
lemma cut_read (a : Test P) (x n) :
    h.cut v a x ≫ v.read a n = v.read a n ≫ (rootMark p _).cut x :=
  (h.exists_cut v a x).choose_spec n

def starMark (a : Test P) : Mark k (Y.obj a) where
  cut := h.cut v a
  sum := by
    refine v.detect (fun n => ?_)
    simp only [Preadditive.sum_comp, cut_read, ← Preadditive.comp_sum]
    rw [Mark.sum, Category.comp_id, Category.id_comp]
  idem x := by
    refine v.detect (fun n => ?_)
    rw [Category.assoc, cut_read, cut_read_assoc, Mark.idem]
  orth e := by
    refine v.detect (fun n => ?_)
    rw [Category.assoc, cut_read, cut_read_assoc, Mark.orth _ e, comp_zero, zero_comp]

lemma read (a : Test P) (n) : Twine (h.starMark v a) (rootMark p _) (v.read a n) :=
  fun x => h.cut_read v a x n

lemma fixed_map {a b} (f : a ⟶ b) (d : a.center = b.center) :
    Twine (h.starMark v a) (h.starMark v b) (Y.map f) := by
  intro x
  refine v.detect fun n => ?_
  obtain ⟨m,r⟩ := (t.often L v.span (leOfHom f) n).exists
  have q : (t.place a m).root = (t.place b n).root := congrArg t.seq d
  rw [Category.assoc, Category.assoc, ← v.square f r, (h.read v a m).comm_assoc,
    (h.read v b n).comm, (h.fixed r q).comm, ← Category.assoc, v.square f r, Category.assoc]

end Threaded

variable {a b : Test P}

lemma place_bound (t : Track k) (a b : Test P) (m n) :
    earl (t.place a m) (t.place b n) = lo a b ∧
    last (t.place a m) (t.place b n) = hi a b := by
  have q : (t.place b n).wind (t.place a m).root = b.val.wind a.center :=
    b.val.rename_wind t.seq a.center
  unfold earl lo last hi early late
  have r : (t.place a m).root = (t.place b n).root ↔ a.center = b.val.root :=
    t.seq.injective.eq_iff
  simp only [q,r,and_self]

namespace Threaded

variable (h : Threaded p) (v : Beacon L t Y)

lemma cross_map (f : a ⟶ b) :
    Cross (h.starMark v a) (h.starMark v b) (lo a b) (hi a b) (Y.map f) := by
  intro x y d
  by_contra! z
  apply d
  refine v.detect fun n => ?_
  obtain ⟨m,e⟩ := (t.often L v.span (leOfHom f) n).exists
  obtain ⟨q,r⟩ := place_bound t a b m n
  have q' := h.cross e
  rw [q,r] at q'
  have w : block (rootMark p _) (rootMark p _) (L.step e) x y = 0 := by
    by_contra ne
    obtain ⟨i,r⟩ := q' x y ne
    exact z _ r
  rw [block, Category.assoc, Category.assoc, (h.read v b n).comm, ← Category.assoc (Y.map f),
    ← v.square f e, Category.assoc, (h.read v a m).comm_assoc, ← block, w, comp_zero, zero_comp]

variable {X : Sys P C}

structure Signals (h : Threaded p) {d : X.Laws}
    (v : Beacon L t d.toLaws.system) : Prop where
  room : 100 * P.T < k.l
  still {a b : Test P} (e : Step P a b) :
    quiet e → Twine (h.starMark v a) (h.starMark v b) (X.step e)

namespace Signals

variable {h} {d : X.Laws} {w : Beacon L t d.toLaws.system}
  (g : Signals (d := d) h w)

/-- Sweep based on static prefix readings. -/
abbrev sweep : Sweep k X where
  m := h.starMark w
  room := g.room
  fixed e := h.fixed_map w (homOfLE e)
  cross e := h.cross_map w (homOfLE e)
  still := g.still

/-- The winding preserves prefix reading. -/
abbrev wind (u : Wheel C) :
    Beacon (L.reset (turns u p)) t (g.sweep.laws u d).toLaws.system where
  span := w.span
  read := w.read
  detect := w.detect
  square {a b} f m n r := by
    obtain ⟨q,s⟩ := place_bound t a b m n
    have v₁ := (h.flow u r).left (h.read w a m)
    rw [q, s, w.square f r] at v₁
    have v₂ := (g.sweep.flow u (leOfHom f)).right (h.read w b n)
    exact v₁.unique v₂ (g.sweep.short (leOfHom f))
  realize {Z a} f z := by
    refine w.realize f (fun m n r => ?_)
    rw [← h.turns_fixed u r rfl]
    exact z m n r

end Signals

end Threaded

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
