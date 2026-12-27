module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ribbon

/-!
# Windows over stencils
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K J : Type} [Preorder J] [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {B : Walls α I} {A : Walls α K}
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {x y z : N.Weft I} {ps qs rs : N.Ps I}
    {s : Audience N} {k : Stencil s I} {V W : Set I}

/-- Schedule of durations. -/
abbrev Schedule (b : Budget α) (J : Type) [Preorder J] := J →o Duration b

/-- Schedule of cuts. -/
abbrev ScaleCuts (b : Budget α) (I J : Type) [Preorder J] :=
  J →o Cut (OTb b I)


def Schedule.cuts (l : Schedule b J) (i : I) : ScaleCuts b I J :=
  ⟨fun j => iarch i (l j), fun _ _ h => iarch_mono i (l.monotone h)⟩

omit [Finite I] [LinearOrder I] in
@[simp]
lemma Schedule.cuts_apply (l : Schedule b J) (i : I) (j : J) :
    (Schedule.cuts l i) j = iarch i (l j) := rfl

/-- Read the marker schedule through this stencil. -/
abbrev Glass (k : Stencil s I) (V : Set I) (ps : N.Ps I) (l : ScaleCuts b.bump I J) : Prop :=
  ∀ j, k.Fits V (l j :: ps)

variable {l m o : ScaleCuts b.bump I J}

lemma Glass.mono (h : Glass k V ps l) (d : W ⊆ V) : Glass k W ps l :=
  fun j => (h j).mono d

variable {w : N.Fabric I} (h : Ready C B w) (t : Tier N Φ A B)
    (u : Glass k w.keys ps l) (v : Glass k w.keys qs m)

lemma Ride.openCut (p) : Ride R B x ps x (p :: ps) :=
  .sub (List.subset_cons_of_subset _ (List.Subset.refl _))

namespace Ready

abbrev window (x : N.Weft I) : Window (scene Φ A s) J where
  wire := t.station w x ps
  mark j := t.station w x (l j :: ps)
  read _ := t.hop w (.openCut _)
  cut d := t.hop w (.snip (l.monotone d))
  lens j := h.port t (u j) x

/-- Wire view through marker j. -/
abbrev eye (x) (j : J) : Lens (scene Φ A s) (t.station w x ps) :=
  h.look t ((u j).read.less (List.subset_cons_of_subset _ (List.Subset.refl _))) x

lemma openCut (x) (j : J) :
    (h.eye t u x j).Strong (h.port t (u j) x) (t.hop w (.openCut _)) :=
  h.strong_less t (u j).read _

lemma look_eye (x) (j : J) :
    ((h.window t u x).look j).Both (h.eye t u x j) (.refl _) := by
  have q := h.openCut t u x j
  constructor
  · apply q.cancel
    rw [Iso.refl_hom, Category.id_comp]
    exact (h.port t (u j) x).reads_pre _
  · apply Lens.reads_pre_iff.mpr
    rw [Iso.refl_inv, Category.id_comp]
    exact q.reads

lemma reel_eye {i j a} {d : i ≤ j} (r : (h.window t u x).Reel d a) :
    (h.port t (u j) x).Reads (h.eye t u x a) r.pull := by
  simpa using r.reads.comp (h.look_eye t u x a).hom

lemma window_wire
    {J' : Type} [Finite J'] [LinearOrder J']
    {B' : Walls α J'} {w' : N.Fabric J'} (h' : Ready C B' w') (t' : Tier N Φ A B')
    {ps' : N.Ps J'} {l' : ScaleCuts b.bump J' J}
    {k' : Stencil s J'} (u' : Glass k' w'.keys ps' l') {x'}
    (e : h.window t u x ≅ h'.window t' u' x') (j) :
    (h.eye t u x j).Both (h'.eye t' u' x' j) (Window.wireIso e) := by
  simpa using ((h.look_eye t u x j).symm.trans (Window.wire_both e j)).trans
    (h'.look_eye t' u' x' j)

def roll (line : Ride R B x ps y qs)
    (mark : ∀ j, Ride R B x (l j :: ps) y (m j :: qs)) :
    h.window t u x ⟶ h.window t v y :=
  ⟨t.hop w line, fun j => t.hop w (mark j),
    fun _ => (t.hops w _ _).trans (t.hops w _ _).symm,
    fun _ => (t.hops w _ _).trans (t.hops w _ _).symm,
    fun j => h.hop t (u j) (v j) (mark j)⟩

@[simp]
lemma roll_wire (line : Ride R B x ps y qs)
    (mark : ∀ j, Ride R B x (l j :: ps) y (m j :: qs)) :
    (h.roll t u v line mark).wire = t.hop w line := rfl

@[simp]
lemma roll_mark (line : Ride R B x ps y qs)
    (mark : ∀ j, Ride R B x (l j :: ps) y (m j :: qs)) (j) :
    (h.roll t u v line mark).mark j = t.hop w (mark j) := rfl

lemma roll_comp (zeta : Glass k w.keys rs o)
    (line : Ride R B x ps y qs) (line' : Ride R B y qs z rs)
    (mark : ∀ j, Ride R B x (l j :: ps) y (m j :: qs))
    (mark' : ∀ j, Ride R B y (m j :: qs) z (o j :: rs)) :
    h.roll t u v line mark ≫ h.roll t v zeta line' mark' =
      h.roll t u zeta (line.trans line') (fun j => (mark j).trans (mark' j)) :=
  Window.hom_ext (t.hops w _ _) (fun _ => t.hops w _ _)

lemma roll_id (line : Ride R B x ps x ps)
    (mark : ∀ j, Ride R B x (l j :: ps) x (l j :: ps)) :
    h.roll t u u line mark = 𝟙 _ :=
  Window.hom_ext (t.stays w _) (fun _ => t.stays w _)


def windTail [OrderBot J] (v : Glass k w.keys ps m)
    (shift : UpBy x y (m ⊥))
    (grow : ∀ j, l j + m ⊥ = m j)
    (safe : N.Secure (m ⊥ :: ps))
    (fever : ∀ j, h.Fever k x (l j :: ps)) :
    Window.Tail ⊥ (h.window t u x) (h.window t v y) where

  inc := h.roll t u v shift.ride fun j => (shift.tail (grow j)).first
  bottom _ := bot_le
  monoWire := shift.cut.mono t w safe
  monoMark j := (shift.tail (grow j)).mono t w safe
  wire := shift.cut.exact t w safe
  mark j := (shift.tail (grow j)).exact t w safe
  strong j := h.strong t (u j) (v j) (v ⊥) (shift.tail (grow j)) (fever j)

end Ready
end BSD.P4.Short.Net

namespace BSD.P4.Short.Net
open P2 Log SharedCat

variable {α I J : Type} [Preorder J] {b : Budget α}


namespace Schedule

def delay (l : Schedule b J) (d : Duration b) : Schedule b J :=
  ⟨fun j => l j + d, fun _ _ h => add_le_add (l.monotone h) le_rfl⟩

@[simp]
lemma delay_apply (l : Schedule b J) (d) (j) : delay l d j = l j + d := rfl

lemma delay_cut (l : Schedule b J) (d) (i : I) (j) :
    (delay l d).cuts i j = l.cuts i j + iarch i d :=
  iarch_add ..

lemma delay_bot [OrderBot J] {l : Schedule b J} (h : l ⊥ = 0) (d) :
    delay l d ⊥ = d := by simp [h]

end Schedule


/-- Through a given duration. -/
def through (L : Duration b) : Schedule b (Set.Iic L) :=
  ⟨Subtype.val, fun _ _ h => h⟩

@[simp]
lemma through_bot (L : Duration b) : through L ⊥ = 0 := rfl

@[simp]
lemma through_top (L : Duration b) : through L ⊤ = L := rfl


variable {N : Net b} {s : Audience N} [Finite I] [LinearOrder I]

lemma glass_blank (s : Audience N) (i : I) (l : Schedule b.bump J) :
    Glass (.blank s I) {i} [] (l.cuts i) :=
  fun j t _ => Chamber.arch (b:=t.full) i (t.dur (l j))

lemma Focus.glass (X : Focus s) {x y : I} (h : x ≠ y) (l : Schedule b.bump J) :
    Glass (X.mark x) {x,y} [] (l.cuts y) :=
  fun _ => X.duo h _

end BSD.P4.Short.Net

namespace BSD.P4.Short.Net.Ready
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K J : Type} [Preorder J] [OrderBot J] [Finite I] [LinearOrder I]
    {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {B : Walls α I} {A : Walls α K}
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {s : Audience N}
    {x y : N.Weft I} {ps : N.Ps I} {k : Stencil s I}
    {w : N.Fabric I}
    (h : Ready C B w) (t : Tier N Φ A B)

def capTail {l : Schedule b.bump J} (bot : l ⊥ = 0) {i : I} {d : Duration b.bump}
    (u : Glass k w.keys ps (l.cuts i))
    (v : Glass k w.keys ps ((l.delay d).cuts i))
    (shift : UpBy x y (iarch i d))
    (safe : N.Secure (iarch i d :: ps))
    (fever : ∀ j, h.Fever k x (l.cuts i j :: ps)) :
    Window.Tail ⊥ (h.window t u x) (h.window t v y) :=
  let top : (l.delay d).cuts i ⊥ = iarch i d := by
    rw [Schedule.cuts_apply, Schedule.delay_bot bot]
  h.windTail t u v (top.symm ▸ shift)
    (fun _ => by rw [top, Schedule.delay_cut]) (top.symm ▸ safe) fever

end BSD.P4.Short.Net.Ready

end OAI.NumberTheory.BirchSwinnertonDyer
