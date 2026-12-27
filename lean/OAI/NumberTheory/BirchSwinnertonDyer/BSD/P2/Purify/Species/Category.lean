module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Language
public import Mathlib.CategoryTheory.Preadditive.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open CategoryTheory

structure Obj (M : Type*) [AddCommGroup M] [Language M] where
  shape : Shape
  num : Cut M shape
  den : Cut M shape
  le : den ≤ num

variable {M : Type*} [AddCommGroup M] [Language M]
variable {X Y Z W : Obj M}

abbrev Obj.arr (X : Obj M) := Arr M X.shape

structure Graph (X Y : Obj M) where
  r : X.arr → Y.arr → Prop
  code : Def₂ r
  src {x : _} {y : _} : r x y → x ∈ X.num
  tgt {x : _} {y : _} : r x y → y ∈ Y.num
  total {x : _} : x ∈ X.num → ∃ y, r x y
  null {x : _} {y : _} : r x y → x ∈ X.den → y ∈ Y.den
  sat {y} : y ∈ Y.den → r 0 y

namespace Graph

variable (f : Graph X Y) {x : X.arr} {y y' : Y.arr}

lemma origin : f.r 0 0 := f.code.zero

lemma diff (h : f.r x y) (h' : f.r x y') : y-y' ∈ Y.den :=
  f.null (f.code.sub h h') (by simp)

lemma shift (h : f.r x y) (hd : y'-y ∈ Y.den) : f.r x y' := by
  simpa using f.code.add (f.sat hd) h

lemma trivial_pair (hx : x ∈ X.den) (hy : y ∈ Y.den) : f.r x y := by
  obtain ⟨z, hz⟩ := f.total (X.le hx)
  exact f.shift hz (Y.den.sub hy (f.null hz hx))

/-- To prove equality it suffices to specify a common value at each input. -/
lemma ext {f g : Graph X Y} (h : ∀ x ∈ X.num, ∃ y, f.r x y ∧ g.r x y) : f = g := by
  have e : f.r = g.r := by
    funext x y; apply propext
    constructor
    · intro hf
      obtain ⟨z, fz, gz⟩ := h x (f.src hf)
      exact g.shift gz (f.diff hf fz)
    · intro hg
      obtain ⟨z, fz, gz⟩ := h x (g.src hg)
      exact f.shift fz (g.diff hg gz)
  cases f; cases g; cases e; rfl

/-- Conditions for generating a map without output saturation. -/
structure Good (X Y : Obj M) (r : X.arr → Y.arr → Prop) : Prop where
  code : Def₂ r
  src {x : _} {y : _} : r x y → x ∈ X.num
  tgt {x : _} {y : _} : r x y → y ∈ Y.num
  total {x : _} : x ∈ X.num → ∃ y, r x y
  null {x : _} {y : _} : r x y → x ∈ X.den → y ∈ Y.den

variable {r : X.arr → Y.arr → Prop}

def Good.gen (h : Good X Y r) : Graph X Y where
  r x y := ∃ z, r x z ∧ y-z ∈ Y.den
  code := by
    unfold Def₂
    refine Def.ex ?_
    exact (h.code.sel V.L.l .R).conj (Y.den.code.sub V.L.r .R)
  src := by rintro x y ⟨z, hz, _⟩; exact h.src hz
  tgt := by
    rintro x y ⟨z, hz, hd⟩
    simpa using Y.num.add (Y.le hd) (h.tgt hz)
  total hx := by
    obtain ⟨z, hz⟩ := h.total hx
    exact ⟨z, z, hz, by simp⟩
  null := by
    rintro x y ⟨z, hz, hd⟩ hx
    simpa using Y.den.add hd (h.null hz hx)
  sat hy := ⟨0, h.code.zero, by simpa⟩

lemma Good.rel (h : Good X Y r) (hr : r x y) : h.gen.r x y := ⟨_, hr, by simp⟩

variable (X Y) in
def select (v : V X.shape Y.shape)
    (hn : ∀ x ∈ X.num, v.sel x ∈ Y.num) (hd : ∀ x ∈ X.den, v.sel x ∈ Y.den) :
    Graph X Y where
  r x y := x ∈ X.num ∧ y - v.sel x ∈ Y.den
  code := (X.num.code.sel .L).conj (Y.den.code.sub .R (.seq .L v))
  src h := h.1
  tgt h := by simpa using Y.num.add (Y.le h.2) (hn _ h.1)
  total {x} hx := ⟨v.sel x, hx, by simp⟩
  null h hx := by simpa using Y.den.add h.2 (hd _ hx)
  sat {y} hy := ⟨X.num.zero, by change y - 0 ∈ _; simpa⟩

lemma select_r (v : V X.shape Y.shape) (hn hd) (hx : x ∈ X.num) :
    (select X Y v hn hd).r x (v.sel x) := ⟨hx, by simp⟩

def ident (X : Obj M) := select X X .id (fun _ h => h) (fun _ h => h)

lemma ident_r (hx : x ∈ X.num) : (ident X).r x x := select_r _ _ _ hx

def comp (g : Graph Y Z) : Graph X Z where
  r x z := ∃ y, f.r x y ∧ g.r y z
  code := by
    unfold Def₂
    refine Def.ex ?_
    exact (f.code.sel V.L.l .R).conj (g.code.sel .R V.L.r)
  src := by rintro _ _ ⟨_, h, _⟩; exact f.src h
  tgt := by rintro _ _ ⟨_, _, h⟩; exact g.tgt h
  total hx := by
    obtain ⟨y, hy⟩ := f.total hx
    obtain ⟨z, hz⟩ := g.total (f.tgt hy)
    exact ⟨z, y, hy, hz⟩
  null := by rintro _ _ ⟨_, hf, hg⟩ hx; exact g.null hg (f.null hf hx)
  sat hz := ⟨0, f.origin, g.sat hz⟩

instance : Category (Obj M) where
  Hom := Graph
  id := ident
  comp := comp
  id_comp f := ext fun x hx => by
    obtain ⟨y, hy⟩ := f.total hx
    exact ⟨y, ⟨x, ident_r hx, hy⟩, hy⟩
  comp_id f := ext fun x hx => by
    obtain ⟨y, hy⟩ := f.total hx
    exact ⟨y, ⟨y, hy, ident_r (f.tgt hy)⟩, hy⟩
  assoc f g h := ext fun x hx => by
    obtain ⟨y, hy⟩ := f.total hx
    obtain ⟨z, hz⟩ := g.total (f.tgt hy)
    obtain ⟨w, hw⟩ := h.total (g.tgt hz)
    exact ⟨w, ⟨z, ⟨y, hy, hz⟩, hw⟩, y, hy, z, hz, hw⟩

lemma id_r (hx : x ∈ X.num) : Graph.r (𝟙 X) x x := ident_r hx

lemma comp_r {f : X ⟶ Y} {g : Y ⟶ Z} {z} (hf : f.r x y) (hg : g.r y z) :
    (f ≫ g).r x z := ⟨y, hf, hg⟩

lemma r_comp_iff {f : X ⟶ Y} {g : Y ⟶ Z} {z} :
    (f ≫ g).r x z ↔ ∃ y, f.r x y ∧ g.r y z := .rfl

def nil (X Y : Obj M) : X ⟶ Y where
  r x y := x ∈ X.num ∧ y ∈ Y.den
  code := (X.num.code.sel .L).conj (Y.den.code.sel .R)
  src h := h.1
  tgt h := Y.le h.2
  total hx := ⟨_, hx, Y.den.zero⟩
  null h _ := h.2
  sat hy := ⟨X.num.zero, hy⟩

def plus (f g : X ⟶ Y) : X ⟶ Y where
  r x y := ∃ v w, f.r x v ∧ g.r x w ∧ v+w = y
  code := by
    unfold Def₂
    refine Def.ex (Def.ex ?_)
    exact (f.code.sel V.L.l.l V.L.r).conj
      ((g.code.sel V.L.l.l .R).conj (Def.add V.L.r .R V.L.l.r))
  src := by rintro _ _ ⟨_, _, hv, _⟩; exact f.src hv
  tgt := by
    rintro _ _ ⟨_, _, hv, hw, rfl⟩
    exact Y.num.add (f.tgt hv) (g.tgt hw)
  total hx := by
    obtain ⟨v, hv⟩ := f.total hx
    obtain ⟨w, hw⟩ := g.total hx
    exact ⟨_, _, _, hv, hw, rfl⟩
  null := by
    rintro _ _ ⟨_, _, hv, hw, rfl⟩ hx
    exact Y.den.add (f.null hv hx) (g.null hw hx)
  sat hy := ⟨_, _, f.origin, g.sat hy, zero_add _⟩

def opp (f : X ⟶ Y) : X ⟶ Y where
  r x y := f.r x (-y)
  code := by
    have h : Def₂ (fun x y => ∃ v z, f.r x v ∧ v+y = z ∧ z = 0) := by
      unfold Def₂
      refine Def.ex (Def.ex ?_)
      exact (f.code.sel V.L.l.l V.L.r).conj
        ((Def.add V.L.r V.L.l.r .R).conj (Def.zero .R))
    exact Def.cong h (fun _ => by simp [← eq_neg_iff_add_eq_zero])
  src h := f.src h
  tgt h := by simpa using Y.num.neg (f.tgt h)
  total hx := by
    obtain ⟨v, hv⟩ := f.total hx
    exact ⟨-v, by simpa⟩
  null h hx := by simpa using Y.den.neg (f.null h hx)
  sat hy := f.sat (Y.den.neg hy)

section
local instance : Zero (X ⟶ Y) := ⟨nil _ _⟩
local instance : Add (X ⟶ Y) := ⟨plus⟩
local instance : Neg (X ⟶ Y) := ⟨opp⟩

@[instance_reducible] def addGroup (X Y : Obj M) : AddCommGroup (X ⟶ Y) where
  zero := nil _ _
  add := plus
  neg := opp
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add f := ext fun x hx => by
    obtain ⟨y, h⟩ := f.total hx
    exact ⟨y, ⟨0, y, ⟨hx, Y.den.zero⟩, h, zero_add _⟩, h⟩
  add_zero f := ext fun x hx => by
    obtain ⟨y, h⟩ := f.total hx
    exact ⟨y, ⟨y, 0, h, ⟨hx, Y.den.zero⟩, add_zero _⟩, h⟩
  add_comm f g := ext fun x hx => by
    obtain ⟨v, hv⟩ := f.total hx
    obtain ⟨w, hw⟩ := g.total hx
    exact ⟨_, ⟨_, _, hv, hw, rfl⟩, _, _, hw, hv, add_comm _ _⟩
  add_assoc f g h := ext fun x hx => by
    obtain ⟨u, hu⟩ := f.total hx
    obtain ⟨v, hv⟩ := g.total hx
    obtain ⟨w, hw⟩ := h.total hx
    exact ⟨_, ⟨_, _, ⟨_, _, hu, hv, rfl⟩, hw, add_assoc _ _ _⟩, _, _, hu, ⟨_, _, hv, hw, rfl⟩, rfl⟩
  neg_add_cancel f := ext fun x hx => by
    obtain ⟨y, h⟩ := f.total hx
    refine ⟨0, ⟨-y, y, ?_, h, neg_add_cancel _⟩, hx, Y.den.zero⟩
    change f.r x (- -y)
    simpa

end

instance : Preadditive (Obj M) where
  homGroup := addGroup
  add_comp X Y Z f f' g := ext fun x hx => by
    obtain ⟨y, hy⟩ := f.total hx
    obtain ⟨y', hy'⟩ := f'.total hx
    obtain ⟨z, hz⟩ := g.total (f.tgt hy)
    obtain ⟨z', hz'⟩ := g.total (f'.tgt hy')
    exact ⟨_, ⟨_, ⟨_, _, hy, hy', rfl⟩, g.code.add hz hz'⟩, _, _, ⟨_, hy, hz⟩, ⟨_, hy', hz'⟩, rfl⟩
  comp_add X Y Z f g g' := ext fun x hx => by
    obtain ⟨y, hy⟩ := f.total hx
    obtain ⟨z, hz⟩ := g.total (f.tgt hy)
    obtain ⟨z', hz'⟩ := g'.total (f.tgt hy)
    exact ⟨_, ⟨_, hy, _, _, hz, hz', rfl⟩, _, _, ⟨_, hy, hz⟩, ⟨_, hy, hz'⟩, rfl⟩

lemma r_zero_iff : (0 : X ⟶ Y).r x y ↔ x ∈ X.num ∧ y ∈ Y.den := .rfl

lemma zero_r (hx : x ∈ X.num) : (0 : X ⟶ Y).r x 0 := ⟨hx, Y.den.zero⟩

lemma add_r {f g : X ⟶ Y} (hf : f.r x y) (hg : g.r x y') :
    (f+g).r x (y+y') := ⟨_, _, hf, hg, rfl⟩

lemma nsmul_r {f : X ⟶ Y} (n : ℕ) (hf : f.r x y) :
    (n • f).r x (n • y) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact zero_r (f.src hf)
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact add_r ih hf

end Graph

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
