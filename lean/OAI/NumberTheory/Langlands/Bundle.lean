module

public import OAI.NumberTheory.Langlands.Tau
public import OAI.NumberTheory.Langlands.AbelConcrete
public import OAI.NumberTheory.Langlands.AbelSb
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Formal bundles (Paper 1, §4.1)

The formal-bundle library uses a central parameter. Shifts are
trivialized using uniformizers of arbitrary real order. In particular a window is
specified by its width only. We include nonpositive widths for convenience, using
zero windows.

Use:
* `B : FB C` a formal bundle, `f : Mor B B'` an integral map.
* `win d B` window of width `d`; `(win d).map f` component of an integral map.
* `down B h` projection to width `d` given `h : d ≤ e`.
* `up B h` inclusion from width `d` given `h : d ≤ e`.
* `tau t B` transition endomorphism of a bundle.

Window axiomatics: `down` coherent epi with kernel image of transition by shorter
width (tail rule); projection identifies shorter window with the image of transition
by difference of widths (flatness).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]

namespace FB

/-- Window data to make a formal bundle. -/
structure Tower (C : Ac) [Abel C] [Tau C] where
  obj : ℝ → C
  down {d e : ℝ} : d ≤ e → Mor (obj e) (obj d)
  trans : ∀ {a b c} (h : a ≤ b) (k : b ≤ c), down k ≫ₐ down h = down (h.trans k)
  epic : ∀ {d e} (h : d ≤ e), (down h).Epic
  exact : ∀ {d e} (h : d ≤ e), ExactA (tau d (obj e)) (down h)
  prefix_exists : ∀ {d e} (h : d ≤ e),
    ∃ g, down h ≫ₐ g = tau (e-d) (obj e) ∧ g.Monic

-- Elementary biproduct compatibility.
omit [Tau C] in
theorem map_pair {X Y A B : C} (f : Mor X A) (g : Mor Y B) (x : El X) (y : El Y) :
    bip.map f g (bip.pair x y) = bip.pair (f x) (g y) := by
  simp [bip.map]

omit [Tau C] in
theorem mor_bip_ext {X Y A : C} {f g : Mor (bip X Y) A}
    (h : ∀ x y, f (bip.pair x y) = g (bip.pair x y)) : f = g :=
  Mor.ext fun p => by rw [← bip.pair_eta p]; exact h _ _

theorem tau_pair (t : ℝ) {X Y : C} (x : El X) (y : El Y) :
    tau t (bip X Y) (bip.pair x y) = bip.pair (tau t X x) (tau t Y y) := by
  simp only [bip.pair, Mor.map_add]
  simp only [← Mor.seq_apply, tau_nat]

omit [Tau C] in
theorem pair_eq {X Y : C} {x x' : El X} {y y' : El Y}
    (h : bip.pair x y = bip.pair x' y') : x = x' ∧ y = y' :=
  ⟨by simpa using congrArg (fun p => bip.fst.act p) h,
   by simpa using congrArg (fun p => bip.snd.act p) h⟩

omit [Tau C] in
theorem exists_pair {X Y : C} (p : El (bip X Y)) : ∃ x y, p = bip.pair x y :=
  ⟨_, _, (bip.pair_eta p).symm⟩

@[instance_reducible] def Tower.plus (A B : Tower C) : Tower C where
  obj d := bip (A.obj d) (B.obj d)
  down h := bip.map (A.down h) (B.down h)
  trans h k := by
    refine mor_bip_ext fun x y => ?_
    rw [Mor.seq_apply, map_pair, map_pair, map_pair, ← A.trans h k, ← B.trans h k]
    simp only [Mor.seq_apply]
  epic h p := by
    obtain ⟨x,y,rfl⟩ := exists_pair p
    obtain ⟨u,rfl⟩ := A.epic h x
    obtain ⟨v,rfl⟩ := B.epic h y
    exact ⟨_, map_pair _ _ u v⟩
  exact h p := by
    constructor
    · obtain ⟨x,y,rfl⟩ := exists_pair p
      rw [map_pair, ← bip.pair_zero_zero]
      intro hh
      obtain ⟨u,rfl⟩ := (A.exact h x).mp (pair_eq hh).1
      obtain ⟨v,rfl⟩ := (B.exact h y).mp (pair_eq hh).2
      exact ⟨_, tau_pair _ u v⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨x,y,rfl⟩ := exists_pair q
      rw [tau_pair, map_pair, (A.exact h _).mpr ⟨_,rfl⟩, (B.exact h _).mpr ⟨_,rfl⟩,
        bip.pair_zero_zero]
  prefix_exists h := by
    obtain ⟨f,hf,mf⟩ := A.prefix_exists h
    obtain ⟨g,hg,mg⟩ := B.prefix_exists h
    refine ⟨bip.map f g, ?_, ?_⟩
    · refine mor_bip_ext fun x y => ?_
      rw [Mor.seq_apply, map_pair, map_pair, tau_pair, ← hf, ← hg]
      simp only [Mor.seq_apply]
    · intro p q
      obtain ⟨x,y,rfl⟩ := exists_pair p
      obtain ⟨x',y',rfl⟩ := exists_pair q
      rw [map_pair, map_pair]
      intro hh
      rw [mf (pair_eq hh).1, mg (pair_eq hh).2]

omit [Tau C] in
theorem zero_el (x : El (0 : C)) : x = 0 := by
  rw [← Mor.aid_apply x, Mor.aid_zero, Mor.zero_apply]

@[instance_reducible] def Tower.zero : Tower C where
  obj _ := 0
  down _ := 0
  trans _ _ := Mor.seq_zero _ _
  epic _ x := ⟨0, (Mor.zero_apply _ _).trans (zero_el x).symm⟩
  exact _ x :=
    ⟨fun _ => ⟨0, (Mor.map_zero _).trans (zero_el x).symm⟩, fun _ => Mor.zero_apply _ _⟩
  prefix_exists _ :=
    ⟨0, Mor.ext fun _ => (zero_el _).trans (zero_el _).symm,
      fun _ _ _ => (zero_el _).trans (zero_el _).symm⟩

def towerHom (A B : Tower C) : AddSubgroup (∀ d, Mor (A.obj d) (B.obj d)) where
  carrier := {f | ∀ {d e} (h : d ≤ e), A.down h ≫ₐ f d = f e ≫ₐ B.down h}
  zero_mem' := by intro d e h; simp
  add_mem' := by
    intro f g hf hg d e h
    change A.down h ≫ₐ (f d + g d) = (f e + g e) ≫ₐ B.down h
    rw [Mor.seq_add, Mor.add_seq, hf h, hg h]
  neg_mem' := by
    intro f hf d e h
    change A.down h ≫ₐ (-f d) = (-f e) ≫ₐ B.down h
    refine add_left_cancel (a := A.down h ≫ₐ f d) ?_
    rw [← Mor.seq_add, hf h, ← Mor.add_seq]
    simp
end FB

open FB in
/-- Formal bundles and integral maps. -/
@[instance_reducible] def FB (C : Ac) [Abel C] [Tau C] : Ac where
  Carrier := Tower C
  Hom A B := towerHom A B
  id A := ⟨fun d => aid (A.obj d), by intro _ _ _; simp⟩
  seq f g := ⟨fun d => f.val d ≫ₐ g.val d, by
    intro d e h
    rw [← Mor.seq_assoc, f.property h, Mor.seq_assoc, g.property h, Mor.seq_assoc]⟩
  id_seq f := Subtype.ext <| funext fun d => Mor.aid_seq (f.val d)
  seq_id f := Subtype.ext <| funext fun d => Mor.seq_aid (f.val d)
  seq_assoc f g h := Subtype.ext <| funext fun d =>
    Mor.seq_assoc (f.val d) (g.val d) (h.val d)
  add_seq f f' g := Subtype.ext <| funext fun d =>
    Mor.add_seq (f.val d) (f'.val d) (g.val d)
  seq_add f g g' := Subtype.ext <| funext fun d =>
    Mor.seq_add (f.val d) (g.val d) (g'.val d)
  zero := Tower.zero
  id_zero := Subtype.ext <| funext fun _ => Mor.aid_zero _
  plus := Tower.plus
  fst := ⟨fun _ => bip.fst, by
    intro d e h
    apply Mor.ext
    intro x
    simp [Tower.plus, bip.map]⟩
  snd := ⟨fun _ => bip.snd, by
    intro d e h
    apply Mor.ext
    intro x
    simp [Tower.plus, bip.map]⟩
  inl := ⟨fun _ => bip.inl, by
    intro d e h
    apply Mor.ext
    intro x
    simp [Tower.plus, bip.map, bip.pair, ← Mor.seq_apply _ bip.fst,
      ← Mor.seq_apply _ bip.snd]⟩
  inr := ⟨fun _ => bip.inr, by
    intro d e h
    apply Mor.ext
    intro x
    simp [Tower.plus, bip.map, bip.pair, ← Mor.seq_apply _ bip.fst,
      ← Mor.seq_apply _ bip.snd]⟩
  inl_fst A B := Subtype.ext <| funext fun d => bip.inl_fst (A.obj d) (B.obj d)
  inl_snd A B := Subtype.ext <| funext fun d => bip.inl_snd (A.obj d) (B.obj d)
  inr_fst A B := Subtype.ext <| funext fun d => bip.inr_fst (A.obj d) (B.obj d)
  inr_snd A B := Subtype.ext <| funext fun d => bip.inr_snd (A.obj d) (B.obj d)
  total A B := Subtype.ext <| funext fun d => bip.total (A.obj d) (B.obj d)

namespace FB

/-- Constructor for objects of `FB C`. -/
@[instance_reducible] def Tower.toFB (A : Tower C) : FB C := A

/-- Access the windows. -/
@[instance_reducible] def tower (A : FB C) : Tower C := A

end FB

/-- Window of the given width. -/
@[instance_reducible] def win (d : ℝ) : AF (FB C) C where
  obj A := (FB.tower A).obj d
  map f := (show FB.towerHom _ _ from f).val d
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {A B : FB C} {d e : ℝ}

/-- Project from a longer window (take a tail quotient). -/
@[instance_reducible] def down (A : FB C) (h : d ≤ e) : Mor (win e A) (win d A) :=
  (FB.tower A).down h

/-- Include into a longer window as prefix. -/
noncomputable def up (A : FB C) (h : d ≤ e) : Mor (win d A) (win e A) :=
  ((FB.tower A).prefix_exists h).choose

theorem down_nat (f : Mor A B) (h : d ≤ e) :
    down A h ≫ₐ (win d).map f = (win e).map f ≫ₐ down B h :=
  (show FB.towerHom _ _ from f).property h

namespace FB

def mkMor (f : ∀ d, Mor (win d A) (win d B))
    (nat : ∀ {d e} (h : d ≤ e), down A h ≫ₐ f d = f e ≫ₐ down B h) :
    Mor A B := ⟨f, nat⟩

@[simp] theorem win_mkMor (f : ∀ d, Mor (win d A) (win d B)) (hf) (d) :
    (win d).map (mkMor f hf) = f d := rfl

theorem ext {f g : Mor A B} (h : ∀ d, (win d).map f = (win d).map g) : f = g :=
  Subtype.ext <| funext h

instance : Tau (FB C) where
  tau t X := mkMor (fun d => tau t (win d X)) (fun h => (tau_nat t (down X h)).symm)
  tau_nonpos ht X := ext fun d => tau_nonpos ht (win d X)
  tau_add hs ht X := ext fun d => tau_add hs ht (win d X)
  tau_nat t {_ _} f := ext fun d => tau_nat t ((win d).map f)

@[simp] theorem win_tau (A : FB C) (d t : ℝ) :
    (win d).map (tau t A) = tau t (win d A) := rfl

end FB

/-- Windowwise monic. -/
def Mor.StrictMono (f : Mor A B) : Prop := ∀ d, ((win d).map f).Monic

/-- Windowwise epic. -/
def Mor.StrictEpi (f : Mor A B) : Prop := ∀ d, ((win d).map f).Epic

/-- Windowwise short exact. -/
def StrictShort {Z : FB C} (f : Mor A B) (g : Mor B Z) : Prop :=
  ∀ d, ShortExactA ((win d).map f) ((win d).map g)

end OAI.NumberTheory.Langlands
