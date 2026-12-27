module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PatchChord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed

/-!
# Lifting saturated endomorphisms from the scalar sensor

Those which commute with the window actions have canonical lifts to any
word and the full leg family. Characterization on fixed-leg étale
coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
open LegTwist

variable {d e : SBase p I}

/-- Slice of an arrow with plain fee. -/
abbrev onSlice {x y} (l : I → Leg)
    (g : Sat (S.X x) (S.X y) (plain d)) :
    Sat (S.slice x l) (S.slice y l) d :=
  g.slice (l := l) (m := l) (add_zero _).le

/-- Compatibility of a scalar endomorphism and its lift. -/
def Lifts (x : Wrd I) (f : Sat S.mat S.mat d)
    (g : Sat (S.X x) (S.X x) (plain d)) : Prop :=
  ∀ l, (S.fixed x l).Chord (S.fixed x l) f (S.onSlice l g)

namespace Lifts
variable {S} {x : Wrd I}
variable {f : Sat S.mat S.mat d} {g : Sat (S.X x) (S.X x) (plain d)}

theorem fixed (h : S.Lifts x f g) (l) :
    (S.fixed x l).Chord (S.fixed x l) f (S.onSlice l g) := h l

theorem unique (h : S.Lifts x f g) {g'} (k : S.Lifts x f g') :
    g = g' := by
  apply Sat.sheets_ext id (fun _ => add_zero _)
  exact fun l => (h l).unique (k l)


variable (S x) in
theorem id : S.Lifts x (Sat.id S.mat) (Sat.id _) := by
  intro l
  have e : S.onSlice l (d := 0) (Sat.id (S.X x)) = Sat.id _ :=
    Sat.ext fun _ _ _ => rfl
  rw [e]
  exact fun _ _ _ => Sat.Sq.id _

theorem relax (h : S.Lifts x f g) (p : d ≤ e) :
    S.Lifts x (f.relax p) (g.relax (plain.monotone' p)) :=
  fun l k hk a => (h l k hk a).relax p

theorem comp (h : S.Lifts x f g) {f' : Sat S.mat S.mat e} {g'}
    (h' : S.Lifts x f' g') :
    S.Lifts x (f.comp f') ((g.comp g').relax (map_add plain d e).ge) := by
  intro l
  have e : S.onSlice l ((g.comp g').relax (map_add plain d e).ge) =
      (S.onSlice l g).comp (S.onSlice l g') :=
    g.slice_comp g' (l := l) (m := l) (n := l) (add_zero _).le (add_zero _).le
  rw [e]
  exact fun k hk a => (h l k hk a).comp (h' l k hk a)

variable (S x d) in
theorem zero : S.Lifts x (0 : Sat _ _ d) 0 := by
  intro l
  have e : S.onSlice l (0 : Sat (S.X x) (S.X x) (plain d)) = 0 := Sat.slice_zero _
  rw [e]; exact fun _ _ _ => Sat.Sq.zero ..

theorem add (h : S.Lifts x f g) {f' : Sat S.mat S.mat d} {g'} (h' : S.Lifts x f' g') :
    S.Lifts x (f+f') (g+g') := by
  intro l
  have e : S.onSlice l (g+g') = S.onSlice l g + S.onSlice l g' := Sat.slice_add ..
  rw [e]
  exact fun k hk a => (h l k hk a).add (h' l k hk a)

theorem neg (h : S.Lifts x f g) : S.Lifts x (-f) (-g) := by
  intro l
  have e : S.onSlice l (-g) = - S.onSlice l g := Sat.ext fun _ _ _ => rfl
  rw [e]
  exact fun k hk a => (h l k hk a).neg

end Lifts


private theorem promote_sq
    {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
    {F G H : T ⥤ C} {d e : T} {f : Sat F F d} {g : Sat G G d} {h : Sat H H d}
    {u : Sat G F e} {v : Sat H F e} {w : G ⟶ H}
    (a : Sat.Sq g f u u) (b : Sat.Sq h f v v) (c : v.prepend w = u) :
    (h.prepend w).comp v = (g.append w).comp v := by
  subst u
  have ea : (h.prepend w).comp v = (h.comp v).prepend w := by
    apply Sat.ext
    intro x y p
    simp [Category.assoc]
  have eb : (g.append w).comp v = g.comp (v.prepend w) := by
    apply Sat.ext
    intro x y p
    simp [Category.assoc]
  rw [ea, eb, b.eq, a.eq]
  apply Sat.ext
  intro x y p
  simp [Category.assoc]


theorem exists_lifts (x : Wrd I) {f : Sat S.mat S.mat d}
    (hf : S.scalar.Respects S.scalar f) : ∃ g, S.Lifts x f g := by
  choose g hg using fun l => (S.fixed x l).exists_chord (S.fixed x l) hf
  have nat {l m} (p : l ≤ m) :
      (g m).prepend (promote (S.X x) p) = (g l).append (promote (S.X x) p) := by
    obtain ⟨k,hk⟩ := (S.grid x l).clear
    obtain ⟨j,hj⟩ := (S.grid x m).clear
    apply (S.fixed x m).out_cancel (k ⊔ j) (hj.mono le_sup_right)
    intro a
    exact promote_sq (hg l (k ⊔ j) (hk.mono le_sup_left) a)
      (hg m (k ⊔ j) (hj.mono le_sup_right) a) (S.promote_fixed x p ..)
  refine ⟨Sat.ofSheets (plain d) id (fun _ => add_zero _) g nat, fun l => ?_⟩
  unfold onSlice
  erw [Sat.slice_ofSheets]
  exact hg l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
