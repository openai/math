module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Atelier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Density

/-!
# Monochromatic stars suffice

The universal property of formal faces remains true using only
stars tiny relative to a given admissible palette and the tile
scale. The time-width part uses general subdivision results.
For the colour part, impose monochromaticity bit-by-bit. The
readings at the previous step are recovered via the two-piece
subdivision pullback; compatibility follows because these
subdivisions are functorial (fixed leaf and root).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat Stars Raw Mobile Phase
open scoped Classical

universe v u
variable {p : Nat.Primes} {W V : Coloring} {J : Finset ℝ} {s t : Faces J}
variable {i j : ℝ}


namespace Atelier

variable {U : Atelier J p}
variable {C : Type u} [Category.{v} C]

public abbrev move (X : U.Wheel ⥤ C) {A : U.Key s} {B : U.Key t} (h : A.wheel ≤ B.wheel) :
    X.obj A.wheel ⟶ X.obj B.wheel := X.map (homOfLE h)

variable {X : U.Wheel ⥤ C}

public abbrev read (F : FaceLimit X) (A : U.Key s) :
    F.diagram.obj s.val ⟶ X.obj A.wheel :=
  F.proj _ le_rfl

public structure Reads (F : FaceLimit X) (P : U.Key s → Prop) : Prop where
  hom_ext {T : C} {f g : T ⟶ F.diagram.obj s.val} :
    (∀ A, P A → f ≫ read F A = g ≫ read F A) → f = g
  lift {T : C} (z : ∀ A, P A → (T ⟶ X.obj A.wheel)) :
    (∀ A B (ha hb) (h : A.wheel ≤ B.wheel), z A ha ≫ move X h = z B hb) →
    ∃ f : T ⟶ F.diagram.obj s.val, ∀ A ha, f ≫ read F A = z A ha

@[reassoc] public lemma read_move (F : FaceLimit X) {A : U.Key s} {B : U.Key t}
    (h : A.wheel ≤ B.wheel) (e : s ≤ t) :
    read F A ≫ move X h =
      F.diagram.map (homOfLE (show s.val ≤ t.val from e)) ≫ read F B :=
  (F.proj_map _ _).trans (F.map_proj ..).symm

@[reassoc] public lemma read_same (F : FaceLimit X) {A B : U.Key s} (h : A.wheel ≤ B.wheel) :
    read F A ≫ move X h = read F B :=
  F.proj_map _ _

structure Piece (P Q : U.Key s → Prop) where
  out : U.Key s → U.Key s
  le (A) : A.wheel ≤ (out A).wheel
  in_Q (A) : P A → Q (out A)
  mono (A B) : A.wheel ≤ B.wheel → (out A).wheel ≤ (out B).wheel

variable {P Q : U.Key s → Prop}

structure Fork (X : U.Wheel ⥤ C) (L R : Piece P Q) (A : U.Key s) : Prop where
  ext {T} (x y : T ⟶ X.obj A.wheel) :
    x ≫ move X (L.le A) = y ≫ move X (L.le A) →
    x ≫ move X (R.le A) = y ≫ move X (R.le A) → x = y
  lift {T} (u : T ⟶ X.obj (L.out A).wheel) (v : T ⟶ X.obj (R.out A).wheel) :
    ∃ x : T ⟶ X.obj A.wheel, x ≫ move X (L.le A) = u ∧ x ≫ move X (R.le A) = v

lemma reads_step {F : FaceLimit X} (h : Reads F P) (sub : Q ≤ P)
    (L R : Piece P Q) (fork : ∀ A, Fork X L R A) :
    Reads F Q where
  hom_ext k := h.hom_ext fun A ha => (fork A).ext _ _
    (by rw [Category.assoc, Category.assoc, read_same, k _ (L.in_Q _ ha)])
    (by rw [Category.assoc, Category.assoc, read_same, k _ (R.in_Q _ ha)])
  lift z k := by
    choose x a b using fun A (ha : P A) =>
      (fork A).lift (z _ (L.in_Q _ ha)) (z _ (R.in_Q _ ha))
    obtain ⟨f,g⟩ := h.lift x (by
      intro A B ha hb e
      have sq (L : Piece P Q) :
          move X e ≫ move X (L.le B) = move X (L.le A) ≫ move X (L.mono A B e) :=
        by rw [move, move, move, move, ← X.map_comp, ← X.map_comp]; rfl
      exact (fork B).ext _ _
        (by rw [Category.assoc,sq L,← Category.assoc,a,a, k _ _ _ (L.in_Q _ hb)])
        (by rw [Category.assoc,sq R,← Category.assoc,b,b, k _ _ _ (R.in_Q _ hb)]))
    refine ⟨f,fun A ha => ?_⟩
    have hb := sub _ ha
    rw [g A hb]
    exact (fork A).ext _ _
      (by rw [a,k _ _ _ (L.in_Q _ hb)])
      (by rw [b,k _ _ _ (R.in_Q _ hb)])

namespace Key

def Short (A : U.Key s) : Prop :=
  ∀ i, Outer s i → ShortWind (16 * Tile.span p) (A.wind i)

abbrev Test (W : Coloring) (s : Faces J) := {i // Outer s i} × W.Color

def Focus (F : Finset (Test W s)) (A : U.Key s) : Prop :=
  A.Short ∧ ∀ j ∈ F, ∀ g g', A.wind j.1 g ≠ 0 → A.wind j.1 g' ≠ 0 →
    (W.paint g = j.2 ↔ W.paint g' = j.2)

lemma Focus.trim {F : Finset (Test W s)} {A B : U.Key s} (h : Focus F A)
    (k : Trim A.star B.star) : Focus F B := by
  have ne (i) (hi : Outer s i) (g) (hg : B.wind i g ≠ 0) : A.wind i g ≠ 0 :=
    fun e => hg (le_antisymm ((k.wind i hi g).trans e.le) (Window.zero_le _))
  exact ⟨fun i hi => (h.1 i hi).of_le (k.wind i hi),
    fun j hj _ _ u v => h.2 j hj _ _ (ne _ j.1.property _ u) (ne _ j.1.property _ v)⟩

variable (A : U.Key s) (i : {i // Outer s i})
def part (c : Set W.Color) (g : G) : Window :=
  if W.paint g ∈ c then A.wind i g else 0

lemma part_le (c : Set W.Color) : A.part i c ≤ A.wind i := by
  intro g
  unfold part
  split
  · exact le_rfl
  · exact Window.zero_le _

variable (hw : U.Allows W)

def child (hw : U.Allows W) (c : Set W.Color) : U.Key s where
  wind := (A.star.setWind i (A.part i c)).wind
  ok := U.stage.domain.habitat.down A.ok i.property
    (hw.zip (A.hue i) (fun b w => if b ∈ c then w else 0))
    (A.part_le i c)

lemma trim_child (c : Set W.Color) : Trim A.star (A.child i hw c).star :=
  Trim.setWind (A.part_le i c)

lemma child_eq (c : Set W.Color) : (A.child i hw c).star.wind i = A.part i c :=
  Aster.setWind_wind_self ..

lemma mem_child {c : Set W.Color} {g} (h : (A.child i hw c).star.wind i g ≠ 0) :
    W.paint g ∈ c := by
  rw [child_eq] at h
  exact of_not_not fun hn => h (_root_.ite_eq_right hn)

lemma mask_child {x} (c : Set W.Color) :
    x ∈ (A.child i hw c).star.mask ↔ x ∈ A.star.mask ∧
      W.paint (x.g i * (x.g (prong s))⁻¹) ∈ c := by
  constructor
  · exact fun h => ⟨(A.trim_child i hw c).le.2 h,
      A.mem_child i hw (Good.of_mask h i i.property)⟩
  · rintro ⟨h,e⟩
    refine ⟨h.1,fun j hj => ?_⟩
    obtain rfl|n := eq_or_ne j i.val
    · rw [child_eq,part,_root_.ite_eq_left e]; exact h.2 _ hj
    · rw [show (A.child i hw c).star.wind j = A.star.wind j from
        Aster.setWind_wind_of_ne _ n _]
      exact h.2 _ hj

def cut (c : Set W.Color) : BinaryCut ℝ G where
  parent := A.star
  i := i
  leaf := i.property
  u := A.part i c
  v := A.part i cᶜ
  both := A.part i (∅ : Set W.Color)
  hi g _ := by
    change A.wind _ _ _ = _
    by_cases h : W.paint g ∈ c <;> simp [part,h,Window.nonneg]
  lo g _ := by
    by_cases h : W.paint g ∈ c <;> simp [part,h,Window.nonneg]
  sep := by
    refine ⟨1,zero_lt_one,?_⟩
    intro g t s
    by_cases h : W.paint g ∈ c <;> simp [part,h,(Window.nonneg _ _).not_gt]

variable (F : Finset (Test W s)) (d : Test W s)

def piece (hw : U.Allows W) (F : Finset (Test W s)) (d : Test W s) (c : Set W.Color)
    (h : ∀ x ∈ c, ∀ y ∈ c, x = d.2 ↔ y = d.2) :
    Piece (U := U) (Focus F) (Focus (insert d F)) where
  out A := A.child d.1 hw c
  le A := (A.trim_child ..).le
  in_Q A ha := by
    have k := ha.trim (A.trim_child d.1 hw c)
    refine ⟨k.1, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨fun _ _ u v => h _ (A.mem_child d.1 hw u) _ (A.mem_child d.1 hw v), k.2⟩
  mono A B e := by
    refine ⟨e.1,?_⟩
    intro x hx
    obtain ⟨y,z⟩ := (B.mask_child ..).mp hx
    exact (A.mask_child ..).mpr ⟨e.2 y,z⟩

include hw in
lemma focus_insert {Y : FaceLimit X} (hX : Subdivision X) (h : Reads Y (Focus F)) :
    Reads Y (Focus (insert d F)) := by
  refine reads_step h ?_
    (piece hw F d {d.2} (by simp))
    (piece hw F d {d.2}ᶜ (fun _ u _ v => iff_of_false u v)) ?_
  · exact fun _ k => ⟨k.1,fun _ hj => k.2 _ (Finset.mem_insert_of_mem hj)⟩
  intro A
  have pb := hX.pullback (A.cut d.1 {d.2}) ⟨A.ok,
    (A.child d.1 hw {d.2}).ok,
    (A.child d.1 hw {d.2}ᶜ).ok,
    (A.child d.1 hw ∅).ok⟩
  have z := hX.empty (A.child d.1 hw ∅).wheel
    (eq_empty_iff_forall_notMem.mpr fun _ k => ((A.mask_child ..).mp k).2)
  constructor
  · exact fun _ _ => pb.hom_ext
  · intro T u v
    exact ⟨pb.lift u v (z.eq_of_tgt ..), pb.lift_fst .., pb.lift_snd ..⟩

end Key

variable [HasZeroMorphisms C] (Y : FaceLimit X)

lemma reads_short (hX : Subdivision X) (s : Faces J) :
    Reads Y (Key.Short (s := s)) := by
  let R (a : U.Wheel) := ∃ A : U.Key s, A.Short ∧ A.wheel = a
  have thick : Stars.Thick (U.n.base U.live)
      (fun a => a.val.face = s.val ∧ a.val.root = prong s) R := by
    constructor
    · rintro _ ⟨A,_,rfl⟩; exact ⟨rfl,rfl⟩
    · exact fun _ _ h k => ⟨k.face.symm.trans h.1,k.root.symm.trans h.2⟩
    · intro a h
      refine ⟨16 * Tile.span p, by linarith [Tile.span_pos p], ?_⟩
      rintro ⟨⟨f,r,hr,w⟩,ok⟩ k l
      have e : f = _ := k.face.symm.trans h.1
      have e' : r = _ := k.root.symm.trans h.2
      subst f r
      exact ⟨⟨w,ok⟩,l.2,rfl⟩
  have rep := (thick.represents U.stage.domain.habitat hX _).mp
    (Y.fixed U.stage.domain hX _ _ (prong_mem s))
  constructor
  · intro _ _ _ h
    refine rep.hom_ext ?_
    rintro _ ⟨A,ha,rfl⟩
    exact h A ha
  intro T z k
  choose A h e using fun a (r : R a) => r
  let g a r := z (A a r) (h a r) ≫ X.map (homOfLE (e a r).le)
  have g_eq (B) (b : Key.Short B) : g B.wheel ⟨B,b,rfl⟩ = z B b :=
    k _ B _ b (e _ _).le
  obtain ⟨l,v⟩ := rep.liftExists ⟨g,by
    rintro _ _ f ⟨B,b,rfl⟩ ⟨D,d,rfl⟩
    rw [g_eq B b,g_eq D d]
    exact k _ _ b d (leOfHom f)⟩
  exact ⟨l,fun B b => (v _ ⟨B,b,rfl⟩).trans (g_eq B b)⟩

open Key in
/-- Formal faces are read on tiny tests at any allowed palette. -/
public lemma reads_tiny (hX : Subdivision X) (hw : U.Allows W) (s : Faces J) :
    Reads Y (fun A : U.Key s => A.Tiny W) := by
  have all (F : Finset (Test W s)) : Reads Y (Focus F) := by
    induction F using Finset.induction with
    | empty =>
      have e : Focus (∅ : Finset (Test W s)) = Short (U := U) := by
        funext A
        simp [Focus]
      rw [e]
      exact reads_short Y hX s
    | @insert d F _ ih => exact focus_insert hw _ _ hX ih
  have : Finite {i // Outer s i} :=
    (s.val.finite_toSet.subset (fun _ (h : Outer s _) => h.1)).to_subtype
  let := Fintype.ofFinite (Test W s)
  have e : (fun A : U.Key s => A.Tiny W) = Focus (W := W) Finset.univ := by
    ext A
    constructor
    · exact fun h => ⟨h.short, fun d _ _ _ u v => by rw [h.hue d.1.2 u v]⟩
    · intro h
      refine ⟨h.1,?_⟩
      intro i hi g g' u v
      exact (h.2 (⟨i,hi⟩,W.paint g') (Finset.mem_univ _) _ _ u v).mpr rfl
  rw [e]
  exact all _

end Atelier
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
