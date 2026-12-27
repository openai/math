module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap.Writing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Comparison

/-! # Certifying finite extraction by a recurrence -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol BSD.Bound


namespace Scrap
open Rope P3

variable {R : Context} {S : Finset Nat.Primes}
abbrev Ensemble (R : Context) (S : Finset Nat.Primes) :=
  Entries S ⥤ Paired.Pair (dock R).Obj ℤ

local notation "Tile" => BSDSpec.Ports.Test

/-- A presentation of the analytic plant by recurrence. -/
structure Driver (P : Config) (A : Ensemble R S) extends OpenPort.Muster P A where
  id (x a) : (op (𝟙 x)).app (flash P a) = 𝟙 _
  comp {x y z} (f : x ⟶ y) (g : y ⟶ z) (a) :
    (op (f ≫ g)).app (flash P a) = (op f).app _ ≫ (op g).app _
  add {x y} (f g : x ⟶ y) (a) :
    (op (f + g)).app (flash P a) = (op f).app _ + (op g).app _
  row (x n) : ∑ i, (lines x).take n i ≫ (lines x).give n i = 𝟙 _
  still (x) : Still (sys x)
  give (x n i) : Static ((lines x).give n i)
  take (x n i) : Static ((lines x).take n i)

namespace Driver

variable {P : Config} {A : Ensemble R S} (m : Driver P A)

abbrev frame : Entries S ⥤ Tile ⥤ (dock R).Obj where
  obj x := stars (m.laws x)
  map f :=
    { app := fun a => (m.op f).app (flash P a)
      naturality := fun _ _ _ => (m.op f).arr _ }
  map_id x := NatTrans.ext (funext (m.id x))
  map_comp f g := NatTrans.ext (funext (m.comp f g))

instance : m.frame.Additive where
  map_add := NatTrans.ext (funext (m.add _ _))

variable [A.Additive]

abbrev flower := plantOf (dock R) m.frame A

lemma pick_natural {x y : Entries S} {t : Tile} {n}
    (u : (m.frame.obj x).obj t ⟶ (A.obj x).R n)
    (v : (m.frame.obj y).obj t ⟶ (A.obj y).R n)
    (h : ∀ f : x ⟶ y, u ≫ (A.map f).f n = (m.op f).app (flash P t) ≫ v) (f) :
    u ≫ m.flower.lane x y f n = (m.flower.star x y f).app t ≫ v := by
  change u ≫ (Relative.act A x y f).f n = (Relative.act m.frame x y f).app t ≫ v
  induction f using TensorProduct.inductionOn with
  | add f g ih ig =>
    rw [map_add,map_add]
    exact (Preadditive.comp_add ..).trans ((congr($ih + $ig)).trans (Preadditive.add_comp ..).symm)
  | tmul z f =>
    rw [Relative.act_tmul,Relative.act_tmul]
    exact (Linear.comp_smul ..).trans ((congrArg (z • ·) (h _)).trans (Linear.smul_comp ..).symm)

lemma send_natural {x y : Entries S} {t : Tile} {n}
    (u : (A.obj x).R n ⟶ (m.frame.obj x).obj t)
    (v : (A.obj y).R n ⟶ (m.frame.obj y).obj t)
    (h : ∀ f : x ⟶ y, u ≫ (m.op f).app (flash P t) = (A.map f).f n ≫ v) (f) :
    u ≫ (m.flower.star x y f).app t = m.flower.lane x y f n ≫ v := by
  change u ≫ (Relative.act m.frame x y f).app t = (Relative.act A x y f).f n ≫ v
  induction f using TensorProduct.inductionOn with
  | add f g ih ig =>
    rw [map_add,map_add]
    exact (Preadditive.comp_add ..).trans ((congr($ih + $ig)).trans (Preadditive.add_comp ..).symm)
  | tmul z f =>
    rw [Relative.act_tmul,Relative.act_tmul]
    exact (Linear.comp_smul ..).trans ((congrArg (z • ·) (h _)).trans (Linear.smul_comp ..).symm)

lemma static_comp {X Y Z : (dock R).Obj} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Static f) (k : Static g) : Static (f ≫ g) := by
  rw [Static,Functor.map_comp,h,k]

abbrev strip (P : Config) (tier : ℕ) (n) : Plant.Strip n where
  I := Σ i, Key (P.cell tier n i)
  test j := glass j.2
  face _ := rfl

def pull (n) : m.flower.Pull n where
  toStrip := strip P 0 n
  pick x j := (m.sys x).inv (glaze j.2) ≫ (m.lines x).give n j.1
  send x j := (m.lines x).take n j.1 ≫ (m.sys x).arr (glaze j.2).le
  constant x j :=
    ⟨static_comp (m.still x (.inv _ (glaze j.2)) rfl) (m.give ..),
      static_comp (m.take ..) (m.still x (.arr (glaze j.2).le) rfl)⟩
  split x := by
    rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl ?_) (m.row x n)
    intro i _
    simp_rw [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc ((m.sys x).arr _), ← Preadditive.sum_comp]
    rw [sum_glass _ (m.laws x),Category.id_comp]
  natural x y f j := by
    refine ⟨m.pick_natural _ _ (fun g => ?_) f,m.send_natural _ _ (fun g => ?_) f⟩
    · rw [Category.assoc,(m.inter g).give]
      exact (m.op g).slice.inv_assoc (glaze j.2) _
    · erw [Category.assoc,(m.op g).arr]
      exact (m.inter g).take_assoc _ _ _

omit [A.Additive] in
lemma delta (x) (t : Paired.Tag) (n : ℤ) :
    Written (m.frame.obj x) 5 (((A.obj x).blocks - Paired.Blocks.basic _).get t n) := by
  obtain ⟨_,_,_,w⟩ := program_quality P 0
  rw [(m.realizes x).blocks,Script.blocks,add_sub_cancel_left,Script.perturbation_get]
  exact total fun i => total fun j =>
    left (m.take ..) (right ((runGrid (m.laws x) (m.still x) (w.delta t n) i j).mono
      (by linarith [P.min_le])) (m.give ..))

lemma deltas (x n) :
    let Y := m.flower.system.obj x
    let Q := m.flower.ambient x
    Written Y 5 (Q.a n) ∧ Written Y 5 (Q.b n) ∧ Written Y 5 (Q.c n) ∧
      Written Y 5 (Q.p n - 𝟙 _) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using! m.delta x .a n
  · simpa using! m.delta x .b n
  · simpa using! m.delta x .c n
  · simpa using! m.delta x .p n

def pen (x : Entries S) {d e} (g : Grid P 1 d 0 e)
    (j : (strip P 1 d).I) : (m.frame.obj x).obj (glass j.2) ⟶ (A.obj x).R e :=
  (m.sys x).inv (glaze j.2) ≫ ∑ i, (m.sys x).run g j.1 i ≫ (m.lines x).give e i

omit [A.Additive] in
lemma pen_words {x d e} {g : Grid P 1 d 0 e} {V c n q r}
    (h : Grid.Fine V c n q (-0.1) r g) (j) :
    Written (m.frame.obj x) (-1) (m.pen x g j) :=
  .mono (left (m.still x (.inv _ (glaze j.2)) rfl)
    (total (fun i => right (runGrid (m.laws x) (m.still x) h j.1 i) (m.give ..))))
    (by norm_num)

lemma pen_natural {x y d e} (f) (g : Grid P 1 d 0 e) (j) :
    m.pen x g j ≫ m.flower.lane x y f _ =
      (m.flower.star x y f).app _ ≫ m.pen y g j := by
  apply pick_natural
  intro g
  unfold pen
  erw [← (m.op g).slice.inv_assoc (glaze j.2)]
  rw [Category.assoc]
  congr 1
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc,(m.inter g).give,(m.op g).run_assoc]
  rfl

lemma static_eqToHom {X Y : (dock R).Obj} (h : X = Y) :
    Static (eqToHom h) := by
  rw [Static, eqToHom_map]

lemma echo_lane {x y d e} (f) (h : d = e) :
    eqToHom (congrArg (A.obj x).R h) ≫ m.flower.lane x y f e =
    m.flower.lane x y f d ≫ eqToHom (congrArg (A.obj y).R h) := by
  subst e; simp

def read (n : ℤ) : m.flower.Read n where
  toStrip := strip P 1 (n+1)
  echo x j := m.pen x ((program P).readOld (n+1)) j ≫
    eqToHom (congrArg (A.obj x).R (add_sub_cancel_right ..))
  head x j := m.pen x ((program P).readNew (n+1)) j
  words x j := by
    obtain ⟨_,_,_,w⟩ := program_quality P 0
    exact ⟨right (m.pen_words (w.readOld _) j) (static_eqToHom _),
      m.pen_words (w.readNew _) j⟩
  natural x y f j := by
    refine ⟨?_,m.pen_natural ..⟩
    erw [Category.assoc,m.echo_lane f (add_sub_cancel_right ..),
      ← Category.assoc,m.pen_natural,Category.assoc]

end Driver
end Scrap
end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
