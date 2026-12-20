module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Impress

/-!
# Panels

A panel at any register represented homogeneously. Verifying
columns by coordinate calculations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

namespace Plate

open Wire

lemma loop_apply (g : A ⟶ᵍ B) (f : A ⟶ᵍ A) (i j) :
    loop g f i j = bead (carried g f) := by
  rw [loop,line_apply,ite_eq_left (Subsingleton.elim ..)]

lemma loop_id (g : A ⟶ᵍ B) :
    loop g (c.S.F.id A) = 1 := by
  ext i j : 1
  rw [loop_apply,Matrix.one_apply,ite_eq_left (Subsingleton.elim ..)]
  simp [carried]

lemma loop_seq (g : A ⟶ᵍ B) (f h : A ⟶ᵍ A) :
    loop g (f ≫ᵍ h) = loop g h * loop g f := by
  simp only [loop,line_comp]
  congr 1
  funext i
  exact c.S.F.faithful (by simp [carried])

lemma pr_inc (a : c.g.G) (I : Slots) (i) :
    pr a I i * inc a I i = 1 :=
  back_fwd _ (Function.injective_of_subsingleton _)

lemma pr_inc_ne (a : c.g.G) (I : Slots) (i j) (h : i ≠ j) :
    pr a I i * inc a I j = 0 :=
  back_fwd_disjoint _ _ (fun _ _ => h)

lemma split (a : c.g.G) (I : Slots) [DecidableEq I] :
    ∑ i, inc a I i * pr a I i = 1 := by
  ext j k : 1
  simp [Matrix.sum_apply,Matrix.mul_apply,inc,pr,fwd_apply,back_apply,mul_ite,Matrix.one_apply]

lemma loops_inc (g : A ⟶ᵍ c.g.R a) (I : Slots) (f : I → (A ⟶ᵍ A)) (i) :
    loops g I f * inc a I i = inc a I i * loop g (f i) := by
  simp [loops,inc,fwd,loop,line_comp]

lemma pr_mix_inc (a : c.g.G) (I : Slots) [DecidableEq I] (g : I.GLQ) (i j) :
    pr a I i * (mixer _ I g * inc a I j) = (g (Pi.single j 1) i) • (1 : Wire (c.g.R a) Uno Uno) := by
  ext k l : 1
  rw [pr,inc,back_mul,mul_fwd,mixer_apply,Matrix.smul_apply,
    Matrix.one_apply,ite_eq_left (Subsingleton.elim ..),Algebra.smul_def,mul_one]

lemma perm_inc (a : c.g.G) (I J : Slots) (e : I ≃ J) (i) :
    fwd _ e * inc a I i = inc a J (e i) :=
  fwd_comp ..

lemma block_inc (a : c.g.G) (K I : Slots) (k i) :
    block a K I k * inc a I i = inc a (K.prod I) (k,i) :=
  fwd_comp ..

end Plate

namespace Loom

open Plate

def token (a : c.g.G) : c.studio.Obj :=
  (Shape.dot a).blank

def col (a : c.g.G) (I : Slots) : Column (token a) I where
  C := (column a I).blank
  inc i := (spot a).wire (spread a I) (inc a I i)
  pr i := (spread a I).wire (spot a) (pr a I i)
  pr_inc i :=
    (((spread a I).shows (spot a) _).comp ((spot a).shows _ _)).same
      ((spot a).shows_unit) (pr_inc a I i)
  pr_inc_ne i j h :=
    (((spread a I).shows (spot a) _).comp ((spot a).shows _ _)).same
      ((spot a).shows_zero _) (pr_inc_ne a I i j h)
  sum := by
    classical
    exact (Shows.sum (fun i =>
        ((spot a).shows (spread a I) (inc a I i)).comp
          ((spread a I).shows (spot a) (pr a I i))) Finset.univ).same
      ((spread a I).shows_unit) (Plate.split a I)

lemma shows_inc (a : c.g.G) (I : Slots) (i) :
    (spot a).Shows (spread a I) (inc a I i) ((col a I).inc i) :=
  (spot a).shows _ _

lemma shows_pr (a : c.g.G) (I : Slots) (i) :
    (spread a I).Shows (spot a) (pr a I i) ((col a I).pr i) :=
  (spread a I).shows _ _

def endo (g : A ⟶ᵍ c.g.R a) (f : A ⟶ᵍ A) :
    c.studio.Hom (token a) (token a) :=
  (spot a).wire (spot a) (loop g f)

lemma shows_endo (g : A ⟶ᵍ c.g.R a) (f : A ⟶ᵍ A) :
    (spot a).Shows (spot a) (loop g f) (endo g f) :=
  (spot a).shows _ _

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]

def panel (g : A ⟶ᵍ c.g.R a) : Panel c.S c.drawing A (token a) where
  raw := (single g).stamp (spot a)
  col := col a
  slots I := (wide g I).stamp (spread a I)
  act := endo g
  act_id := (shows_endo g _).same ((spot a).shows_unit) (loop_id g)
  act_seq f h :=
    (shows_endo g _).same ((shows_endo g h).comp (shows_endo g f)) (loop_seq ..)
  raw_act f := cut_loop g (spot a) f
  cut_ctrl I f := by
    have s := (spread a I).shows (spread a I) (loops g I f)
    exact ⟨_,fun i => (s.comp (shows_inc a I i)).same
      ((shows_inc a I i).comp (shows_endo g (f i))) (loops_inc g I f i),
      fun _ => cut_ctrl g (spread a I) f⟩
  cut_mix I _ f := by
    have s := (spread a I).shows (spread a I) (mixer _ I f)
    exact ⟨_,fun i j => ((shows_pr a I i).comp (s.comp (shows_inc a I j))).same
      ((spot a).shows_scal _) (pr_mix_inc a I f i j),
      fun _ => cut_mix g (spread a I) f⟩
  cut_perm I J e := by
    have s := (spread a I).shows (spread a J) (Wire.fwd _ e)
    exact ⟨_,fun i => (s.comp (shows_inc a I i)).same
      (shows_inc a J (e i)) (perm_inc a I J e i),
      fun _ => cut_perm g (spread a I) (spread a J) e⟩
  raw_stack I := cut_stack g (spot a) (spread a I)
  cut_stack K I := by
    have s (k) := (spread a I).shows (spread a (K.prod I)) (block a K I k)
    exact ⟨fun k => (spread a I).wire (spread a (K.prod I)) (block a K I k),
      fun k i => ((s k).comp (shows_inc a I i)).same
        (shows_inc a (K.prod I) (k,i)) (block_inc a K I k i),
      fun _ => cut_block g K (spread a I) (spread a (K.prod I))⟩

end Loom
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
