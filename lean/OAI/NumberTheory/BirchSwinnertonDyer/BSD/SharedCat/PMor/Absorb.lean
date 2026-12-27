module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open CochainComplex HomComplex

namespace BSD.SharedCat

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  {X Y Z : CochainComplex C ℤ} {k : ℤ}

namespace PMor

/-- Power of an endomorphism. -/
def iter (p : PMor k X X) : ℕ → PMor k X X
  | 0 => ofHom k (𝟙 _)
  | n+1 => (p.iter n).comp p

section
variable (p : PMor k X X)

@[simp] lemma iter_zero : p.iter 0 = ofHom k (𝟙 _) := rfl

lemma iter_succ (n) : p.iter (n+1) = (p.iter n).comp p := rfl

@[simp] lemma iter_one : p.iter 1 = p := by simp [iter_succ]

lemma iter_add (n m) : p.iter (n+m) = (p.iter n).comp (p.iter m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, iter_succ, iter_succ, ih, comp_assoc]

lemma iter_succ' (n) : p.iter (n+1) = p.comp (p.iter n) := by rw [add_comm, iter_add, iter_one]

@[simp] lemma map_iter (F : C ⥤ D) [F.Additive] (n) :
    (p.iter n).map F = (p.map F).iter n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iter_succ, iter_succ, map_comp, ih]

lemma class_iter (hp : p.classOf ≫ p.classOf = p.classOf) {n} (hn : 0 < n) :
    (p.iter n).classOf = p.classOf := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih => rw [iter_succ, classOf_comp, ih (by omega), hp]

end

variable [FDel C] [FDel D] {a b c : ℝ}

/-- Delay bound on all components of a partial map. -/
def Delayed (f : PMor k X Y) (a : ℝ) : Prop := ∀ n, Del a (f.f n)

/-- Homotopy with delay. No delay bound on the maps themselves. -/
def DelEq (a : ℝ) (f g : PMor k X Y) : Prop :=
  ∃ e : f.Homotopy g, ∀ i j h, Del a (e.h.v i j h)

namespace Delayed

variable {f : PMor k X Y} {g : PMor k Y Z}

lemma mono (hf : f.Delayed a) (h : b ≤ a) : f.Delayed b :=
  fun i => (hf i).mono h

@[simp] lemma id : (ofHom k (𝟙 X)).Delayed 0 := by simp [Delayed]

lemma comp (hf : f.Delayed a) (hg : g.Delayed b) : (f.comp g).Delayed (a+b) := by
  intro i; rw [comp_f]; exact (hf i).comp (hg i)

lemma map (hf : f.Delayed a) (F : C ⥤ D) [F.Additive] [PreservesDel F] :
    (f.map F).Delayed a := fun i => (hf i).map F

lemma iter {p : PMor k X X} (hp : p.Delayed a) (n : ℕ) :
    (p.iter n).Delayed (n • a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, iter_succ]; exact ih.comp hp

end Delayed

namespace DelEq

variable {f g h : PMor k X Y}

lemma mono (e : DelEq a f g) (h : b ≤ a) : DelEq b f g := by
  obtain ⟨e,t⟩ := e
  exact ⟨e,fun _ _ _ => (t ..).mono h⟩

lemma class_eq (e : DelEq a f g) : f.classOf = g.classOf := PMor.class_eq e.choose

@[refl,simp] lemma refl (f : PMor k X Y) : DelEq a f f :=
  ⟨HomotopyLE.refl _, fun _ _ _ => Del.zero⟩

@[symm] lemma symm : DelEq a f g → DelEq a g f
  | ⟨e,t⟩ => ⟨e.symm, fun _ _ _ => (t ..).neg⟩

lemma trans : DelEq a f g → DelEq a g h → DelEq a f h
  | ⟨e,t⟩,⟨e',t'⟩ => ⟨e.trans e', fun _ _ _ => (t ..).add (t' ..)⟩

instance : Trans (DelEq (k := k) (X := X) (Y := Y) a) (DelEq a) (DelEq a) := ⟨trans⟩

lemma map (F : C ⥤ D) [F.Additive] [PreservesDel F] :
    DelEq a f g → DelEq a (f.map F) (g.map F)

  | ⟨e,t⟩ => ⟨e.map F, fun _ _ _ => (t ..).map F⟩

lemma pre {p : PMor k Z X} (e : DelEq a f g) (hp : p.Delayed b) :
    DelEq (b+a) (p.comp f) (p.comp g) := by
  obtain ⟨e,t⟩ := e
  refine ⟨e.pre p, fun i j h => ?_⟩
  change Del _ ((p.coe.comp e.h (zero_add _)).v i j h)
  rw [Cochain.zero_cochain_comp_v]
  exact (hp i).comp (t ..)

lemma post {p : PMor k Y Z} (e : DelEq a f g) (hp : p.Delayed b) :
    DelEq (a+b) (f.comp p) (g.comp p) := by
  obtain ⟨e,t⟩ := e
  refine ⟨e.post p, fun i j h => ?_⟩
  change Del _ ((e.h.comp p.coe (add_zero _)).v i j h)
  rw [Cochain.comp_v _ _ _ _ _ _ h (add_zero _)]
  exact (t ..).comp (hp j)

lemma exists_of_class (e : f.classOf = g.classOf)
    (hX : {i | ¬ IsZero (X.X i)}.Finite) : ∃ a, DelEq a f g := by
  obtain ⟨e⟩ := (class_eq_iff _ _).mp e
  choose t ht using fun i => exists_del (e.h.v i _ rfl)
  obtain ⟨a,ha⟩ := (hX.image t).bddBelow
  refine ⟨a,e,?_⟩
  rintro i _ rfl
  by_cases hi : IsZero (X.X i)
  · rw [hi.eq_of_src (e.h.v i _ rfl) 0]
    exact Del.zero
  · exact (ht i).mono (ha ⟨i,hi,rfl⟩)

end DelEq

variable {p : PMor k X X} {f g : PMor k X Y}

/-- Repeated absorption. -/
lemma absorb_iter (hp : p.Delayed a) (ha : 0 ≤ a) (e : DelEq b (p.comp f) f)
    (m n : ℕ) :
    DelEq (m • a + b) ((p.iter (m+n)).comp f) ((p.iter m).comp f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine DelEq.trans ?_ ih
    rw [← Nat.add_assoc, iter_succ, comp_assoc]
    exact (e.pre (hp.iter _)).mono (add_le_add_left (nsmul_le_nsmul_left ha (by omega)) _)

lemma absorb_iter_zero (hp : p.Delayed a) (ha : 0 ≤ a) (e : DelEq b (p.comp f) f)
    (n : ℕ) :
    DelEq b ((p.iter n).comp f) f := by
  simpa using absorb_iter hp ha e 0 n

/-- After powering, a homotopy projector of positive delay has both the
representative and idempotence homotopy of arbitrarily large delay. -/
theorem powering (hp : p.Delayed a) (ha : 0 < a)
    (idem : p.classOf ≫ p.classOf = p.classOf)
    (hX : {i | ¬ IsZero (X.X i)}.Finite)
    (c : ℝ) :
    ∃ n : ℕ, 0 < n ∧ (p.iter n).Delayed c ∧
      DelEq c ((p.iter n).comp (p.iter n)) (p.iter n) := by
  obtain ⟨b,e⟩ := DelEq.exists_of_class
    (show (p.comp p).classOf = p.classOf from idem) hX

  obtain ⟨n,hn⟩ := Archimedean.arch (max c (c - b)) ha
  rw [max_le_iff, sub_le_iff_le_add] at hn
  refine ⟨n+1, by omega, (hp.iter _).mono ?_, ?_⟩
  · exact hn.1.trans (nsmul_le_nsmul_left ha.le (by omega))
  · rw [← iter_add, show n+1+(n+1)=n+(n+1)+1 by omega, iter_succ (n := n + (n+1))]
    exact (absorb_iter hp ha.le e n (n+1)).mono hn.2

/-- Absorption trick. The comparison homotopy may initially have had
poor delay. Actual idempotence isn't needed. -/
theorem absorb_compare (hp : p.Delayed a) (ha : 0 < a)
    (ef : DelEq b (p.comp f) f) (eg : DelEq b (p.comp g) g)
    (h : p.classOf ≫ f.classOf = p.classOf ≫ g.classOf)
    (hX : {i | ¬ IsZero (X.X i)}.Finite) :
    DelEq b f g := by
  obtain ⟨d,e⟩ := DelEq.exists_of_class
    (show (p.comp f).classOf = (p.comp g).classOf from h) hX
  obtain ⟨n,hn⟩ := Archimedean.arch (b - d) ha
  refine (absorb_iter_zero hp ha.le ef (n+1)).symm.trans <|
    DelEq.trans ?_ (absorb_iter_zero hp ha.le eg (n+1))
  rw [iter_succ, comp_assoc, comp_assoc]
  exact (e.pre (hp.iter n)).mono (sub_le_iff_le_add.mp hn)

end PMor

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
