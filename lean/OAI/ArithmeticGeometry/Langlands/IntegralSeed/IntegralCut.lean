module

public import OAI.ArithmeticGeometry.Langlands.IntegralSeed
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Sorting extensions of shifts of a candidate heart

Finite extension words, insertion sort across two frequency bands. The key
swap of two atoms uses kernels and cokernels in the input heart in the case
of adjacent frequencies.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.IntegralSeed

open NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject Ac

variable {C : TriCat.{0}} {A : Ac.{0}} {X Y Z : C} {i j : ℤ}

def atHz (F : AF A C.ac) (i : ℤ) (X : C) : Prop :=
  ∃ a, Nonempty (C.shift (C.unpack (F a)) i ≅ X)

variable {F : AF A C.ac}

lemma zeroHz :
    atHz F 0 X ↔ ∃ a, Nonempty (C.unpack (F a) ≅ X) := by simp [atHz]

lemma atHz.iso (x : atHz F i X) (e : X ≅ Y) : atHz F i Y :=
  let ⟨a,h⟩ := x
  ⟨a, ⟨h.some ≪≫ e⟩⟩

lemma atHz.shift (x : atHz F i X) (j : ℤ) : atHz F (i+j) (C.shift X j) :=
  let ⟨a,h⟩ := x
  ⟨a, ⟨(C.shift_add _ _ _).some ≪≫ (TriCat.shift_iso h.some j).some⟩⟩

def Ortho (X Y : C) : Prop := ∀ f : X ⟶ Y, f = 0

lemma Ortho.iso {W : C} (o : Ortho X Y) (e : X ≅ Z) (d : Y ≅ W) : Ortho Z W :=
  fun f => by
    rw [← cancel_epi e.hom, ← cancel_mono d.inv, comp_zero, zero_comp]; exact o _

lemma Ortho.shift (o : Ortho X Y) (i : ℤ) : Ortho (C.shift X i) (C.shift Y i) := by
  refine TriCat.shift_ind (p := fun i => Ortho (C.shift X i) (C.shift Y i)) ?_
    (fun i => ((C.susp_shift _ _).hom_zero (C.susp_shift _ _)).symm) i
  simpa using o

lemma atHz.ortho (x : atHz F i X) (y : atHz F j Y)
    (h : ∀ a b, Ortho (C.unpack (F a)) (C.shift (C.unpack (F b)) (j-i))) : Ortho X Y := by
  obtain ⟨a,ex⟩ := x
  obtain ⟨b,ey⟩ := y
  have k := C.shift_add (C.unpack (F b)) (j-i) i
  rw [sub_add_cancel] at k
  exact ((h a b).shift i).iso ex.some (k.some.symm ≪≫ ey.some)

section Swap
variable [Abel A] (h : IntegralSeed F)
include h

lemma swap_adjacent {B D : A}
    (t : C.ext (C.unpack (F B)) Y (C.shift (C.unpack (F D)) 1)) :
    ∃ U V, atHz F 1 U ∧ atHz F 0 V ∧ C.ext U Y V := by
  obtain ⟨k,g,t⟩ := t.rot' (C.shift_one _)
  obtain ⟨f,hf⟩ := h.full (k : Mor (F D) (F B))
  replace hf : (F.map f).untri = k := hf
  rw [← f.factor_incl, AF.map_seq, Mor.untri_seq] at hf
  rw [← hf] at t
  obtain ⟨_,u⟩ := (h.short f.short_factor).rot (C.shift_one _)
  exact ⟨_, _, ⟨_, ⟨.refl _⟩⟩, zeroHz.mpr ⟨_,⟨.refl _⟩⟩,
    u.oct_ext (h.short f.range.short) t⟩

lemma swap (x : atHz F i X) (z : atHz F j Z) (ij : i < j) (t : C.ext X Y Z) :
    ∃ U V, atHz F j U ∧ atHz F i V ∧ C.ext U Y V := by
  by_cases ha : j = 1+i
  · subst j
    have x' := x.shift (-i)
    have z' := z.shift (-i)
    rw [add_neg_cancel, zeroHz] at x'
    rw [add_neg_cancel_right] at z'
    obtain ⟨_,ex⟩ := x'
    obtain ⟨_,ez⟩ := z'
    obtain ⟨U,V,u,v,s⟩ := h.swap_adjacent
      ((t.shift (-i)).of_iso ex.some.symm (.refl _) ez.some.symm)
    have v' := v.shift i
    rw [zero_add] at v'
    have e := C.shift_add Y (-i) i
    rw [neg_add_cancel, TriCat.shift_zero] at e
    exact ⟨_, _, u.shift i, v', (s.shift i).of_iso (.refl _) e.some.symm (.refl _)⟩
  · obtain ⟨k,g,t⟩ := t.rot' (C.shift_neg_one _)
    have hk := (z.shift (-1)).ortho x (h.neg _ (by omega)) k
    rw [show k = (0 : C.shift Z (-1) ⟶ 0) ≫ (0 : 0 ⟶ X) from by simpa using hk] at t
    exact ⟨_, _, z, x, (C.shift_neg_one Z).tri.oct_ext (C.id₂ X) t⟩

end Swap

inductive Word (F : AF A C.ac) (S : ℤ → Prop) : C → Prop
| nil {X : C} : IsZero X → Word F S X
| cons {X Y Z : C} {i : ℤ} : S i → atHz F i X → Word F S Z → C.ext X Y Z → Word F S Y

variable {S T : ℤ → Prop}

lemma Word.zero : Word F S 0 := .nil (isZero_zero _)

lemma atHz.singleton (x : atHz F i X) (s : S i) : Word F S X :=
  .cons s x .zero (C.id₁ X).ext

lemma Word.iso (x : Word F S X) (e : X ≅ Y) : Word F S Y := by
  cases x with
  | nil h => exact .nil (h.of_iso e.symm)
  | cons a b c t => exact .cons a b c (t.of_iso (.refl _) e (.refl _))

lemma Word.ext (x : Word F S X) (z : Word F S Z) (t : C.ext X Y Z) : Word F S Y := by
  induction x generalizing Y with
  | nil h => exact z.iso (t.iso₂ h).some.symm
  | cons a b c u ih =>
    obtain ⟨_,e,e'⟩ := u.assoc t
    exact .cons a b (ih e') e

lemma Word.mono (x : Word F S X) (h : S ≤ T) : Word F T X := by
  induction x with
  | nil z => exact .nil z
  | cons a b _ t ih => exact .cons (h _ a) b ih t

lemma isZero_shift (z : IsZero X) (j : ℤ) : IsZero (C.shift X j) :=
  TriCat.shift_ind (p := fun j => IsZero (C.shift X j)) (by simpa using z)
    (fun _ => (C.susp_shift _ _).isZero_iff.symm) j

lemma Word.shift (x : Word F S X) (j : ℤ) (h : ∀ i, S i → T (i+j)) : Word F T (C.shift X j) := by
  induction x with
  | nil z => exact .nil (isZero_shift z _)
  | cons a b _ t ih => exact .cons (h _ a) (b.shift j) ih (t.shift j)

lemma word_susp (t : C.susp X Y) (h : ∀ i, S i ↔ T (i+1)) :
    Word F T Y ↔ Word F S X :=
  ⟨fun y =>
    (y.shift (-1) (T := S) (fun i ht => (h _).mpr (by simpa using ht))).iso
      ((C.shift_neg_one Y).iso' t).some,
   fun x =>
    (x.shift 1 (fun _ => (h _).mp)).iso ((C.shift_one X).iso t).some⟩

lemma Word.ortho (x : Word F S X) (y : Word F T Y)
    (h : ∀ i j, S i → T j →
      ∀ a b, Ortho (C.unpack (F a)) (C.shift (C.unpack (F b)) (j-i))) :
    Ortho X Y := by
  induction x with
  | nil z => exact fun _ => z.eq_of_src _ _
  | cons i a _ t ih =>
    refine t.left ?_ ih
    clear ih
    induction y with
    | nil z => exact fun _ => z.eq_of_tgt _ _
    | cons j b _ t ih => exact t.right (a.ortho b (h _ _ i j)) ih


variable [Abel A] (h : IntegralSeed F)
include h

lemma all_word (X : C) : Word F (fun _ => True) X := by
  let W := Word F (fun _ => True)
  have s : ∀ {X Y}, C.susp X Y → (W Y ↔ W X) := fun t => word_susp t (fun _ => .rfl)
  refine h.gen W ⟨Word.zero, ?_, fun t x z => x.ext z t, ?_⟩ ?_ X
  · intro X Y Z t y z
    exact ((s (C.shift_neg_one Z)).mp z).ext y (t.rot' (C.shift_neg_one Z))
  · intro X Y Z t x y
    exact y.ext ((s (C.shift_one X)).mpr x) (t.rot (C.shift_one X))
  · intro a
    exact (zeroHz.mpr ⟨_,⟨.refl _⟩⟩).singleton trivial

lemma swap_word (x : atHz F i X) (z : Word F S Z)
    (o : ∀ j, S j → i < j) (t : C.ext X Y Z) :
    ∃ U V, Word F S U ∧ atHz F i V ∧ C.ext U Y V := by
  induction z generalizing X Y with
  | nil hz => exact ⟨_, _, .zero, x.iso (t.iso₁ hz).some, (C.id₂ Y).ext⟩
  | cons a b _ u ih =>
    obtain ⟨_,r,s⟩ := t.assoc' u
    obtain ⟨_,_,f,g,v⟩ := h.swap x b (o _ a) s
    obtain ⟨_,r,s⟩ := v.assoc r
    obtain ⟨_,_,m,n,v⟩ := ih g s
    obtain ⟨_,r,s⟩ := r.assoc' v
    exact ⟨_, _, .cons a f m s, n, r⟩

lemma word_cut {H L : ℤ → Prop}
    (o : ∀ i, L i → ∀ j, H j → i < j) (mix : ∀ i, S i → H i ∨ L i)
    (x : Word F S X) :
    ∃ U V, Word F H U ∧ Word F L V ∧ C.ext U X V := by
  induction x with
  | nil z => exact ⟨_,_,.zero,.nil z,(C.id₂ _).ext⟩
  | cons i a _ t ih =>
    obtain ⟨_,_,u,v,e⟩ := ih
    obtain ⟨_,r,s⟩ := t.assoc' e
    rcases mix _ i with hi | hi
    · exact ⟨_,_,.cons hi a u s, v, r⟩
    · obtain ⟨_,_,u',v',e⟩ := h.swap_word a u (o _ hi) s
      obtain ⟨_,r,s⟩ := e.assoc r
      exact ⟨_,_,u',.cons hi v' v s,r⟩

def Q (h : IntegralSeed F) : Cuts C where
  High p := Word F (fun i => p < i)
  Low p := Word F (fun i => i ≤ p)
  high_iso := Word.iso
  low_iso := Word.iso
  high_susp s := word_susp s (by simp)
  low_susp s := word_susp s (by simp)
  high_mono w le := w.mono (fun _ gt => le.trans_lt gt)
  low_mono w le := w.mono (fun _ le' => le'.trans le)
  orth u v := u.ortho v fun i j iu jv =>
    h.neg _ (sub_neg.mpr (by exact_mod_cast jv.trans_lt iu))
  exists_cut p X :=
    h.word_cut (fun _ iu _ jv => by exact_mod_cast iu.trans_lt jv)
      (fun _ _ => lt_or_ge ..) (h.all_word X)
  bounded X := by
    induction h.all_word X with
    | nil z => exact ⟨0,0,.nil z,.nil z⟩
    | @cons _ _ _ i _ a _ t ih =>
      obtain ⟨p,q,u,v⟩ := ih
      exact ⟨min p (i-1), max q i,
        .cons (lt_of_le_of_lt (min_le_right ..) (by linarith)) a
          (u.mono (fun _ => lt_of_le_of_lt (min_le_left ..))) t,
        .cons (le_max_right ..) a
          (v.mono (fun _ e => le_trans e (le_max_left ..))) t⟩


lemma only_zero (x : Word F (fun i => i = 0) X) :
    ∃ a, Nonempty (C.unpack (F a) ≅ X) := by
  induction x with
  | nil z =>
    exact ⟨0, ⟨(F.map_isZero (.zero _)).isoZero.untri ≪≫ (isZero_zero _).iso z⟩⟩
  | cons i b _ t ih =>
    obtain ⟨_,r⟩ := ih
    rw [i, zeroHz] at b
    obtain ⟨_,l⟩ := b
    exact h.closed (t.of_iso l.some.symm (.refl _) r.some.symm)

lemma heart_word (X : h.Q.heart (-1/2)) : Word F (fun i => i = 0) X.1 := by
  let L := fun i : ℤ => (i : ℝ) ≤ -1/2
  have o : ∀ i, L i → ∀ j : ℤ, j = 0 → i < j := by
    rintro i (li : (i : ℝ) ≤ _) _ rfl
    exact_mod_cast (by linarith : (i : ℝ) < 0)
  have m : ∀ i : ℤ, (i : ℝ) ≤ -1/2 + 1 → i = 0 ∨ L i := by
    intro i hi
    have : i < 1 := by exact_mod_cast (by linarith : (i : ℝ) < 1)
    by_cases e : i = 0
    · exact Or.inl e
    · have : (i : ℝ) ≤ -1 := by exact_mod_cast (by omega : i ≤ -1)
      exact Or.inr (this.trans (by norm_num))
  obtain ⟨U,V,u,v,t⟩ := h.word_cut o m X.2.2
  have c : h.Q.IsCut (-1/2) U X.1 V := ⟨u.mono (by rintro _ rfl; norm_num),v,t⟩
  exact u.iso (c.iso (h.Q.cut_high X.2.1)).1.some

/-- The integral cuts with the prescribed heart. -/
public theorem cuts :
    ∃ (Q : Cuts C) (lands : ∀ a, Q.Ioc (-1/2) (-1/2 + 1) (C.unpack (F a))),
      (heartFunctor lands).IsEquiv ∧
      (∀ p X, Q.High p X ↔ Q.High ⌊p⌋ X) ∧
      (PosVanishing F → ∀ p X Y, Q.Low p X → Q.High p Y → ∀ f : X ⟶ Y, f = 0) := by
  have l : ∀ a, h.Q.Ioc (-1/2) (-1/2 + 1) (C.unpack (F a)) := fun a => by
    have s : atHz F 0 (C.unpack (F a)) := zeroHz.mpr ⟨_,⟨.refl _⟩⟩
    exact ⟨s.singleton (by norm_num), s.singleton (by norm_num)⟩
  refine ⟨h.Q, l, ⟨fun _ _ f => h.full f, fun _ _ _ _ e => h.faithful e, ?_⟩, ?_, ?_⟩
  · intro X
    obtain ⟨a,e⟩ := h.only_zero (h.heart_word X)
    exact ⟨a,⟨.heart e.some⟩⟩
  · intro p X
    exact ⟨fun x => h.Q.high_mono x (Int.floor_le p),
      fun x => Word.mono x (fun _ e => Int.floor_lt.mp (by exact_mod_cast e))⟩
  · intro w p X Y x y
    exact Word.ortho x y fun i j xi yj =>
      w _ (sub_pos.mpr (by exact_mod_cast xi.trans_lt yj))

end OAI.ArithmeticGeometry.Langlands.IntegralSeed
