module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Stage.Join

/-!
# List systems for literal subgroups

A subgroup S in the ultrapower has its list system: internal lists with
range in S, modulo low range. A list has range in S if every path along
it gives a germ in S.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool}
variable {V W : Type}

open Stage

abbrev VecRun (i : Pool) (V : Type) := Run i (fun _ => V)
abbrev Paths (i : Pool) := ∀ n, i n
abbrev Gm := Lens U.ultra

def sound (x : VecRun i V) (a : Paths i) : Gm V :=
  ↑(fun n => x n (a n))

lemma ae_pool {P : ∀ n, i n → Prop}
    (h : ∀ a : Paths i, ∀ᶠ n in U.f, P n (a n)) :
    ∀ᶠ n in U.f, ∀ a, P n a := by
  have hi (n) : ∃ b, P n b → ∀ a, P n a := by
    by_cases h : ∀ a, P n a
    · exact ⟨Classical.ofNonempty, fun _ => h⟩
    · push Not at h
      obtain ⟨b, hb⟩ := h
      exact ⟨b, fun h => (hb h).elim⟩
  choose a ha using hi
  exact (h a).mono fun n => ha n

lemma sound_range (x : VecRun i V) :
    sheet U.ultra (fun n => Set.range (x n)) = Set.range (sound x) := by
  ext y
  refine ⟨?_, ?_⟩
  · induction y using Germ.inductionOn with
    | _ y =>
      intro hy
      refine ⟨fun n => Function.invFun (x n) (y n), Germ.coe_eq.mpr ?_⟩
      exact (mem_sheet.mp hy).mono fun _ => Function.invFun_eq
  · rintro ⟨a, rfl⟩
    exact mem_sheet.mpr (.of_forall fun _ => ⟨_,rfl⟩)

abbrev Script (V : Type) [AddCommGroup V] := AddSubgroup (Gm V)

variable [AddCommGroup V]

lemma sound_congr {x y : VecRun i V} (h : ∀ a, sound x a = sound y a) :
    sing g x = sing g y :=
  sing_congr (ae_pool fun a => Germ.coe_eq.mp (h a))

def Valid (S : Script V) (x : VecRun i V) : Prop :=
  ∀ a, sound x a ∈ S

variable {S S' : Script V}

lemma Valid.mono {x : VecRun i V} (h : Valid S x) (e : S ≤ S') : Valid S' x :=
  fun _ => e (h _)

lemma Valid.follow {x : VecRun j V} (h : Valid S x) (r : Reach i j) : Valid S (follow r x) :=
  fun a => h (fun n => r n (a n))

lemma valid_iff {x : VecRun i V} :
    Valid S x ↔ sheet U.ultra (fun n => Set.range (x n)) ⊆ ground S := by
  rw [sound_range, Set.range_subset_iff]
  rfl

abbrev chorusV (g : ℕ) (V : Type) [AddCommGroup V] := chorus g (fun _ => V)

def verse (g : ℕ) (S : Script V) (i : Pool) : AddSubgroup (chorusV g V i) where
  carrier := {z | ∃ x, Valid S x ∧ sing g x = z}
  zero_mem' := ⟨0, fun _ => S.zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y, fun a => S.add_mem (hx a) (hy a), map_add ..⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x, fun a => S.neg_mem (hx a), map_neg ..⟩

def song (g : ℕ) (S : Script V) : Bass where
  seq i := verse g S i
  play r := (((chorusV g V).play r).comp (verse g S _).subtype).codRestrict _ (by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨_,hx.follow r,rfl⟩)

def out (g : ℕ) (S : Script V) : Tune (song g S) (chorusV g V) where
  atI := (verse g S _).subtype
  play _ _ := rfl

lemma out_mono : (out g S).Mono := fun _ => Subtype.val_injective

lemma sung (z : song g S i) : ∃ x, Valid S x ∧ sing g x = (out g S).atI z :=
  z.property

lemma Valid.enters (g : ℕ) {x : VecRun i V} (h : Valid S x) :
    ∃ z, sing g x = (out g S).atI z :=
  ⟨⟨_,x,h,rfl⟩,rfl⟩

def enter {A : Bass} (t : Tune A (chorusV g V))
    (h : ∀ i (z : A i), ∃ x, Valid S x ∧ sing g x = t.atI z) : Tune A (song g S) where
  atI := t.atI.codRestrict _ (h _)
  play r z := Subtype.ext (t.play r z)

def rise (g : ℕ) (h : S ≤ S') : Tune (song g S) (song g S') :=
  enter (out g S) fun _ z =>
    let ⟨_,hv,hs⟩ := sung z
    ⟨_,hv.mono h,hs⟩

lemma rise_id : rise g (show S ≤ S from le_rfl) = .id _ := rfl

lemma rise_comp {D : Script V} (h : S ≤ S') (k : S' ≤ D) :
    rise g (h.trans k) = (rise g k).comp (rise g h) := rfl

/-- Growth class for literal scripts. -/
structure Tuned (g : ℕ) (S : Script V) : Prop where
  tame : Nested (ground S)
  small : SmallEnough g (ground S)

lemma Tuned.inf (h : Tuned g S) (k : Tuned g S') : Tuned g (S ⊓ S') :=
  ⟨h.tame.inter k.tame, h.small.sub Set.inter_subset_left⟩

lemma omega_free : U.f ≤ atTop := (frame 0).free

lemma Tuned.sup (h : Tuned g S) (k : Tuned g S') : Tuned g (S ⊔ S') :=
  ⟨h.tame.join omega_free k.tame, h.small.join k.small⟩

abbrev cost (g : ℕ) (S : Script V) : ℝ := price g (ground S)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
