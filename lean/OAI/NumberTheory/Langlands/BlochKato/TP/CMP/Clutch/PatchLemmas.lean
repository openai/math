module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Pure

/-! # Exact square via vanishing double kernel -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function
open scoped Cell

variable {R : Type} [Ring R]

open Studio

variable {D : Type} [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D}

lemma comm {X Y U V : Post D}
    (i : Inc F X Y) (j : Inc F Y V)
    (p : Inc F X U) (q : Inc F U V)
    (x) : j.map.f (i.map.f x) = q.map.f (p.map.f x) :=
  (i.map_trans j x).trans (p.map_trans q x).symm

lemma comm_H {X Y U V : Post D}
    (i : Inc F X Y) (j : Inc F Y V)
    (p : Inc F X U) (q : Inc F U V)
    (n x) : j.map.H n (i.map.H n x) = q.map.H n (p.map.H n x) :=
  H_square _ _ _ _ (comm i j p q) n x

variable {A B C D' K L P : Post D} {n : ℤ}

lemma Pinch.short (p : Pinch F A B C) : Short p.fst.map p.snd.map :=
  Short.ofSES p.ses

lemma Pinch.first_inj (p : Pinch F A B C) (h : (C.slot F).Van (n-1)) :
    Injective (p.fst.map.H n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (p.short.exact_δ_H (n-1) n (by simp) x).mp hx
  rw [h.elim y 0, map_zero]

lemma Pinch.second_surj (p : Pinch F A B C) (h : (A.slot F).Van (n+1)) :
    Surjective (p.snd.map.H n) :=
  fun x => (p.short.exact_H_δ n _ rfl x).mp (h.elim _ _)

lemma patch (p : Pinch F K A B) (q : Pinch F L C D') (k : Pinch F P K L)
    (a : Inc F A C) (b : Inc F B D')
    (hp : ∀ i, (P.slot F).Van i) (ha : (A.slot F).Van (n+1)) (hd : (D'.slot F).Van (n-1)) :
    Patch F A B C D' n := by
  have iso := k.short.quasi_second.mpr hp
  have natural := p.short.δ_naturality q.short k.snd.map a.map b.map
    (comm k.snd q.fst p.fst a) (comm a q.snd p.snd b) n _ rfl
  refine ⟨p.snd,a,b,q.snd,?_,?_,?_⟩
  · intro x e f
    obtain ⟨y,rfl⟩ := (p.short.exact_H n x).mp e
    have : y = 0 := by
      apply (iso n).1
      apply q.first_inj hd
      rw [comm_H k.snd q.fst p.fst a, f, map_zero, map_zero]
    rw [this, map_zero]
  · intro y z e
    have dy : p.short.δ n _ rfl y = 0 := by
      apply (iso _).1
      rw [map_zero, ← natural, e]
      exact (q.short.exact_H_δ n _ rfl _).mpr ⟨_,rfl⟩
    obtain ⟨x,rfl⟩ := (p.short.exact_H_δ n _ rfl y).mp dy
    obtain ⟨u,hu⟩ := (q.short.exact_H n (z - a.map.H n x)).mp
      (by rw [map_sub, comm_H a q.snd p.snd b, e, sub_self])
    obtain ⟨v,rfl⟩ := (iso _).2 u
    refine ⟨p.fst.map.H n v + x, ?_, ?_⟩
    · rw [map_add, add_eq_right]
      exact (p.short.exact_H n _).mpr ⟨_,rfl⟩
    rw [map_add, comm_H p.fst a k.snd q.fst, hu, sub_add_cancel]
  · intro w
    obtain ⟨u,hu⟩ := (iso _).2 (q.short.δ n _ rfl w)
    obtain ⟨y,rfl⟩ := (p.short.exact_δ_H n _ rfl u).mp (ha.elim _ _)
    obtain ⟨z,hz⟩ := (q.short.exact_H_δ n _ rfl (b.map.H n y - w)).mp
      (by rw [map_sub, natural, hu, sub_self])
    exact ⟨y,z,by rw [hz, sub_sub_cancel]⟩

lemma patch_insert [IsOrderedAddMonoid D] {k : Set D} {i j d : D}
    (mono_i : F.Monic k i) (mono_j : F.Monic k j)
    (mono : F.Monic (insert j k) i)
    (hp : ∀ n, (F.slot k (d-i-j)).Van n)
    (ha : (F.slot k d).Van (n+1))
    (hd : (F.slot (insert i (insert j k)) d).Van (n-1)) :
    Patch F ⟨k,d⟩ ⟨insert i k,d⟩ ⟨insert j k,d⟩ ⟨insert i (insert j k), d⟩ n :=
  patch (pinch_cut mono_i d) (pinch_cut mono d) (pinch_cut mono_j (d-i))
    (F.to_res (Set.subset_insert ..) d)
    (F.to_res (Set.insert_subset_insert (Set.subset_insert ..)) d)
    hp ha hd

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
