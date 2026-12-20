module

public import OAI.NumberTheory.EllipticRank.ANG.Product
public import OAI.NumberTheory.EllipticRank.ANG.Refine

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

variable {m : ℕ} [NeZero m]
variable {k l j : Sector ι}
variable {x y z : E.Ω → ZMod m}

open Set

variable {I : Type} {S : Finset I} {R : I → Sector ι}

def Apart (S : Finset I) (R : I → Sector ι) : Prop :=
  ∀ i ∈ S, ∀ h ∈ S, i ≠ h →
    Disjoint (interior (R i : Set (Slope ι))) (interior (R h : Set (Slope ι)))

private lemma expansion (tx : Typed k x) (apart : Apart S R)
    (f : (E.Ω → ZMod m) → E.Ω → ZMod m)
    (add : ∀ x y, Colorful x → Colorful y → Agree (f (x+y)) (f x + f y))
    (congr : ∀ x y, Colorful x → Colorful y → Agree x y → Agree (f x) (f y))
    (zero : ∀ x, Colorful x → Black x → Black (f x))
    (kill : ∀ j ≤ k, (∀ i ∈ S, Disjoint (interior j.cone) (R i).cone) →
      ∀ y, Typed j y → Black (f y)) :
    Agree (f x) (∑ i ∈ S, f (proj (R i) x)) := by
  refine tx.refine R S (fun x => Agree (f x) (∑ i ∈ S, f (proj (R i) x))) ?_ ?_
  · intro x y z tx ty tz e hy hz
    refine ((congr _ _ tx (ty.add tz) e).trans (add _ _ ty tz)).trans ?_
    refine ((hy.add hz).trans (.of_eq Finset.sum_add_distrib.symm)).trans ?_
    apply Agree.sum
    intro i _
    have py := (proj_typed (R i) ty).color
    have pz := (proj_typed (R i) tz).color
    exact ((congr _ _ (proj_typed _ tx).color (py.add pz)
      ((proj_agree _ tx (ty.add tz) e).trans (proj_add _ ty tz))).trans
      (add _ _ py pz)).symm
  intro j jk face y ty
  classical
  by_cases in_ : ∃ i ∈ S, j ≤ R i
  · obtain ⟨i,mi,e⟩ := in_
    refine (Agree.of_eq (show f y = ∑ h ∈ S, if h = i then f y else 0 by simp [mi])).trans ?_
    apply Agree.sum
    intro h mh
    split
    next eq =>
      subst h
      exact congr _ _ ty.color (proj_typed _ ty.color).color
        (proj_of_typed (ty.mono e)).symm
    next ne =>
      exact (agree_zero.mpr (zero _ (proj_typed _ ty.color).color
        (proj_orthogonal (ty.mono e) (apart i mi h mh (Ne.symm ne))))).symm
  · have d := fun i m => (face i m).resolve_left (fun h => in_ ⟨i,m,h⟩)
    refine (agree_zero.mpr (kill j jk d y ty)).trans (Agree.symm ?_)
    simpa only [Finset.sum_const_zero] using
      Agree.sum (s := S) (x := fun i => f (proj (R i) y)) (y := fun _ => 0)
        (fun i m => agree_zero.mpr (zero _ (proj_typed _ ty.color).color
          (proj_orthogonal ty (slope_disjoint ((d i m).mono_right interior_subset)))))

lemma proj_cover (tx : Typed k x) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, p ∈ interior j.cone → p none = 1 →
      ∃ i ∈ S, p ∈ (R i).cone) :
    Agree (proj j x) (∑ i ∈ S, proj j (proj (R i) x)) := by
  refine expansion tx apart (proj j) (fun _ _ => proj_add j)
    (fun _ _ => proj_agree j) (fun _ => proj_black j) ?_
  intro l lk outside y ty
  apply proj_orthogonal ty
  rw [Set.disjoint_left]
  intro s m n
  obtain ⟨i,mi,h⟩ := cover (dir s) (by simpa using interior_mono lk m) (by simpa) rfl
  exact Set.disjoint_left.mp (outside i mi) ((Sector.dir_mem_interior_cone _).mpr m) h

lemma proj_nested (h : Colorful x) (e : k ≤ l) :
    Agree (proj k (proj l x)) (proj k x) := by
  have a : Apart {()} (fun _ => l) := by simp [Apart]
  simpa only [Finset.sum_singleton] using
    (proj_cover (j := k) h.start a
      (fun _ _ m _ => ⟨(),by simp,Sector.cone_mono e (interior_subset m)⟩)).symm

lemma resolution (tx : Typed k x) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, p none = 1 → ∃ i ∈ S, p ∈ (R i).cone) :
    Agree x (∑ i ∈ S, proj (R i) x) := by
  refine expansion tx apart id (fun _ _ _ _ => .refl _) (fun _ _ _ _ => id)
    (fun _ _ => id) ?_
  intro l lk outside y ty
  obtain ⟨s,m⟩ := l.solid
  have n : dir s ∈ interior l.cone := (Sector.dir_mem_interior_cone _).mpr m
  obtain ⟨i,mi,h⟩ := cover _ (interior_mono (Sector.cone_mono lk) n) rfl
  exact (Set.disjoint_left.mp (outside i mi) n h).elim

lemma product_cover (tx : Typed k x) (ty : Typed l y)
    (dis : Disjoint (l : Set (Slope ι)) (j : Set (Slope ι))) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, ∀ q ∈ interior l.cone,
      p+q ∈ interior j.cone → (p+q) none = 1 → ∃ i ∈ S, p ∈ (R i).cone) :
    Agree (proj j (x*y)) (∑ i ∈ S, proj j (proj (R i) x * y)) := by
  refine expansion tx apart (fun x => proj j (x*y)) ?_
    (fun _ _ m n e => e.product m n ty dis)
    (fun _ m b => b.product m ty dis) ?_
  · intro _ _ m n
    rw [add_mul]
    exact proj_add _ (m.mul ty.color) (n.mul ty.color)
  intro t tk outside z tz
  apply product_missing tz ty
  intro p mp q mq n e
  obtain ⟨i,mi,h⟩ := cover p (interior_mono (Sector.cone_mono tk) mp) q mq n e
  exact Set.disjoint_left.mp (outside i mi) mp h

lemma triple_cover {t : Sector ι} (tx : Typed k x) (ty : Typed l y) (tz : Typed t z)
    (dis : Disjoint (t : Set (Slope ι)) (j : Set (Slope ι))) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, ∀ q ∈ interior l.cone, ∀ r ∈ interior t.cone,
      p+q+r ∈ interior j.cone → (p+q+r) none = 1 → ∃ i ∈ S, p+q ∈ (R i).cone) :
    Agree (proj j (x*y*z)) (∑ i ∈ S, proj j (proj (R i) (x*y) * z)) := by
  apply product_cover ((tx.mono (hull_left ..)).mul (ty.mono (hull_right ..))) tz dis apart
  intro s ms
  obtain ⟨p,hp,q,hq,rfl⟩ := hull_interior ms
  exact cover p hp q hq

end OAI.NumberTheory.EllipticRank.ANG
