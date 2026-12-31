module

public import OAI.Geometry.PlaneColoring.SkeletonCenters
public import OAI.Geometry.PlaneColoring.AlgebraicSkeleton

/-!
# Shields

Given a pentagon compatible with a center's fan, no actual triple of
either forbidden kind can touch even the near shadow of the tips. In the
triple of three consecutive labels use the sampling shield when the tip
index is odd; for an even index first transport nearness to the next or
previous tip.
-/

public section
noncomputable section
namespace OAI.Geometry.PlaneColoring
open Skel

namespace Radials

variable {P : Post} {A : Atlas} {t : P.Token}

theorem pentagon (R : Radials A t) (s : A.Stable R.hub) (p : R.star.period = 5) :
    ∃ l : Fin 5 → Color, Function.Injective l ∧ (∀ i, A.label R.hub ≠ l i) ∧
      ∀ v, A.Edge R.hub v → Cons l (A.label v) (A.label (A.turn R.hub v)) := by
  refine ⟨fun i => R.shade i.val, ?_, fun i => A.link_label (R.ray s _).2.1, ?_⟩
  · intro i j eq
    have m := R.shade_eq.mp eq
    simp [p,Int.ModEq] at m
    omega
  · intro v l
    obtain ⟨j,rfl⟩ := R.index l
    rw [R.turn_tip s]
    refine ⟨⟨(j%5).toNat,by omega⟩, .inl ⟨?_,?_⟩⟩
    · rw [R.shade_eq]
      simp [p,Int.ModEq]; omega
    · rw [R.shade_eq]
      simp [p,Int.ModEq,Fin.val_add]; omega

variable {R : Radials A t} {l : Fin 5 → Color}
variable (inj : Function.Injective l)
variable (ok : ∀ j, Cons l (R.shade j) (R.shade (j+1)))

include inj

omit inj in
private theorem cons_symm {a b} (h : Cons l a b) : Cons l b a :=
  ⟨_,h.choose_spec.symm⟩

private theorem chord (i) : ¬ Cons l (l i) (l (i+2)) := by
  rintro ⟨k,⟨e,f⟩|⟨e,f⟩⟩
  · exact (by decide : ∀ i k : Fin 5, i=k → i+2≠k+1) i k (inj e) (inj f)
  · exact (by decide : ∀ i k : Fin 5, i+2=k → i≠k+1) i k (inj e) (inj f)

private theorem steps {b} (i) (h : Cons l (l (i+1)) b) : b = l i ∨ b = l (i+2) := by
  obtain ⟨k,⟨e,rfl⟩|⟨rfl,e⟩⟩ := h
  · right; rw [← inj e,add_assoc]; rfl
  · left; rw [(by decide : ∀ i k : Fin 5, i+1=k+1 → k=i) _ _ (inj e)]

include ok

private theorem span (j) (i) (e : R.shade j = l (i+1)) :
    (R.shade (j-1) = l i ∧ R.shade (j+1) = l (i+2)) ∨
    (R.shade (j-1) = l (i+2) ∧ R.shade (j+1) = l i) := by
  have ne : R.shade (j-1) ≠ R.shade (j+1) := by
    rw [show j+1 = j-1+2 by omega]; exact R.shade_two _
  have f := cons_symm (ok (j-1))
  rw [sub_add_cancel,e] at f
  have g := ok j
  rw [e] at g
  rcases steps inj i f with x|x <;> rcases steps inj i g with y|y
  · exact (ne (x.trans y.symm)).elim
  · exact .inl ⟨x,y⟩
  · exact .inr ⟨x,y⟩
  · exact (ne (x.trans y.symm)).elim

private theorem middle (j) (i) (mem : R.shade j ∈ ({l i, l (i+1), l (i+2)} : Finset Color)) :
    ∃ k, R.shade k = l (i+1) ∧ k-1 ≤ j ∧ j ≤ k+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with e|e|e
  · have sp := span inj ok j (i+4) (by rwa [(by decide : ∀ i : Fin 5, i+4+1=i) _])
    rw [(by decide : ∀ i : Fin 5, i+4+2=i+1) _] at sp
    exact sp.elim (fun x => ⟨_,x.2,by omega⟩) (fun x => ⟨_,x.1,by omega⟩)
  · exact ⟨_,e,by omega⟩
  · have sp := span inj ok j (i+1) (by rw [add_assoc]; exact e)
    exact sp.elim (fun x => ⟨_,x.1,by omega⟩) (fun x => ⟨_,x.2,by omega⟩)

private theorem five (k) (i) (e : R.shade k = l (i+1)) : R.star.period = 5 := by
  rcases R.star.period_cases with p|p
  · have eq : R.shade (k+1+1) = R.shade (k-1) := by
      rw [R.shade_eq]
      simp only [p,Int.ModEq]; omega
    have g := ok (k+1)
    rw [eq] at g
    exfalso
    apply chord inj i
    rcases span inj ok k i e with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y] at g
    · exact cons_symm g
    · exact g
  · exact p

private theorem excludes_chord (s : A.Stable R.hub)
    (miss : ∀ i, A.label R.hub ≠ l i)
    {f x} (j) (near : A.Near (R.tip j) x) (hx : A.Inc f x) (i) :
    A.colors f ≠ {A.label R.hub, l i, l (i+2)} := by
  intro e
  have mem : A.label R.hub ∈ A.colors f := by simp [e]
  obtain ⟨v,hv,ev⟩ := A.mem_colors.mp mem
  have ray := R.ray s j
  have near' := A.compare_tip ray (A.edge_symm ray.2) hx hv ev.symm near
  rw [← A.center_near R.center near'] at hv
  obtain ⟨k,fan,_⟩ := R.someFace hv
  have read d (hd : l d ∈ A.colors f) : l d = R.shade k ∨ l d = R.shade (k+1) := by
    obtain ⟨w,hw,ew⟩ := A.mem_colors.mp hd
    rcases (fan.inc _).mp hw with rfl | rfl | rfl
    · exact (miss d ew).elim
    · exact .inl ew.symm
    · exact .inr ew.symm
  have ne := inj.ne ((by decide : ∀ i : Fin 5, i ≠ i+2) i)
  apply chord inj i
  rcases read i (by simp [e]) with a|a <;> rcases read (i+2) (by simp [e]) with b|b
  · exact (ne (a.trans b.symm)).elim
  · rw [a,b]; exact ok k
  · rw [a,b]; exact cons_symm (ok k)
  · exact (ne (a.trans b.symm)).elim

private theorem excludes_walk (s : A.Stable R.hub)
    {f x} (j) (near : A.Near (R.tip j) x) (hx : A.Inc f x) (i) :
    A.colors f ≠ {l i, l (i+1), l (i+2)} := by
  intro e
  have mem : R.shade j ∈ A.colors f := A.mem_colors.mpr ⟨_,hx,(A.near_label near).symm⟩
  rw [e] at mem
  obtain ⟨k,mid,lo,hi⟩ := middle inj ok j i mem
  have eq : A.colors f = {R.shade (k-1),R.shade k,R.shade (k+1)} := by
    rw [e,mid]
    rcases span inj ok k i mid with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have triple : A.colors f = A.triple f := by
    apply Finset.eq_of_subset_of_card_le (A.colors_sub f)
    have p := inj.ne ((by decide : ∀ i : Fin 5, i ≠ i+1) i)
    have q := inj.ne ((by decide : ∀ i : Fin 5, i ≠ i+2) i)
    have r := inj.ne ((by decide : ∀ i : Fin 5, i+1 ≠ i+2) i)
    simp [A.triple_card,e,p,q,r]
  have ban z (odd : Odd z) v (hv : A.Inc f v) : ¬ A.Near (R.tip z) v := by
    refine R.shield (five inj ok k i mid) (k-1) z f odd ?_ v hv.1
    rw [← triple,sub_add_cancel,show k-1+2=k+1 by omega]
    exact eq
  by_cases odd : Odd j
  · exact ban j odd _ hx near
  rw [Int.odd_iff] at odd
  obtain ⟨z,oz,adj,hz⟩ : ∃ z, z%2=1 ∧ (j+1=z ∨ z+1=j) ∧ (z=k ∨ z=k+1) := by
    by_cases je : j=k
    · exact ⟨k+1,by omega⟩
    · exact ⟨k,by omega⟩
  have edge : A.Edge (R.tip j) (R.tip z) := by
    rcases adj with rfl|rfl
    · exact R.rim s j
    · exact A.edge_symm (R.rim s z)
  have mem : R.shade z ∈ A.colors f := by
    rw [eq]; rcases hz with h|h <;> simp [h]
  obtain ⟨v,hv,ev⟩ := A.mem_colors.mp mem
  exact ban z (Int.odd_iff.mpr oz) v hv
    (A.compare_tip (R.ray s j) edge hx hv ev.symm near)

end Radials

theorem Sampling.excludes {P : Post} {C : Carrier P} {A : Atlas} (m : Sampling C A)
    {c} {l : Fin 5 → Color} (hc : A.CenterS c) (inj : Function.Injective l)
    (miss : ∀ i, A.label c ≠ l i)
    (compatible : ∀ v, A.Edge c v → Cons l (A.label v) (A.label (A.turn c v)))
    {v w f} (hv : A.Edge c v) (near : A.Near v w) (hw : A.Inc f w) (i) :
    A.colors f ≠ {A.label c, l i, l (i+2)} ∧ A.colors f ≠ {l i, l (i+1), l (i+2)} := by
  obtain ⟨_,R,rfl⟩ := m.radial hc
  obtain ⟨j,rfl⟩ := R.index hv
  have ok k : Cons l (R.shade k) (R.shade (k+1)) := by
    have h := compatible _ (R.ray hc.2 k).2
    rwa [R.turn_tip hc.2] at h
  exact ⟨Radials.excludes_chord inj ok hc.2 miss j near hw i,
    Radials.excludes_walk inj ok hc.2 j near hw i⟩

end OAI.Geometry.PlaneColoring
