module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Panel
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Blocks
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

/-! Lens blocks from lamps. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon
open Coh Sheet Real

variable [BackAPI] [Affordable.API]
variable {W : Coh} [W.Zonal] {σ : Type} {Z : σ → Zone none}

open Ob Arr in
private lemma product_source {A A' : W.C.Ob} {ι κ : Type} [Fintype ι] [Fintype κ]
    {B : Blocks W Z A ι} {B' : Blocks W Z A' κ} {P : ι → Prop} {Q : κ → Prop}
    (orth : Pairwise (Function.onFun Disjoint Z))
    {X X' : W.G.Back.Cut} {t t' : ℝ}
    (s : Source A B.op P X t) (s' : Source A' B'.op Q X' t') :
    Nonempty (Source (A*A') (B.times B').op
      (fun p => B.parent p.1 = B'.parent p.2 ∧ P p.1 ∧ Q p.2)
      (X * X') (t + t')) := by
  refine ⟨{
    T := s.T * s'.T
    f := s.f * s'.f
    affordable := by
      rw [H_mul, full_mul]
      exact @Affordable.mul W inferInstance inferInstance _ _ _ _ _ _ s.affordable s'.affordable
    typed := by
      rw [Ob.back_mul, Ob.back_mul]
      exact s.typed.mul s'.typed
    image := by rw [Harr_mul,im_mul,s.image,s'.image]
    vanishes := ?_
  }⟩
  intro p hp
  have := redArr_on s.typed
  have := redArr_on s'.typed
  rw [redArr_mul]
  by_cases e : B.parent p.1 = B'.parent p.2
  swap
  · rwₒ [B.times_zero B' p orth e, red_mul, red_mul, zero_comp]
    congr 1; wt
  have := B.resolves.typed p.1
  have := B'.resolves.typed p.2
  rwₒ [red_mul, red_mul, Blocks.times_op, ← comp_mul_comp]
  by_cases h : P p.1
  · rw [s'.vanishes p.2 (fun h' => hp ⟨e,h,h'⟩),mul_zero_arr]
    congr 1 <;> wt
  · rw [s.vanishes p.1 h,zero_mul_arr]
    congr 1 <;> wt

variable {G : Type} [AddCommGroup G] {D d : ℕ} {J w : ℝ} {c : σ → Chart G D}
  {l : Fin d → Lamp W G}

private def host (l : Fin d → Lamp W G) (m : List (Fin d)) : W.C.Ob :=
  (m.map fun i => (l i).host).prod

private def rect (l : Fin d → Lamp W G) (m : List (Fin d)) (g : Fin d → G) (t : Fin d → ℝ) :
    W.G.Back.Cut :=
  (m.map fun i => (l i).packet (g i) (t i)).prod

private lemma tiles (hl : ∀ i, Shines J Z c w (l i))
    (orth : Pairwise (Function.onFun Disjoint Z))
    (m : List (Fin d)) (hne : m ≠ []) :
    W.Register (host l m) ∧
    ∃ (ι : Type) (_ : Fintype ι) (B : Blocks W Z (host l m) ι)
    (P : (Fin d → G) → ι → Prop),
    (∀ j g h, P g j → P h j → ∀ i ∈ m,
      dist ((c (B.parent j)).val (g i)) ((c (B.parent j)).val (h i)) ≤ J / √w) ∧
    ∀ g (t : Fin d → ℝ), (∀ i, t i ∈ Set.Ioc 0 0.1) →
      Nonempty (Source (host l m) B.op (P g) (rect l m g t)
        (m.map (fun i => price J w (t i))).sum) := by
  induction m with
  | nil => contradiction
  | cons i m ih =>
    obtain ⟨ι,_,B,P,hd,src⟩ := (hl i).blocks
    rcases eq_or_ne m [] with rfl | hm
    · rw [show host l [i] = (l i).host by simp [host]]
      refine ⟨(hl i).reg, ι, inferInstance, B, (fun g => P (g i)), ?_, ?_⟩
      · intro j g h hg hh k hk
        obtain rfl := List.mem_singleton.mp hk
        exact hd _ _ j hg hh
      · intro g t ht
        simpa [rect,price] using src (g i) (t i) (ht i)
    obtain ⟨r',κ,_,B',P',hd',src'⟩ := ih hm
    rw [show host l (i :: m) = (l i).host * host l m by simp [host]]
    refine ⟨(hl i).reg.mul r', _, _, B.times B',
      (fun g p => B.parent p.1 = B'.parent p.2 ∧ P (g i) p.1 ∧ P' g p.2), ?_, ?_⟩
    · intro p g h hg hh k hk
      rw [Blocks.times_parent]
      rcases List.mem_cons.mp hk with rfl | hn
      · exact hd _ _ _ hg.2.1 hh.2.1
      · rw [hg.1]
        exact hd' _ g h hg.2.2 hh.2.2 _ hn
    · intro g t ht
      obtain ⟨s⟩ := src (g i) _ (ht i)
      obtain ⟨s'⟩ := src' g t ht
      simpa only [rect, price, List.map_cons, List.sum_cons, List.prod_cons] using product_source orth s s'

public lemma lens_panel (hl : ∀ i, Shines J Z c w (l i)) (hd : 0 < d)
    (orth : Pairwise (Function.onFun Disjoint Z)) :
    (lens l).Panel J w Z c := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨r,ι,_,B,P,diam,src⟩ := tiles hl orth Finset.univ.toList (by simpa using (Finset.univ_nonempty (α := Fin d)).ne_empty)
  refine ⟨r, ι, inferInstance, B, P, ?_, ?_⟩
  · exact fun j g h hg hh i => diam j g h hg hh i (by simp)
  · intro g t ht
    simpa using! src g t ht

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
