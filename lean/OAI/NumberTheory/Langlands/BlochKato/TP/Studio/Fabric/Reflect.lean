module

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit

/-!
# Reflect bounds along a constant hyper comparison
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R S : Type} [Ring R] [Ring S] {F : Fabric R (Paint K)}
  {G : Fabric S (HD I K)} {P : Packets K} {b : ℕ → ℝ}

def ReflectVan (F : Fabric R (Paint K)) (G : Fabric S (HD I K)) : Prop :=
  ∀ J : Set (Paint K), J.Finite → F.Reg J → G.Reg (HD.const I '' J) →
    ∀ d i, (G.slot (HD.const I '' J) (HD.const I d)).Van i → (F.slot J d).Van i

lemma ReflectVan.base (r : F.ReflectVan G) {d i}
    (h : (G.w (HD.const I d)).cx.Van i) : (F.w d).cx.Van i := by
  specialize r ∅ Set.finite_empty (by intro a ha; cases ha)
  rw [Set.image_empty] at r
  apply ((Hom.quasi_of_bijective _ (F.rf_empty_bij _)).van_iff i).mpr
  apply r (by intro a ha; cases ha)
  exact ((Hom.quasi_of_bijective _ (G.rf_empty_bij _)).van_iff i).mp h

lemma ReflectVan.aligned (r : F.ReflectVan G) (f : F.Alit (P.bed b))
    (g : G.Aligned (P.hbed I b)) : F.Aligned (P.bed b) where
  ok := f.ok
  pos := f.pos
  covered := f.covered
  lower i h _ l := r.base (g.lower i (Packets.lift_cold h) _ l)
  upper i h _ l := r.base (g.upper i (Packets.lift_hot h) _ l)

open Scale
open scoped Slices

variable (I) in
lemma route_constant {l : Route (Pole K) (Seam K)} (h : l.Legal (shortRoad K)) :
    ∃ m : Route (HP I K) (HS I K), m.Legal (hRoad I K) ∧ m.used = l.used ∧
      m.pay = l.pay ∧ m.cuts = HD.const I '' l.cuts := by
  induction l with
  | nil => exact ⟨.nil,trivial,rfl,rfl,by simp⟩
  | cons c l ih =>
    obtain ⟨hc,f,h⟩ := h
    obtain ⟨m,hm,u,p,r⟩ := ih h
    rw [← u] at f
    cases c with
    | tag i a =>
      refine ⟨.cons (.tag i (HP.const I a)) m, ⟨?_,f,hm⟩, by simp [u], by simp [p], ?_⟩
      · rw [Job.legal_tag]
        ultra with n k; exact hc
      · simp only [Route.cuts, Job.val_tag, Set.image_insert_eq, r]
        congr 1
        ultra with n k; rfl
    | edge i j a =>
      refine ⟨.cons (.edge i j (HS.const I a)) m, ⟨?_,f,hm⟩, by simp [u], by simp [p], ?_⟩
      · refine ⟨hc.1, ?_, HS.short_const hc.2.2⟩
        ultra with n k; exact hc.2.1
      · simp only [Route.cuts, Job.val_edge, Set.image_insert_eq, r]
        congr 1
        ultra with n k; rfl

lemma ReflectVan.boost (r : F.ReflectVan G)
    (f : F.Loom (P.bed b) (shortRoad K))
    (g : G.Loom (P.hbed I b) (hRoad I K))
    (h : G.Boost (P.hbed I b) (hRoad I K)) :
    F.Boost (P.bed b) (shortRoad K) where
  lower := by
    intro l hl d J hj hd i hi
    obtain ⟨m,hm,u,_,c⟩ := route_constant I hl
    apply r l.cuts l.cuts_finite (f.reg ⟨l,hl,rfl⟩) (g.reg ⟨m,hm,c⟩)
    rw [← c]
    rw [← u] at hj
    exact h.lower hm J hj (Packets.lift_cold hd) i hi
  upper := by
    intro l hl d J hj hd i hi
    obtain ⟨m,hm,u,p,c⟩ := route_constant I hl
    apply r l.cuts l.cuts_finite (f.reg ⟨l,hl,rfl⟩) (g.reg ⟨m,hm,c⟩)
    rw [← c]
    rw [← u,← p] at hj
    rw [← p] at hd
    exact h.upper hm J hj (Packets.lift_hot hd) i hi

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
