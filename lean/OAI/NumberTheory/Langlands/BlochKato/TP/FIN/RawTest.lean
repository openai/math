module

public import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-!
# V-test for FIN (before imposing widths)

* v, t = vertices (M, output X).
* a, b, w = edges (M_x, M_y, Y).
* capA, capB, capY = edge caps of a, b, w, always at x.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
open scoped LiftChain

structure RawTest (R : Type) [Ring R] {V E : Type} (x y : E → V) where
  v : V → LiftChain R
  t : V → LiftChain R
  a : E → LiftChain R
  b : E → LiftChain R
  w : E → LiftChain R
  capA : E → LiftChain R
  capB : E → LiftChain R
  capY : E → LiftChain R
  out : ∀ i, v i ⟶l t i
  xa : ∀ i, v (x i) ⟶l a i
  yb : ∀ i, v (y i) ⟶l b i
  aw : ∀ i, a i ⟶l w i
  bw : ∀ i, b i ⟶l w i
  ca : ∀ i, a i ⟶l capA i
  cb : ∀ i, b i ⟶l capB i
  fa : ∀ i, capA i ⟶l capY i
  fb : ∀ i, capB i ⟶l capY i

namespace RawTest
variable {V E R : Type} [Ring R] {x y : E → V}
variable (D : RawTest R x y) (n : ℕ)

/-- Pair of cocycles and cap primitives, with equal images. -/
structure Match (i : E) (u : ((D.v (x i)).X n).H 1)
    (v : ((D.v (y i)).X n).H 1)
    (a : (D.a i).X n) (b : (D.b i).X n)
    (α : (D.capA i).X n) (β : (D.capB i).X n) : Prop where
  da : ((D.a i).X n).d a = 0
  db : ((D.b i).X n).d b = 0
  cls_a : ((D.a i).X n).cls 1 a = ((D.xa i).f n).H 1 u
  cls_b : ((D.b i).X n).cls 1 b = ((D.yb i).f n).H 1 v
  dα : ((D.capA i).X n).d α = ((D.ca i).f n).f a
  dβ : ((D.capB i).X n).d β = ((D.cb i).f n).f b
  main : ((D.aw i).f n).f a = ((D.bw i).f n).f b
  cap : ((D.fa i).f n).f α = ((D.fb i).f n).f β

namespace Match

lemma zero (i : E) : D.Match n i 0 0 0 0 0 0 := by constructor <;> simp

variable {D n} {i : E}
variable {u v a b α β} (h : D.Match n i u v a b α β)
include h

lemma add {u' v' a' b' α' β'} (h' : D.Match n i u' v' a' b' α' β') :
    D.Match n i (u+u') (v+v') (a+a') (b+b') (α+α') (β+β') where
  da := by rw [map_add, h.da, h'.da, add_zero]
  db := by rw [map_add, h.db, h'.db, add_zero]
  cls_a := by rw [DC.cls_add _ _ h.da h'.da, h.cls_a, h'.cls_a, map_add]
  cls_b := by rw [DC.cls_add _ _ h.db h'.db, h.cls_b, h'.cls_b, map_add]
  dα := by rw [map_add, h.dα, h'.dα, map_add]
  dβ := by rw [map_add, h.dβ, h'.dβ, map_add]
  main := by rw [map_add, h.main, h'.main, map_add]
  cap := by rw [map_add, h.cap, h'.cap, map_add]

lemma smul (r : R) :
    D.Match n i (r • u) (r • v) (r • a) (r • b) (r • α) (r • β) where
  da := by rw [map_smul, h.da, smul_zero]
  db := by rw [map_smul, h.db, smul_zero]
  cls_a := by rw [DC.cls_smul _ _ _ h.da, h.cls_a, map_smul]
  cls_b := by rw [DC.cls_smul _ _ _ h.db, h.cls_b, map_smul]
  dα := by rw [map_smul, h.dα, map_smul]
  dβ := by rw [map_smul, h.dβ, map_smul]
  main := by rw [map_smul, h.main, map_smul]
  cap := by rw [map_smul, h.cap, map_smul]

lemma homog : D.Match n i u v (((D.a i).X n).p 1 a) (((D.b i).X n).p 1 b)
    (((D.capA i).X n).p 0 α) (((D.capB i).X n).p 0 β) where
  da := DC.p_cycle _ _ h.da
  db := DC.p_cycle _ _ h.db
  cls_a := (DC.cls_p _ _ h.da).trans h.cls_a
  cls_b := (DC.cls_p _ _ h.db).trans h.cls_b
  dα := by rw [DC.dp, h.dα, zero_add, DC.Hom.p_f]
  dβ := by rw [DC.dp, h.dβ, zero_add, DC.Hom.p_f]
  main := by rw [← DC.Hom.p_f, h.main, DC.Hom.p_f]
  cap := by rw [← DC.Hom.p_f, h.cap, DC.Hom.p_f]

end Match

def passes : Submodule R (∀ i, ((D.v i).X n).H 1) where
  carrier := {z | ∀ i, ∃ a b α β, D.Match n i (z (x i)) (z (y i)) a b α β}
  zero_mem' i := ⟨_,_,_,_,Match.zero ..⟩
  add_mem' h k i := by
    obtain ⟨_,_,_,_,ha⟩ := h i
    obtain ⟨_,_,_,_,hb⟩ := k i
    exact ⟨_,_,_,_,ha.add hb⟩
  smul_mem' r _ h i := by
    obtain ⟨_,_,_,_,ha⟩ := h i
    exact ⟨_,_,_,_,ha.smul r⟩

def report : (∀ i, ((D.v i).X n).H 1) →ₗ[R] (∀ i, ((D.t i).X n).H 1) :=
  LinearMap.pi fun i => ((D.out i).f n).H 1 ∘ₗ LinearMap.proj i

/-- Output H¹ image of the test group. -/
def goal : Submodule R (∀ i, ((D.t i).X n).H 1) :=
  (D.passes n).map (D.report n)

lemma mem_goal {z} : z ∈ D.goal n ↔ ∃ u : ∀ i, ((D.v i).X n).H 1,
    (∀ i, ∃ a b α β, D.Match n i (u (x i)) (u (y i)) a b α β) ∧
      ∀ i, ((D.out i).f n).H 1 (u i) = z i :=
  exists_congr fun _ => and_congr Iff.rfl funext_iff

end RawTest
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
