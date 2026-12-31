module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link.Lattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.MapWire

/-!
# Generic morphisms through a fixed graph
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

variable {U : UFrame ℕ} {R S : Arith} {p : Passage U (fun _ => R) S} {m : Map R S}
variable (δ : Diagonal p m) {κ} (b : ReturnFilter m κ)

variable {δ b} {A B : R.Bundle} {X x}

theorem Link.push_map (h : Link δ b A X x) (a : Mor A.obj B.obj) :
    Link δ b B (fun n => (A.map B a).push (X n))
      (fun r => (A.map B a).push (x r)) := by
  obtain ⟨Y, cy, hy⟩ := h
  let f := A.map B a
  refine ⟨(m.g.map f).push Y, ?_, ?_⟩
  · have hc := ((δ.bridge A).GenMor_mor (δ.bridge B) (fun _ => a)).push cy
    rw [δ.mor, m.bundle_map] at hc
    exact hc
  filter_upwards [hy, b.naturalG f] with r h₁ h₂
  rw [← h₁]
  unfold Return.backCut
  rw [r.exactG.sub_push, ← Mor.seq_push, h₂, Mor.seq_push]

theorem Link.push (h : Link δ b A X x) (f : Mor A.gen B.gen) :
    Link δ b B (fun n => f.push (X n)) (fun r => f.push (x r)) := by
  let C : R.Bundle := bip A.inB B.inB
  let q : Mor (R.gen (bip A.inB B.inB)) (R.gen B.inB) := R.gen.map bip.snd
  let p : Mor (R.gen (bip A.inB B.inB)) (R.gen A.inB) := R.gen.map bip.fst
  let i : Mor (R.gen A.inB) (R.gen (bip A.inB B.inB)) := R.gen.map bip.inl
  let g := R.gen.graphSb (X := A.inB) (Y := B.inB) f
  have eq : f.push = fun T => q.push (g ⊓ (i.push T ⊔ p.ker)) := by
    have ip : i ≫ₐ p = aid _ := by simp [i, p, ← AF.map_seq]
    funext T
    rw [← p.pull_push, ← Mor.seq_push i p, ip, Mor.aid_push]
    exact R.gen.push_via_graph (X := A.inB) (Y := B.inB) f T
  rw [eq]
  exact ((link_const δ b C g).inf ((h.push_map (B := C) (R.obj.map bip.inl)).sup
    (link_const δ b C p.ker))).push_map (B := B) (R.obj.map bip.snd)

theorem Link.tensor {Y y} (h : Link δ b A X x) (k : Link δ b B Y y) :
    Link δ b (A.tensor B) (fun n => (X n).tensor (Y n))
      (fun r => (x r).tensor (y r)) := by
  obtain ⟨Y₁, c₁, h₁⟩ := h
  obtain ⟨Y₂, c₂, h₂⟩ := k
  refine ⟨(m.tg.mul _ _).hom.push (Y₁.tensor Y₂), ?_, ?_⟩
  · erw [δ.tensor, ← m.mul_hom A B]
    exact (c₁.tensor c₂).via _
  · filter_upwards [h₁, h₂, b.backCut_tensor A B] with r e₁ e₂ g
    rw [← e₁, ← e₂]
    exact g _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
