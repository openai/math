module

public import OAI.NumberTheory.Langlands.ED.Physical.Voyager
public import OAI.NumberTheory.Langlands.ED.Physical.Torches
public import OAI.NumberTheory.Langlands.Similarity
import OAI.NumberTheory.Langlands.ED.Physical.Relays

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

variable {S : Arith} {t : Scalar S} {F : TFun R.B S.B}

def Cargo.post (X : Cargo R d) (F : TFun R.B S.B) : Cargo S d :=
  ⟨X.D,X.A.post F.toAF⟩

private structure Carried (s : Scalar R) (t : Scalar S) (F : TFun R.B S.B)
    (T : Torch R d) (U : Torch S d) : Prop where
  a : U.a = T.a
  b : U.b = T.b
  q : U.q = T.q
  loaded : Loaded s T.cargo
  loaded' : Loaded t U.cargo
  dom : U.cargo.D = T.cargo.D
  iso : U.cargo.A.IsoOn (T.cargo.A.post F.toAF) U.cargo.D

namespace Carried

variable {c : ℝ} (hf : s.Similarity t F c)
include hf

private lemma bank_post {p : Tests R} (hp : ∀ q, Test s (p q)) {U}
    (h : U ∈ bank (fun q => (p q).post F)) : ∃ T ∈ bank p, Carried s t F T U := by
  have x q : Loaded s (p q) := ⟨hf.src,(hp q).upper,(hp q).pencil⟩
  rcases h with (⟨q,rfl⟩|⟨q,rfl⟩)
  · exact ⟨beam p q, .inl ⟨q,rfl⟩, rfl,rfl,rfl,x q,hf.family (x q),rfl,.refl ..⟩
  · exact ⟨(beam p q).back,.inr ⟨q,rfl⟩,rfl,rfl,rfl,x q,hf.family (x q),rfl,.refl ..⟩

variable [PencilExtension.{0}] [Division.Laws]

private lemma step {T : Torch R d} {U : Torch S d} {T' : Torch R e} {U' : Torch S e}
    (x : Carried s t F T U) (y : Carried s t F T' U') :
    Carried s t F (snoc s T T') (snoc t U U') where
  a := congrArg leftRow x.a
  b := congrArg rightRow y.b
  q := congrArg₂ (·*·) y.q x.q
  loaded := x.loaded.both y.loaded
  loaded' := x.loaded'.both y.loaded'
  dom := congrArg₂ joint x.dom y.dom
  iso := by
    have a := (x.loaded'.isBox y.loaded').congr x.iso y.iso
    refine a.unique ?_ hf.tgt.effective x.loaded'.upper.domain y.loaded'.upper.domain
    rw [x.dom,y.dom]
    exact (x.loaded.isBox y.loaded).post_tensor hf.tgt.effective F hf.preserves

private lemma relay {p : Tests R} (hp : ∀ q, Test s (p q)) {U : Torch S d} {r}
    (g : Relay t (bank (fun q => (p q).post F)) U r) :
    ∃ T, Relay s (bank p) T r ∧ Carried s t F T U := by
  induction g with
  | one x =>
    obtain ⟨T,h,k⟩ := bank_post hf hp x
    exact ⟨_,.one h,k⟩
  | more _ u ih =>
    obtain ⟨T,h,x⟩ := ih
    obtain ⟨T',h',y⟩ := bank_post hf hp u
    refine ⟨_,?_,step hf x y⟩
    rw [x.b,y.a]
    exact .more h h'

private lemma cycles {p : Tests R} (v : Voyager s p) :
    Cycles t (bank (fun q => (p q).post F)) := by
  intro d _ U r g
  obtain ⟨T,h,x⟩ := relay hf v.test g
  have k : U.cargo.rk = T.cargo.rk := by
    refine x.loaded'.isRank.eq_of_eval x.loaded'.upper x.loaded.isRank.poly (fun W hw => ?_)
    rw [Cargo.rk,x.loaded.isRank.eval (show W ∈ T.cargo.D from x.dom ▸ hw), ← hf.rank]
    exact congrArg (fun z : ℝ => (z : ℂ)) (brank_iso ((x.iso.app hw).some)).symm
  rw [x.a,x.b,x.q,k]
  exact v.cycles h

end Carried

lemma Voyager.post {c : ℝ} (hf : s.Similarity t F c)
    (hn : ∀ X : R.B, Arith.Bundle.Neutral (R := R) X →
      Arith.Bundle.Neutral (R := S) (F X))
    [PencilExtension.{0}] [Division.Laws]
    {p : Tests R} (v : Voyager s p) : Voyager t (fun q => (p q).post F) where
  test q := by
    have x := v.test q
    refine ⟨x.upper,hf.pencil x.pencil,fun _ h => hn _ (x.neutral _ h), ?_⟩
    intro A B w
    obtain ⟨d,g⟩ := x.diag A B w
    exact ⟨d,(hf.rank _).trans g⟩
  cycles := Carried.cycles hf v
  norm q := by
    have x := v.test q
    have k : ((p q).post F).rk = (p q).rk :=
      hf.rank_post ⟨hf.src,x.upper,x.pencil⟩
    rw [k]
    exact v.norm q

end OAI.NumberTheory.Langlands.ED.Physical
