module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Recover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RawForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail

/-! # Changing the source of a bridge by (eventual) iso -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}

namespace Bridge

section

variable (b : Bridge p B Y) (f : ∀ i, Mor (A i).obj (B i).obj)
    (h : ∀ᶠ i in U.f, (f i).IsIso)
include h

private lemma socket_exists :
    ∃ a : Bridge p A Y, a.mor b f = aid _ := by
  have := p.coherent_src
  have u : UI U A := b.ui.of_iso (h.mono fun _ hi => ⟨hi.iso.symm⟩)
  let a := p.bridge u
  let e := (a.mor_isIso b f h).iso
  refine ⟨a.via e,?_⟩
  simpa using a.via_mor b (Z := Y) (W := Y) e (.refl _) f |>.trans (by
    change e.inv ≫ₐ e.hom ≫ₐ aid _ = _
    simp)

@[no_expose] def socket : Bridge p A Y := (b.socket_exists f h).choose

lemma socket_mor : (b.socket f h).mor b f = aid _ := (b.socket_exists f h).choose_spec

end

variable {L : I → Arith} (j : ∀ i, AddMap (L i) (R i))
  {M N : ∀ i, (L i).Bundle}
  (a : Bridge p (Post.bundles j M) X) (b : Bridge p (Post.bundles j N) Y)

/-- Bridge biproduct along post. -/
def socketPair : Bridge p (Post.bundles j (fun i => (M i).bip (N i))) (X.bip Y) :=
  (a.bip b).socket (fun i => ((j i).c.bipIso _ _).hom) (.of_forall fun _ => IsoA.hom_isIso _)

theorem socketPair_mor :
    (socketPair j a b).mor (a.bip b) (fun i => ((j i).c.bipIso _ _).hom) = aid _ :=
  socket_mor ..

theorem socketPair_cut (r : RelSeq M N) (s)
    (h : (a.bip b).Cut (fun i => (Post.rel j r i).sb) s) :
    (socketPair j a b).Cut (fun i => (j i).g.sub (r i).sb) s := by
  have g := (socketPair j a b).GenMor_mor (a.bip b) (fun i => ((j i).c.bipIso _ _).hom)
  rw [socketPair_mor, Bundle.map_aid] at g
  have t := g.pull h
  rw [Mor.aid_pull] at t
  refine t.congr (.of_forall fun i => ?_)
  rw [Post.rel, AF.sb_relMap, (j i).bundle_bipIso (M i) (N i)]
  exact (IsoA.hom_monic _).pull_push _

theorem socketPair_recover (r : RelSeq M N) (s)
    (h : (a.bip b).Recover (fun i => (Post.rel j r i).sb) s) :
    (socketPair j a b).Recover (fun i => (j i).g.sub (r i).sb) s :=
  ⟨socketPair_cut _ _ _ _ _ h.cut,h.rat,
    h.degree.congr fun i => (j i).d_relMap _ _ _⟩

open Langlands.bip

theorem socketPair_snd :
    (socketPair j a b).mor b (fun i => (j i).c.map snd) = snd := by
  have r := (socketPair j a b).mor_seq (a.bip b) b (fun i => ((j i).c.bipIso _ _).hom)
    (fun _ => snd)
  rw [socketPair_mor, mor_snd, Mor.aid_seq] at r
  simpa using r

theorem socketPair_fst :
    (socketPair j a b).mor a (fun i => (j i).c.map fst) = fst := by
  have r := (socketPair j a b).mor_seq (a.bip b) a (fun i => ((j i).c.bipIso _ _).hom)
    (fun _ => fst)
  rw [socketPair_mor, mor_fst, Mor.aid_seq] at r
  simpa using r

theorem socketPair_inl :
    a.mor (socketPair j a b) (fun i => (j i).c.map inl) = inl := by
  rw [← Mor.seq_aid (Bridge.mor ..), ← socketPair_mor j a b, ← Bridge.mor_seq]
  simpa using a.mor_inl b

theorem socketPair_inr :
    b.mor (socketPair j a b) (fun i => (j i).c.map inr) = inr := by
  rw [← Mor.seq_aid (Bridge.mor ..), ← socketPair_mor j a b, ← Bridge.mor_seq]
  simpa using a.mor_inr b

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
