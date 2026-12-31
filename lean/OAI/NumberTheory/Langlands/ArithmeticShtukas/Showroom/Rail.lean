module

public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.UFrame.BlendNat
import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension

/-! # Static handles are handles -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Display

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
  {I M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D} {U : UFrame I} {P : Pod B D}
  {A : Rig S a U} {X Y : A.actor.N}

omit [B.Central] in
private lemma injective : Function.Injective (A.ambient.mat (X := X) (Y := Y)) := by
  intro f g e
  exact A.actor.W.coeff_ext fun d => A.ambient.arr_injective
    (by rw [A.ambient.arr_coeff,A.ambient.arr_coeff,e])

private lemma supports (h : A.Holds P) (t : I → B.S.Region) {f : A.actor.W.Mat X Y}
    (hf : (U.brew fun _ => a.g.brew fun _ => B).R.stored.Supports
      (U.cls fun i => a.g.cls fun _ => t i) (A.ambient.mat f)) :
    A.actor.R.stored.Supports (U.cls t) f := by
  choose m n k using fun i => B.S.exists_twins (t i)
  have low := U.twins_store_of_forall _ k
  have hi := U.twins_store_of_forall _ fun i => a.g.twins_store_of_forall _ fun _ => k i
  change (A.actor.R.stored.storage X Y).Supports _ _
  refine low.supports_iff.mpr (injective (A := A) ?_)
  erw [h.ambient_move m f, h.ambient_move n f]
  exact hf hi.agree

omit [B.Central] [Wires.ExtensionKit] in
private lemma wr (f : A.actor.W.Mat X Y) (Z) :
    A.ambient.mat (A.actor.R.active.wr f Z) =
      (U.brew fun _ => a.g.brew fun _ => B).R.active.wr (A.ambient.mat f) (A.ambient.F Z) := by
  have e (X) : (A.ambient.F.mul X Z).hom = aid _ := rfl
  have h := A.ambient.wr_square f Z
  erw [e,e, AF.map_aid, AF.map_aid, Mor.seq_aid,Mor.aid_seq] at h
  exact h.symm

omit [B.Central] [Wires.ExtensionKit] in
private lemma wl (f : A.actor.W.Mat X Y) (Z) :
    A.ambient.mat (A.actor.R.active.wl Z f) =
      (U.brew fun _ => a.g.brew fun _ => B).R.active.wl (A.ambient.F Z) (A.ambient.mat f) := by
  unfold Active.wl
  rw [A.ambient.mat_seq,A.ambient.mat_seq,A.ambient.mat_wire,A.ambient.mat_wire,wr]
  rfl

public theorem static_handle (h : A.Holds P) (t : I → B.S.Region)
    {X : (U.brew fun _ => B).N} (s : ∀ i, B.W.Mat (U.pass _ i X) (U.pass _ i X))
    (hs : ∀ i, B.R.stored.IsHandle (t i) (s i)) :
    A.actor.R.stored.IsHandle (U.cls t) (A.static.mat (U.bmat _ X X s)) := by
  have g : (U.brew fun _ => a.g.brew fun _ => B).R.stored.IsHandle
      (U.cls fun i => a.g.cls fun _ => t i)
      (A.ambient.mat (A.static.mat (U.bmat _ X X s))) := by
    erw [h.ambient_static,U.tint_bmat]
    exact U.brew_isHandle _ _ _ _
      (.of_forall fun i => a.g.brew_isHandle _ _ _ _ (.of_forall fun _ => hs i))
  refine ⟨supports h t g.supports, ?_, ?_⟩
  · apply injective
    rw [A.ambient.mat_seq,A.ambient.mat_aid]
    exact g.invol
  · intro Y Z f
    refine supports h (fun i => (t i)ᶜ) ?_
    rw [A.ambient.mat_seq,wl,A.ambient.mat_seq,wr,wl]
    exact g.release _

omit [Serre.Available] [Brew] [Blend] [Wires.ExtensionKit] in
private lemma common {C : Cloud} {X Y : C.N} {M : Set (C.W.Mat X Y)} (h : M.Countable) :
    ∃ t, C.S.Tiny t ∧ ∀ x ∈ M, C.R.stored.Supports t x := by
  let g := Set.enumerateCountable h 0
  have hg : M ⊆ Set.range g := Set.subset_range_enumerate _ _
  choose r hr hs using fun n => C.R.stored.exists_tiny (g n)
  obtain ⟨t,ht,k⟩ := DirectedStore.directed r hr
  refine ⟨t,ht,fun x hx => ?_⟩
  obtain ⟨n,rfl⟩ := hg hx
  exact (hs n).mono (k n)

omit [Wires.ExtensionKit] in
public theorem rail_tiny {Z : Type} (f : A.actor.op.W.Mat X.op Y.op)
    (s : ∀ i, Z → B.op.W.Mat (U.pass (fun _ => B) i X).op (U.pass (fun _ => B) i Y).op)
    (hs : ∀ i, (Set.range (s i)).Countable) :
    ∃ t : I → B.S.Region, (∀ i, B.S.Tiny (t i)) ∧ A.actor.op.R.stored.Supports (U.cls t) f ∧
      ∀ i z, B.op.R.stored.Supports (t i) (s i z) := by
  obtain ⟨r,hr,h⟩ := A.actor.op.R.stored.exists_tiny f
  obtain ⟨r,rfl,hr'⟩ := U.store_tiny_lift (fun _ => B.S) hr
  choose t ht k using fun i => common (C := B.op) (hs i)
  exact ⟨fun i => r i ⊔ t i, fun i => (hr' i).sup (ht i),
    h.mono (le_sup_left (b := U.cls t)),
    fun i z => (k i _ ⟨z,rfl⟩).mono le_sup_right⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
