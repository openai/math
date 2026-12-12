module

public import OAI.AlgebraicGeometry.ZilberPink.AG.ZPi
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd

/-!
# Constructible maps
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  {f : X → Y} {g : Y → Z} {s : Set X}

@[fun_prop]
def ZKMap (f : X → Y) : Prop := ZK (range fun x => (x,f x))

namespace ZKMap

lemma zk (hf : ZKMap f) : ZK (range fun x => (x,f x)) := hf

lemma graph (hf : ZKMap f) : ZK {p : X × Y | f p.1 = p.2} := by
  convert hf.zk using 1
  ext ⟨x,y⟩; simp

lemma mk (h : ZK {p : X × Y | f p.1 = p.2}) : ZKMap f := by
  change ZK _
  convert h using 1
  ext ⟨x,y⟩; simp

lemma graphOn (hf : ZKMap f) (hs : ZK s) : ZK (s.graphOn f) := by
  convert (hs.preimage morph_fst).inter hf.graph using 1
  ext; simp

lemma of_morph (h : Morph f) : ZKMap f :=
  h.closedImm_graph.zc_range.zk

lemma image (hf : ZKMap f) (hs : ZK s) : ZK (f '' s) := by
  rw [← image_snd_graphOn]
  exact (hf.graphOn hs).image morph_snd

lemma preimage (hf : ZKMap f) {t : Set Y} (ht : ZK t) : ZK (f ⁻¹' t) := by
  convert (hf.graph.inter (ht.preimage morph_snd)).image morph_fst using 1
  ext; simp

@[fun_prop] lemma prodMk {g : X → Z} (hf : ZKMap f) (hg : ZKMap g) :
    ZKMap (fun x => (f x,g x)) := by
  apply mk
  simp only [Prod.ext_iff]
  exact (hf.graph.preimage (morph_fst.prodMk morph_snd.fst)).inter
    (hg.graph.preimage (morph_fst.prodMk morph_snd.snd))

lemma precomp {a : Z → X} (hf : ZKMap f) (ha : Morph a) : ZKMap (fun z => f (a z)) :=
  mk (hf.graph.preimage ((ha.comp morph_fst).prodMk morph_snd))

@[fun_prop] lemma comp (hg : ZKMap g) (hf : ZKMap f) : ZKMap (fun x => g (f x)) :=
  mk (((hf.precomp morph_fst).prodMk (of_morph morph_snd)).preimage hg.graph)

@[fun_prop] lemma id : ZKMap (fun x : X => x) := of_morph Morph.id

@[fun_prop] lemma const (y : Y) : ZKMap (fun _ : X => y) := of_morph (.const _)

@[fun_prop] lemma pi {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Var (A i)]
    {f : X → ∀ i, A i} (h : ∀ i, ZKMap (fun x => f x i)) : ZKMap (fun x i => f x i) := by
  apply mk
  simp only [funext_iff,ofPred_forall]
  exact zk_iInter fun i => (h i).graph.preimage (morph_fst.prodMk (morph_snd.apply i))

end ZKMap

lemma zkMap_extend [Fact (ZLC s)] [DecidablePred (· ∈ s)] {f : s → Y} (h : ZKMap f)
    (y : Y) : ZKMap (fun x : X => if hx : x ∈ s then f ⟨x,hx⟩ else y) := by
  apply ZKMap.mk
  convert (h.graph.image (morph_val.prodMap Morph.id)).union
      (((Fact.out : ZLC s).zk.compl).prod (zk_singleton (x := y))) using 1
  ext ⟨a,b⟩
  simp [Subtype.exists]
  by_cases k : a ∈ s <;> simp [k,eq_comm]

end OAI.AlgebraicGeometry.ZilberPink.AG
