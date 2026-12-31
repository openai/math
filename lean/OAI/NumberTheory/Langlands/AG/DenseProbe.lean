module

public import OAI.NumberTheory.Langlands.AG.DenseImage

import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # Testing immersion of a graph projection on open pieces -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k] {W Y X P B Q U : Space k}
variable {j : W ⟶ Y} {x : X ⟶ B} {q : Q ⟶ B} {p : P ⟶ B}
variable {u : U ⟶ X} {v : U ⟶ Q} {a : Y ⟶ X} {b : Y ⟶ Q}
variable {c : W ⟶ U} {f : Y ⟶ P} {r : P ⟶ Q}

lemma over_open_range (hd : DenseRange (ptMap j)) (hr : Reduced Y) (hq : Separated q)
    (hu : OpenImm u) (w : u ≫ x = v ≫ q)
    (e : a ≫ x = b ≫ q) (ha : j ≫ a = c ≫ u) (hb : j ≫ b = c ≫ v) :
    ptMap a ⁻¹' Set.range (ptMap u) ⊆ ptMap b ⁻¹' Set.range (ptMap v) := by
  have hi := hu.pb_fst a
  have he : pb.fst a u ≫ b = pb.snd a u ≫ v := by
    refine hq.ext_dense (hi.reduced hr) ?_ (pb.lift j c ha)
      (hi.of_denseRange_comp _ hd) hb
    rw [Category.assoc, ← e, ← Category.assoc, pb.condition,
        Category.assoc, Category.assoc, w]
  rw [← (pb.isPullback a u).range_ptMap]
  rintro _ ⟨z,rfl⟩
  exact ⟨ptMap (pb.snd a u) z, by rw [← ptMap_comp, ← ptMap_comp, he]⟩

lemma over_closed_lift (hd : DenseRange (ptMap j)) (hr : Reduced Y)
    (hx : Separated x) {V : Space k} {i : V ⟶ Q} (hi : Mono i)
    {l : U ⟶ V} (hl : ClosedImm l) (ev : l ≫ i = v)
    (w : u ≫ x = v ≫ q) (e : a ≫ x = b ≫ q)
    (ha : j ≫ a = c ≫ u) (hb : j ≫ b = c ≫ v)
    (g : Y ⟶ V) (eg : g ≫ i = b) :
    ∃ lift : Y ⟶ U, a = lift ≫ u ∧ b = lift ≫ v := by
  have h : j ≫ g = c ≫ l := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, eg, ev, hb]
  obtain ⟨s, hs⟩ := hl.exists_lift_of_dense hr g (hd.mono (by
    rintro _ ⟨z,rfl⟩
    exact ⟨ptMap c z, by rw [← ptMap_comp, ← ptMap_comp, h]⟩))
  have := hl.mono
  have hc : j ≫ s = c := by rw [← cancel_mono l, Category.assoc, hs, h]
  have he : b = s ≫ v := by rw [← eg, ← ev, ← Category.assoc, hs]
  exact ⟨s, hx.ext_dense hr (by rw [e, he, Category.assoc, Category.assoc, w]) j hd
    (by rw [← Category.assoc, hc, ha]), he⟩

lemma lift_detects (e : a ≫ x = f ≫ p) (he : Immersion (pb.lift _ _ e))
    (hv : Immersion v) (w : u ≫ x = v ≫ q) (wr : r ≫ q = p)
    (s : Y ⟶ U) (ha : a = s ≫ u) (hf : f ≫ r = s ≫ v) :
    Immersion f := by
  have ww : (pb.fst v r ≫ u) ≫ x = pb.snd v r ≫ p := by
    rw [Category.assoc, w, ← Category.assoc, pb.condition, Category.assoc, wr]
  have hl : Separated (pb.lift _ _ ww) := .of_comp (g := pb.snd x p)
    (hv.pb_snd r).separated
  have eq : pb.lift _ _ hf.symm ≫ pb.lift _ _ ww = pb.lift _ _ e :=
    pb.hom_ext ha.symm rfl
  have hs : Immersion (pb.lift _ _ hf.symm) := .of_comp (eq.symm ▸ he) hl
  exact hs.comp (hv.pb_snd r)

/-- Let Y be immersed in X×P, with a dense family W. If on W the projections to X
land in an open U and the projection to P records, via a probe r:P→Q, the coordinates
of U embedded in Q, then around any point over U, projection Y→P is an immersion
(after restricting to an open of P). -/
public lemma immersion_near_graph (hd : DenseRange (ptMap j)) (hY : Reduced Y)
    (hx : Separated x) (hq : Separated q)
    (hu : OpenImm u) (hv : Immersion v)
    (e : a ≫ x = f ≫ p) (he : Immersion (pb.lift _ _ e))
    (w : u ≫ x = v ≫ q) (wr : r ≫ q = p)
    (ha : j ≫ a = c ≫ u) (hb : j ≫ f ≫ r = c ≫ v)
    (z : Y.Pt) (hz : ptMap a z ∈ Set.range (ptMap u)) :
    ∃ (T : Space k) (d : T ⟶ P), OpenImm d ∧ ptMap f z ∈ Set.range (ptMap d) ∧
      Immersion (pb.snd f d) := by
  obtain ⟨V,l,i,hl,hi,ev⟩ := id hv
  have eb : a ≫ x = (f ≫ r) ≫ q := by rw [Category.assoc, wr, e]
  let d := pb.fst r i
  have ho : OpenImm d := hi.pb_fst _
  refine ⟨_, d, ho, ?_, ?_⟩
  · obtain ⟨t,ht⟩ := over_open_range hd hY hq hu w eb ha hb hz
    exact (pb.isPullback r i).range_ptMap.ge ⟨ptMap l t, by
      rw [← ptMap_comp, ← ptMap_comp, ev]; exact ht⟩
  let k := pb.fst f d
  have hk : OpenImm k := ho.pb_fst _
  let d' : W ⟶ pb r i := pb.lift (j ≫ f) (c ≫ l) (by rw [Category.assoc, hb, Category.assoc, ev])
  let j' : W ⟶ pb f d := pb.lift j d' rfl
  obtain ⟨s, es, es'⟩ := over_closed_lift (a := k ≫ a) (b := (k ≫ f) ≫ r)
    (hk.of_denseRange_comp j' hd) (hk.reduced hY) hx hi.mono hl ev w
    (by rw [Category.assoc, eb]; simp only [Category.assoc]) ha hb
    (pb.snd f d ≫ pb.snd r i) (by
      rw [Category.assoc, ← pb.condition, ← Category.assoc, ← pb.condition]
    )
  have eq : (k ≫ a) ≫ x = (k ≫ f) ≫ p := by rw [Category.assoc, e, Category.assoc]
  apply Immersion.of_comp _ ho.separated
  rw [← pb.condition]
  refine lift_detects eq ?_ hv w wr s es es'
  have eql : pb.lift _ _ eq = k ≫ pb.lift _ _ e := pb.hom_ext rfl rfl
  exact eql.symm ▸ hk.immersion.comp he

end OAI.NumberTheory.Langlands.AG
