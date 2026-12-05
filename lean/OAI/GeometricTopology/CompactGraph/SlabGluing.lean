module

public import OAI.GeometricTopology.ModelTori.Meridians

namespace OAI

@[expose] public section

/-!
Gluing parametrizations of four adjacent slabs while preserving the interval coordinate.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

namespace CompactGraph
variable {X Y X' Y': Type} [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace X'] [TopologicalSpace Y']
 {U U' U'': Set X} {V V' V'': Set Y} {R R': Set X'} {S S': Set Y'}
 {f : CompactGraph U V} {g : CompactGraph U' V'}

lemma enlarge_tensor (a : f.Enlarges g) {j : CompactGraph R S} {k : CompactGraph R' S'}
    (b : j.Enlarges k) :
  (f.prod j).Enlarges (g.prod k) := by
   rintro ⟨x, y⟩ ⟨u, v⟩; exact ⟨a.maps u, b.maps v⟩
lemma enlarge_refl {c : IsCompact U} {d : IsCompact U'} (h : U' ⊆ U) :
   (refl c).Enlarges (refl d) := by
 rintro ⟨x, y⟩ t
 exact (refl_iff (h := c)).mpr (((refl_iff (h := d)).mp t).imp_left fun v => h v)

lemma agrees_union_left (e : f.Agrees g) {j : CompactGraph U'' V''} (a : f.Agrees j)
    (b : g.Agrees j) :
  (f.glueUnion g e).Agrees j := by
   intro x y x' y' v q
   exact Or.elim v (fun t => a t q) (fun t => b t q)
lemma agrees_union_right {j : CompactGraph U'' V''} (e : g.Agrees j) (a : f.Agrees g)
    (b : f.Agrees j) :
  f.Agrees (g.glueUnion j e) := (agrees_union_left e a.symm b.symm).symm
end CompactGraph

namespace CubicalShelling
variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y][CubicalPartition X][CubicalPartition Y]
abbrev Correspondence (p : EncodedSet X) (q : EncodedSet Y) := CompactGraph p.s q.s
-- type abbrev?
lemma agrees_of_match {u u' u'': EncodedSet X} {v v' v'': EncodedSet Y} {p : Correspondence u v}
    {q : Correspondence u' v'}
    (t : Correspondence u'' v'') (a : CompactGraph.Enlarges p t) (b : CompactGraph.Enlarges q t)
    (h : (u ∩ u').bits = u''.bits) (k : (v ∩ v').bits = v''.bits) : CompactGraph.Agrees p q :=
  CompactGraph.agrees_compare p q t a b ((u ∩ u').eq u'' h).le ((v ∩ v').eq v'' k).le

lemma agrees_of_disjoint {u u': EncodedSet X} {v v': EncodedSet Y} (p : Correspondence u v)
    (q : Correspondence u' v')
    (h : (u ∩ u').bits = 0) (k : (v ∩ v').bits = 0) : CompactGraph.Agrees p q :=
   agrees_of_match (u := u) (v := v) (u' := u') (v' := v') (u'' := EncodedSet.empty _) (v'' := EncodedSet.empty _)
      (CompactGraph.empty X Y) (by rintro ⟨_, _⟩ t; cases t) (by rintro ⟨_, _⟩ t; cases t) h k
end CubicalShelling

namespace ModelTori
open CubicalShelling
def identifySeam : Correspondence seam squareBoundary :=
    (CompactGraph.ofInjection squarePair.edge_compact outerFaceMap (Continuous.continuousOn
      (by unfold outerFaceMap rightParam; fun_prop)) outer_boundary_image outerFace_injective.injOn).symm

-- vertical product with identity on an edge cup (or vertex)
variable {U V : EncodedSet planePair}
def productIdentification {U : EncodedSet planePair} {p : EncodedSet Plane}
    (j : Correspondence U p) (q : EncodedSet Plane) (c : IsCompact q.s) :
    Correspondence (U ×ⁿ q) (p ×ⁿ q) :=
  j.prod (CompactGraph.refl c)

lemma isCompact_edge (r) : IsCompact (verticalEdge r).s := by
 cases r
 · exact isCompact_singleton.prod isCompact_Icc
 exact isCompact_singleton.prod isCompact_Icc

lemma isCompact_lowerVertex (r) : IsCompact (lowerVertex r).s := by
 cases r <;> exact isCompact_singleton.prod isCompact_singleton
lemma isCompact_upperVertex (r) : IsCompact (upperVertex r).s := by
 cases r <;> exact isCompact_singleton.prod isCompact_singleton

theorem exists_relative_identification (r : Bool) (f : Correspondence firstEndFace square)
    (g : Correspondence secondEndFace square)
    (α : f.Enlarges identifySeam) (β : g.Enlarges identifySeam) :
     ∃ W : Correspondence (edgeSlab r) (square ×ⁿ verticalEdge r),
        W.Enlarges (productIdentification f (lowerVertex r) (isCompact_lowerVertex r)) ∧
        W.Enlarges (productIdentification g (upperVertex r) (isCompact_upperVertex r)) ∧
        W.Enlarges (productIdentification identifySeam (verticalEdge r) (isCompact_edge r)) := by

 let bot := productIdentification f (lowerVertex r) (isCompact_lowerVertex r)
 let top := productIdentification g (upperVertex r) (isCompact_upperVertex r)
 let side := productIdentification identifySeam (verticalEdge r) (isCompact_edge r)
 have bs : bot.Agrees side :=
    CubicalShelling.agrees_of_match (productIdentification identifySeam (lowerVertex r) (isCompact_lowerVertex r))
      (CompactGraph.enlarge_tensor α (fun _ => id))
      (CompactGraph.enlarge_tensor (fun _ => id) (CompactGraph.enlarge_refl ((lowerVertex r).sub (verticalEdge r)
         (by cases r <;> decide +kernel))))
      (by cases r <;> decide +kernel)
      (by cases r <;> decide +kernel)
 have ts : top.Agrees side :=
    CubicalShelling.agrees_of_match (productIdentification identifySeam (upperVertex r) (isCompact_upperVertex r))
      (CompactGraph.enlarge_tensor β (fun _ => id))
      (CompactGraph.enlarge_tensor (fun _ => id) (CompactGraph.enlarge_refl ((upperVertex r).sub (verticalEdge r)
         (by cases r <;> decide +kernel))))
      (by cases r <;> decide +kernel)
      (by cases r <;> decide +kernel)

 have p := CubicalShelling.agrees_of_disjoint bot top (by cases r <;> decide +kernel) (by cases r <;> decide +kernel)
 have q := CompactGraph.agrees_union_left p bs ts
 let rimW := (bot.glueUnion top p).glueUnion side q

 let boundary := (square ×ⁿ lowerVertex r ∪ square ×ⁿ upperVertex r) ∪ squareBoundary ×ⁿ verticalEdge r
 have k : BallPair 3 (square ×ⁿ verticalEdge r).s boundary.s := by
    cases r
    · exact ((segmentBall ⊠ᵒ segmentBall) ⊠ᵒ (negativeEndpoint ⊠ᵒ segmentBall)).ballPair_of_eq (square ×ⁿ verticalEdge false) boundary
        (by decide +kernel) (by decide +kernel)
    exact ((segmentBall ⊠ᵒ segmentBall) ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)).ballPair_of_eq (square ×ⁿ verticalEdge true) boundary
        (by decide +kernel) (by decide +kernel)
 obtain ⟨W, v⟩ := (slabPair r).extend k rimW
 exact ⟨W, v.trans fun _ t => Or.inl (Or.inl t),
       v.trans fun _ t => Or.inl (Or.inr t), v.trans fun _ t => Or.inr t⟩

lemma isCompact_bottom : IsCompact bottomEdge.s := isCompact_Icc.prod isCompact_singleton
lemma isCompact_top : IsCompact topEdge.s := isCompact_Icc.prod isCompact_singleton
lemma agrees_bottom {r} {f : Correspondence firstEndFace square}
    {W : Correspondence (edgeSlab r) (square ×ⁿ verticalEdge r)}
   (t : W.Enlarges (productIdentification f (lowerVertex r) (isCompact_lowerVertex r))) :
   (productIdentification f bottomEdge isCompact_bottom).Agrees W := CubicalShelling.agrees_of_match (productIdentification f (lowerVertex r) (isCompact_lowerVertex r))
   (CompactGraph.enlarge_tensor (by exact fun _ => id) (CompactGraph.enlarge_refl
       ((lowerVertex r).sub bottomEdge (by cases r <;>decide +kernel)))) t
   (by cases r <;> decide +kernel) (by cases r <;> decide +kernel)
lemma agrees_top {r} {f : Correspondence secondEndFace square}
    {W : Correspondence (edgeSlab r) (square ×ⁿ verticalEdge r)}
   (t : W.Enlarges (productIdentification f (upperVertex r) (isCompact_upperVertex r))) :
   (productIdentification f topEdge isCompact_top).Agrees W := CubicalShelling.agrees_of_match (productIdentification f (upperVertex r) (isCompact_upperVertex r))
   (CompactGraph.enlarge_tensor (by exact fun _ => id) (CompactGraph.enlarge_refl
       ((upperVertex r).sub topEdge (by cases r <;>decide +kernel)))) t
   (by cases r <;> decide +kernel) (by cases r <;> decide +kernel)

/-- Whole thing including both torus handles is (as abstract 3-space) a solid torus.
   Posture uses left-right coordinate. -/
structure RelativeIdentification where
  graph : Correspondence filledComplement solidTorus
  boundary_fixed (w) : w ∈ torusBoundary.s → graph.rel (outerEmbedding w) w
  preserves_angle {z w} (e : graph.rel z w) : w.2.1 = z.2.1 ∧ (|z.2.1| ≠ 1 → w.2 = z.2)

lemma mem_crossEdge {r} {x : planeTriple} (h : x ∈ (edgeSlab r).s) : x.2 ∈ (verticalEdge r).s :=
 (((edgeSlab r).sub (square ×ⁿ square ×ⁿ verticalEdge r) (by cases r<;>decide +kernel)) h).2
lemma equal_along_edge {r} {t u : Plane} (x : t ∈ (verticalEdge r).s) (y : u ∈ (verticalEdge r).s) :
 u.1 = t.1 ∧ (|t.1| ≠ 1 → u = t) := by
 cases r
 · have a : t.1 = -1 := x.1; have b : u.1 = -1 := y.1
   simp [a, b]
 have a : t.1 = 1 := x.1; have b : u.1 = 1 := y.1
 simp [a, b]

theorem cube_lock : Nonempty RelativeIdentification := by
 obtain ⟨f, α⟩ := firstEndPair.extend squarePair identifySeam
 obtain ⟨g, β⟩ := secondEndPair.extend squarePair identifySeam
 obtain ⟨e, eb, et, er⟩ := exists_relative_identification true f g α β
 obtain ⟨w, wb, wt, wr⟩ := exists_relative_identification false f g α β
 let m := productIdentification f bottomEdge isCompact_bottom
 let n := productIdentification g topEdge isCompact_top
 have h := CubicalShelling.agrees_of_disjoint m n (by decide +kernel) (by decide +kernel)
 have q := CubicalShelling.agrees_of_disjoint e w (by decide +kernel) (by decide +kernel)
 let M := firstEndFace ×ⁿ bottomEdge ∪ secondEndFace ×ⁿ topEdge ∪ (edgeSlab true ∪ edgeSlab false)
 let N := square ×ⁿ bottomEdge ∪ square ×ⁿ topEdge ∪ (square ×ⁿ verticalEdge true ∪ square ×ⁿ verticalEdge false)
 let B : Correspondence M N := (m.glueUnion n h).glueUnion (e.glueUnion w q)
     (CompactGraph.agrees_union_right q (CompactGraph.agrees_union_left h (agrees_bottom eb) (agrees_top et))
          (CompactGraph.agrees_union_left h (agrees_bottom wb) (agrees_top wt)))
 refine ⟨B.cast (M.eq filledComplement (by decide +kernel)) (N.eq solidTorus (by decide +kernel)), ?_, ?_⟩
 · intro p x
   have a : identifySeam.rel (outerFaceMap p.1) p.1 := ⟨p.1, x.1, rfl, rfl⟩
   have u : p.2 ∈ squareBoundary.s := x.2
   rcases u with ((v | v) |v )|v
   · exact Or.inr (Or.inr (wr.maps ⟨a, ⟨p.2, v, rfl, rfl⟩⟩))
   · exact Or.inr (Or.inl (er.maps ⟨a, ⟨p.2, v, rfl, rfl⟩⟩))
   · exact Or.inl (Or.inl ⟨α.maps a, ⟨p.2, v, rfl, rfl⟩⟩)
   exact Or.inl (Or.inr ⟨β.maps a, ⟨p.2, v, rfl, rfl⟩⟩)
 rintro z t ((l|l)|(l|l))
 · have H := ((CompactGraph.refl_iff (h := isCompact_bottom)).mp l.2).2
   exact ⟨congrArg Prod.fst H.symm, fun _ => H.symm⟩
 · have H := ((CompactGraph.refl_iff (h := isCompact_top)).mp l.2).2
   exact ⟨congrArg Prod.fst H.symm, fun _ => H.symm⟩
 · exact equal_along_edge (mem_crossEdge (e.mem_source l)) (e.mem_target l).2
 exact equal_along_edge (mem_crossEdge (w.mem_source l)) (w.mem_target l).2

end ModelTori

end GeometricTopology

end

end

end OAI
