module

public import OAI.GeometricTopology.TorusEmbedding.Reparametrization

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusEmbedding
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding InvarianceOfDomain TorusSubdivision Point _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point
set_option autoImplicit false
noncomputable section
variable {K U V : Set ComplexPlanePair} {p : TorusParametrization} {H : InvariantCondition} {I T : HeightInterval} {δ : ℝ}
  {a : RadiusProfile I} {b : RadiusProfile T} {k : TorusSubdivision.IntervalSubdivision I}

def BandReplacement.patchRegion (q : BandReplacement p U H a δ) := q.K ∪ ⋃ i, q.supports i

namespace BandReplacement
variable (q : BandReplacement p U H a δ) (h : p.AdmissibleRegion U)
lemma exists_radius {x : ComplexPlanePair} (m : x ∈ q.patchRegion\U) : ∃ (w y : SquareBoundary)
    (r : ℝ), r ∈ I.closedInterval ∧ x = radialPoint p w y (a.r r) := by
 rcases m with ⟨t, h⟩; rcases t with t|t; · exact q.patch.outside_subset ⟨t, h⟩
 obtain ⟨i, t⟩ := mem_iUnion.mp t; exact False.elim (h ((q.supported i).movable.inside t))

lemma after_shift (g : RadiusChange p U) :
    (q.changeRadius g).patchRegion = g.motion '' q.patchRegion := by
 change (g.motion '' q.K) ∪ (⋃ i, g.motion '' (q.supports i)) = _; rw [patchRegion, image_union, image_iUnion]
end BandReplacement

namespace InvariantCondition
variable (p0 : H.AdmitsIteratedReplacement) (h : p.AdmissibleRegion U) (s : H.condition p U) (v : 0<δ) (a : RadiusProfile I) (b : RadiusProfile T)
include p0 h s v

lemma exists_replacement (a : RadiusProfile T) : Nonempty (BandReplacement p U H a δ) := by
 obtain ⟨p⟩ := p0 _ _ h s _ v; let x := p.profile.r p.interval.a; let y := p.profile.r p.interval.z
 obtain ⟨g, u, w⟩ := RadiusChange.exists_two_radii h x y (a.r T.a) (a.r T.z) p.profile.pos (p.profile.strictMonoOn p.interval.low p.interval.high p.interval.lt_end)
     p.profile.bound a.pos (a.strictMonoOn T.low T.high T.lt_end) a.bound
 obtain ⟨r, c⟩ := IntervalMap.extend (a := a) (b := transformProfile p.profile g) (by change _ = Icc (g.θ x) (g.θ y); rw [u, w])
 exact ⟨(p.replacement.changeRadius g).reparametrize r c⟩

theorem exists_disjoint_replacements (x : a.r I.z < b.r T.a) : ∃ (e : BandReplacement p U H a δ)
    (g : BandReplacement p U H b δ), Disjoint e.patchRegion g.patchRegion := by
 obtain ⟨g⟩ := p0 _ _ h s _ v
 let d := g.proportion; let D := g.innerSupport; let q := p.scale d g.pos (g.bound.trans (radius_mem g.profile g.interval.a g.interval.low).2).le
 obtain ⟨e⟩ := p0 q D g.opens g.repeatable _ v
 let S := rescaleProfile e.profile d g.pos (g.bound.trans (radius_mem g.profile g.interval.a g.interval.low).2).le
 let E : BandReplacement p U H S δ := e.replacement.extend g.inside
 have z : S.r e.interval.z < g.profile.r g.interval.a := lt_trans (lt_of_lt_of_le (mul_lt_mul_of_pos_left e.profile.bound g.pos)
    (mul_one d).le) g.bound
 have V : Disjoint E.patchRegion g.replacement.patchRegion := disjoint_left.mpr (fun r u v => by
   by_cases t : r ∈ D; · exact disjoint_left.mp g.clear t v
   obtain ⟨w, y, s, v', d'⟩ := e.replacement.exists_radius (show r ∈ e.replacement.patchRegion \ g.innerSupport from ⟨u, t⟩)
   have l : S.r s ∈ Ioo 0 1 := radius_mem S s v'
   replace d' : r = radialPoint p w y (S.r s) := d'.trans (by dsimp only [radialPoint, polarPoint, torusPoint, S, rescaleProfile]; rw [mul_smul]; rfl)
   obtain ⟨c, f, t, w', B⟩ := g.replacement.exists_radius (show r ∈ g.replacement.patchRegion\U from ⟨v, d'.symm ▸ h.outside_region _ (solidTorus_needle l)⟩)
   have L := radius_mem g.profile t w'
   have C := p.smooth_embedding.inj (cap_in (solidTorus_needle (x := w) (y := y) l)) (cap_in (solidTorus_needle (x := c) (y := f) L)) (d'.symm.trans B)
   replace C := congrArg (fun x : ComplexPlanePair => ‖x.2‖) C; simp only [hand_angle, abs_of_pos l.1, abs_of_pos L.1] at C
   have a := g.profile.strictMonoOn.monotoneOn g.interval.low w' w'.1; have b := S.strictMonoOn.monotoneOn v' e.interval.high v'.2; linarith )
 obtain ⟨t, z, a', b', c⟩ := RadiusChange.exists_four_radii h S.pos (S.strictMonoOn e.interval.low e.interval.high e.interval.lt_end) z (g.profile.strictMonoOn g.interval.low g.interval.high g.interval.lt_end) g.profile.bound a.pos
   (a.strictMonoOn I.low I.high I.lt_end) x (b.strictMonoOn T.low T.high T.lt_end) b.bound
 obtain ⟨u, U'⟩ := IntervalMap.extend (a := a) (b := transformProfile S t) (by change _ = Icc (t.θ (S.r _)) (t.θ (S.r _)); rw [z, a'])
 obtain ⟨w, W'⟩ := IntervalMap.extend (a := b) (b := transformProfile g.profile t) (by change _ = Icc (t.θ (g.profile.r _)) (t.θ (g.profile.r _)); rw [b', c])
 refine ⟨(E.changeRadius t).reparametrize u U', (g.replacement.changeRadius t).reparametrize w W',?_⟩; change Disjoint (E.changeRadius t).patchRegion (g.replacement.changeRadius t).patchRegion
 rw [BandReplacement.after_shift, BandReplacement.after_shift]; exact disjoint_image_of_injective t.motion.homeomorph.injective V
end InvariantCondition

lemma subinterval_subset (x : k.intervals) : x.val.closedInterval ⊆ I.closedInterval :=
    (subset_iUnion₂
 (s := fun (p : HeightInterval) (_ : p ∈ k.intervals) => p.closedInterval) x.val x.prop).trans k.intervals_subset

structure DisjointReplacements (k : TorusSubdivision.IntervalSubdivision I)
    (p : TorusParametrization) (U : Set ComplexPlanePair) (H : InvariantCondition) (δ : ℝ)
    (a : RadiusProfile I) where
 replacement (x : k.intervals) : BandReplacement p U H (restrictProfile a (subinterval_subset x)) δ
 disjoint : Pairwise (fun i j => Disjoint (replacement i).patchRegion (replacement j).patchRegion)

namespace DisjointReplacements
variable (f : H.AdmitsIteratedReplacement) (h : p.AdmissibleRegion U) (j : H.condition p U) (u : 0<δ)
include f h j u

lemma exists_localReplacements : Nonempty (DisjointReplacements k p U H δ a) := by
 classical
 cases k with
 | none =>
   let _ : Subsingleton ↥(TorusSubdivision.IntervalSubdivision.intervals (p := I) none) := ⟨fun x y => Subtype.ext (Set.subsingleton_singleton x.prop y.prop)⟩
   exact ⟨⟨fun i => (InvariantCondition.exists_replacement f h j u _).some, fun x y k => False.elim (k (Subsingleton.elim x y))⟩⟩
 | some v =>
   let W := ↥(TorusSubdivision.IntervalSubdivision.intervals (some v)); let A : W := ⟨v.leftInterval, Or.inl rfl⟩; let B : W := ⟨v.rightInterval, Or.inr rfl⟩
   let J (x : W) := restrictProfile a (subinterval_subset x)
   obtain ⟨R, S, d⟩ := InvariantCondition.exists_disjoint_replacements f h j u (J A) (J B) (a.strictMonoOn
      (subinterval_subset A v.leftInterval.high) (subinterval_subset B v.rightInterval.low) v.q.lt_end)
   have e : A ≠ B := fun m => by have x : v.leftInterval.a = v.rightInterval.a := congrArg (fun x : W => x.val.a) m; exact ((v.lo.trans v.q.lt_end).ne) x
   have c x : x = A ∨ x = B := by
     have L : x.val = v.leftInterval ∨ x.val ∈ {v.rightInterval} := x.prop
     exact L.imp Subtype.ext fun h => Subtype.ext (mem_singleton_iff.mp h)
   let p0 (x : W) : BandReplacement p U H (J x) δ := if h : x = A then h.symm ▸ R else (c x |>.resolve_left h).symm ▸ S
   have a : p0 A = R := by simp [p0]
   have b : p0 B = S := by simp [p0, e.symm]
   refine ⟨⟨p0, fun x y z => ?_⟩⟩; change Disjoint (p0 x).patchRegion (p0 y).patchRegion
   rcases c x with L|L <;> rcases c y with N|N <;> rw [L, N] at z ⊢ <;>
       first | exact False.elim (z rfl) | (rw [a, b]; first | exact d | exact d.symm)
end DisjointReplacements
end
end GeometricTopology.TorusEmbedding

end

end OAI
