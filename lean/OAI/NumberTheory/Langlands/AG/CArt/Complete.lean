module

public import OAI.NumberTheory.Langlands.AG.CArt.Split
public import OAI.NumberTheory.Langlands.AG.WK.Thickness

/-!
# Thickness, self-intersection and CAPI

This finishes the proof of `WK.CAPI` (assuming `MeshAPI`). It works over
commutative rings. Below is a guide to the directory and the argument.
Throughout, s and t are stamps (equivariant lines included into the unit,
when sharp); write x for an affine point, x/s for its cut point.

* `CArt.Solid`: for a complex P, `Solid T P` means P has a perfect resolution
  and any perfect resolution remains a quasi-isomorphism after tensoring with T.
  Closure under triangles and (for resolvable complexes) retracts.
  `qi_base`: applied to T = S[0] (scalar complex for a ring map R → S),
  solidity says naive BC agrees with derived BC; formulated for squares with
  cartesian arrows (up to homotopy).
* `Bands`, `Restrict`: dévissage for solidity. Codify "finite sums and
  retracts from a given R-module M" (`Band M`). Complexes made of such modules
  are similarly generated using shifts and cones too. Thus solidity of M[0]
  (plus perfect-length ≤1) implies solidity of any such complex.
  Variant for solidity of U⊗P, given solidity of U⊗M[0] and an augmentation
  from U to a module in degree 0 that behaves well after tensoring with M
  (`solid_band_quot`). Includes some API for complexes under scalar restriction.
* `Cut`: lift arrows to cuts. Quotient ring Q, point `pt`, projection step `proj`.
  Any arrow to cut factors uniquely (`fac`). Thus `forward` lift from arrows
  between points of the ambient to arrows between cut points.
* `Resident`: the naive direct image `resident P`, on x given by P(x/s)
  with scalars restricted; arrows via `forward`. Preserves Cart and triangles.
  `sail`: the map to P(x/s).
* `Counit`: more generally, given arrow from x to w on cut, we have
  `ashore` from resident at x to P(w). Hence a counit `land` to P from
  restriction of resident. Conversely a map like the counit, from D|cut to P,
  induces a map `board` to resident.
* `Resolve`: a Cart diagram, pointwise resolvable on net (flat points) and
  with cohomology supported (all together: `Ready`), admits an augmentation
  from a strictly perfect diagram that's a QI on net. We consider its
  weight `wt` in WK, defined by this resolution. `lift_resolution`:
  if D also solid on arrows from a net point to an arbitrary point satisfying
  a condition c (preserved under flat arrows), then the augmentation is a QI
  at all c-points; proof by local lifting to flat ancestors.
* `Sharp`, `Salt`: The module `salt` of x/s, the corresponding degree-zero
  complex `brine`. Koszul gives a perfect resolution wherever sharp.
  Thus solid along arrows sharp → sharp. Hence similarly for any resident from
  a perfect diagram (by dévissage: restricted finite projectives are
  sums/retracts from this module).
* `Push`: Thus the resident of perfect P has a resolution Q as above,
  giving the desired model by composing the augmentation with counit.
  Conversely any model augments to such a resolution. This gives the
  construction of cPush (by weight of resident).
* `Projection`: More generally, for any Cart complex D, the naive tensor of
  brine with D admits a quasi-isomorphism to the resident of D|cut, or of P
  if D|cut maps by a quasi-isomorphism to P. Briefly: on cut the brine tensor
  doesn't change D (the natural map aka `taste` is an equivalence); thus we get
  an arrow by adjunction (`board`), a QI since transition of brine from x to x/s
  is bijective while transition of D is cartesian. For perfect D this implies
  the cPush formula for classes restricted from ambient.
* `Layer`: Exact sequence presenting the salt of x/s by that of x/st and
  as kernel the `layer` (s-line tensored with salt of x/t); exact wherever s
  sharp. This gives the pocket complex U and its augmentation (`spill`) to
  the s-brine, also a map `pack` from s-Koszul to U.
* `Pocket`: Tensor the spill with D, the resident of perfect P on st cut.
  Still QI on net, since true for st-brine (all terms of U and s-brine already
  killed by st). Moreover U⊗D is solid for points where t vanishes:
  by dévissage enough U⊗(st-brine) ≃ U. And this is clear, since pack
  gives a resolution whenever s sharp, and is also a QI whenever t vanishes.
* `Split`: Thus the layer triangle tensored with D exhibits the desired
  splitting formula once resolved. E.g. right term U⊗D agrees (net-QI) with
  s-brine ⊗ D by spill, hence with resident of P restricted further to s cut
  by projection.
* `Complete` (here): For perfect P on st, we can thus compute the direct
  image from s and pull back this along t. Use again U⊗D resolved,
  as for splitting (here only s sharp is needed); after restricting
  to t-cut, this also computes naive restriction of U⊗D by solidity.
  But there U looks like s-Koszul, D looks like restriction of P; so
  that naive restriction looks like restricted P tensored with restricted
  s-Koszul. Thus the thickness comparison (`WK.Thickness`), in supported WK.
  Finally, for self-intersection of s we assume a lift to st with t=s;
  thus we can use thickness. Here the Koszul class is one minus s-line.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}

variable (s t) (P : WPerf (s.mul t).cut (s.mul t).cutGD.steps)

private lemma replace_tensor {U D : CD G.mesh} {R : WPerf t.cut t.cutGD.steps}
    (L : WPerf X G.steps) {f : L.cd ⟶ U}
    (i : CD.Eqv (f.pull (iMap t))) (w : To (D.pull (iMap t)) R.cd) :
    To ((U.tensor D).pull (iMap t)) ((L.pullF t.incGD.steps).tensor R).cd :=
  (To.of_eqv (tensor_eqv i _)).trans (w.tensor (L.pullF t.incGD.steps).perf_cd)

lemma pocket_koszul :
    To ((right s t P).pull (iMap t))
      ((WPerf.koszE (s.pull t.incGD)).tensor (cutT s t P)).cd := by
  have i : CD.Eqv ((pack s t).pull (iMap t)) :=
    fun _ w => pack_eqv s t (x := t.inc.app w) w.property
  rw [←WPerf.pull_koszE]
  exact replace_tensor t (WPerf.koszE s) i (slice_to (s.mul_le_right t) P)

lemma To.iso {M N : WPerf X G.steps} (j : To M.cd N.cd) : WPerf.Iso M N := by
  obtain ⟨f, i⟩ := j
  exact WPerf.iso_iff_cd.mpr ⟨f, fun _ x =>
    (i x).eqv (M.perf x).projective (N.perf x).projective⟩

variable {s t P} [MeshAPI k]

lemma thickness_iso (h : G.CanNet) (sharp : s.Sharp)
    {R : WPerf X G.steps} {f : R.cd ⟶ right s t P} (i : NetQI f) :
    WPerf.Iso (R.pullF t.incGD.steps)
      ((WPerf.koszE (s.pull t.incGD)).tensor (cutT s t P)) := by
  apply To.iso
  refine To.trans ⟨f.pull (iMap t), ?_⟩ (pocket_koszul s t P)
  intro A w
  exact lift_resolution h i (right_cart s t P) (fun x => I t x = ⊥)
    (fun _ _ φ x _ j => (t.ideal.naturality φ x).trans (by
      rw [show t.ideal.val x = ⊥ from j, Ideal.map_bot]))
    (fun _ _ φ x j => pocket_resident_solid s t P (G.step rfl) (sharp _ x.property) j)
    w.property

theorem thickness : WK.Thickness k where
  formula {X G s t _ _ _} h sharp js jt m x := by
    induction x using WK.inductionOn with
    | of P p =>
      rw [WK.pullG_of, WK.pullG_of, WK.koszE, WK.mul_of]
      obtain ⟨R, r, ⟨f, i⟩, e⟩ :=
        right_class (t := t) (P := P) h sharp (p.pullF _ js)
      rw [e, WK.pullG_of]
      exact WK.of_iso (thickness_iso h sharp i) _ _
    | _ => simp [*]

omit [MeshAPI k] in
lemma koszul_diff (s : EStamp G) (x : WK u G.steps) :
    WK.mul Set.inter_subset_right (WK.koszE s .rfl) x =
      x - WK.mul Set.inter_subset_right (WK.LE s.L) x := by
  have e : WK.mul Set.inter_subset_right (WK.koszE s .rfl) x =
      WK.mul Set.inter_subset_right (WK.koszE s (Set.subset_univ _)) x := by
    induction x using WK.inductionOn with
    | of => rw [WK.koszE, WK.koszE, WK.mul_of, WK.mul_of]
    | _ => simp [*]
  rw [e, WK.koszE_univ, map_sub, LinearMap.sub_apply, WK.one_mul]

lemma self (h : G.CanNet) (sharp : s.Sharp)
    (x : WK (s.trace u) s.cutGD.steps)
    (j : x ∈ LinearMap.range (WK.slice (s.mul_le_left s) u)) :
    WK.pullG s.incGD (Set.Subset.refl (s.trace u)) (WK.cPush s u x) =
      x - WK.mul Set.inter_subset_right (WK.LE (s.L.pull s.incGD)) x := by
  obtain ⟨y, rfl⟩ := j
  have tr : ptMap (EStamp.cutSlice (s.mul_le_left s)) ⁻¹' (s.mul s).trace u ⊆ s.trace u :=
    fun x hx => by
      change ptMap _ (ptMap _ x) ∈ u at hx
      rwa [←ptMap_comp] at hx
  let := thickness (k := k)
  exact (WK.Thickness.formula h sharp tr tr Set.inter_subset_right y).trans (koszul_diff _ _)

theorem complete : WK.CAPI k where
  model h g _ p := model h g p
  spec := spec
  self := self
  split h sharp x := by
    induction x using WK.inductionOn with
    | of P p => exact split_of h sharp p
    | zero => simp
    | add _ _ a b =>
      simp only [map_add, a, b]
      abel
    | smul => simp [*, smul_add]
  projection h sharp tr v x := by
    induction x using WK.inductionOn with
    | of R r =>
      rw [WK.pullG_of, WK.koszE, WK.mul_of]
      exact projection_of h sharp R _ _
    | _ => simp [*]

end CArt
end OAI.NumberTheory.Langlands.AG
