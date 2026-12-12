import OAI.CategoryTheory.BigradedDG.Morita.PointedKernels
import OAI.CategoryTheory.DG.MoritaBicategory
import OAI.CategoryTheory.HorizontalBar.FreeBasis

/-!
Composition on the left transports a marked filtration together with its layers.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

attribute [local irreducible] Morita.Bimodule.comp

section After
variable {U S T : Morita.Bimodule A B}

lemma extend_prepend (f : Morita.DerivedMap U S) (e : Morita.DerivedEquivalence S T)
    (M : Morita.RightModule A) {j} (x : (M ⊚ U).cohomology () j) :
    ((f.trans e.toDerivedMap).prepend M).cohomMap x =
      (e.prepend M).cohomMap ((f.prepend M).cohomMap x) := by
  rw [Morita.Zigzag.prepend, Morita.Zigzag.trans_cohomMap]
  rw [← Morita.Zigzag.derivedHom_cohomology, Morita.Zigzag.prepend_derivedHom,
      Morita.Zigzag.toDerivedMap, Morita.Zigzag.relax_derivedHom,
    ← Morita.Zigzag.prepend_derivedHom, Morita.Zigzag.derivedHom_cohomology]

def transportFiltration (v : Morita.SequentialFiltration S) (e : Morita.DerivedEquivalence S T) :
    Morita.SequentialFiltration T where
  stage := v.stage
  layerSucc := v.layerSucc
  step := v.step
  fromInitial := v.fromInitial
  inclusion p := (v.inclusion p).trans e.toDerivedMap
  initial := v.initial
  compose := v.compose
  commute M j x p := by
    rw [extend_prepend, extend_prepend, v.commute]
  ker M j x h := by
    rw [extend_prepend] at h
    apply v.ker
    apply ((e.prepend M).bijective () j).injective
    rw [map_zero, h]
  lift M j y g hy := by
    obtain ⟨p, x, hx, h⟩ := v.lift M j _ g ((e.prepend M).symm.cohomMap.map_degree hy)
    exact ⟨p, x, hx, by rw [extend_prepend, h, Morita.Zigzag.apply_symm]⟩
  bound := v.bound

lemma transportFiltration_layer (v : Morita.SequentialFiltration S)
    (e : Morita.DerivedEquivalence S T) (n) :
    (transportFiltration v e).layer n = v.layer n := by cases n <;> rfl

end After

open MoritaObj.Coherence

variable (P : Morita.Bimodule A B) {S T : Morita.Bimodule B C}

lemma prepend_prepend (M : Morita.RightModule A) (f : Morita.DerivedMap S T) {j}
    (x : (M ⊚ P ⊚ S).cohomology () j) :
    (Morita.barAssociator M P T).cohomMap (((f.prepend P).prepend M).cohomMap x) =
      (f.prepend (M ⊚ P)).cohomMap ((Morita.barAssociator M P S).cohomMap x) := by
  have h := congrArg (fun z => DerivedHom.fiberH z x) (α_right M P f.derivedHom)
  rw [DerivedHom.fiberH_comp, DerivedHom.fiberH_comp, ← Morita.Zigzag.prepend_derivedHom,
      ← Morita.Zigzag.prepend_derivedHom,
    ← Morita.Zigzag.prepend_derivedHom, Morita.Zigzag.derivedHom_cohomology, Morita.Zigzag.derivedHom_cohomology] at h
  rw [← Morita.Zigzag.derivedHom_cohomology, ← Morita.Zigzag.derivedHom_cohomology
      (Morita.barAssociator ..)]
  exact h

private lemma connectivityBound_pull {S T S' T' : Cochain}
    {f : Morita.CohomologyMap S T} {g : Morita.CohomologyMap S' T'} {a : Morita.CohomologyMap S S'}
      {b : Morita.CohomologyMap T T'} {n : ℤ}
    (h : ∀ x, b (f x) = g (a x))
    (p : Function.Bijective a) (q : Function.Bijective b)
    (hg : Morita.ConeBound n g) : Morita.ConeBound n f :=
  ((Morita.ConeBound.of_bij p).comp hg).post (Morita.ConeBound.of_bij (b.inv_bijective q))
    (fun x => by
    rw [Morita.CohomologyMap.comp_apply, ← h, Morita.CohomologyMap.inv_apply])

private lemma connectivityBound_prepend (M : Morita.RightModule A) (f : Morita.DerivedMap S T) {j}
    {n}
    (h : Morita.ConeBound n ((f.prepend (M ⊚ P)).cohomMap (i := ()) (j := j))) :
    Morita.ConeBound n (((f.prepend P).prepend M).cohomMap (i := ()) (j := j)) :=
  connectivityBound_pull (prepend_prepend P M f)
    ((Morita.barAssociator ..).bijective ..) ((Morita.barAssociator ..).bijective ..) h

def prependFiltration (v : Morita.SequentialFiltration T) :
    Morita.SequentialFiltration (P ⊚ T) where
  stage p := P ⊚ v.stage p
  layerSucc p := P ⊚ v.layerSucc p
  step p := (v.step p).prepend P
  fromInitial p := (v.fromInitial p).prepend P
  inclusion p := (v.inclusion p).prepend P
  initial M j x := by
    apply ((Morita.barAssociator M P _).bijective () j).injective
    rw [prepend_prepend, v.initial]
  compose M j x p := by
    apply ((Morita.barAssociator M P _).bijective () j).injective
    rw [prepend_prepend, prepend_prepend, prepend_prepend, v.compose]
  commute M j x p := by
    apply ((Morita.barAssociator M P _).bijective () j).injective
    rw [prepend_prepend, prepend_prepend, prepend_prepend, v.commute]
  ker M j x h := by
    have e := prepend_prepend P M (v.inclusion 0) x
    rw [h, map_zero] at e
    obtain ⟨p, g⟩ := v.ker (M ⊚ P) j _ e.symm
    refine ⟨p, ?_⟩
    apply ((Morita.barAssociator M P _).bijective () j).injective
    rw [map_zero, prepend_prepend, g]
  lift M j y g hy := by
    obtain ⟨p, x, hx, h⟩ :=
      v.lift (M ⊚ P) j _ g ((Morita.barAssociator M P T).cohomMap.map_degree hy)
    refine ⟨p, _, (Morita.barAssociator M P (v.stage p)).symm.cohomMap.map_degree hx, ?_⟩
    apply ((Morita.barAssociator M P T).bijective () j).injective
    rw [prepend_prepend, Morita.Zigzag.apply_symm, h]
  bound M j p n h :=
    connectivityBound_prepend P M _ (v.bound _ j p n (h.equiv (Morita.barAssociator ..)))

lemma prependFiltration_layer (v : Morita.SequentialFiltration T) (n) :
    (prependFiltration P v).layer n = P ⊚ v.layer n := by cases n <;> rfl

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BigradedDG.Morita.Pointed

variable {X Y Z : PointedCategory}

def zeroMark {X Y : PointedCategory} (M : BigradedDG.Morita.Bimodule X.A Y.A) : KernelClass X Y :=
  (BigradedDG.Morita.PointedBimodule.kernelClass ⟨M, 0, BigradedDG.Morita.Homogeneous.zero⟩)

lemma zeroMark_iff {M N : BigradedDG.Morita.Bimodule X.A Y.A} :
    zeroMark (X := X) (Y := Y) M = zeroMark N ↔ Nonempty
      (BigradedDG.Morita.DerivedEquivalence M N) := by
  rw [zeroMark, zeroMark, KernelClass.eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨e.map⟩, fun ⟨e⟩ => ⟨e, map_zero e.cohomMap⟩⟩

private lemma class_of_zero_mark (p : BigradedDG.Morita.PointedBimodule X.A Y.A X.basepoint
      Y.basepoint) (e : p.point = 0) :
    p.kernelClass = zeroMark p.bimodule := by
  obtain ⟨M, t, h⟩ := p
  change t = 0 at e
  subst t
  rfl

lemma zeroMark_prepend (p : BigradedDG.Morita.PointedBimodule X.A Y.A X.basepoint Y.basepoint)
    (M : BigradedDG.Morita.Bimodule Y.A Z.A) :
    zeroMark (X := X) (Y := Z) (p.bimodule ⊚ M) = p.kernelClass ≫ᶜ zeroMark M :=
  (class_of_zero_mark (p.comp ⟨M, 0, BigradedDG.Morita.Homogeneous.zero⟩)
      (map_zero (BigradedDG.Morita.barPairing p.point))).symm

def HasLayers (x : KernelClass X Y) (e : ℕ → KernelClass X Y) : Prop :=
  ∃ (M : BigradedDG.Morita.Bimodule X.A Y.A) (v : BigradedDG.Morita.SequentialFiltration M),
    zeroMark M = x ∧
    ∀ n, zeroMark (v.layer n) = e n

lemma HasLayers.realize {M : BigradedDG.Morita.Bimodule X.A Y.A} {e : ℕ → KernelClass X Y}
    (w : HasLayers (zeroMark M) e) :
    ∃ v : BigradedDG.Morita.SequentialFiltration M, ∀ n, zeroMark (v.layer n) = e n := by
  obtain ⟨_, v, h, j⟩ := w
  obtain ⟨d⟩ := zeroMark_iff.mp h
  exact ⟨transportFiltration v d, fun n => by rw [transportFiltration_layer, j]⟩

lemma HasLayers.prepend {x : KernelClass Y Z} {e} (w : HasLayers x e) (p : KernelClass X Y) :
    HasLayers (p ≫ᶜ x) (fun n => p ≫ᶜ e n) := by
  obtain ⟨M, v, rfl, j⟩ := w
  induction p using KernelClass.ind with |pt p =>
  exact ⟨_, prependFiltration p.bimodule v, zeroMark_prepend p M,
    fun n => by rw [prependFiltration_layer,zeroMark_prepend,j]⟩

def IsMarkedFiltration (x y : KernelClass X Y) (e : ℕ → KernelClass X Y) : Prop :=
  ∃ (q : BigradedDG.Morita.PointedBimodule X.A Y.A X.basepoint Y.basepoint)
    (v : BigradedDG.Morita.SequentialFiltration q.bimodule)
    (t : (v.stage 0).cohomology X.basepoint Y.basepoint) (h : BigradedDG.Morita.Homogeneous 0 t),
    BigradedDG.Morita.PointedBimodule.kernelClass ⟨_, t, h⟩ = x ∧ q.kernelClass = y ∧
      (v.inclusion 0).cohomMap t = q.point ∧
    ∀ n, zeroMark (v.layerSucc n) = e n

lemma IsMarkedFiltration.prepend {x y : KernelClass Y Z} {e} (w : IsMarkedFiltration x y e)
    (p : KernelClass X Y) :
    IsMarkedFiltration (p ≫ᶜ x) (p ≫ᶜ y) (fun n => p ≫ᶜ e n) := by
  obtain ⟨q, v, t, h, rfl, rfl, m, j⟩ := w
  induction p using KernelClass.ind with |pt p =>
  refine ⟨p.comp q, prependFiltration p.bimodule v, p.point ⋈ t, p.point_degree.barPairing_zero h,
      rfl, rfl, ?_,
    fun n => (zeroMark_prepend ..).trans (by rw [j])⟩
  change ((v.inclusion 0).prepend p.bimodule).cohomMap (p.point ⋈ t) = p.point ⋈ q.point
  rw [BigradedDG.Morita.Zigzag.prepend_barPairing, m]

def HasRefinement (x y : KernelClass X Y) (e : ℕ → ℕ → KernelClass X Y) : Prop :=
  ∃ a, IsMarkedFiltration x y a ∧ ∀ n, HasLayers (a n) (e n)

lemma HasRefinement.prepend {x y : KernelClass Y Z} {e} (w : HasRefinement x y e)
    (p : KernelClass X Y) :
    HasRefinement (p ≫ᶜ x) (p ≫ᶜ y) (fun n d => p ≫ᶜ e n d) := by
  obtain ⟨_, v, j⟩ := w
  exact ⟨_, v.prepend p, fun n => (j n).prepend p⟩

lemma HasRefinement.refinementData {p q : BigradedDG.Morita.PointedBimodule X.A Y.A X.basepoint
      Y.basepoint} {e : ℕ → ℕ → KernelClass X Y}
    (w : HasRefinement p.kernelClass q.kernelClass e) :
    ∃ r : BigradedDG.Morita.PointedFiltration p q, ∀ n d, zeroMark (r.layer n d) = e n d := by
  obtain ⟨a, ⟨q', v, t, h, x, y, m, l⟩, s⟩ := w
  obtain ⟨b⟩ := KernelClass.eq_iff.mp x.symm
  obtain ⟨d⟩ := KernelClass.eq_iff.mp y
  have z (n) : HasLayers (zeroMark (v.layerSucc n)) (e n) := by rw [l]; exact s n
  choose i j using fun n => (z n).realize
  refine ⟨⟨transportFiltration v d.map, b.map, ?_, i⟩, j⟩
  change ((v.inclusion 0).trans d.map.toDerivedMap).cohomMap (b.map.cohomMap p.point) = _
  have bt : b.map.cohomMap p.point = t := b.map_point
  rw [BigradedDG.Morita.Zigzag.trans_cohomMap, BigradedDG.Morita.Zigzag.toDerivedMap_cohomMap, bt,
      m, d.map_point]

end

end OAI.CategoryTheory.DG.DerivedBimodule
