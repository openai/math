import Mathlib.Algebra.BigOperators.Field
import OAI.Geometry.Skein.Lee.SaddleMaps

/-!
Colorings of glued tangles correspond to pairs agreeing on the common boundary. Horizontal
composition preserves the quantum filtration.
-/

namespace OAI.Geometry.Skein.Lee.Complexes.VerticalComposition

open Function Equiv Equiv.Perm OrbitColoring ColoringSystem Matching
open Sum Fintype Classical
noncomputable section
variable {A B : Type} (M N P : Matching A B)

abbrev ComposableEnds := Endpoints M N ⊕ Endpoints N P

def disjointPermutation : Perm (ComposableEnds M N P) :=
  Equiv.sumCongr (Matching.closurePermutation M N) (Matching.closurePermutation N P)

abbrev x (a : A) : ComposableEnds M N P := Sum.inl (sourcePoint M N a)

abbrev y (a : A) : ComposableEnds M N P := Sum.inr (sourcePoint N P a)

def disjointEquiv :
    NaturalEquiv (prod (system (Matching.closurePermutation M N))
        (system (Matching.closurePermutation N P))) (system (disjointPermutation M N P)) where
  equiv U :=
    let f (a : InvariantFunctions (Matching.closurePermutation M N) U × InvariantFunctions (Matching.closurePermutation N P) U) : InvariantFunctions (disjointPermutation M N P) U := ⟨Sum.elim a.1.val a.2.val,by rintro (b|b); exacts [a.1.prop b,a.2.prop b]⟩
    let g (a : InvariantFunctions (disjointPermutation M N P) U) :
        InvariantFunctions (Matching.closurePermutation M N) U× InvariantFunctions
          (Matching.closurePermutation N P) U :=
      (⟨a.val∘inl, fun x => a.prop (inl x)⟩, ⟨a.val ∘ inr, fun x => a.prop (inr x)⟩)
    { toFun := f
      invFun := g
      left_inv _ := rfl
      right_inv t := Subtype.ext (funext <| by rintro (_|_)<;> rfl) }
  natural f s := Subtype.ext (funext <| by rintro (_|_)<;>rfl)

private def gluingSwaps : Perm (ComposableEnds M N P) :=
  let f : ComposableEnds M N P → ComposableEnds M N P := fun t=> match t with
    | .inl (.inl (.inl a)) => y M N P a
    | .inr (.inl (.inl a)) => x M N P a
    | b => b
  let i : LeftInverse f f := by rintro (((i|i)|i)|((i|i)|i))<;> rfl
  ⟨f, f, i, i⟩

def gluedPermutation := gluingSwaps M N P* disjointPermutation M N P

lemma switch_all [Fintype A] :
    DisjointSwaps (disjointPermutation M N P) (gluedPermutation M N P) Finset.univ (x M N P)
      (y M N P) where
  move i _ := by rw [gluedPermutation,Perm.mul_apply,apply_symm_apply];rfl
  return_ i _ := by rw [gluedPermutation,Perm.mul_apply,apply_symm_apply];rfl
  stay a f := by
    rw [gluedPermutation, Perm.mul_apply, apply_symm_apply]
    rcases a with (((a|a)|a)|((a|a)|a)) <;> first| rfl | exact False.elim ((f a (by simp)).1 rfl) | exact False.elim ((f a (by simp)).2 rfl)

lemma injective_gluedPoints : Injective (Sum.elim (x M N P) (y M N P)) := by
  rintro (a|a) (b|b) h; all_goals simp [x,y] at h
  all_goals rw [h]

variable {N} (e : A ≃ B) (v : N.strands = Equiv.sumCongr e (Equiv.refl _))
local notation "L" => (gluedPermutation M N P)

lemma glued_left (a : A⊕ M.Interior) :
    L (inl (inl a)) = inl (Sum.elim (targetPoint M N) (leftInterior M N) (M.strands a)) := by
  rw [gluedPermutation, Perm.mul_apply, disjointPermutation, Equiv.sumCongr_apply, map_inl,
      closurePermutation_left]
  cases M.strands a <;>rfl

lemma glued_right (b : B ⊕ P.Interior) :
    L (inr (inr b)) = Sum.elim (x M N P) (inr ∘ rightInterior N P) (P.strands.symm b) := by
  rw [gluedPermutation, Perm.mul_apply, disjointPermutation, Equiv.sumCongr_apply, map_inr, closurePermutation_right];cases P.strands.symm b<;>rfl

include v
lemma glued_middle (b) : L (inl (targetPoint M N b)) = y M N P (e.symm b) := by
  unfold gluedPermutation targetPoint; rw [Perm.mul_apply, disjointPermutation, Equiv.sumCongr_apply, map_inl, closurePermutation_right, v]; rfl

lemma glued_middle_end (a) : L (y M N P a) = inr (targetPoint N P (e a)) := by
  unfold gluedPermutation y sourcePoint; rw [Perm.mul_apply, disjointPermutation, Equiv.sumCongr_apply, map_inr, closurePermutation_left, v];rfl

variable {U : Type}

lemma colors_middle (s : InvariantFunctions L U) (b) :
    s.val (inl (targetPoint M N b)) = s.val (inr (targetPoint N P b)) := by
  have i := s.prop (inl (targetPoint M N b)); have j := s.prop (y M N P (e.symm b)); rw [glued_middle M P e v] at i; rw [glued_middle_end M P e v, e.apply_symm_apply b] at j; rw [j, i]

lemma fixed_middle (z : N.Interior) :
    L (inl (rightInterior M N z)) = inl (rightInterior M N z) ∧ L (inr (leftInterior N P z)) =
      inr (leftInterior N P z) := by
  dsimp only [gluedPermutation, rightInterior, leftInterior]; rw [mul_apply, disjointPermutation, Equiv.sumCongr_apply, map_inl, closurePermutation_right, v, mul_apply, Equiv.sumCongr_apply, map_inr, closurePermutation_left, v]; exact ⟨rfl, rfl⟩

abbrev CompositionSystem (M N P : Matching A B) :=
  prod (pairSystem M P) (freeSystem (N.Interior⊕ N.Interior))

abbrev glueColors (d : CompatiblePair M P U) (w : N.Interior⊕N.Interior→U) :
    ComposableEnds M N P→U :=
 Sum.elim (Sum.elim (Sum.elim d.source.L d.source.inside) (Sum.elim d.target.R (w∘inl)))
   (Sum.elim (Sum.elim (d.target.R ∘ e) (w ∘ inr)) (Sum.elim d.target.R d.target.inside))

def gluedColoring (d : CompatiblePair M P U) (w : N.Interior⊕ N.Interior → U) :
    InvariantFunctions L U :=
 let f := glueColors M P e d w
 ⟨f, by
    rintro ((a|(b|z))|((a|z)|b))
    · rw [glued_left]; change (f∘inl) _ = _; rw [comp_sumElim (f ∘ inl)]; change Sum.elim d.target.R d.source.inside (M.strands a) = _; rw [← d.right_eq];exact (d.source.agrees a).symm
    · exact congrArg f (glued_middle M P e v b) |>.trans (show d.target.R (e (e.symm b)) =
          _ from congrArg _ (e.apply_symm_apply _))
    · exact congrArg f (fixed_middle M P e v z).1
    · change f (L (y M N P a)) = _; rw [glued_middle_end M P e v]; rfl
    · exact congrArg f (fixed_middle M P e v z).2
    rw [glued_right, comp_sumElim f]; change Sum.elim d.source.L d.target.inside (P.strands.symm b) = _; rw [d.left_eq, d.target.agrees, P.strands.apply_symm_apply];rfl⟩

def gluingEquiv : NaturalEquiv (CompositionSystem M N P) (system L) := by
  let k (U) (z : (CompositionSystem M N P).Colorings U) := gluedColoring M P e v z.1 z.2
  refine ⟨fun U => Equiv.ofBijective (k U) ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, a⟩ ⟨q, b⟩ g
    have f (i) := congrFun (congrArg Subtype.val g) i
    apply Prod.ext
    · change p = q
      exact ((orbitEquiv M P).equiv U).injective (Subtype.ext (funext <| by
        rintro ((i|i)|(j|j)); exacts [f (x M N P i),f (inl (leftInterior M N i)),f (inr (targetPoint N P j)),f (inr (rightInterior N P j))]))
    change a=b; exact funext <| by rintro (i|i); exacts [f (inl (rightInterior M N i)), f (inr (leftInterior N P i))]
  · rintro F
    let k := F.val; let l := k ∘ x M N P; let r := k ∘ inr ∘ targetPoint N P
    let g := k ∘ inl ∘ leftInterior M N; let h := k ∘ inr ∘ rightInterior N P
    have i : k ∘ inl ∘ targetPoint M N = r := funext (colors_middle M P e v F)
    let j : M.Coloring U := ⟨l, r, g, by
      intro a; have w := F.prop (inl (inl a)); rw [glued_left] at w
      change (k ∘inl) _ = _ at w; rw [comp_sumElim (k∘inl)] at w; rw [← i]; cases a <;> exact w.symm ⟩
    let n : P.Coloring U := ⟨l, r, h, by
      intro a; let b := P.strands a; have w := F.prop (inr (inr b)); unfold b at w
      change k _ = _ at w; rw [glued_right] at w
      rw [Equiv.symm_apply_apply, comp_sumElim k] at w; apply w.trans; generalize t : P.strands a = y; cases y<;>rfl ⟩
    let w : (freeSystem (N.Interior⊕ N.Interior)).Colorings U :=
      Sum.elim (k∘ inl ∘ rightInterior M N) (k∘inr ∘ leftInterior N P)
    refine ⟨(⟨j, n, rfl, rfl⟩, w), Subtype.ext (funext ?_)⟩
    rintro (((a|a)|(b|z))|((a|z)|(b|b)))
    all_goals first| rfl | exact (colors_middle M P e v F b).symm | exact ((congrArg k (glued_middle_end M P e v a).symm).trans (F.prop _))
  intro U V f t; exact Subtype.ext (funext <| by rintro (((i|i)|(k|k))|((i|i)|(j|j)))<;>rfl)

end

end OAI.Geometry.Skein.Lee.Complexes.VerticalComposition

namespace OAI.Geometry.Skein.Lee.Complexes.VerticalComposition

open Function Equiv OrbitColoring ColoringSystem Matching
open Sum Fintype Classical
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type} {M N P : Matching A B}
    [Fintype A] [Finite B]
-- Outer pairing auxiliary sum.
local notation "C" => orbitEquiv
variable (f : StateMatrix M N) (g : StateMatrix N P)

def disjointCoordinates :
    NaturalEquiv (prod (pairSystem M N) (pairSystem N P)) (system (disjointPermutation M N P)) :=
 NaturalEquiv.trans (E := system _) (D := prod (system (Matching.closurePermutation M N))
     (system (Matching.closurePermutation N P)))
   { equiv := fun Z => Equiv.prodCongr ((C M N).equiv Z) ((C N P).equiv Z)
     natural := fun u c => Prod.ext ((C M N).natural u c.1) ((C N P).natural u c.2) } (disjointEquiv ..)

private def product (c : (prod (pairSystem M N) (pairSystem N P)).Colorings Bool) :=
  normalizedEntry f c.1*normalizedEntry g c.2

def gluedAmplitude : Amplitude (InvariantFunctions (gluedPermutation M N P) Bool) :=
  (switch_all M N P).transform (product f g∘ (disjointCoordinates.equiv Bool).symm)

variable {f g}

lemma gluedAmplitude_filtered {k j} (h : f ∈ filteredMaps M N k) (d : g ∈ filteredMaps N P j) :
    gluedAmplitude f g ∈ ColoringSystem.filtration (system (gluedPermutation M N P))
      (k+j-card A) := by
  obtain ⟨_, a⟩ := mem_filteredMaps_iff.mp h; obtain ⟨_, b⟩ := mem_filteredMaps_iff.mp d
  rw [knownFiltration (Matching.orbitCoordinates M N)] at a; rw [knownFiltration (Matching.orbitCoordinates N P)] at b
  have i : product f g ∈ _ := tensor_filtered _ _ a b
  have r :=
    mosaic_filtered (injective_gluedPoints M N P) (switch_all M N P)
      ((switch_all M N P).isMultiSaddleMap _)
      ((mem_filtration_iff (disjointCoordinates (M := M) (N := N) (P := P)).symm _
          (OrbitColoring.orbitCoordinates (disjointPermutation M N P))).mp i)
  rw [Finset.card_univ, show k-card A+(j-card A)+card A = k+j-card A by ring] at r
  exact r

variable (t : A≃B) (v : N.strands = Equiv.sumCongr t (Equiv.refl _))
include v

def middleColoring {U} (f : A→U) (g : N.Interior→U) : Coloring N U where
  L := f
  R := f∘t.symm
  inside := g
  agrees i := by rw [v]; cases i<;>simp

omit [Fintype A] [Finite B] in
lemma middle_compatible {U} (b : Coloring N U) : b.R∘ t = b.L := by
  ext a; have h := b.agrees (inl a); rw [v] at h; exact h.symm

def splitColoringEquiv {U} : (A→ U) × (N.Interior→U) ≃ Coloring N U where
  toFun a := middleColoring t v a.1 a.2
  invFun b := (b.L, b.inside)
  left_inv _ := rfl
  right_inv a := Coloring.ext_of_eq (fun _ => rfl) (fun x => by
    change a.L (t.symm x) = _; rw [← middle_compatible t v a]; simp) (fun _ => rfl)

omit [Finite B] in
private lemma gluedAmplitude_apply (d : CompatiblePair M P Bool) (w : N.Interior→Bool)
    (a : d.target.R ∘ t = d.source.L) :
 gluedAmplitude f g (gluedColoring M P t v d (Sum.elim w w)) =
   g d.target (middleColoring t v d.source.L w) * f (middleColoring t v d.source.L w) d.source /
     boundaryFactor d.source.L := by
  let y := middleColoring t v d.source.L w
  have r : y.R=d.target.R := by change (d.source.L ∘ t.symm)=_; rw [←a,Function.comp_assoc];simp
  let u : CompatiblePair M N Bool := ⟨d.source, y, rfl, d.right_eq.trans r.symm⟩
  let s : CompatiblePair N P Bool := ⟨y, d.target, d.left_eq, r⟩
  let l := (gluedColoring M P t v d (Sum.elim w w))
  have e : (disjointCoordinates.equiv Bool (u, s)).val = l.val := by
    ext q; rcases q with (((q|q)|(q|q))|((q|q)|(q|q)))<;> first | rfl | exact congrFun r q | exact congrFun a.symm q
  have p :
      ∀ j ∈ (Finset.univ : Finset A), l.val (x M N P j) = l.val (VerticalComposition.y M N P j) :=
    fun j _ => congrFun a.symm j
  unfold gluedAmplitude; rw (transparency := .default) [((switch_all M N P).isMultiSaddleMap _).same _ l p e, comp_apply, (disjointCoordinates.equiv Bool).symm_apply_apply]
  change (boundaryFactor d.source.L)*( (f y d.source/boundaryFactor d.source.L)* (g d.target y/boundaryFactor d.source.L)) = _; field_simp; ring

lemma sum_gluedAmplitude {f : StateMatrix M N} {g : StateMatrix N P} (w₁ : f ∈ supportedMaps M N)
    (d : CompatiblePair M P Bool) :
    ∑ w, gluedAmplitude f g (gluedColoring M P t v d (Sum.elim w w)) = normalizedEntry (g*f) d := by
  unfold normalizedEntry
  rw [Matrix.mul_apply, ← (splitColoringEquiv t v).sum_comp, Fintype.sum_prod_type]
  by_cases k : d.target.R ∘ t = d.source.L
  · rw [Finset.sum_eq_single d.source.L, Finset.sum_div]
    · exact Finset.sum_congr rfl fun w _ => gluedAmplitude_apply t v d w k
    · intro a _ u
      apply Finset.sum_eq_zero
      intro k _
      exact mul_eq_zero_of_right _ (w₁ _ _ fun i => u i.1.symm)
    simp
  obtain ⟨a, e⟩ := Function.ne_iff.mp k
  refine Eq.trans (Finset.sum_eq_zero (fun z _ => ?_)) (Eq.symm ?_)
  · unfold gluedAmplitude
    apply ((switch_all M N P).isMultiSaddleMap _).miss
    exact ⟨a, by simp, fun g => e g.symm⟩
  rw [Finset.sum_eq_zero, zero_div]; intro f' _; apply Finset.sum_eq_zero
  intro u' _; apply mul_eq_zero_of_right; apply w₁
  intro m; apply k
  exact ((congrArg (· ∘ t) (d.right_eq.symm.trans m.2)).trans (middle_compatible t v _)).trans
    m.1.symm

private theorem filtered_clean {k j} (h : f ∈ filteredMaps M N k) (d : g ∈ filteredMaps N P j) :
    g*f ∈ filteredMaps M P (j+k) := by
  obtain ⟨a, _⟩ := mem_filteredMaps_iff.mp h; obtain ⟨b, _⟩ := mem_filteredMaps_iff.mp d
  have c : g*f ∈ supportedMaps M P := by
    intro m n o; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero
    intro z _; rcases Classical.em (SameEnds m z) with p|p
    · rw [b z n (fun t => o (p.trans t)), zero_mul];
    rw [a m z p, mul_zero]
  suffices u : normalizedEntry (g*f) ∈ _ from mem_filteredMaps_iff.mpr ⟨c, u⟩
  have x := (ColoringSystem.mem_filtration_iff (gluingEquiv M P t v) _ (let s := Matching.orbitCoordinates M P; ColoringSystem.prodCoordinates s (NaturalEquiv.refl (freeSystem (N.Interior⊕N.Interior))))).mp (gluedAmplitude_filtered h d)
  let J := ColoringSystem.bindFiltration (B := N.Interior) (Matching.orbitCoordinates M P) x
  rw [add_comm j k, ← show (fun d : CompatiblePair M P Bool => ∑ w, gluedAmplitude f g
        (gluedColoring M P t v d (Sum.elim w w))) = normalizedEntry (g*f) from funext
      (sum_gluedAmplitude t v a)]
  exact J
omit v
lemma filtered {j k} (h : f ∈ filteredMaps M N k) (d : g ∈ filteredMaps N P j) :
    g*f ∈ filteredMaps M P (j+k) := by
  obtain ⟨L, ⟨u, b⟩, ⟨s⟩⟩ := exists_split N
  let D : StateMatrix M L := Matrix.of fun x a => f (s.val.symm x) a
  let E : StateMatrix L P := Matrix.of fun a x => g a (s.val.symm x)
  have i : E*D = g*f := by
    ext p m; rw [Matrix.mul_apply, Matrix.mul_apply]; let e : L.State ≃ N.State := s.val.symm; exact Equiv.sum_comp e (fun x : N.State => g p x*f x m)
  rw [←i]; exact filtered_clean u b ((ColoringEquiv.refl M).pullback_filtered s.symm h) (s.symm.pullback_filtered (ColoringEquiv.refl P) d)

end

end OAI.Geometry.Skein.Lee.Complexes.VerticalComposition
