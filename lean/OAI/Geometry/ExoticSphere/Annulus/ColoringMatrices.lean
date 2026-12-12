import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.Skein.SignedDisk.WebSector.Coherence
import OAI.RepresentationTheory.Algebraic.TensorWords

/-!
Count compatible colorings of a planar web to form a matrix. Stacking webs multiplies matrices and
removing a circle gives the splitting relation.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Annulus.ParallelCores
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open Skein.SignedDisk.WebSector

open AnnularWords.Word

def signedBoundary (x : Word .bare) : BoundaryDegree :=
  boundaryDegree (Skein.SignedDisk.boundaryList ⟨x.n, x.sign⟩)

theorem signedBoundary_n (x : Word .bare) : (signedBoundary x).size = x.n := size_row ⟨x.n, x.sign⟩

theorem signedBoundary_height (x : Word .bare) :
    (signedBoundary x).charge = x.weight := by
  change Skein.SignedDisk.charge (Skein.SignedDisk.boundaryList _) = _
  rw [Skein.SignedDisk.charge, Skein.SignedDisk.boundaryList, List.map_ofFn, List.sum_ofFn]
  rfl

theorem signedBoundary_cat (x y : Word .bare) :
    signedBoundary (x.append y) = signedBoundary x + signedBoundary y := by
  apply BoundaryDegree.ext
  · change _ = (signedBoundary x).size + (signedBoundary y).size
    rw [signedBoundary_n, signedBoundary_n, signedBoundary_n]
    rfl
  rw [height_add, signedBoundary_height, signedBoundary_height, signedBoundary_height,
      weight_append]

theorem signedBoundary_of_cat {x y z : Word .bare} (e : x.append y = z) :
    signedBoundary z = signedBoundary x + signedBoundary y := e ▸ signedBoundary_cat x y

abbrev Webs (x y : Word .bare) := Web (signedBoundary x) (signedBoundary y)

abbrev PlanarLines (x y : Word .bare) := Matching (signedBoundary x) (signedBoundary y)

variable {ι : Type} {S : Morita.BundledCategory}

structure WebCalculus (w : ι → Word .bare) (cl : ι → S) where
  concentration : DegreeBound cl
  webClass (i j : ι) : Webs (w i) (w j) → S.cohomology (cl i) (cl j)
  graded (i j) (x : Webs (w i) (w j)) : Morita.Homogeneous 0 (webClass i j x)
  independent (i j : ι) :
    LinearIndependent ℂ (fun x : PlanarLines (w i) (w j) => webClass i j x.web)
  span (i j) (u : S.cohomology (cl i) (cl j)) : Morita.Homogeneous 0 u →
    u ∈ Submodule.span ℂ (Set.range (fun x : PlanarLines (w i) (w j) => webClass i j x.web))
  split (i j) (x : Webs (w i) (w j)) :
    ∃ V : Type, Finite V ∧
      Nonempty (Skein.Lee.Complexes.Matching.Components x.diagram x.underlyingMatching.arc V) ∧
      webClass i j x = (2 ^ Nat.card V : ℂ) • webClass i j x.underlyingMatching.web
  empty (i) : webClass i i (through _) = S.one (cl i)
  stack (i j k) (x : Webs (w i) (w j)) (y : Webs (w j) (w k)) :
    webClass i k (x.stack y) = webClass j k y ⋄ webClass i j x

namespace WebCalculus

variable {w : ι → Word .bare} {cl : ι → S}

def Through {a b} (x : Web a b) : Prop :=
  CircleFree x ∧ ∀ s : x.BinaryColoring, leftBoundary s = rightBoundary s

def EqualNeighbors (k : ℕ) (w : List Bool) : Prop :=
  k+2 ≤ w.length ∧ w[k]? = w[k+1]?

def strip (k : ℕ) (w : List Bool) := w.take k ++ w.drop (k+2)

def Bent {a b} (k : ℕ) (x : Web a b) : Prop :=
  CircleFree x ∧ ∀ s : x.BinaryColoring,
    EqualNeighbors k (leftBoundary s) ∧ EqualNeighbors k (rightBoundary s) ∧
      strip k (leftBoundary s) = strip k (rightBoundary s)

structure WebRepresentation (d : WebCalculus w cl) extends Representation w cl where
  adapter (i j) (e : w i = w j)
    (x : Webs (w i) (w j)) (th : Through x)
    (a b : (w i).cols) :
    map (d.webClass i j x) (castCol e b) a = if b = a then 1 else 0
  cup (i j) (s : Bool) (e₁ : Word.nil = w i) (e₂ : twoLetters s (!s) = w j)
    (x : Webs (w i) (w j)) (th : CircleFree x)
    (a : (w i).cols) (b : Fin 2 → BasisIndex) :
    map (d.webClass i j x) (castCol e₂ b) a = if b 0 = b 1 then 1 else 0
  cap (i j) (s : Bool) (e₁ : twoLetters s (!s) = w i) (e₂ : Word.nil = w j)
    (x : Webs (w i) (w j)) (th : CircleFree x)
    (a : Fin 2 → BasisIndex) (b : (w j).cols) :
    map (d.webClass i j x) b (castCol e₁ a) = if a 0 = a 1 then 1 else 0
  swap (i j) (k l : Fin (w i).n) (adj : k.val + 1 = l.val)
    (r : Fin (w i).n ≃ Fin (w j).n)
    (step : ∀ m, (r m).val = (Equiv.swap k l m).val)
    (sign : ∀ m, (w j).sign (r m) = (w i).sign m)
    (x y : Webs (w i) (w j)) (th : Through x) (tr : Bent k.val y)
    (a : (w i).cols) (b : (w j).cols) :
    map
      (if (w i).sign k = (w i).sign l
        then d.webClass i j x - d.webClass i j y
        else d.webClass i j y - d.webClass i j x) b a =
      if b ∘ r = a then 1 else 0
  side (i i' j j' k k')
    (e : (w i).append (w j) = w k)
    (e' : (w i').append (w j') = w k')
    (B : S.cohomology (cl i) (cl i') →ₗ[ℂ] S.cohomology (cl j) (cl j') →ₗ[ℂ] S.cohomology (cl k) (cl k'))
    (gr : ∀ g h u v, Morita.Homogeneous g u → Morita.Homogeneous h v → Morita.Homogeneous (g+h) (B u v))
    (web : ∀ x y,
      B (d.webClass i i' x) (d.webClass j j' y) =
        d.webClass k k' (x.side y (signedBoundary_of_cat e) (signedBoundary_of_cat e')))
    (u v a a' b b') :
    map (B u v) (castCol e' (appendCol a' b')) (castCol e (appendCol a b)) =
      map u a' a * map v b' b

end WebCalculus
end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.WebMatrices
open scoped Matrix Classical
open AnnularWords Skein.EnhancedSewing Skein.SignedDisk.WebSector
open Skein.Lee.Complexes.Matching

abbrev Colors (n : ℕ) := Fin n → BasisIndex

variable {a b c d e f : BoundaryDegree}

lemma exists_colors {n : ℕ} {w : List BasisIndex} (h : w.length = n) :
    ∃ i : Colors n, List.ofFn i = w := by
  subst n
  exact ⟨w.get, by simp⟩

abbrev Layer (x : Web a b) (w e : List BasisIndex) :=
  { s : x.Coloring BasisIndex // leftBoundary s = w ∧ rightBoundary s = e }

def count (x : Web a b) (w e : List BasisIndex) : ℂ :=
  Nat.card (Layer x w e)

section

variable (x : Web a b) (y : Web b c) (w z : List BasisIndex)

private abbrev Middle (m : ℕ) :=
  Σ i : Colors m, Layer y (List.ofFn i) z × Layer x w (List.ofFn i)

private def paste (m : ℕ) :
    Middle x y w z m → Layer (x.stack y) w z
  | ⟨_,⟨v,hv⟩,⟨u,hu⟩⟩ =>
    ⟨glueColors u v (hu.2.trans hv.1.symm), by rw [leftBoundary_stack, leftColors_glueColors, hu.1],
      by rw [rightBoundary_stack, rightColors_glueColors, hv.2]⟩

private lemma paste_bij {m} (len : b.size = m) : Function.Bijective (paste x y w z m) := by
  constructor
  · rintro ⟨i, ⟨v, hv⟩, ⟨u, hu⟩⟩ ⟨j, ⟨v', hv'⟩, ⟨u', hu'⟩⟩ h
    simp only [paste, Subtype.mk.injEq] at h
    have he := congrArg leftColors h
    have he' := congrArg rightColors h
    rw [leftColors_glueColors, leftColors_glueColors] at he
    rw [rightColors_glueColors, rightColors_glueColors] at he'
    subst u' v'
    have : i = j := List.ofFn_injective (hu.2.symm.trans hu'.2)
    subst j
    rfl
  · rintro ⟨s, h, k⟩
    rw [leftBoundary_stack] at h
    rw [rightBoundary_stack] at k
    obtain ⟨i, p⟩ := exists_colors ((rightBoundary_length (leftColors s)).trans len)
    exact ⟨⟨i, ⟨rightColors s, (seam s).symm.trans p.symm, k⟩, ⟨leftColors s, h, p.symm⟩⟩,
      Subtype.ext (glueColors_eta s)⟩

lemma count_stack {m} (len : b.size = m) :
    count (x.stack y) w z =
      ∑ i : Colors m, count y (List.ofFn i) z * count x w (List.ofFn i) := by
  rw [count, ← Nat.card_congr (Equiv.ofBijective _ (paste_bij x y w z len)), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_sum, Nat.cast_mul, count]

end

lemma count_side (x : Web a b) (y : Web c d) (l : e = a+c) (r : f = b+d)
    (w z w' z' : List BasisIndex) (hw : w.length = a.size) (hz : z.length = b.size) :
    count (x.side y l r) (w ++ w') (z ++ z') = count x w z * count y w' z' := by
  let cut : Layer (x.side y l r) (w ++ w') (z ++ z') → Layer x w z × Layer y w' z' :=
    fun s =>
      have i :=
        List.append_inj ((leftBoundary_side _).symm.trans s.2.1)
          ((leftBoundary_length _).trans hw.symm)
      have j :=
        List.append_inj ((rightBoundary_side _).symm.trans s.2.2)
          ((rightBoundary_length _).trans hz.symm)
      (⟨_, i.1, j.1⟩, ⟨_, i.2, j.2⟩)
  have bij : Function.Bijective cut := by
    constructor
    · intro s t h
      apply Subtype.ext
      apply side_ext
      · exact congrArg Subtype.val (congrArg Prod.fst h)
      exact congrArg Subtype.val (congrArg Prod.snd h)
    · rintro ⟨⟨s, i, j⟩, ⟨t, k, h⟩⟩
      refine ⟨⟨pairColors l r s t, ?_, ?_⟩, ?_⟩
      · rw [leftBoundary_side, lo_pairColors, hi_pairColors, i, k]
      · rw [rightBoundary_side, lo_pairColors, hi_pairColors, j, h]
      exact Prod.ext (Subtype.ext (lo_pairColors ..)) (Subtype.ext (hi_pairColors ..))
  simp only [count, Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, Nat.cast_mul]

def colors {x : Web a b} (h : CircleFree x) : x.Coloring BasisIndex ≃ (BoundaryEnds a b → BasisIndex) :=
  Equiv.ofBijective (fun s => s.L) <| by
    constructor
    · intro s t e
      exact h.pairingEquiv.unique e
    exact fun f => ⟨_, ThroughMatching.left_extend h.pairingEquiv f⟩

lemma layer_subsingleton {x : Web a b} (h : CircleFree x) (w z) :
    Subsingleton (Layer x w z) := by
  constructor
  rintro ⟨s, p, q⟩ ⟨t, p', q'⟩
  apply Subtype.ext
  have H : SameEnds s t := (aligned_iff s t).mpr ⟨p.trans p'.symm, q.trans q'.symm⟩
  exact h.pairingEquiv.unique H.1

lemma count_of_thin {x : Web a b} (h : CircleFree x) (w z) (P : Prop) [Decidable P]
    (t : Nonempty (Layer x w z) ↔ P) :
    count x w z = if P then 1 else 0 := by
  have := layer_subsingleton h w z
  unfold count
  split
  next i =>
    have := t.mpr i
    rw [Nat.card_unique, Nat.cast_one]
  next i =>
    have : IsEmpty (Layer x w z) := not_nonempty_iff.mp (mt t.mp i)
    simp

lemma count_split (x : Web a b) {r : Matching a b} {V : Type} [Finite V]
    (p : Components x.diagram r.arc V) (w z) :
    count x w z = 2 ^ Nat.card V * count r.web w z := by
  let join : (V → BasisIndex) × Layer r.web w z → Layer x w z :=
    fun t =>
      let s := p.coloringEquiv BasisIndex (t.2.1.L, t.1)
      have h : SameEnds s t.2.1 := (p.aligned r.pairingEquiv).mpr (p.left_extend ..)
      have m := (aligned_iff s t.2.1).mp h
      ⟨s, m.1.trans t.2.2.1, m.2.trans t.2.2.2⟩
  have bij : Function.Bijective join := by
    constructor
    · intro u v h
      have k := (p.coloringEquiv BasisIndex).injective (congrArg Subtype.val h)
      exact Prod.ext (Prod.mk.inj k).2
        (Subtype.ext (r.pairingEquiv.unique (Prod.mk.inj k).1))
    · rintro ⟨s, hs⟩
      obtain ⟨⟨f, g⟩, rfl⟩ := (p.coloringEquiv BasisIndex).surjective s
      let t := r.pairingEquiv.extend f
      have ht : t.L = f := ThroughMatching.left_extend _ _
      have h : SameEnds t (p.coloringEquiv BasisIndex (f, g)) :=
        (r.pairingEquiv.aligned p).mpr (ht.trans (p.left_extend ..).symm)
      have k := (aligned_iff ..).mp h
      refine ⟨(g, ⟨t, k.1.trans hs.1, k.2.trans hs.2⟩), Subtype.ext ?_⟩
      exact congrArg (fun i => p.coloringEquiv BasisIndex (i, g)) ht

  unfold count
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod,
    Nat.card_fun, show Nat.card BasisIndex = 2 by simp [BasisIndex]]
  norm_cast

/-- Raw matrix. -/
def coloringMatrix (m n : ℕ) (x : Web a b) : Matrix (Colors n) (Colors m) ℂ :=
  Matrix.of fun j i => count x (List.ofFn i) (List.ofFn j)

lemma coloringMatrix_apply (m n : ℕ) (x : Web a b) (j i) :
    coloringMatrix m n x j i = count x (List.ofFn i) (List.ofFn j) := rfl

lemma coloringMatrix_stack (m n k) (x : Web a b) (y : Web b c) (len : b.size = n) :
    coloringMatrix m k (x.stack y) = coloringMatrix n k y * coloringMatrix m n x := by
  ext j i
  exact count_stack x y _ _ len

lemma coloringMatrix_split (m n) (x : Web a b) {r : Matching a b} {V : Type} [Finite V]
    (p : Components x.diagram r.arc V) :
    coloringMatrix m n x = (2 ^ Nat.card V : ℂ) • coloringMatrix m n r.web := by
  ext j i
  exact count_split x p _ _

end Annulus.ParallelCores.WebMatrices

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.WebMatrices
open scoped Matrix Classical
open AnnularWords Skein.EnhancedSewing Skein.SignedDisk.WebSector
open Skein.Lee Skein.Lee.Complexes Skein.Lee.Complexes.Matching Skein.Lee.Tangle
  Skein.Lee.Tangle.Boundary Skein.Lee.BasedTangle Skein.Lee.Diagram
  OAI.CategoryTheory.BigradedDG.Morita.ConeBound
open Skein.TangleMovie Skein.TangleMovie.Foam

variable {a b : BoundaryDegree} {n : ℕ}

abbrev Posts (a b : BoundaryDegree) := BoundaryEnds a b → BasisIndex

def port (a b : BoundaryDegree) (i : WebMatrices.Colors a.size) (j : WebMatrices.Colors b.size) :
    Posts a b :=
  incomingColors (i ∘ endpointEquiv _) (j ∘ endpointEquiv _)

def draw (f : Posts a b) (g : Posts b a) : WebMatrices.Colors a.size :=
  Sum.elim (f ∘ Sum.inl) (g ∘ Sum.inr) ∘ (endpointEquiv _).symm

lemma port_draw (f : Posts a b) (g : Posts b a) :
    port a b (draw f g) (draw g f) = f := by
  funext i; cases i <;> simp [port, draw, incomingColors]

lemma draw_port (a b : BoundaryDegree) (i : WebMatrices.Colors a.size)
    (j : WebMatrices.Colors b.size) :
    draw (port a b i j) (port b a j i) = i := by
  funext k
  obtain ⟨l, rfl⟩ := (endpointEquiv _).surjective k
  cases l <;> simp [draw, port, incomingColors]

def ports (a b : BoundaryDegree) :
    WebMatrices.Colors a.size × WebMatrices.Colors b.size ≃ Posts a b × Posts b a where
  toFun p := (port a b p.1 p.2, port b a p.2 p.1)
  invFun p := (draw p.1 p.2, draw p.2 p.1)
  left_inv _ := Prod.ext (draw_port ..) (draw_port ..)
  right_inv _ := Prod.ext (port_draw ..) (port_draw ..)

variable {x : Web a b}

lemma west_draw (s : x.Coloring BasisIndex) :
    leftBoundary s = List.ofFn (draw (a := a) (b := b) s.L s.R) := rfl

lemma east_draw (s : x.Coloring BasisIndex) :
    rightBoundary s = List.ofFn (draw (a := b) (b := a) s.R s.L) := rfl

lemma draws_iff (s : x.Coloring BasisIndex) (f : Posts a b) (g : Posts b a) :
    leftBoundary s = List.ofFn (draw f g) ∧ rightBoundary s = List.ofFn (draw g f) ↔
      s.L = f ∧ s.R = g := by
  rw [west_draw, east_draw, List.ofFn_injective.eq_iff, List.ofFn_injective.eq_iff]
  exact (Prod.mk.injEq ..).symm.to_iff.trans <|
    ((ports a b).symm.injective.eq_iff (a := (s.L, s.R)) (b := (f, g))).trans
    (Prod.mk.injEq ..).to_iff

lemma coloringMatrix_draw (r : Skein.SignedDisk.WebSector.Matching a b) (f : Posts a b)
    (g : Posts b a) :
    coloringMatrix a.size b.size r.web (draw g f) (draw f g) = if f = g ∘ r.arc then 1 else 0 := by
  apply count_of_thin r.circleFree
  constructor
  · rintro ⟨⟨s, h, k⟩⟩
    obtain ⟨rfl, rfl⟩ := (draws_iff s f g).mp ⟨h, k⟩
    exact funext (r.pairingEquiv.across s)
  · rintro rfl
    refine ⟨⟨r.pairingEquiv.extend _, (draws_iff ..).mpr ⟨ThroughMatching.left_extend _ _, ?_⟩⟩⟩
    rw [r.pairingEquiv.right_eq, ThroughMatching.left_extend]
    ext1
    simp

section

open OAI.Combinatorics OAI.Combinatorics.NoncrossingMatching
open Skein.SignedDisk.WebSector.BoundaryOrder

def bit : Bool ≃ BasisIndex := Fintype.equivOfCardEq (by decide)

lemma coloringMatrix_boundary (w : BoundaryOrder.Boundary a b → Bool) :
    ∃ i j, ∀ r : Skein.SignedDisk.WebSector.Matching a b, coloringMatrix a.size b.size r.web j i =
      NoncrossingMatching.cupWeight r.chords w := by
  let f : Posts a b := bit ∘ w ∘ order a b ∘ Sum.inl
  let g : Posts b a := bit ∘ w ∘ order a b ∘ Sum.inr
  refine ⟨draw f g, draw g f, ?_⟩
  intro r
  rw [coloringMatrix_draw]
  have iff : (f = g ∘ r.arc) ↔ ∀ i, w (pairing r.arc i) = w i := by
    constructor
    · intro h i
      obtain ⟨l|l,rfl⟩ := (order a b).surjective i
      · rw [at_left]
        exact (bit.injective (congrFun h l)).symm
      obtain ⟨l, rfl⟩ := r.arc.surjective l
      rw [at_right, Equiv.symm_apply_apply]
      exact bit.injective (congrFun h l)
    · intro h
      funext i
      apply congrArg bit
      change w (order a b (.inl i)) = w (order a b (.inr (r.arc i)))
      rw [← at_left, h]
  simp only [iff, NoncrossingMatching.cupWeight, show r.chords.partner = pairing r.arc from rfl]

lemma coloringMatrix_independent {m n : ℕ} (ha : a.size = m) (hb : b.size = n) :
    LinearIndependent ℂ (fun r : Skein.SignedDisk.WebSector.Matching a b => coloringMatrix m n
        r.web) := by
  subst m n
  have hi :
      LinearIndependent ℂ (fun r : Skein.SignedDisk.WebSector.Matching a
          b => NoncrossingMatching.cupWeight r.chords) :=
    (Matrix.mulVec_injective_iff.mp NoncrossingMatching.cupMatrix_mulVec_injective).comp _ Matching.chords_inj
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro t p
  apply hi
  ext w
  obtain ⟨i, j, k⟩ := coloringMatrix_boundary w
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, k]
    using congrArg (fun f => f j i) p

end

def alternatingWord (m : ℕ) : AnnularWords.Word .bare := ⟨⟨m, checkerboard⟩, by simp⟩

def alternatingRepresentation (m : ℕ) (g : GL₂) :
    Matrix (WebMatrices.Colors m) (WebMatrices.Colors m) ℂ :=
  act (alternatingWord m) g

lemma alternatingRepresentation_draw (g : GL₂) (f f' : Posts a b) (e e' : Posts b a) :
    alternatingRepresentation a.size g (draw f e) (draw f' e') =
    (∏ i, g.val (f (.inl i)) (f' (.inl i))) * (∏ i, g.inv (e' (.inr i)) (e (.inr i))) := by
  change (∏ j : Fin a.size, if checkerboard j then g.val (draw f e j) (draw f' e' j)
    else g.inv (draw f' e' j) (draw f e j)) = _
  have hp (i) : checkerboard (endpointEquiv a.size (.inl i)) = true := i.2
  have hn (i) : ¬ checkerboard (endpointEquiv a.size (.inr i)) = true := i.2
  rw [← (endpointEquiv a.size).prod_comp, Fintype.prod_sum_type]
  simp [draw, hp, hn]

lemma alternatingRepresentation_pair (g : GL₂) (f f' : Posts a b) (e e' : Posts b a) :
    alternatingRepresentation b.size g (draw e f) (draw e' f') *
      alternatingRepresentation a.size g⁻¹ (draw f' e') (draw f e) =
      (∏ i, g.val (e i) (e' i)) * (∏ i, g.inv (f' i) (f i)) := by
  rw [alternatingRepresentation_draw, alternatingRepresentation_draw, Fintype.prod_sum_type,
      Fintype.prod_sum_type]
  rw [show g⁻¹.inv = g.val from rfl, show g⁻¹.val = g.inv from rfl]
  ac_rfl

lemma alternatingRepresentation_action (g : GL₂) (f : Posts a b) (e : Posts b a)
    (M : Matrix (WebMatrices.Colors b.size) (WebMatrices.Colors a.size) ℂ) :
    (alternatingRepresentation b.size g * M * alternatingRepresentation a.size g⁻¹) (draw e f)
      (draw f e) =
      ∑ e' : Posts b a, ∑ f' : Posts a b, M (draw e' f') (draw f' e') *
        ((∏ i, g.val (e i) (e' i)) * (∏ i, g.inv (f' i) (f i))) := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (ports b a).symm _ _ ?_
  rintro ⟨e', f'⟩
  rw [← alternatingRepresentation_pair]
  rw [← mul_assoc, mul_comm (M ..)]
  rfl

lemma alternatingRepresentation_line (g : GL₂) (r : Skein.SignedDisk.WebSector.Matching a b) :
    alternatingRepresentation b.size g * coloringMatrix a.size b.size r.web *
      alternatingRepresentation a.size g⁻¹ = coloringMatrix a.size b.size r.web := by
  ext j i
  suffices ∀ (f : Posts a b) (e : Posts b a),
      (alternatingRepresentation b.size g * coloringMatrix a.size b.size r.web * alternatingRepresentation a.size g⁻¹) (draw e f) (draw f e) =
        coloringMatrix a.size b.size r.web (draw e f) (draw f e) by
    simpa only [draw_port] using this (port a b i j) (port b a j i)
  intro f e
  simp only [alternatingRepresentation_action, coloringMatrix_draw, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

  let d := f ∘ r.arc.symm
  calc
    _ = (RepresentationTheory.Algebraic.kron (fun _ : BoundaryEnds b a => g.val) * RepresentationTheory.Algebraic.kron (fun _ : BoundaryEnds b a => g.inv)) e d := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [RepresentationTheory.Algebraic.kron_apply, RepresentationTheory.Algebraic.kron_apply]
      refine congrArg (_ * ·) (Fintype.prod_equiv r.arc _ _ fun i => ?_)
      simp [d]
    _ = if e = d then 1 else 0 := by
      rw [← RepresentationTheory.Algebraic.kron_mul, g.val_inv,
          RepresentationTheory.Algebraic.kron_one, Matrix.one_apply]
    _ = _ := by
      have : e = d ↔ f = e ∘ r.arc := by
        constructor
        · rintro rfl
          funext i; simp [d]
        · rintro rfl
          funext i; simp [d]
      simp only [this]

lemma coloringMatrix_alternatingRepresentation (g : GL₂) (x : Web a b) {m n}
    (ha : a.size = m) (hb : b.size = n) :
    coloringMatrix m n x * alternatingRepresentation m g = alternatingRepresentation n g *
      coloringMatrix m n x := by
  subst m n
  obtain ⟨_, _, ⟨p⟩⟩ := x.hasUnderlyingMatching
  rw [coloringMatrix_split _ _ x p, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have one : alternatingRepresentation a.size g⁻¹ * alternatingRepresentation a.size g = 1 := by
    rw [alternatingRepresentation, alternatingRepresentation,
        ← RepresentationTheory.Algebraic.act_mul, inv_mul_cancel]
    exact RepresentationTheory.Algebraic.act_one _
  conv_lhs => rw [← alternatingRepresentation_line g x.underlyingMatching, Matrix.mul_assoc, one, Matrix.mul_one]

end Annulus.ParallelCores.WebMatrices

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.WebMatrices
open scoped Matrix Classical
open AnnularWords Skein.EnhancedSewing Skein.SignedDisk.WebSector

variable {a b : BoundaryDegree} {x : Web a b} {m n : ℕ}

lemma card_coloring (h : CircleFree x) (d : ℕ) (hd : a.size + b.size = 2*d) :
    Fintype.card (x.Coloring BasisIndex) = 2 ^ d := by
  have sz : Fintype.card (BoundaryEnds a b) = d := by
    have hm := Fintype.card_congr (BoundaryOrder.order a b)
    rw [Fintype.card_sum, Fintype.card_fin, hd,
      ← Fintype.card_congr x.underlyingMatching.arc] at hm
    omega
  rw [Fintype.card_congr (colors h)]
  rw [Fintype.card_fun, sz]
  rfl

lemma saturate (h : CircleFree x) (a' : a.size = m) (b' : b.size = n) (d : ℕ) (hd : m + n = 2*d)
    (P : Colors m → Colors n → Prop)
    (test : ∀ i j, Nonempty (Layer x (List.ofFn i) (List.ofFn j)) → P i j)
    {E : Type} [Fintype E] (size : Fintype.card E = 2^d) (g : Colors m → Colors n → E)
    (inj : ∀ i j i' j', P i j → P i' j' → g i j = g i' j' → i = i' ∧ j = j')
    (i j) [Decidable (P i j)] :
    coloringMatrix m n x j i = if P i j then 1 else 0 := by
  apply count_of_thin h
  refine ⟨test i j, ?_⟩

  choose L hL using fun s : x.Coloring BasisIndex => exists_colors ((leftBoundary_length s).trans a')
  choose R hR using fun s : x.Coloring BasisIndex => exists_colors ((rightBoundary_length s).trans b')
  have t (s) : P (L s) (R s) := test _ _ ⟨⟨s, (hL s).symm, (hR s).symm⟩⟩
  have surj : Function.Surjective (fun s => g (L s) (R s)) := by
    suffices Function.Bijective (fun s => g (L s) (R s)) from this.2
    rw [Fintype.bijective_iff_injective_and_card, card_coloring h d (by omega), size]
    refine ⟨?_, rfl⟩
    intro s u p
    obtain ⟨q, r⟩ := inj _ _ _ _ (t s) (t u) p
    apply h.pairingEquiv.unique
    exact ((aligned_iff s u).mpr (by rw [← hL, ← hR, q, r, hL, hR]; exact ⟨rfl, rfl⟩)).1
  intro p
  obtain ⟨s, hs⟩ := surj (g i j)
  obtain ⟨rfl, rfl⟩ := inj _ _ _ _ (t s) p hs
  exact ⟨⟨s, (hL s).symm, (hR s).symm⟩⟩

lemma card_colors (d : ℕ) : Fintype.card (Colors d) = 2^d := by simp [Colors, BasisIndex]

lemma coloringMatrix_through (hx : WebCalculus.Through x) (a' : a.size = n) (b' : b.size = n) :
    coloringMatrix n n x = 1 := by
  ext j i
  rw [Matrix.one_apply]
  refine saturate hx.1 a' b' n (by omega) (fun u v => v = u) ?_ (card_colors n)
    (fun u _ => u) (by rintro u _ _ _ rfl rfl rfl; exact ⟨rfl, rfl⟩) i j
  rintro u v ⟨⟨s, w, e⟩⟩
  have p := hx.2 (s.recolor bit.symm)
  rw [leftBoundary_colorMap, rightBoundary_colorMap, w, e, List.map_ofFn, List.map_ofFn] at p
  exact funext (fun i => bit.symm.injective (congrFun (List.ofFn_injective p.symm) i))

lemma pair_feet (s : x.Coloring BasisIndex) (j : Colors 2)
    (h : leftBoundary s ++ rightBoundary s = List.ofFn j) : j 0 = j 1 := by
  by_contra hne
  let f : BasisIndex → ℤ := fun i => if j 0 = i then 1 else 0
  have one : weightSum f (List.ofFn j) = 1 := by simp [weightSum, f, List.ofFn_succ, hne]
  rw [← h, weightSum_append, balancedCount] at one
  omega

lemma color_pair_ext {i j : Colors 2} (p : i 0 = j 0) (q : i 1 = j 1) : i = j := by
  funext k; fin_cases k
  · exact p
  · exact q

lemma coloringMatrix_cup (hx : CircleFree x) (a' : a.size = 0) (b' : b.size = 2) (i j) :
    coloringMatrix 0 2 x j i = if j 0 = j 1 then 1 else 0 := by
  refine saturate hx a' b' 1 rfl (fun _ v => v 0 = v 1) ?_ ?_ (fun _ v => v 0) ?_ i j
  · rintro u v ⟨⟨s, w, e⟩⟩
    apply pair_feet s
    simp [w, e]
  · decide
  · exact fun _ _ _ _ p q h => ⟨Subsingleton.elim _ _, color_pair_ext h (p.symm.trans (h.trans q))⟩

lemma coloringMatrix_cap (hx : CircleFree x) (a' : a.size = 2) (b' : b.size = 0) (i j) :
    coloringMatrix 2 0 x j i = if i 0 = i 1 then 1 else 0 := by
  refine saturate hx a' b' 1 rfl (fun v _ => v 0 = v 1) ?_ ?_ (fun v _ => v 0) ?_ i j
  · rintro u v ⟨⟨s, w, e⟩⟩
    apply pair_feet s
    simp [w, e]
  · decide
  · exact fun _ _ _ _ p q h => ⟨color_pair_ext h (p.symm.trans (h.trans q)), Subsingleton.elim _ _⟩

def Away (k l : Fin n) (i j : Colors n) : Prop :=
  ∀ m, m ≠ k → m ≠ l → i m = j m

variable (k l : Fin n)

lemma twin_test (adj : k.val + 1 = l.val) (i : Colors n)
    (h : WebCalculus.EqualNeighbors k.val (List.ofFn (bit.symm ∘ i))) : i k = i l := by
  have e := h.2
  rw [adj, List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left k.isLt, dite_eq_left l.isLt] at e
  exact bit.symm.injective (Option.some.inj e)

lemma away_test (adj : k.val + 1 = l.val) (i j : Colors n)
    (h : WebCalculus.strip k.val (List.ofFn (bit.symm ∘ i)) =
         WebCalculus.strip k.val (List.ofFn (bit.symm ∘ j))) :
    Away k l i j := by
  obtain ⟨p, q⟩ := List.append_inj h (by simp)
  intro m hm hm'
  suffices t : (List.ofFn (bit.symm ∘ i))[m.val]? = (List.ofFn (bit.symm ∘ j))[m.val]? by
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left m.isLt, dite_eq_left m.isLt] at t
    exact bit.symm.injective (Option.some.inj t)
  by_cases lt : m.val < k.val
  · simpa only [List.getElem?_take, lt, ite_true] using congrArg (·[m.val]?) p
  simpa only [List.getElem?_drop,
    show k.val+2+(m.val-(k.val+2)) = m.val by omega] using congrArg (·[m.val-(k.val+2)]?) q

lemma coloringMatrix_bent (adj : k.val + 1 = l.val) (hx : WebCalculus.Bent k.val x)
    (a' : a.size = n) (b' : b.size = n) (i j) :
    coloringMatrix n n x j i = if i k = i l ∧ j k = j l ∧ Away k l i j then 1 else 0 := by
  refine saturate hx.1 a' b' n (by omega)
    (fun i j => i k = i l ∧ j k = j l ∧ Away k l i j)
    ?_ (card_colors n) (fun i j m => if m = l then j m else i m) ?_ i j
  · rintro u v ⟨⟨s, w, e⟩⟩
    have t := hx.2 (s.recolor bit.symm)
    rw [leftBoundary_colorMap, rightBoundary_colorMap, w, e, List.map_ofFn, List.map_ofFn] at t
    exact ⟨twin_test k l adj _ t.1, twin_test k l adj _ t.2.1,
      away_test k l adj _ _ t.2.2⟩
  · rintro u v r s ⟨p, q, t⟩ ⟨p', q', t'⟩ e
    have on : v l = s l := by simpa using congrFun e l
    have off (m) (hm : m ≠ l) : u m = r m := by simpa [hm] using congrFun e m
    constructor
    · funext m
      obtain rfl|hm := eq_or_ne m l
      · rw [← p, ← p', off k (by omega)]
      exact off m hm
    · funext m
      obtain rfl|hm := eq_or_ne m l
      · exact on
      obtain rfl|h := eq_or_ne m k
      · rw [q, q', on]
      rw [← t m h hm, ← t' m h hm, off m hm]

end Annulus.ParallelCores.WebMatrices

end

end OAI.Geometry.ExoticSphere
