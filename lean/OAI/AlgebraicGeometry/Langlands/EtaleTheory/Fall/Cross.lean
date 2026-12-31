module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Frame
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Branch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart
public import OAI.NumberTheory.Langlands.AG.Cartier
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Compare
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.PointHit
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Specialization using the relative resolution

Key argument: `cross`. Given a square on each side (special fiber; chosen
component of general fiber), `Wall` gives compatible resolutions. Vertical
maps on cohomology defined by `Back.along`; `Across.bijective` then applies.
And if there were a point outside the component we'd take the pair "that
point, inclusion": off the diagonal, contradicting `no_slice`. This gives
`Sole` in the reduction done earlier.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open CategoryTheory NumberTheory.Langlands.AG Space Function HTheory

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : Type} [CommRing R] {d : ℕ}
    {L K : Type} [Field L] [Field K]
    (b : Base R L ℓ) {X : Var R} (W : Wall X d)

variable [Concrete]

private noncomputable abbrev theory (f : R →+* K) :=
  RAdic.theory (RAdic.chern (b.wheel.pull (sp f)))

private noncomputable def e : H ℓ W.B 2 :=
  (b.wheel.pull (W.p ≫ base X)).c W.line

private lemma pull_e
    {f : R →+* K} {Y : Var K} {y : X.BaseOver f Y} {D : Over (spec K)}
    {i : D ⟶ Y.obj} {S : Square D d} {ρ : Resolution d S.diag}
    {j : ρ.B.left ⟶ W.B} (sq : IsPullback j ρ.π.left W.p (frame y i S))
    (cl : Pic.pull j W.line = ρ.s.L.cls) :
    pull ℓ j 2 (e b W) = ρ.e (theory b f) := by
  have := (W.proper.comp (proper_base X)).finiteType.locallyFiniteType.representable.scheme
  have := ρ.spB.proper.finiteType.locallyFiniteType.representable.scheme
  refine (Mu.Wheel.c_pull _ j W.line).trans ?_
  rw [cl, ← Mu.Wheel.pull_comp, sq.w_assoc, frame, pair_base, Over.w_assoc, Mu.Wheel.pull_comp]
  rfl

private lemma kill_e
    {D : Space ℤ} [IsScheme D] (j : D ⟶ W.B) (hj : Pic.pull j W.line = 0) :
    pull ℓ j 2 (e b W) = 0 := by
  have := (W.proper.comp (proper_base X)).finiteType.locallyFiniteType.representable.scheme
  refine (Mu.Wheel.c_pull _ j W.line).trans ?_
  rw [hj, map_zero]

omit [Concrete] in
private lemma flat_nat {X Y Z : Spc} {i : Y ⟶ X} (h : Back ℓ i) {j : Z ⟶ X}
    {X' Y' : Spc} {i' : Y' ⟶ X'} {j' : Z ⟶ X'} {a : Y ⟶ Y'} (h' : Back ℓ i')
    (t : X ⟶ X') (ha : a ≫ i' = i ≫ t) (hb : j ≫ t = j') {n} (u) :
    h.along j n (pull ℓ a n u) = h'.along j' n u := by
  refine (h.along_nat h' t (b := 𝟙 Z) (j' := j') ha hb.symm u).trans ?_
  rw [pull, RAdic.pull_id]
  rfl

variable [TestChartAPI] [CartierAPI] [RAdic.WheelLaws]
    [IsAlgClosed L] [IsAlgClosed K]

include W in
private lemma cross
    {Z : Var L} (z : X.BaseOver b.origin Z) (T : Square Z.obj d)
    (hd : 0 < d) (gL : Geometry L) (gK : Geometry K)
    {f : R →+* K} {Y : Var K} (y : X.BaseOver f Y)
    {D : Over (spec K)} (i : D ⟶ Y.obj) (hi : OpenImm i.left)
    (S : Square D d) :
    Sole ℓ y i := by
  have h : (theory b b.origin).EtaleLaws := RAdic.WheelLaws.laws _
  have h' : (theory b f).EtaleLaws := RAdic.WheelLaws.laws _
  obtain ⟨ρ, j, sq, cl⟩ := W.resolution z (𝟙 _) (OpenImm.of_isIso (𝟙 _)) T
  obtain ⟨σ, k, sq', cl'⟩ := W.resolution y i hi S
  have pd := h.residue_pd gL (h.residue gL.toForms gL.toCones hd ρ)
  have pd' := h'.residue_pd gK (h'.residue gK.toForms gK.toCones hd σ)
  have cart := frame_cartesian z T
  have hz := b.back X.proper z.sq
  have ht := b.back (proper_base X) cart
  have hj := b.back (W.proper.comp (proper_base X)) (sq.paste_vert cart)
  -- Across the diagonal.
  have a : Across (T := theory b b.origin) (U := theory b f) ρ σ
      (hz.along (i.left ≫ y.top)) (ht.along (frame y i S)) (hj.along k) := by
    refine ⟨fun n u => ?_, fun n u => ?_, fun n u => ?_, ?_⟩
    · exact ht.along_nat hz (fst X) (j := frame y i S) (b := S.l.left)
        (j' := i.left ≫ y.top) rfl rfl u
    · exact ht.along_nat hz (snd X) (j := frame y i S) (b := S.r.left)
        (j' := i.left ≫ y.top) rfl rfl u
    · exact hj.along_nat ht W.p sq.w.symm sq'.w.symm u
    · rw [← pull_e b W sq cl, ← pull_e b W sq' cl']
      exact hj.along_pull k _
  have bij := a.bijective pd pd'
  constructor
  · intro n
    exact (congrArg Bijective (funext (hz.along_pull _))).mp ((bij n).comp (hz n))
  · -- A different component would give an impossible slice.
    intro x hx
    let m := pair y (toBase D ≫ x) i
    obtain ⟨l, hl, he⟩ := W.off m (pair_off _ _ _ (Disjoint.mono_left (by
      rintro _ ⟨p, rfl⟩
      rw [Over.comp_left, ptMap_comp]
      exact Set.mem_range_self _) hx))
    refine no_slice pd _ (ht.along m) (hj.along l) (bij _).1 ?_ ?_ ?_ ?_
    · intro n hn u
      refine (ht.along_nat hz (fst X) (j := m) (j' := x.left ≫ y.top)
        (b := D.hom) rfl rfl u).trans ?_
      have sub : Subsingleton (H ℓ (spec K) n) := h'.basic.point.2 n hn
      exact (congrArg _ (sub.allEq _ 0)).trans (map_zero _)
    · intro n u
      exact flat_nat ht hz (snd X) (j := m) (j' := i.left ≫ y.top) rfl rfl u
    · intro n u
      exact flat_nat hj ht W.p sq.w.symm hl u
    · rw [← pull_e b W sq cl]
      have := S.spX.smooth.representable.scheme
      exact (hj.along_pull _ _).trans (kill_e b W l he)

include b in
lemma isoPull [LynFacts] [Grass.API]
    (g : ∀ (K : Type) [Field K] [IsAlgClosed K], Geometry K)
    (w : ∀ (X : Var R) (d : ℕ), 0 < d → Nonempty (Wall X d))
    (h : FibersPureDim X.obj.hom d) :
    Base.IsoPull ℓ X := by
  refine b.reduce X ?_ h
  intro X n pos dim conn K _ _ Y f y
  obtain ⟨W⟩ := w X n pos
  let z := X.changeOver b.origin
  obtain ⟨T⟩ := b.square_special dim (g L).toForms z
  exact b.of_sole dim (g K).toForms y (cross b W z T pos (g L) (g K) y)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
