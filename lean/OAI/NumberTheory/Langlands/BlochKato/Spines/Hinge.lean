module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Transfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap

/-!
# Hinged slot diagrams

Fresh slots anchor to the ambient system restricted to fresh indices.
Specialization to a tangent is required to restrict to an exact extension
of fresh slots. This triangle gives compatible divisor specializations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

variable {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T U : Space}

/-- Exact extension of slots. -/
structure Includes (A : Slots G ι S) (B : Slots G ι T) (e : S.NomEmb T) : Prop where
  source : A.Scene
  target : B.Scene
  preserves : A.map e.toHom = B

lemma Includes.transfer {A : Slots G ι S} {B : Slots G ι T} {e : S.NomEmb T}
    (h : Includes A B e) : Transfer A B (Cut.map e.toHom) where
  source := h.source
  target := h.target
  mono := fun _ _ hxy => e.cut_map_le.mpr hxy
  rank := e.rk_cut_map
  smul g X := (e.cut_map_smul g X).symm
  lo P := by rw [A.map_obj_lo,h.preserves]
  hi P := by rw [A.map_obj_hi,h.preserves]
  tri P Q f := by rw [A.map_tri e.cut_isometry.continuous,h.preserves]
  corect _ _ _ _ _ := by rw [Cut.map_corect,A.map_obj,A.map_obj,h.preserves]

/-- Anchor of fresh to ambient slots. -/
structure Anchor (A : Slots G ι S) (B : Slots G κ T) (j : ι → κ) (e : S.NomEmb T) : Prop where
  source : A.Scene
  ambient : B.Scene
  inj : Function.Injective j
  preserves : A.map e.toHom = B.reindex j

/-- Triangle: anchor, target slots, and glint to target extending
the fresh inclusion. -/
structure Hinge (A : Slots G ι S) (B : Slots G κ T) (j : ι → κ) (e : S.NomEmb T)
    (C : Slots G ι U) (i : S.NomEmb U) (c : Glint T U) : Prop where
  anchor : Anchor A B j e
  tangent : Includes A C i
  extends_fresh (x : Cut S) : c.cut (x.map e.toHom) = x.map i.toHom

lemma Includes.exact {A : Slots G ι S} {B : Slots G ι T} {e : S.NomEmb T}
    (h : Includes A B e) : Exact A B (Cut.map e.toHom) where
  toTransfer := h.transfer
  inf _ _ := Cut.map_inf ..
  sup _ _ := Cut.map_sup ..
  exact_rect _ _ _ _ := by rw [Cut.map_corect,A.map_obj,A.map_obj,h.preserves]
  image _ _ := Cut.map_image ..
  iso := by
    have mh {P Q a} (ha : A.Horizontal P Q a) : B.Horizontal P Q (a.map e.toHom) := by
      rw [← h.preserves]
      constructor
      · rw [← A.map_obj, ← A.map_obj]
        exact e.map_hom.mpr ha.hom
      · intro X
        rw [← A.map_slot, ← A.map_slot, ← Cut.map_image]
        exact e.cut_map_le.mpr (ha.slot_le X)
    intro P Q a ha
    refine ⟨mh ha.horizontal, ?_⟩
    rw [← Cut.map_rev]
    exact mh ha.rev_horizontal

variable {A : Slots G ι S} {B : Slots G κ T} {C : Slots G ι U}
  {j : ι → κ} {e : S.NomEmb T} {i : S.NomEmb U} {c : Glint T U}

section
variable [Infinite ι]

theorem Anchor.includes (h : Anchor A B j e) : Includes A (B.reindex j) e where
  source := h.source
  target := ⟨h.ambient.toSeams.reindex h.inj, h.ambient.sat⟩
  preserves := h.preserves

theorem Hinge.transfer (h : Hinge A B j e C i c) : Transfer (B.reindex j) C c.cut := by
  have p := h.anchor.includes.transfer
  have q := h.tangent.transfer
  apply c.transfer p.target q.target
  · intro P; rw [← p.lo, h.extends_fresh, q.lo]
  · intro P; rw [← p.hi, h.extends_fresh, q.hi]
  · intro P Q f; rw [← p.tri, h.extends_fresh, q.tri]

variable [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]

lemma Special.after_reindex {s : Cut T → Cut U} (b : B.Scene) (hj : Function.Injective j)
    (q : Special (B.reindex j) C Rechart.id s) :
    Special B C (Rechart.reindex j) s where
  source := b
  target := q.target
  mono := q.mono
  smul := q.smul
  rank := q.rank
  lo := q.lo
  hi := q.hi
  twin pq p e m hx sx hy sy tw :=
    q.twin pq p e m hx sx hy sy
      ((Spines.reindex b hj).twin pq p e m hx sx hy sy tw)
  face pq p r m hx sx hy sy hz sz f :=
    q.face pq p r m hx sx hy sy hz sz
      ((Spines.reindex b hj).face pq p r m hx sx hy sy hz sz f)

end

/-- Extension principle for slot divisors: enlarging the
epoch set conserves divisors. Here only matching one evaluation
is required; below we then recover all evaluations. -/
class Extension : Prop where
  lift {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [T2Space G] [SecondCountableTopology G] [Uncountable ι] [Uncountable κ]
      {T : Space} {B : Slots G κ T} (b : B.Scene)
      {j : ι → κ} (hj : Function.Injective j)
      (D : (B.reindex j).Divisor) {P : Chart G ι} (hp : D.deg < P.width) :
    ∃ E : B.Divisor, E.deg = D.deg ∧ E (P.reindex j) = D P

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι] [Uncountable κ]
  [Zoom] [ZoomGeometry] [FaceTheory]

omit [Uncountable κ] in
lemma Hinge.special (h : Hinge A B j e C i c) :
    Special B C (Rechart.reindex j) c.cut :=
  Special.after_reindex h.anchor.ambient h.anchor.inj h.transfer.special

variable [DivisorTheory]

namespace Anchor

variable (h : Anchor A B j e) [A.DivisorAlgebra] [B.DivisorAlgebra]

include h

def restrict (D : B.Divisor) : (B.reindex j).Divisor :=
  (reindex h.ambient h.inj).specialize D

def includeDiv (D : A.Divisor) : (B.reindex j).Divisor :=
  h.includes.transfer.special.specialize D

section
omit [A.DivisorAlgebra]

omit [DivisorTheory] in
lemma restrict_apply (D P) : h.restrict D P = D (P.reindex j) :=
  (reindex h.ambient h.inj).evaluate D P

omit [DivisorTheory] in
lemma deg_restrict (D) : (h.restrict D).deg = D.deg :=
  (reindex h.ambient h.inj).deg D

lemma restrict_le_iff (D E : B.Divisor) :
    h.restrict D ≤ h.restrict E ↔ D ≤ E := by
  obtain ⟨P,hp⟩ := wideChart (G := G) (κ := ι) E.deg
  rw [h.includes.target.divisor_le_iff
    (show (h.restrict E).deg < P.width by rw [deg_restrict]; exact hp),
    restrict_apply, restrict_apply]
  exact (h.ambient.divisor_le_iff (show E.deg < (P.reindex j).width by simpa)).symm

lemma restrict_injective : Function.Injective h.restrict :=
  fun _ _ e => le_antisymm ((h.restrict_le_iff ..).mp e.le) ((h.restrict_le_iff ..).mp e.ge)

lemma restrict_surjective [Extension] : Function.Surjective h.restrict := by
  intro D
  obtain ⟨P,hp⟩ := wideChart (G := G) (κ := ι) D.deg
  obtain ⟨E,hd,he⟩ := Extension.lift h.ambient h.inj D hp
  refine ⟨E, le_antisymm ((h.includes.target.divisor_le_iff hp).mpr ?_)
    ((h.includes.target.divisor_le_iff
      (show (h.restrict E).deg < P.width by rw [deg_restrict, hd]; exact hp)).mpr ?_)⟩
  all_goals rw [restrict_apply, he]

end

variable [Extension]

/-- Extend an exact-fibre divisor to the ambient. -/
def lift (D : A.Divisor) : B.Divisor :=
  (h.restrict_surjective (h.includeDiv D)).choose

lemma restrict_lift (D) : h.restrict (h.lift D) = h.includeDiv D :=
  (h.restrict_surjective (h.includeDiv D)).choose_spec

lemma lift_deg (D) : (h.lift D).deg = D.deg := by
  rw [← h.deg_restrict, h.restrict_lift]
  exact h.includes.transfer.special.deg D

lemma lift_eval (D P) :
    h.lift D (P.reindex j) = (D P).map e.toHom := by
  rw [← h.restrict_apply, h.restrict_lift]
  exact h.includes.transfer.special.evaluate D P

lemma lift_add (D E) : h.lift (D + E) = h.lift D + h.lift E := by
  have := h.includes.target.divisorAlgebra
  have ha (X Y) : h.restrict (X + Y) = h.restrict X + h.restrict Y :=
    (reindex h.ambient h.inj).add X Y
  apply h.restrict_injective
  rw [ha, restrict_lift, restrict_lift, restrict_lift]
  exact h.includes.transfer.special.add ..

lemma lift_inf (D E) : h.lift (D ⊓ E) = h.lift D ⊓ h.lift E := by
  have := h.includes.target.divisorAlgebra
  have ha (X Y) : h.restrict (X ⊓ Y) = h.restrict X ⊓ h.restrict Y :=
    (reindex h.ambient h.inj).inf_of_exact (fun _ _ => rfl) X Y
  apply h.restrict_injective
  rw [ha, restrict_lift, restrict_lift, restrict_lift]
  exact h.includes.transfer.special.inf_of_exact (fun _ _ => Cut.map_sup ..) ..

end Anchor

omit [Uncountable κ] [DivisorTheory] in
theorem Hinge.reflects (h : Hinge A B j e C i c) : Reflects A C (Cut.map i.toHom) :=
  h.tangent.exact.reflects

lemma Hinge.special_lift [Extension] [A.DivisorAlgebra] [B.DivisorAlgebra]
    (h : Hinge A B j e C i c) (D : A.Divisor) :
    h.special.specialize (h.anchor.lift D) = h.reflects.map D := by
  apply Slots.Divisor.ext
  · rw [Special.deg, Anchor.lift_deg, h.reflects.deg_map]
  · funext P
    rw [Special.evaluate, h.reflects.eval]
    exact (congrArg _ (h.anchor.lift_eval D P)).trans (h.extends_fresh _)

end OAI.NumberTheory.Langlands.BlochKato.Spines
