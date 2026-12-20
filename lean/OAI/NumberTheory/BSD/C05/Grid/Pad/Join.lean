module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.Mark.Basic

/-!
# Padding join formulas

Components (first and second kind), scale, and coherence on three tiers.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C05

namespace PLbl

variable {α β : Type}

lemma block_one : (1 : PLbl α).block (1 : PLbl β) = 1 := by
  simp [block]

lemma deg_block [Finite α] [Finite β] (a : PLbl α) (b : PLbl β) :
    (a.block b).deg = a.deg.block b.deg := by
  simp [deg, block, WallPos.weight_pad, Herm.block_eq_lifts, Herm.lift_pad]

end PLbl

namespace PadEdge

section

variable {α : Type}

lemma asFace_bot : asFace (α := α) ⊥ = ⊥ := dpair_ext rfl rfl

lemma asFace_le {f g : Face α ℝ} : asFace f ≤ asFace g ↔ f ≤ g :=
  ⟨fun h => h false, fun h => by rintro (_ | _); exact h; exact le_rfl⟩

lemma dim_asFace (g : Face α ℝ) : (asFace g).dim = g.dim := by
  simp [asFace, DFace.dim]

lemma asWidth_zero : asWidth (α := α) 0 = 0 := dpair_ext rfl rfl

lemma asWidth_add (V V' : Herm α ℝ) : asWidth (V + V') = asWidth V + asWidth V' :=
  dpair_ext rfl (add_zero (0 : Herm Empty ℝ)).symm

lemma asPos_one : asPos (α := α) 1 = 0 := dpair_ext rfl rfl

variable {M : MarkAlg} [Finite α]

lemma asLbl_one : asLbl (M := M) (α := α) 1 = 1 := by
  rw [asLbl, asPos_one, FLbl.ofWalls_zero]

lemma deg_asLbl (b : PLbl α) : (asLbl (M := M) b).deg = asWidth b.deg := by
  rw [asLbl, FLbl.deg_ofWalls]
  exact dpair_ext rfl (map_zero (WallPos.weight (ι := Empty) (R := ℝ)))

end

variable {M : MarkAlg} {ι κ : Bool → Type} {α : Type}
  [∀ c, Finite (ι c)] [Finite α] [∀ c, Finite (κ c)] (p : PadEdge ι α κ)

lemma iso_scale : p.iso.scale = 1 :=
  DEquiv.toIso_scale _

section

variable (f : DFace ι) (g : Face α ℝ)

lemma joinFace_false : p.joinFace f g false =
    ((f false).block g).pad (p.equiv false).toEmbedding :=
  (Face.lift_block (f false) g (p.iso false).toQEmb).symm

lemma thick_joinFace_false : (p.joinFace f g false).thick =
    WallExp.pad (p.left false) (f false).thick + WallExp.pad (p.right false) g.thick := by
  rw [joinFace_false, Face.thick_pad, Face.thick_block, map_add,
    WallExp.pad_pad, WallExp.pad_pad]; rfl

lemma joinFace_true : p.joinFace f g true = (f true).pad (p.left true) := by
  rw [joinFace, asFace, DFace.pair_true, QEmb.joinFace_bot, ← DIso.left_apply, iso_left]
  rfl

lemma joinFace_bot : p.joinFace ⊥ ⊥ = ⊥ := by
  funext c; simp [joinFace, asFace_bot]

lemma dim_joinFace : (p.joinFace f g).dim = f.dim + g.dim := by
  rw [← dim_asFace g]
  simp only [DFace.dim, joinFace, QIso.dim_joinFace]
  exact add_add_add_comm ..

lemma joinFace_mono {f f' : DFace ι} {g g' : Face α ℝ} (h : f ≤ f') (k : g ≤ g') :
    p.joinFace f g ≤ p.joinFace f' g' :=
  fun c => QEmb.joinFace_mono _ (h c) (asFace_le.mpr k c)

end

section

omit [∀ c, Finite (κ c)]
variable (U : DWidth ι) (V : Herm α ℝ)

lemma joinWidth_false : p.joinWidth U V false =
    ((U false).block V).reindex (p.equiv false) := by
  rw [joinWidth, DIso.joinWidth_apply, QIso.join_eq, asWidth, DWidth.pair_false]
  exact Herm.lift_reindex _ _

lemma joinWidth_pad :
    p.joinWidth U V = U.pad p.left + (asWidth V).pad p.right := by
  rw [joinWidth, DIso.joinWidth, iso_left, iso_right, DWidth.lift_pad, DWidth.lift_pad]

lemma joinWidth_pad_false : p.joinWidth U V false =
    (U false).pad (p.left false) + V.pad (p.right false) := by
  rw [joinWidth_pad]; rfl

lemma joinWidth_true : p.joinWidth U V true = (U true).pad (p.left true) := by
  rw [joinWidth_pad]; simp [asWidth]

lemma joinWidth_zero : p.joinWidth U 0 = U.lift p.left.toEmb := by
  rw [joinWidth, asWidth_zero, DIso.joinWidth_zero, iso_left]

lemma joinWidth_add (U U' : DWidth ι) (V V' : Herm α ℝ) :
    p.joinWidth (U + U') (V + V') = p.joinWidth U V + p.joinWidth U' V' := by
  rw [joinWidth, asWidth_add, DIso.joinWidth_add]; rfl

end

omit [Finite α]
variable (a : FLbl M ι) (b : PLbl α)

lemma walls_joinLbl_false : (p.joinLbl a b).walls false =
    WallPos.pad (p.left false) (a.walls false) + WallPos.pad (p.right false) b.toAdd :=
  rfl

lemma walls_joinLbl_true : (p.joinLbl a b).walls true =
    WallPos.pad (p.left true) (a.walls true) := by
  simp [joinLbl, asPos]

lemma mark_joinLbl : (p.joinLbl a b).mark = a.mark.pad (p.left true) := by
  rw [MarkAlg.Lbl.pad, MarkAlg.Lbl.lift, QEmb.M_rat]; rfl

lemma joinLbl_one_one : p.joinLbl (M := M) 1 1 = 1 :=
  FLbl.ext (by simp [joinLbl, asPos_one]) (by simp [mark_joinLbl])

end PadEdge

namespace Edge

open PadEdge

variable {b α β : Type} [Finite b] [Finite α] [Finite β] (e : Edge)

lemma joinFace_true (f : DFace (e.src.axes b α β)) (g : Face (e.layer.axes b) ℝ) :
    (e.pad b α β).joinFace f g true = f true := by
  rw [PadEdge.joinFace_true, e.pad_left_true, Face.pad_refl]

lemma joinWidth_true (U : DWidth (e.src.axes b α β)) (V : Herm (e.layer.axes b) ℝ) :
    (e.pad b α β).joinWidth U V true = U true := by
  rw [PadEdge.joinWidth_true, e.pad_left_true, Herm.pad_refl]

lemma walls_joinLbl_true {M : MarkAlg} (a : FLbl M (e.src.axes b α β)) (d : PLbl (e.layer.axes b)) :
    ((e.pad b α β).joinLbl a d).walls true = a.walls true := by
  rw [PadEdge.walls_joinLbl_true, e.pad_left_true, WallPos.pad_refl]

lemma mark_joinLbl {M : MarkAlg} (a : FLbl M (e.src.axes b α β)) (d : PLbl (e.layer.axes b)) :
    ((e.pad b α β).joinLbl a d).mark = a.mark := by
  rw [PadEdge.mark_joinLbl, e.pad_left_true, MarkAlg.Lbl.pad_refl]

lemma joinFace_assoc (f : DFace (DPair α β)) (g h : Face b ℝ) :
    (midHi.pad b α β).joinFace ((loMid.pad b α β).joinFace f g) h =
      (loHi.pad b α β).joinFace f (g.block h) := by
  apply dpair_ext
  · apply Face.thick_injective
    simp only [thick_joinFace_false, Face.thick_block, map_add, WallExp.pad_pad, add_assoc]
    rfl
  · rw [joinFace_true, joinFace_true, joinFace_true]

lemma joinWidth_assoc (U : DWidth (DPair α β)) (V W : Herm b ℝ) :
    (midHi.pad b α β).joinWidth ((loMid.pad b α β).joinWidth U V) W =
      (loHi.pad b α β).joinWidth U (V.block W) := by
  apply dpair_ext
  · simp only [joinWidth_pad_false, Herm.block_eq_lifts, Herm.lift_pad,
      Herm.pad_add, Herm.pad_pad, add_assoc]
    rfl
  · rw [joinWidth_true, joinWidth_true, joinWidth_true]

end Edge

namespace DIso

lemma tierBlock_scale {α i α' : Type} [Finite α] [Finite i] [Finite α']
    (s : QIso (α ⊕ i) α') (b : Type) [Finite b] :
    (tierBlock s b).scale = s.scale := by
  simp [tierBlock, QIso.comp_scale]

lemma tier_scale {α β α' β' : Type} {ι : Bool → Type}
    [Finite α] [Finite β] [Finite α'] [Finite β'] [∀ c, Finite (ι c)]
    (s : DSplit (DPair α β) ι (DPair α' β')) (b : Type) [Finite b] (t : Tier) :
    (s.tier b t).scale = s.scale := by
  have h : (s.tier b t false).scale = (s false).scale := by
    cases t
    · rfl
    · exact tierBlock_scale (s false) b
    · exact tierBlock_scale (s false) (b ⊕ b)
  rw [scale, h, tier_true, scale]

end DIso
end OAI.NumberTheory.BSD.C05
