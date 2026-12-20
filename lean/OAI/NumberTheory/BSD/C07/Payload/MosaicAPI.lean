module

public import OAI.NumberTheory.BSD.C07.Payload.Mosaic
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display
public import OAI.NumberTheory.BSD.Cat.Conj

/-!
# Mask projections API

`MosaicAPI`: `hw.mosaic hD` gives the mosaic laws. The projection
is characterized at the fitted widths. And we get a test for
mask-preservation of cuts at a tail of fitted widths.

Also deduce basic algebra and evaluation of cells, clips, and through
cuts. With `AmbientAPI` for the splitting isomorphism.

Applications:
* `Images`: preserved cuts from cone formulas.
* `Images` also: specialization to calibration settings.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso

theorem conj_comap {C : Stage} {X Y : C.Obj}
    (e : X ≅ₒ Y) (f : X ⟶ₒ X) (U : X.Cut) :
    (e.conj f).comap (e.cut U) = e.cut (f.comap U) := by
  ext y
  rw [Hom.mem_comap, conj_apply_apply, apply_mem_cut, mem_cut, Hom.mem_comap]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
variable (W : Studio κ η Y Z' J) (D : Kit S E G κ)

namespace Studio

/-- A cut is preserved by masks. -/
def Preserved (X : (W.pair D).F.gen.Cut) : Prop :=
  ∀ s, X ≤ W.through D s X

structure MosaicLaw : Prop where
  valid : (W.pair D).Valid
  masked (a c) : ((W.pair D).board a c).Masked (D.mask (.diag a))
  reads (s) : W.Reads D s (W.proj D s)
  ext {f g : (W.pair D).F.gen.Hom (W.pair D).F.gen}
    (he : ∀ a c, (W.pair D).Fit a c →
      f.eval ((W.pair D).wt a c) = g.eval ((W.pair D).wt a c)) : f = g
  cut_le {p} (hp : (W.pair D).IsTail p) {X U : (W.pair D).F.gen.Cut}
    (hle : ∀ a c, p a c →
      X.eval ((W.pair D).wt a c) ≤ U.eval ((W.pair D).wt a c)) : X ≤ U

end Studio

class MosaicAPI : Prop where
  mosaic {S : ArithSys} {E : Geo} {G : PhaseGroup}
    {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
    {W : Studio κ η Y Z J} {D : Kit S E G κ} {K}
    (hw : W.Valid) (hD : D.Valid K) :
    W.MosaicLaw D

alias Studio.Valid.mosaic := MosaicAPI.mosaic

variable {W D}

namespace Studio.MosaicLaw

variable (m : W.MosaicLaw D) (s : Set (Z G))
variable {a : κ → ℚ} {c : η → ℚ}

include m

theorem split_proj' (hf : (W.pair D).Fit a c) {Θ} (he : Θ = (W.pair D).wt a c) :
    ((W.pair D).splitMap' a c Θ).fiber ∘ₒ (W.proj D s).eval Θ =
      W.boardProj D s a c ∘ₒ ((W.pair D).splitMap' a c Θ).fiber := by
  subst Θ
  exact m.reads s hf

variable [AmbientAPI]

theorem conj_proj (hf : (W.pair D).Fit a c) :
    (m.valid.split hf).fiber.conj ((W.proj D s).eval ((W.pair D).wt a c)) =
      W.boardProj D s a c :=
  Iso.conj_eq_iff.mpr (m.reads s hf)

def onBoard (hf : (W.pair D).Fit a c) :
    (W.pair D).F.gen.End →+* ((W.pair D).board a c).obj.fiber.End :=
  (m.valid.split hf).fiber.conj.toRingHom.comp ((W.pair D).F.gen.endApp _)

theorem onBoard_proj (hf : (W.pair D).Fit a c) :
    m.onBoard hf (W.proj D s) = W.boardProj D s a c :=
  m.conj_proj s hf

theorem board_ext {f g : (W.pair D).F.gen.End}
    (h : ∀ a c (hf : (W.pair D).Fit a c), m.onBoard hf f = m.onBoard hf g) :
    f = g :=
  m.ext fun a c hf => (m.valid.split hf).fiber.conj.injective (h a c hf)

theorem proj_unique {s} {f} (h : W.Reads D s f) : f = W.proj D s := by
  refine m.board_ext fun _ _ hf => ?_
  rw [m.onBoard_proj]
  exact Iso.conj_eq_iff.mpr (h hf)

theorem idem : (W.proj D s).Idem := by
  change W.proj D s * W.proj D s = W.proj D s
  refine m.board_ext fun _ _ hf => ?_
  rw [map_mul, m.onBoard_proj]
  exact Board.maskProj_sq ..

theorem commute (t) : Commute (W.proj D s) (W.proj D t) := by
  refine m.board_ext fun _ _ hf => ?_
  rw [map_mul, map_mul, m.onBoard_proj, m.onBoard_proj]
  exact Board.maskProj_comm ..

theorem proj_empty : W.proj D ∅ = 0 := by
  refine m.board_ext fun _ _ hf => ?_
  rw [map_zero, m.onBoard_proj]
  exact Board.maskProj_empty ..

theorem proj_univ : W.proj D Set.univ = 1 := by
  refine m.board_ext fun _ _ hf => ?_
  rw [map_one, m.onBoard_proj]
  exact Board.maskProj_univ ..

theorem proj_inter {t} (ht : MeasurableSet t) :
    W.proj D (s ∩ t) = W.proj D s * W.proj D t := by
  refine m.board_ext fun _ _ hf => ?_
  rw [map_mul, m.onBoard_proj, m.onBoard_proj, m.onBoard_proj]
  exact Board.maskProj_inter _ _ ht

theorem proj_union {s t} (hd : Disjoint s t) (ht : MeasurableSet t) :
    W.proj D (s ∪ t) = W.proj D s + W.proj D t := by
  refine m.board_ext fun _ _ hf => ?_
  rw [map_add, m.onBoard_proj, m.onBoard_proj, m.onBoard_proj]
  exact Board.maskProj_union _ _ hd ht

theorem proj_compl {s} (hs : MeasurableSet s) :
    W.proj D sᶜ = 1 - W.proj D s := by
  apply eq_sub_of_add_eq
  rw [← m.proj_union disjoint_compl_left hs, Set.compl_union_self, m.proj_univ]

variable {X : (W.pair D).F.gen.Cut} {Θ : Width}

theorem cell_eval (Θ : Width) :
    (W.cell D s).eval Θ = ((W.proj D s).eval Θ).range :=
  (m.idem s).fixed_obj _

theorem good_cell (h : (W.pair D).F.gen.Good Θ) :
    (W.cell D s).Good Θ :=
  (m.idem s).good_fixed h

theorem good_clip (hp : W.Preserved D X) (h : X.Good Θ) :
    (W.clip D s X).Good Θ :=
  X.good_inf_fixed h (m.idem s) (hp s)

theorem good_through (hp : W.Preserved D X) (hf : (W.pair D).F.gen.Good Θ) (h : X.Good Θ) :
    (W.through D s X).Good Θ :=
  (m.idem s).good_comap hf h (hp s)

theorem split_cell (hf : (W.pair D).Fit a c) :
    ((W.pair D).splitMap a c).fiber.map ((W.cell D s).eval ((W.pair D).wt a c)) =
      (W.boardProj D s a c).range := by
  rw [m.cell_eval, ← m.conj_proj s hf, Iso.conj_range]
  rfl

variable {U : ((W.pair D).board a c).obj.Cut}

theorem split_clip (hf : (W.pair D).Fit a c)
    (hx : ((W.pair D).splitMap a c).fiber.map (X.eval ((W.pair D).wt a c)) = U) :
    ((W.pair D).splitMap a c).fiber.map ((W.clip D s X).eval ((W.pair D).wt a c)) =
      U ⊓ (W.boardProj D s a c).range := by
  rw [← hx, ← m.split_cell s hf, clip_eval]
  exact map_inf (m.valid.split hf).fiber.cut _ _

theorem split_through (hf : (W.pair D).Fit a c)
    (hx : ((W.pair D).splitMap a c).fiber.map (X.eval ((W.pair D).wt a c)) = U) :
    ((W.pair D).splitMap a c).fiber.map ((W.through D s X).eval ((W.pair D).wt a c)) =
      (W.boardProj D s a c).comap U := by
  rw [← hx, through_eval, ← m.conj_proj s hf]
  exact ((m.valid.split hf).fiber.conj_comap ..).symm

theorem stable_iff (hf : (W.pair D).Fit a c)
    (hx : ((W.pair D).splitMap a c).fiber.map (X.eval ((W.pair D).wt a c)) = U) :
    (W.boardProj D s a c).Stable U ↔
      X.eval ((W.pair D).wt a c) ≤ (W.through D s X).eval ((W.pair D).wt a c) := by
  rw [Hom.Stable, Hom.gc, ← m.split_through s hf hx, ← hx]
  exact (m.valid.split hf).fiber.cut.le_iff_le

theorem stable (hf : (W.pair D).Fit a c) (hp : W.Preserved D X)
    (hx : ((W.pair D).splitMap a c).fiber.map (X.eval ((W.pair D).wt a c)) = U) :
    (W.boardProj D s a c).Stable U :=
  (m.stable_iff s hf hx).mpr (hp s _)

/-- Test preservation on a tail of fitted widths. -/
theorem preserved_of_board {p} (hp : (W.pair D).IsTail p)
    (h : ∀ a c (_ : p a c) s, (W.boardProj D s a c).Stable
      (((W.pair D).splitMap a c).fiber.map (X.eval ((W.pair D).wt a c)))) :
    W.Preserved D X :=
  fun s => m.cut_le hp <| fun a c hab =>
    (m.stable_iff s (hp.fit hab) rfl).mp (h a c hab s)

theorem through_univ (X) : W.through D Set.univ X = X := by
  rw [through, m.proj_univ]
  exact LexMod.Hom.id_comap X

theorem through_empty (X) : W.through D ∅ X = ⊤ := by
  rw [through, m.proj_empty]
  exact top_unique (fun A _ _ => (X.obj A).zero_mem)

theorem through_inter {t} (ht : MeasurableSet t) (X) :
    W.through D (s ∩ t) X = W.through D t (W.through D s X) := by
  rw [through, m.proj_inter s ht]
  exact LexMod.Hom.comp_comap ..

theorem through_anti {s t} (hp : W.Preserved D X) (ht : MeasurableSet t)
    (hst : s ⊆ t) :
    W.through D t X ≤ W.through D s X := calc
  _ ≤ W.through D t (W.through D s X) := LexMod.Hom.comap_mono _ (hp s)
  _ = _ := by rw [← m.through_inter s ht, Set.inter_eq_self_of_subset_left hst]

end Studio.MosaicLaw

namespace Studio.Valid

variable [MosaicAPI] [AmbientAPI]
variable {K} (hw : W.Valid) (hD : D.Valid K)
variable {H : PhaseGroup} (f : G → H) (hf : Measurable f)

include hw hD

theorem proj_map {s : Set (Z H)} (hs : MeasurableSet s) :
    W.proj (D.map f hf) s = W.proj D (Z.remap f ⁻¹' s) := by
  apply (hw.mosaic hD).proj_unique
  intro a c hac
  have eq : W.boardProj (D.map f hf) s a c = W.boardProj D (Z.remap f ⁻¹' s) a c :=
    Board.maskProj_map _ _ f hf hs
  rw [← eq]
  exact (hw.mosaic (hD.map f hf)).reads s hac

theorem through_map {s : Set (Z H)} (hs : MeasurableSet s) (X) :
    W.through (D.map f hf) s X = W.through D (Z.remap f ⁻¹' s) X :=
  congrArg (fun p => LexMod.Hom.comap p X) (hw.proj_map hD f hf hs)

end Studio.Valid
end OAI.NumberTheory.BSD.C07
