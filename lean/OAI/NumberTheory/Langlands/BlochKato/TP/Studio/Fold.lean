module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Velvet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Warp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Congr

/-!
# Folding the sheet
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Scale Envelope Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

def Envelope.lensRing (R V : Type) [Ring R] [AddCommGroup V] [Module R V] :
    Module.End R V →+* (Lens.T R V).End where
  toFun := Lens.map
  map_one' := Lens.map_id
  map_mul' := Lens.map_comp
  map_zero' := Lens.map_zero_hom
  map_add' := Lens.map_add_hom

namespace Raw

/-- Fold the sheet by the constant Lens functor. -/
def fold (U : Raw P b T) (I : ℕ → Type) (g : Grid.Gauge U.system) :
    (Lens.T T.target.R (U.ambient I)).Sub :=
  warp (U.sheet I g)

/-- Scalar action after folding. -/
def spindle (U : Raw P b T) (I : ℕ → Type) :
    HZ →+* (Lens.T T.target.R (U.ambient I)).End :=
  (lensRing _ _).comp (U.number I)

theorem spindle_val (U : Raw P b T) (I : ℕ → Type) (a) :
    U.spindle I a = Lens.map (U.number I a) := rfl

variable {g l : Grid.Gauge U.system}

theorem eta_fold (g : Grid.Gauge U.system) (x : U.ambient I) :
    Lens.eta T.target.R _ x ∈ (U.fold I g).space ↔ x ∈ U.sheet I g :=
  eta_warp _ _

theorem fold_maps {V : Raw P b T} {J : ℕ → Type} {k : Grid.Gauge V.system}
    {f : U.ambient I →ₗ[T.target.R] V.ambient J}
    (hf : U.sheet I g ≤ (V.sheet J k).comap f) :
    U.fold I g ≤ (V.fold J k).comap (Lens.map f) := by
  rw [fold, fold, ← warp_comap]
  exact warp_mono hf

theorem fold_le_fold :
    U.fold I g ≤ U.fold I l ↔ U.sheet I g ≤ U.sheet I l :=
  warp_le_warp _ _

namespace Clear

variable [Grid.Theory] (h : U.Clear I) {d : HD I K}
include h

local notation "t" => P.hbar I b

theorem eta_fold_lift (hg : g.RectRule) (hd : (t).High d)
    {x : U.ambient I} (hx : x ∈ U.w d) :
    Lens.eta T.target.R _ x ∈ (U.fold I g).space ↔ x ∈ g.lift.val (reps d) := by
  rw [eta_fold, ← h.inf_sheet hg hd]
  exact ⟨fun he ↦ ⟨hx,he⟩, And.right⟩

omit [Grid.Theory] in
theorem good_draw {r} (hd : (t).High d) (hr : Draw d r) :
    (P.space b).Good r :=
  (h.good hd).congr (hr.eventually.mono fun _ ↦ funext)

theorem sheet_draw {r} (hg : g.RectRule) (hd : (t).High d) (hr : Draw d r) :
    U.w d ⊓ U.sheet I g = g.lift.val r :=
  (h.inf_sheet hg hd).trans
    ((Grid.Gauge.sound h.system hg).squares.congr (h.good hd) (hr.eventually.mono fun _ ↦ funext))

theorem sheet_rect {r} (hg : g.RectRule) (hd : (t).High d) (hr : Draw d r) (re : Grid.Rect r) :
    U.w d ⊓ U.sheet I g = g.val r :=
  (h.sheet_draw hg hd hr).trans
    ((Grid.Gauge.sound h.system hg).extends_rect (h.good_draw hd hr) re)

theorem eta_fold_rect {r} (hg : g.RectRule) (hd : (t).High d) (hr : Draw d r)
    (re : Grid.Rect r) {x : U.ambient I} (hx : x ∈ U.w d) :
    Lens.eta T.target.R _ x ∈ (U.fold I g).space ↔ x ∈ g.val r := by
  rw [eta_fold, ← h.sheet_rect hg hd hr re]
  exact ⟨fun he ↦ ⟨hx,he⟩, And.right⟩

theorem fold_le_full (hg : g.RectRule) :
    U.fold I g ≤ U.fold I U.full :=
  warp_mono (h.sheet_le_full hg)

theorem fold_mono (hg : g.RectRule) (hl : l.RectRule)
    (hle : ∀ {J} {d}, (P.space b).rectDomain J d → g.val d ≤ l.val d) :
    U.fold I g ≤ U.fold I l :=
  warp_mono (h.sheet_mono hg hl hle)

theorem fold_nil : U.fold I (.nil _) = ⊥ := by
  rw [fold,h.sheet_nil,warp_bot]

theorem fold_meet (hg : g.RectRule) (hl : l.RectRule) :
    U.fold I (g.meet l) = U.fold I g ⊓ U.fold I l := by
  rw [fold,fold,fold,h.sheet_meet hg hl,warp_inf]

theorem fold_join (hg : g.RectRule) (hl : l.RectRule) :
    U.fold I (g.join l) = U.fold I g ⊔ U.fold I l := by
  rw [fold,fold,fold,h.sheet_join hg hl,warp_sup]

theorem fold_image (hg : g.RectRule) (a : HZ) :
    U.fold I (g.image a) = (U.fold I g).map (U.spindle I a) := by
  rw [fold,fold,h.sheet_image hg,warp_map,spindle_val]

theorem fold_preimage (hg : g.RectRule) (a : HZ) :
    U.fold I (g.preimage a) = U.fold I U.full ⊓ (U.fold I g).comap (U.spindle I a) := by
  rw [fold,fold,fold,h.sheet_preimage hg,warp_inf,warp_comap,spindle_val]

theorem reading_fold :
    U.Reading ((DC.End.fRing _).comp (U.spindle I)) (fun g ↦ (U.fold I g).space) where
  mono hg hl hm := h.fold_mono hg hl hm
  meet hg hl := by rw [h.fold_meet hg hl]; rfl
  join hg hl := by rw [h.fold_join hg hl, DC.Sub.sup_space]
  image hg _ := by rw [h.fold_image hg]; rfl
  preimage hg _ := by rw [h.fold_preimage hg]; rfl

theorem fold_kernel {M : Type} [AddCommGroup M] [Module T.target.R M]
    (f : U.ambient I →ₗ[T.target.R] M) (a : HZ)
    (hk : ∀ d, (t).High d → U.w d ⊓ LinearMap.ker f = (U.w d).map (U.number I a)) :
    U.fold I U.full ⊓ DC.Sub.comap ⊥ (Lens.map f) =
      (U.fold I U.full).map (U.spindle I a) := by
  rw [fold, ← warp_bot, ← warp_comap, ← warp_inf, spindle_val, ← warp_map]
  exact congrArg warp (h.sheet_kernel _ a hk)

end Clear

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
