module
public import OAI.NumberTheory.BSD.Prob.Label.Proj
public import OAI.NumberTheory.BSD.C13.Change.Weight
public import OAI.NumberTheory.BSD.C13.Layout.View
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Vertical
public import OAI.NumberTheory.BSD.C07.Payload.Kit
public import OAI.NumberTheory.BSD.C12.BLex.Linear
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OrderDual

namespace OAI.NumberTheory.BSD.C13
open AC C07

variable [RFClosed]

/-- Joint module. -/
structure Joint (X : Case) {d : ℕ} {S : ArithSys} {G : PhaseGroup}
    (D : Kit S X.E G (Fin d)) where
  V (B : Box) (w : ℝ) : BLex (widthChart X.E (vScope X d)) S.A
  linear (B w) : (V B w).IsLinear S.k
  rate (B : Box) (w : ℝ) : Width →ₗ[ℝ] ℝ
  weighed (B w) : Weighed (vSplit X d) (V B w) (rate B w)
  rate_le (B w) : rate B w (lam X).sq ≤ B.band.upper
  diag (B : Box) (w : ℝ) {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    (V B w).eval (vWidth X a 0) ≅ᵦ D.pkt.slot (.diag a) B w
  res {B C : Box} (h : C ≤ B) (w : ℝ) : (V B w).Hom (V C w)
  srad (B : Box) (p : goodPrimes X.E) {w w' : ℝ} (h : w ≤ w') : (V B w).Hom (V B w')
  mask (B : Box) (w : ℝ) (s : Set (Z G)) : (V B w).gen.Hom (V B w).gen
  packet (B : Box) (w : ℝ) (i : Fin d) (g : Dyad) (r : ℝ) : (V B w).RCut
  diag_res {B C : Box} (h : C ≤ B) (w) {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    (diag C w ha).hom ∘ᵦ (res h w).eval (vWidth X a 0) =
      (D.pkt.R (.diag a)).res h w ∘ᵦ (diag B w ha).hom
  diag_srad (B p) {w w' : ℝ} (h : w ≤ w') {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    (diag B w' ha).hom ∘ᵦ (srad B p h).eval (vWidth X a 0) =
      (D.pkt.R (.diag a)).srad B p h ∘ᵦ (diag B w ha).hom
  diag_mask (B w) {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) {s} (hs : MeasurableSet s) :
    (diag B w ha).fiber.hom ∘ₒ (mask B w s).eval (vWidth X a 0) =
      ((D.mask (.diag a)).label B w).proj s ∘ₒ (diag B w ha).fiber.hom
  diag_packet (B w) {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (i g r) :
    (diag B w ha).fiber.hom.dmap (D.pkt.Y (.diag a) B w (.axis i) g r) =
      toDual ((packet B w i g r).eval (vWidth X a 0))
  cross_lift [BarePlace.EvalGap] (p : goodPrimes X.E) {t : ℝ} (ht : 0 < t)
      {B C : Box} (h : CrossSpec p t B C) (w : ℝ) :
    let v := (S.goodEnv X.E).place p
    let P := v.point t ht
    ∃ f : ((V B w).red P).Hom ((V C w).red P),
      ∀ {a : Fin d → ℚ} (ha : ∀ i, 0 < a i),
        let W := vWidth X a 0
        let cmp (B) : P.obj (D.pkt.slot (.diag a) B w) ⟶ₒ ((V B w).red P).eval W :=
          (V B w).compareEval P W ∘ₒ P.map (diag B w (a := a) ha).symm.hom
        f.eval W ∘ₒ cmp B =
          cmp C ∘ₒ v.wrapRKHom t _ _ ((D.pkt.R (.diag a)).cross v t B C w)

namespace Joint

variable {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup}
variable {D : Kit S X.E G (Fin d)}
variable (J : Joint X D)

theorem good (B : Box) (w : ℝ) {W} (h : (vSplit X d).pos W) :
    (J.V B w).Good W :=
  (J.weighed B w).good h

open Classical in
/-- Sub-box kernel. -/
def sub (B : Box) (w : ℝ) (C : Box) : (J.V B w).RCut :=
  if h : C ≤ B then (J.res h w).ker else ⊤

theorem sub_eq {B C : Box} (h : C ≤ B) (w : ℝ) :
    J.sub B w C = (J.res h w).ker :=
  dite_eq_left h

omit [RFClosed] in
private theorem dmap_ker {A : AC} {B C B' C' : A.Bundle}
    {e : B ≅ᵦ B'} {e' : C ≅ᵦ C'} {f : B ⟶ᵦ C} {g : B' ⟶ᵦ C'}
    (h : e'.hom ∘ᵦ f = g ∘ᵦ e.hom) :
    e.fiber.hom.dmap (toDual g.fiber.ker) = toDual f.fiber.ker := by
  change toDual (g ∘ᵦ e.hom).fiber.ker = _
  rw [← h, Bundle.Hom.comp_fiber, Obj.Hom.ker_comp,
    show e'.hom.fiber.ker = ⊥ from Obj.Hom.ker_eq_bot.mpr e'.fiber.injective]
  rfl

theorem diag_sub (B : Box) (w : ℝ) {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (C : Box) :
    (J.diag B w ha).fiber.hom.dmap ((D.pkt.R (.diag a)).slotCut B w C) =
      toDual ((J.sub B w C).eval (vWidth X a 0)) := by
  by_cases h : C ≤ B
  · rw [BDiag.slotCut_eq _ h, J.sub_eq h]
    exact dmap_ker (J.diag_res h w ha)
  · rw [BDiag.slotCut, dite_eq_right h, Obj.Hom.dmap_bot, sub, dite_eq_right h]
    rfl

/-- Compatibility with the vertical module on all marker variables. -/
structure Alignment (B : Box) (w : ℝ) where
  iso {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    (J.V B w).eval (vWidth X a 0) ≅ᵦ
      (D.act.slot B w (vView X d)).eval ((vView X d).wt a)
  naturality {a b : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
      {s} (hs : s ∈ marks X.E (vWidth X b 0 - vWidth X a 0)) :
    (iso hb).hom ∘ᵦ (J.V B w).act _ _ s =
      (D.act.slot B w (vView X d)).act _ _ s ∘ᵦ (iso ha).hom
  diag_eq {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    (J.diag B w ha).hom =
      ((D.act.vertMap (vView X d) a).rf.slot B w) ∘ᵦ (iso ha).hom

def Aligns : Prop := ∀ B w, Nonempty (J.Alignment B w)

end Joint
end OAI.NumberTheory.BSD.C13
