module
public import OAI.NumberTheory.EllipticRank.Flux.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Seat
variable (a : p.Seat)

/-- Spill for one guard. -/
def leak (i : p.guards) (U : a.X.Sub) : z.G.R :=
  spill (a.guardMap i) U

/-- Cut pulled back through a tube after duplication. -/
def test (j : p.tests) (U : a.X.Sub) : (a.src j).Sub :=
  (a.tube j).preimage (U.pow p.K)

/-- Test price on a seat (on decks, definitionally `Request.price`). -/
def price (j : p.tests) (U : a.X.Sub) : z.G.R :=
  charge m (a.test j ⊥) - charge m (a.test j U) - p.rate j * U.dim

@[legal] theorem legal_leak : Legal (@leak z _ m p) := by unfold leak; legal
@[legal] theorem legal_test : Legal (@test z _ m p) := by unfold test; legal
@[legal] theorem legal_price : Legal (@price z _ m p) := by unfold price; legal

@[simp] theorem leak_bot (i) : a.leak i ⊥ = 0 := by simp [leak,spill]
@[simp] theorem leak_top (i) : a.leak i ⊤ = 0 := by simp [leak,spill]
theorem leak_nonneg (i) (U) : 0 ≤ a.leak i U := HX.Obj.Sub.leak_nonneg ..

@[simp] theorem test_bot (j) : a.test j ⊥ = (a.tube j).ker := by
  simp [test]
@[simp] theorem test_top (j) : a.test j ⊤ = ⊤ := by
  simp [test,HX.Obj.Sub.pow_top]

@[simp] theorem price_bot (j) : a.price j ⊥ = 0 := by simp [price]

theorem price_top (j) :
    a.price j ⊤ = charge m (a.test j ⊥) - p.rate j * a.X.dim := by
  rw [price,test_top,(a.bare_src j).charge_top,sub_zero,HX.Obj.Sub.dim_top]

end Seat

/-- The pullbacks of `test` carry splices to splices along a clean lift,
  using tube surjectivity. -/
theorem score_price (j : p.tests) : Score (p := p) fun a => a.price j where
  legal := by legal
  bot a := a.price_bot j
  splice {a b f} h U V := by
    obtain ⟨g,hg,e⟩ := h.lift j
    have l : a.test j (U ⊓ f.preimage V) =
        a.test j U ⊓ g.preimage (b.test j V) := by
      unfold Seat.test
      rw [HX.Obj.Sub.pow_inf, ←Hom.pow_preimage,Hom.preimage_inf,
        ← Hom.preimage_comp,e,Hom.preimage_comp]
    have k : (f.pow p.K).image (U.pow p.K) =
        (b.tube j).image (g.image (a.test j U)) := by
      rw [←Hom.image_comp,←e,Hom.image_comp,Seat.test,(a.epi j).image_preimage]
    have r : b.test j (f.image U ⊔ V) =
        g.image (a.test j U) ⊔ b.test j V := by
      rw [sup_comm,Seat.test,HX.Obj.Sub.pow_sup,← Hom.pow_image,k,
        Hom.preimage_sup_image,sup_comm]
      rfl
    unfold Seat.price
    rw [l,r]
    have d := congrArg (fun s => p.rate j * s) (f.splice_dim U V)
    linarith [hg.splice (a.test j U) (b.test j V)]

namespace Seat
variable (a : p.Seat)

private def widen (i : p.guards) (U : a.X.Sub) := (a.guardMap i).image U ⊔ U

private theorem widen_mono (i) {U V} (h : U ≤ V) : a.widen i U ≤ a.widen i V :=
  sup_le_sup ((a.guardMap i).image_mono h) h

private theorem widen_sup (i) (U V) : a.widen i (U ⊔ V) = a.widen i U ⊔ a.widen i V := by
  unfold widen
  rw [Hom.image_sup]
  ac_rfl

private theorem leak_eq (i) (U) : a.leak i U = (a.widen i U).dim - U.dim :=
  HX.Obj.Sub.leak_eq ..

end Seat

/-- Negative spill is a score: widening after splicing is contained
  in splicing after widening. -/
theorem score_leak (i : p.guards) : Score (p := p) fun a U => -a.leak i U where
  legal := by legal
  bot _ := by simp
  splice {a b f} h U V := by
    have e (T) : f.image (a.widen i T) = b.widen i (f.image T) := by
      unfold Seat.widen
      rw [Hom.image_sup,← Hom.image_comp,h.guards,Hom.image_comp]
    have l : a.widen i (U ⊓ f.preimage V) ≤ a.widen i U ⊓ f.preimage (b.widen i V) := by
      refine le_inf (a.widen_mono i inf_le_left) ?_
      rw [← Hom.image_le,e]
      exact b.widen_mono i (Hom.image_le.mpr inf_le_right)
    simp only [Seat.leak_eq,Seat.widen_sup,←e]
    linarith [HX.Obj.Sub.dim_mono l,
      f.splice_dim U V, f.splice_dim (a.widen i U) (b.widen i V)]
