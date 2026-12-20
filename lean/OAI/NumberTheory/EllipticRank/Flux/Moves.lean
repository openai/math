module
public import OAI.NumberTheory.EllipticRank.Flux.Seat
public import OAI.NumberTheory.EllipticRank.HX.SpellMatrix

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

scoped instance small_top {G : Scale} (K : NSA.Obj.{0}) [h : G.Small K] :
    (⊤ : Obs G).q.Small K := h

namespace Seat
variable (a : p.Seat)

/-- One coordinate of a tube. -/
def atKey (j : p.tests) (k : p.K) : a.src j ⟶ₕ a.X :=
  (Hom.eval _ k).comp (a.tube j)

theorem atKey_pow (j : p.tests) (k : p.K) :
    (a.pow I).atKey j k = (a.atKey j k).pow I := by
  ext
  simp (disch := licit) [atKey,pow,tubePow]

end Seat

theorem compatible_lift {a b : p.Seat} {j : p.tests} {f : a.X ⟶ₕ b.X}
    {g : a.src j ⟶ₕ b.src j}
    (e : ∀ k, f.comp (a.atKey j k) = (b.atKey j k).comp g) :
    (f.pow p.K).comp (a.tube j) = (b.tube j).comp g := by
  ext x k
  simp
  simpa (disch := licit) [Seat.atKey] using
    congrArg (fun h : _ ⟶ₕ _ => h x) (e k)

namespace Moves
variable (a : p.Seat)

theorem eval (i : I) : Moves (a.pow I) a (Hom.eval _ i) where
  clean := .spell (.eval ..) (a.pow I).bare a.bare
  guards j := by ext; simp (disch := licit) [Seat.pow]
  lift j :=
    ⟨Hom.eval _ i, .spell (.eval ..) ((a.pow I).bare_src j) (a.bare_src j),
      compatible_lift fun k => by
        rw [Seat.atKey_pow]
        ext; simp (disch := licit)⟩

theorem single (i : I) : Moves a (a.pow I) (Hom.single (fun _ => a.X) i) where
  clean := .spell (.single ..) a.bare (a.pow I).bare
  guards j := by
    ext x
    simp [Seat.pow,Hom.pow_single]
  lift j :=
    ⟨Hom.single (fun _ => a.src j) i, .spell (.single ..) (a.bare_src j) ((a.pow I).bare_src j),
      compatible_lift fun k => by
        rw [Seat.atKey_pow]
        ext x
        simp [Hom.pow_single]⟩

/-- Integer matrix actions are moves: spelled (so clean); lift to
  tube sources via the same matrix. -/
theorem actZ {D : Scale} [D.Small I] [D.Small J] (h : D ≤ z.G) (F : D.MatZ I J) :
    Moves (a.pow J) (a.pow I) (Hom.actZ h a.X F) where
  clean := .spell (.actZ ..) (a.pow J).bare (a.pow I).bare
  guards i := (Hom.actZ_natural h (a.guardMap i) F).symm
  lift j :=
    ⟨Hom.actZ h (a.src j) F,
      .spell (.actZ ..) ((a.pow J).bare_src j) ((a.pow I).bare_src j),
      compatible_lift fun k => by rw [Seat.atKey_pow,Seat.atKey_pow,Hom.actZ_natural]⟩

theorem add {b c : p.Seat} {f g : b.X ⟶ₕ c.X} (h : Moves b c f) (k : Moves b c g) :
    Moves b c (f+g) where
  clean := h.clean.add k.clean b.bare c.bare
  guards i := calc
    _ = f.comp (b.guardMap i) + g.comp (b.guardMap i) := by ext; simp
    _ = _ := by rw [h.guards,k.guards]; ext; simp
  lift j := by
    obtain ⟨_,hf,ef⟩ := h.lift j
    obtain ⟨_,hg,eg⟩ := k.lift j
    refine ⟨_,hf.add hg (b.bare_src j) (c.bare_src j),?_⟩
    rw [Hom.pow_add]
    calc
      _ = (f.pow p.K).comp (b.tube j) + (g.pow p.K).comp (b.tube j) := by ext; simp
      _ = _ := by rw [ef,eg]; ext; simp
