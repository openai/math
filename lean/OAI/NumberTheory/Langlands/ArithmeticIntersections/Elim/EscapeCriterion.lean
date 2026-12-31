module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Criterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
public import OAI.NumberTheory.Langlands.WireSys.Orthogonal

/-!
# Run as a trial in the optimization criterion

We separate off two inputs needed to build a Trial: narrow testing
and compatibility of optimal prefixes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable [Spectator.PriceAPI]
variable {O : Arith} {I : O.B → Type}

namespace Run

variable (x : Run I) {A : O.B}

abbrev price : Pricing (Symbols.trivial O.B) x.W :=
  x.H.price x.m.bundleT

abbrev Fits (p : x.W.pred A) :=
  Tile.Fits x.F x.plan (H := x.gen) x.seed p

def compat : x.W.Sub :=
  x.price.rational ⊓ ⨅ A, ⨅ i : I A, (⊤ : x.W.Sub).orth (x.seed i)
    ((x.W.semiflat_iff_semi_top _).mp (x.valid.flat i))

theorem mem_compat {p : x.W.pred A} : x.compat.mem p ↔ x.price.Rational p ∧ x.Fits p := by
  simp only [compat, WireSys.Sub.mem_inf, WireSys.Sub.mem_iInf]
  constructor
  · intro h
    refine ⟨h.1, fun B i => ?_⟩
    exact sub_eq_zero.mp ((x.W.discrepancy_comm ..).trans (h.2 B i).2)
  · intro h
    exact ⟨h.1, fun B i => ⟨trivial, (x.W.discrepancy_comm ..).trans (sub_eq_zero.mpr (h.2 B i))⟩⟩

theorem rational_seed (i : I A) : x.price.Rational (x.seed i) := by
  have e : x.price.degree ((Symbols.trivial O.B).base A) (x.seed i) = 0 := x.valid.clear i
  rw [Pricing.Rational, e]
  exact EReal.zero_ne_bot

theorem seed_mem (i : I A) : x.compat.mem (x.seed i) :=
  x.mem_compat.mpr ⟨x.rational_seed i, x.good.fits i⟩

end Run

/-- Inputs for treating runs as trials. -/
class Trust (O : Arith) : Prop where
  narrow {I : O.B → Type} (x : Run I) : NarrowTest x.price
  fits {I : O.B → Type} (x : Run I) {A} (a : (Symbols.trivial O.B).sym A)
    (J : CutTilt (x.W.pred A)) (h : J.Uses x.compat.mem) (t : ℝ) :
    x.Fits ((x.price.tilt a J).hn.ge t)

variable [Trust O]

/-- Trial for the optimization criterion. -/
def Run.trial (x : Run I) : Trial (Symbols.trivial O.B) I x.W where
  price := x.price
  compat := x.compat
  rational hp := (x.mem_compat.mp hp).1
  seed := x.seed
  seed_mem := x.seed_mem
  discrepancy_seed hp i := sub_eq_zero.mpr ((x.mem_compat.mp hp).2 _ i)
  hn_mem a J h t := x.mem_compat.mpr ⟨x.price.rational_hn_ge a J t, Trust.fits x a J h t⟩
  narrow := Trust.narrow x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
end
end

/-!
# Criterion for arithmetic elimination

Assume compactness and a conditioning principle in the zone. Then we
can escape from the spectator.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable [Spectator.PriceAPI]
variable {O : Arith} [Trust O] {I : O.B → Type}

namespace Zone

@[expose] section

/-- Runs in zone remain compact when constrained by reachability. -/
def Compact (Z : Zone O) : Prop :=
  ∀ {I : O.B → Type} (x : Run I)
    {ι : Type} (U : UFrame ι) [U.CI] (y : ι → Run I),
    (∀ i, Z (y i).toHub) → (∀ i, x.To (y i)) →
      ∃ w : Run I, Z w.toHub ∧ x.To w ∧
        Nonempty (Trial.Limit U (fun i => (y i).trial) w.trial)

/-- Conditioning in zone (all pivots). -/
def Condition (Z : Zone O) : Prop :=
  ∀ {I : O.B → Type} (x : Run I), Z x.toHub →
    ∀ {B} (b : Pivot x.trial B), ∃ d : b.Budget, ∀ s : Slab, 0 < b.mass s →
      ∃ y : Run I, Z y.toHub ∧ x.To y ∧ Nonempty (Pivot.Child d s y.trial)

end

variable [Full O] [Trimmed O] [Spectator.ModelAPI]

theorem exit_exists (r : Resources O)
    (x : Run I) (U : x.W.Sub) [U.sys.Complete] (hu : x.trial.Retains U) :
    ∃ k : Hub O, Nonempty (Exit x k) := by
  obtain ⟨v, hv⟩ := r.places
  obtain ⟨S, hf, ht, n, M, old⟩ := Spectator.ModelAPI.model v hv x.m x.strong x.H U hu.full
  have h {A} (i : I A) := (M.range (x.seed i)).mpr (hu.seed i)
  exact ⟨{ R := S, m := n, strong := M.strong }, ⟨{
    e := M.e
    d A p := (M.d A p).symm
    old := old
    seed i := (h i).choose
    eq i := (h i).choose_spec
  }⟩⟩

theorem escapes [Criterion] (r : Resources O) {Z : Zone O}
    (hc : Z.Compact) (hd : Z.Condition) : Escapes Z := by
  intro I x hx
  let Ω := {y : Run I // Z y.toHub ∧ x.To y}
  let T := fun y : Ω => y.val.trial
  have h : Optimizable T := {
    exists_trial := ⟨x, hx, Reach.start⟩
    mass_eq t t' A := (t.val.mass A).trans (t'.val.mass A).symm
    compact U _ t := by
      obtain ⟨w, zw, xw, hw⟩ := hc x U (fun j => (t j).val)
        (fun j => (t j).property.1) (fun j => (t j).property.2)
      exact ⟨⟨w, zw, xw⟩, hw⟩
    condition t _ b _ := by
      obtain ⟨d, h⟩ := hd t.val t.property.1 b
      refine ⟨d, fun s hs => ?_⟩
      obtain ⟨y, zy, ty, hy⟩ := h s hs
      exact ⟨⟨y, zy, t.property.2.trans ty⟩, hy⟩
  }
  obtain ⟨y, U, hcu, hu⟩ := Criterion.exists_full T h
  exact ⟨y.val, y.property.1, y.property.2, exit_exists r y.val U hu⟩

end Zone
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
