module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.StepBound

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Fulfills
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Flow quotients

Project through epimorphisms whose kernel is inside the static slot.
All such projected streams can be added as joint Jensen generators
and fulfill the projected targets; see `Flow.QuotientsAPI`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
variable {R : Arith} {p : Nat.Primes} {F : GField} {w : ℝ}

namespace Spindle

variable {s : Spindle R} {r : Request F}

/-- Projecting through part or all of the static slot. -/
structure Exit (s : Spindle R) (w : ℝ) (r : Request F) (Z : R.Bundle)
    (f : Mor (s.X w).obj Z.obj) : Prop where
  epic : f.Epic
  kernel : ((s.X w).map Z f).ker ≤ s.slot w F r.A

namespace Valid

variable {A K} (hs : s.Valid A K 1)
include hs

theorem rank_pos (hr : r.Fits p w) : 0 < (s.X w).rank := by
  rw [(hs.holds hr.width_pos.le).rank, one_mul]
  exact hr.width_pos

theorem target_good (hF : F ∈ K) (hr : r.Fits p w) :
    (s.target w p r).Good where
  anti k h _ _ _ _ huv :=
    ((hs.holds hr.width_pos.le).active hF).mono (hr.level_antitone k h huv)
  affine := by
    refine ⟨-(r.b * r.area), fun k h u hu => ?_⟩
    have W := (hs.holds hr.width_pos.le).active hF
    dsimp only [target, Request.mean]
    rw [W.slot_rank, one_mul, min_eq_right (hr.level_mass_lt k h hu.1).le,
      hr.level_mass k h hu.2]
    ring

theorem kernel_level {Z f} (ex : s.Exit w r Z f) (hF : F ∈ K) (hw : 0 ≤ w)
    (k h u) :
    ((s.X w).map Z f).ker ≤ (s.target w p r).level k h u :=
  ex.kernel.trans (((hs.holds hw).active hF).mono (show r.A ≤ r.level p k h u from by
    unfold Request.level; exact le_self_add))

theorem exit_pos {Z f} (ex : s.Exit w r Z f) (hF : F ∈ K) (hr : r.Fits p w) :
    0 < Z.rank := by
  have ha : r.A.mass < w :=
    lt_trans (lt_add_of_pos_right _ (mul_pos hr.base_pos hr.area_pos)) hr.slack
  let g := (s.X w).map Z f
  have W := (hs.holds hr.width_pos.le).active hF
  have h : (len R.G).sb g.ker < (s.X w).rank := by
    apply lt_of_le_of_lt ((len R.G).sb_mono ex.kernel)
    change R.rank _ < _
    rw [W.slot_rank, W.rank, min_eq_right ha.le, one_mul, one_mul]
    exact ha
  change _ < len R.G (s.X w).gen at h
  rw [← (len R.G).ker_add_rk g] at h
  exact lt_of_lt_of_le ((lt_add_iff_pos_right _).mp h) ((len R.G).rk_le_tgt g)

theorem step_rational (hw : 0 ≤ w) (hF : F ∈ K)
    {f : Profile F.G} (hf : f.Step) :
    (s.X w).Rational (s.slot w F f) :=
  let h := (hs.holds hw).active hF
  h.step_rational h.cheap.weakCheap hf

theorem exit_drop (hF : F ∈ K) (hr : r.Fits p w) :
    s.Exit w r ((s.X w).drop (s.slot w F r.A)) ((s.X w).dropProj _) :=
  ⟨(s.X w).dropProj_epic _,
    (hs.step_rational hr.width_pos.le hF hr.step).ker_dropGen.le⟩

end Valid
end Spindle

namespace Flow

variable [LMS.RevalueAPI.{0}] {B : Base} {s : Spindle B.R} {T : PlaceTower}

theorem Good.fulfills (hs : s.Valid B.pal Set.univ 1) {d : Flow B s} (hd : d.Good T)
    {e : (B.prime p).Eval} {ι} {r : Request F} (ok : Allowed B T w e ι r) :
    (d.stream w p ι r).Fulfills e ι r (s.target w p r) :=
  ⟨hs.rank_pos ok.fits, hs.target_good trivial ok.fits, hd.meets ok _⟩

local notation "K(" p ")" => Tilt p (Cp p)

inductive QuotGen (d : Flow B s) (T : PlaceTower) (p : Nat.Primes) (e : (B.prime p).Eval)
    (S : Study K(p)) (U : Set (BLine K(p))) :
    (A : Row B.R.B) → (K(p) → e.system A) → Prop where
  | play {w : ℝ} {F : GField} {ι} {r : Request F} {c : Cue p} {a} {Z} {f}
      (hU : S.Domain U) (ok : Allowed B T w e ι r)
      (ex : s.Exit w r Z f) (hz) (hc : c.Good S U a) :
      QuotGen d T p e S U _ (((d.stream w p ι r).push Z f).play e hz c)

/-- Marking by the quotient paths. -/
def quotients (d : Flow B s) (T : PlaceTower) : Marking B :=
  fun p e S U A => { x | QuotGen d T p e S U A x }

theorem quot_visible (d : Flow B s) {e} {ι} {r : Request F}
    (ok : Allowed B T w e ι r) {Z f} (ex : s.Exit w r Z f) (hz) (a) :
    ((d.stream w p ι r).push Z f).Visible e hz a (d.quotients T p e) := by
  intro _ _ hU _ hc
  exact QuotGen.play hU ok ex hz hc

/-- All quotient motion laws at one prime. -/
structure QuotLaw (d : Flow B s) (T : PlaceTower) (p : Nat.Primes) : Prop where
  add (m : Marking B) :
    Marking.JointAt (d.marking T ⊔ m) p →
    Marking.JointAt (d.quotients T ⊔ m) p
  fulfills {F : GField} {w : ℝ} {e : (B.prime p).Eval} {ι} {r : Request F}
      (ok : Allowed B T w e ι r) {Z f} (ex : s.Exit w r Z f) :
    ((d.stream w p ι r).push Z f).Fulfills e ι r ((s.target w p r).push Z f)

end Flow

namespace Flow

class QuotientsAPI : Prop where
  quotLaw [LMS.RevalueAPI.{0}] {B : Base} [Full B.R] {s : Spindle B.R} {T}
    {d : Flow B s} {p : Nat.Primes} :
    s.Valid B.pal Set.univ 1 → d.Good T → (d.marking T).JointAt p → d.QuotLaw T p

export QuotientsAPI (quotLaw)

theorem add_quotients [LMS.RevalueAPI.{0}] [QuotientsAPI]
    {B : Base} [Full B.R] {s : Spindle B.R} {d : Flow B s} {T}
    (hs : s.Valid B.pal Set.univ 1) (hd : d.Good T)
    {m : Marking B} (h : Marking.Joint (d.marking T ⊔ m)) :
    Marking.Joint (d.quotients T ⊔ m) :=
  fun p => (quotLaw hs hd (h.mono le_sup_left p)).add m (h p)

end Flow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
