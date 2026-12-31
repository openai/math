module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Trial passage

This file: claim `TrialTransfer` and deduction of full flow
persistence from it. See also assembly via capped trials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter

section
variable [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I} {A : I → Base}
  {B : Base} (r : Base.Relay U A B) (m : ∀ i, Marking (A i))

/-- The largest marking lifted from a family along a relay. -/
def smoke : Marking B :=
  fun p e S V _ => {u | S.Domain V → ∀ s : (r.prime p).Sample e,
    s.flue.Lift V (fun j => m j.1 p j.2 S V) u}

theorem smoke_iff {b : Marking B} :
    Marking.Lifts r m b ↔ b ≤ smoke r m := by
  constructor
  · intro h p e S V _ _ hx hV s
    exact h p s hV hx
  · intro h p e s S V hV _ _ hx
    exact h p e S V _ hx hV s

theorem smoke_joint [Marking.TransportAPI] [∀ i, Full (A i).R] [Full B.R]
    (hm : ∀ᶠ i in U.f, (m i).Joint) :
    (smoke r m).Joint :=
  ((smoke_iff r m).mpr le_rfl).joint hm

end

/-- Passage for trials on a hub with expanding scopes and decreasing fees.
Needs no assumption that markings are jointly valid.
All registers must have positive rank (to use them as rows). -/
class TrialTransfer : Prop where
  trial [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R] [∀ i, (A i).Regular] [B.Regular]
    {r : Base.Relay U A B} {T T'} (path : r.Paths T T')
    {K} (reach : Palettes.Reaches r.p (fun i => (A i).pal) K B.pal Set.univ)
    {w} {x : ∀ i, Hub (A i).R} {y : Hub B.R}
    (pos : ∀ i, 0 < (x i).X.rank)
    (ok : ∀ᶠ i in U.f, (x i).Works (A i).pal (K i) 1 w)
    {b} (trace : Hub.Trace r.p x y Set.univ b)
    {p : Nat.Primes} {F : GField} {ι : F →+* Cp p}
    {c : Request F} (fit : c.Fits p w) (loc : c.Local ι)
    {m : ∀ i, Marking (A i)} {Y : ∀ i, Stream p ((A i).prime p) (x i).X}
    (good : ∀ a ε, 0 < ε → ∀ᶠ i in U.f, (Y i).Trial (m i) (T i) ι c ((x i).target p c) a ε)
    (a : Scope) : (Stream.along (r.prime p) b Y).Trial (smoke r m) T' ι c (y.target p c) a 0

namespace Flow

variable [LMS.RevalueAPI.{0}] {B : Base} {s : Spindle B.R}

def Exact (d : Flow B s) (m : Marking B) (T : PlaceTower) : Prop :=
  ∀ ⦃p : Nat.Primes⦄ ⦃F : GField⦄ ⦃ι : F →+* Cp p⦄
    ⦃c : Request F⦄ ⦃w : ℝ⦄, c.Fits p w → c.Local ι →
    ∀ a, (d.stream w p ι c).Trial m T ι c (s.target w p c) a 0

variable {d : Flow B s} {m : Marking B} {T : PlaceTower}

theorem exact_of_good (hs : s.Valid B.pal Set.univ 1) (hd : d.Good T) :
    d.Exact (d.marking T) T := by
  intro p F ι c w fit loc a
  have pos : 0 < (s.X w).rank := (hs.holds fit.width_pos.le).rank.symm ▸
    (mul_pos zero_lt_one fit.width_pos)
  refine ⟨pos, fun h => hd.meets ⟨h,fit,loc⟩ pos a, fun h => ?_⟩
  exact d.visible ⟨h,fit,loc⟩ pos a

theorem Exact.good (h : d.Exact m T) : d.Good T where
  meets ok _ a := (h ok.fits ok.uniform a).meets ok.match_path

theorem Exact.marking_le (h : d.Exact m T) : d.marking T ≤ m :=
  Flow.marking_le (fun ok _ a => (h ok.fits ok.uniform a).visible ok.match_path)

theorem exact_exists (h :
    ∀ (p : Nat.Primes) (F : GField) (ι : F →+* Cp p)
      (c : Request F) (w : ℝ), c.Fits p w → c.Local ι →
      ∃ Y : Stream p (B.prime p) (s.X w), ∀ a,
        Y.Trial m T ι c (s.target w p c) a 0) :
    ∃ d : Flow B s, d.Exact m T := by
  classical
  let d : Flow B s := ⟨fun w p F ι c =>
    if ok : c.Fits p w ∧ c.Local ι then (h p F ι c w ok.1 ok.2).choose else default⟩
  refine ⟨d, ?_⟩
  intro p F ι c w fit loc a
  simpa only [d, dite_eq_left (And.intro fit loc)] using (h p F ι c w fit loc).choose_spec a

end Flow

open Flow in
theorem relayAPI [TrialTransfer] [HaveCanSpec] : Flow.RelayAPI where
  persists r k d T T' path hs hd := by
    have h : (along r k d).Exact (smoke r (fun i => (d i).marking (T i))) T' := by
      intro p F ι c w fit loc a
      simp only [along, dite_eq_left fit.width_pos.le]
      refine TrialTransfer.trial path (Palettes.reaches r) ?_ ?_ (k.trace fit.width_pos.le) fit loc ?_ a
      · exact fun i => (exact_of_good (hs i) (hd i) fit loc a).pos
      · exact Eventually.of_forall fun i => (hs i).holds fit.width_pos.le
      · intro b ε he
        exact Eventually.of_forall fun i =>
          (exact_of_good (hs i) (hd i) fit loc b).mono le_rfl he.le le_rfl
    exact ⟨h.good, (smoke_iff ..).mpr h.marking_le⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
