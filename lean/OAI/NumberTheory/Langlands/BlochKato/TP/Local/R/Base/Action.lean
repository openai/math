module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RBase

/-!
# Duets on a slot and on its sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


lemma x_seen (n d) (ht : 0 ≤ t) :
    (B.F n).Seen (B.tick a.x) (B.cuts a e t) d :=
  (B.F n).seen_insert _ ht

lemma y_seen (he : Fray e) (n d) (ht : 0 ≤ t) :
    (B.F n).Seen (B.tick a.y) (B.cuts a e t) d :=
  Fabric.CoTimer.cap_seen (B.xy _ a he) d t ht

def act (he : Fray e) (n d) (ht : 0 ≤ t) : Duet p →+* End (B.slot a e n t d) :=
  Double.pair _ _ ((B.g.clock n).comm a.x a.y (B.x_seen a _ _ ht) (B.y_seen a he _ _ ht))


variable (he : Fray e) (n d) (ht : 0 ≤ t)

def op (he : Fray e) (n d) (ht : 0 ≤ t) : Duet p →+* Module.End B.E.R (B.H a e n t d) :=
  (End.cyclesRing _ _).comp (B.act a he n d ht)

@[simp] lemma act_L (r) : B.act a he n d ht (Duet.L r) =
    (B.g.lit n a.x).act (B.x_seen a n d ht) r :=
  Double.pair_left ..

@[simp] lemma act_R (r) : B.act a he n d ht (Duet.R r) =
    (B.g.lit n a.y).act (B.y_seen a he n d ht) r :=
  Double.pair_right ..

lemma op_def (r) : B.op a he n d ht r = (B.act a he n d ht r).cycles 0 := rfl

variable {n d}

lemma op_to (hf : Fray f) (hs : 0 ≤ s)
    (h : (B.F n).To (B.cuts a e t) d (B.cuts a f s) d') (le : d ≤ d') (r z) :
    h.map.cycles 0 (B.op a he n d ht r z) =
      B.op a hf n d' hs r (h.map.cycles 0 z) := by
  induction r using Double.induction generalizing z with
  | left r =>
    rw [op_def, op_def, act_L, act_L]
    exact Subtype.ext ((B.g.lit _ _).natural _ _ le h r z.val)
  | right r =>
    rw [op_def, op_def, act_R, act_R]
    exact Subtype.ext ((B.g.lit _ _).natural _ _ le h r z.val)
  | add _ _ h g => simp [h,g]
  | mul _ _ h g => simp [h,g]

abbrev coeff (e) (t) (d) (r : digit p n →+ digit p m) :
    B.H a e n t d →ₗ[B.E.R] B.H a e m t d :=
  (B.S.spools.slot r (B.cuts a e t) d).cycles 0

lemma op_coeff (d) (r : digit p n →+ digit p m) (u z) :
    B.coeff a e t d r (B.op a he n d ht u z) =
      B.op a he m d ht u (B.coeff a e t d r z) := by
  induction u using Double.induction generalizing z with
  | left u =>
    rw [op_def, op_def, act_L, act_L]
    exact Subtype.ext (B.natural r _ _ _ u z.val)
  | right u =>
    rw [op_def, op_def, act_R, act_R]
    exact Subtype.ext (B.natural r _ _ _ u z.val)
  | add _ _ h g => simp [h,g]
  | mul _ _ h g => simp [h,g]

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
