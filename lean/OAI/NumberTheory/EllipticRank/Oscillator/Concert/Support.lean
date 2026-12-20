module
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Wave

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

open Radio

@[internal] def venue (f : Pen) (X : Packet E ⟶ᵢ B) :
    Read E (B ×ᵢ (HFin slips ⟶ᵢ Coin)) :=
  ★(fun z => (X z.1,fun i => f (z.2 i)))

theorem venue_wide {f : Pen} (b : Broad f) (x : WideArrow X) :
    WideArrow (venue f X) := by brief

theorem venue_ind (ind : hIndep X Y) :
    hIndep (venue leftPen X) (venue rightPen Y) := by
  have j : hIndep leftPen rightPen := by
    standardize
    exact Indep.fst_snd.of (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e)
  standardize with ind j
  exact ind.box (j.iid _)

theorem Keyed.coupon {K} (h : Keyed X K) (f : Pen) (j) :
    hFactors (coupons (pen f K) j) (venue f X) := by
  standardize with h
  intro a b e
  obtain ⟨r,s⟩ := Prod.mk.inj e
  simp only [Booking.ink,h r]
  split
  · rw [congrFun s]
  · rfl

theorem Hears.wave (h : Hears d k X) (f : Pen) :
    ReadsOnly (wave d f k) (venue f X) := by
  intro j _
  rw [wave_eq,slot,track_eq]
  suffices ∀ i, i < 2^d → ∀ n, hFactors (lens (samples (pen f (k i)) n)) (venue f X)
    from this _ (lo_lt ..) _
  intro i hi n
  have p := (h i hi).coupon f (2^(spool-snip)*n)
  standardize with p; exact fun _ _ e => congrArg _ (p e)
