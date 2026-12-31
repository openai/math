module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Relay
import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.Jensen
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Tickets from a relay

Validity, solar, splice and pay moves.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Relay

open Analysis.Langlands

open Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {L : Layer R D}
variable {A : Relay R D} {w : D.X → R.M.Space}
variable (W : A.Walk w) (H : A.Light L)
variable {s : Slot L}

/-- A claim of a certain value through edits and tolls. -/
def Claim (g : Age R.G) (m : A.Edit) (X : A.Sample → ℝ) (prize : ℝ) : Prop :=
  ∃ r, A.Earn g m r ∧
    Lower A.U (fun i => r i - W.shift g i + A.collect g X i) prize

/-- Witness for a valid ticket. -/
structure Witness (g : Age R.G) (t : Ticket s) (m : A.Edit) (X : A.Sample → ℝ) : Prop where
  claim : Claim W g m X t.prize
  inks (i : s.Place) : (H.b i).band.Inks (A.age g) m
  stamp (i : s.Place) : (H.b i).band.Stamped (A.age g) m (H.b i).m (t.st i)
  read (i : s.Place) : (H.b i).m.Read X (t.toll i)

def valid (c : ℝ) (t : Ticket s) : Prop := ∃ m X, Witness W H (c • s.f) t m X

theorem witness {c prize : ℝ} {m X} (hc : Claim W (c • s.f) m X prize)
    (hm : ∀ i : s.Place, (H.b i).band.Inks (A.age (c • s.f)) m)
    (hX : ∀ i : s.Place, Guarded (H.b i).l X) :
    ∃ t : Ticket s, Witness W H (c • s.f) t m X ∧ t.prize = prize := by
  choose f hf using fun i => (hm i).stamp (H.b i).normal
  exact ⟨⟨prize, fun i => (H.b i).m.e X, f⟩, ⟨hc, hm, hf,
    fun i => (H.b i).m.read (hX i)⟩, rfl⟩

variable {c : ℝ}

theorem paper (s : Slot L) (hc : 0 < c) : Paper R.M (c • s.f) :=
  Paper.smul ⟨s.tile.nonneg, s.tile.compact, s.tile.continuous, s.tile.test⟩ hc.le

variable (A)

/-- Solar edit. -/
def sun (g : Age R.G) (x : A.Lift) : A.Edit :=
  fun r => (A.B r.1).solar g (x r.1) r.2

def mid (m n : A.Edit) : A.Edit := fun r => interp (m r) (n r) (1/2)

/-- Savings as a function on samples. -/
def defect (g : Age R.G) (m n : A.Edit) (r : A.Sample) :=
  ((A.B r.1).P r.2).defect (A.age g r) (m r) (n r)

def save (g : Age R.G) (m n : A.Edit) (r : A.Sample) :=
  R.M.r g (A.label r) * A.defect g m n r

variable {A} {g : Age R.G}

theorem Earn.mid {m n r t} (hm : A.Earn g m r) (hn : A.Earn g n t) (hg : Paper R.M g) :
    A.Earn g (A.mid m n) (fun i => (r i + t i)/2 + A.collect g (A.save g m n) i) :=
  (hm.and hn).mono fun i p => (A.law i).mid hg p.1 p.2

theorem sun_claim (hg : Paper R.M g) {x} (hx : x ∈ D.d.dom) :
    Claim W g (A.sun g (W.lift x)) 0 (R.fare w g x) := by
  refine ⟨_, (W.mem hx).mono (fun i hi => (A.law i).solar hg _ hi), ?_⟩
  have h := W.intercept.add (Lower.of_tendsto (W.fare g hx))
  rw [zero_add] at h
  refine h.congr (.of_forall fun i => ?_)
  have z : A.collect g 0 i = 0 := map_zero ((A.B i).pay g)
  simp only [z, add_zero, add_sub_assoc]

theorem solar (s : Slot L) {x} (hc : 0 < c) (hx : x ∈ D.d.dom) :
    ∃ t : Ticket s, valid W H c t ∧ t.prize = R.fare w (c • s.f) x ∧
      t.toll = 0 ∧ ∀ i, (t.st i).γ x = 0 := by
  obtain ⟨t,ht,hp⟩ := witness W H (sun_claim W (paper s hc) hx)
    (fun i => Band.sun_inks ((H.b i).pos hc) ((H.b i).here (W.here x)))
    (fun _ => .const 0)
  refine ⟨t, ⟨_, _, ht⟩, hp, funext fun i => (ht.read i).unique (H.b i).m.zero,
    fun i => ?_⟩
  exact Band.Stamped.sun ((H.b i).pos hc) (ht.stamp i) ((H.b i).here (W.here x))

theorem pay (s : Slot L) {x y} {B : ℝ}
    (hc : 0 < c) (hx : x ∈ D.d.dom) (hy : y ∈ D.d.dom) (hB : 0 ≤ B)
    (hr : ∀ z, s.f z ≠ 0 → -B ≤ R.M.r (c • s.f) z) :
    let z := interp x y (1/2)
    ∃ t : Ticket s, valid W H c t ∧
      t.prize = (R.fare w (c • s.f) x + R.fare w (c • s.f) y)/2 -
        B * (D.d.h z - (D.d.h x + D.d.h y)/2) ∧
      ∀ i, t.toll i = -B * (t.st i).γ z := by
  intro z
  let f := c • s.f
  have hf : Paper R.M f := paper s hc
  let m := A.sun f (W.lift x)
  let n := A.sun f (W.lift y)
  let z' : A.Lift := fun i => interp (W.lift x i) (W.lift y i) (1/2)
  let T (r : A.Sample) :=
    -B * ((A.B r.1).P r.2).Γ (A.age f r) (A.mid m n r) (z' r.1)
  have hclaim : Claim W f (A.mid m n) T
      ((R.fare w f x + R.fare w f y)/2 + B * ((D.d.h x + D.d.h y)/2 - D.d.h z)) := by
    obtain ⟨_, hx₁, hx₂⟩ := sun_claim W hf hx
    obtain ⟨_, hy₁, hy₂⟩ := sun_claim W hf hy
    refine ⟨_, hx₁.mid hy₁ hf, ?_⟩
    refine (((hx₂.add hy₂).half).add ((W.gap hx hy).const_mul hB)).mono ?_
    filter_upwards [W.mem hx, W.mem hy] with i hx' hy'
    have h : -B * ((A.B i).d.h (z' i) -
        ((A.B i).d.h (W.lift x i) + (A.B i).d.h (W.lift y i))/2) ≤
        A.collect f (A.save f m n) i + A.collect f T i :=
      (A.law i).pay hf hx' hy' hB (fun z hz => hr z (right_ne_zero_of_mul (show c * _ ≠ 0 from hz)))
    have hu : A.collect f 0 i = 0 := map_zero ((A.B i).pay f)
    dsimp only [z', m, n] at h
    simp only [hu]
    linear_combination h
  have hz (i : s.Place) := (H.b i).here (W.mid x y)
  have ink (i : s.Place) : (H.b i).band.Inks (A.age f) (A.mid m n) :=
    (Band.sun_inks ((H.b i).pos hc) ((H.b i).here (W.here x))).mid
      (Band.sun_inks ((H.b i).pos hc) ((H.b i).here (W.here y)))
  obtain ⟨t,ht,hp⟩ := witness W H hclaim ink
    (fun i => ((ink i).gamma (hz i)).const_mul (-B))
  exact ⟨t, ⟨_, _, ht⟩, hp.trans (by dsimp only [f]; ring),
    fun i => (ht.read i).unique (((ht.stamp i).gamma (hz i)).const_mul (-B))⟩


theorem Claim.mid {m n X Y r t}
    (hx : Claim W g m X r) (hy : Claim W g n Y t) (hg : Paper R.M g) :
    Claim W g (A.mid m n) (fun p => (X p + Y p)/2 - A.save g m n p) ((r+t)/2) := by
  obtain ⟨_, hx, hx'⟩ := hx
  obtain ⟨_, hy, hy'⟩ := hy
  refine ⟨_, hx.mid hy hg, ?_⟩
  refine (hx'.add hy').half.congr (.of_forall fun i => ?_)
  have e :
      A.collect g (fun p => (X p + Y p)/2 - A.save g m n p) i =
        (A.collect g X i + A.collect g Y i)/2 - A.collect g (A.save g m n) i := by
    unfold collect
    gather_meter
  simp only [e]
  ring

theorem splice {t u : Ticket s}
    (hc : 0 < c) (ht : valid W H c t) (hu : valid W H c u) :
    ∃ v : Ticket s, valid W H c v ∧ v.prize = (t.prize + u.prize)/2 ∧
      ∀ i, ∃ d : ℝ, 0 ≤ d ∧
        v.toll i = (t.toll i + u.toll i)/2 - R.M.r (c • s.f) i.z * d ∧
        ∀ x y, s.pane.Preserves (c • s.f) x y →
          let z := interp x y (1/2)
          (v.st i).η z ≤ ((t.st i).η x + (u.st i).η y)/2 ∧
          (v.st i).γ z + d ≤ ((t.st i).γ x + (u.st i).γ y)/2 +
            ((t.st i).η x + (u.st i).η y) * dist x y := by
  obtain ⟨m,X,ht⟩ := ht
  obtain ⟨n,Y,hu⟩ := hu
  have hd (i) := (H.b i).m.read ((ht.inks i).defect (hu.inks i))
  have hv (i) :=
    (((ht.read i).add (hu.read i)).div_const 2).sub
      (((H.b i).loc (R.M.continuous_r (c • s.f))).scale (hd i))
  obtain ⟨v,hv',hp⟩ := witness W H (Claim.mid W ht.claim hu.claim (paper s hc))
    (fun i => (ht.inks i).mid (hu.inks i))
    (fun i => (hv i).guard)
  refine ⟨v, ⟨_, _, hv'⟩, hp, fun i =>
    ⟨_, (hd i).nonneg (.of_forall fun r => ((A.B r.1).P r.2).defect_nonneg ..),
      (hv'.read i).unique (hv i), fun x y h =>
        Band.splice (ht.inks i) (hu.inks i) (H.b i).normal (ht.stamp i) (hu.stamp i) (hv'.stamp i)
          ((H.b i).here (A.here x)) ((H.b i).here (A.here y)) (H.iso hc h i)⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.SR.Relay
