module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Manifest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Taps
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

/-!
# Silencing the pie gap

The ratio obtained in the finite pie estimate is small enough, even
accounting for weights and summing over a batch, that the error vanishes
in transfer. Here we assume the scaled volume bound as a limit encapsulated
by `Line.quiet`. Thus the gap errors tap into the denominator at the
corresponding slot.

Initial part of realizing predictions (see `Studio.Fabric.Album`, MUL.Promulgate),
also used separately at wind windows to establish the resonance law.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Lens
open scoped ENNReal _root_.Topology

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T} {R : Rates K}

/-- The signed readings of this raw system (canonical weight). -/
@[instance_reducible] def letters (h : U.OK) (n : ℕ) : Signed P (E n) where
  A := U.M n
  W := U.X n
  t := ⟨b,b,U.c n,h.pos,by simp,h.nonneg n⟩

/-- Row-wise conditions, including the volume estimate needed to absorb
the loss. -/
structure Line (U : Raw P b T) (I : ℕ → Type) (R : Rates K) : Prop extends U.OK where
  signed (n) : (letters toOK n).OK R.catalog.pulse
  test : TestAPI K
  glue : Light.MatchAPI R
  finiteI (n) : Finite (I n)
  quiet (t : HD I K) : (P.hbar I b).High t →
    Tendsto (fun n =>
      s n * ∑ᶠ i, ENNReal.ofReal (blur n) * (E n).length (U.X n (reps t n i)))
      uf.f (𝓝 0)

namespace Line

variable (l : Line U I R)

abbrev pen (n) := letters l.toOK n

include l in
private theorem absorb {t : HD I K} (ht : (P.hbar I b).High t)
    {A B : ∀ n, I n → Submodule (E n).R (U.M n)}
    (k : ∀ᶠ n in uf.f, ∀ i, (E n).h (A n i : Set (U.M n)) (B n i) ≤
      ENNReal.ofReal (blur n) * (E n).length (U.X n (reps t n i))) :
    U.take A ≤ U.take B := by
  let : ∀ n, Finite (I n) := l.finiteI
  let : ∀ n, Fintype (I n) := fun n => Fintype.ofFinite (I n)
  refine (T.lane_le_iff ..).mpr ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (l.quiet t ht)
  · exact Eventually.of_forall fun _ => zero_le
  · refine k.mono fun _ h => ?_
    rw [finsum_eq_sum_of_fintype]
    exact mul_le_mul_right (Finset.sum_le_sum fun i _ => h i) _

end Line

namespace Entry

variable (p : Entry I K)

local notation "hw" => P.hbar I b

/-- Both marked poles clear the bill. -/
def ClearBill (a b : HP I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i,
    reps a n i ⊓ (p.brush.c n i).bill false = 0 ∧
    reps b n i ⊓ (p.brush.c n i).bill true = 0

variable (P b)

/-- High with both axes wide enough to absorb the slack.
We use base widths here; cofinally attainable since the slack is QP. -/
structure Spacious (a c : HP I K) (t : HD I K) : Prop where
  high : (hw).High t
  room : ∀ᶠ n in uf.f, ∀ i,
    let r := Light.Film.slack (p.brush.c n i) (reps a n i) (reps c n i)
    1 + r < (P.bed b).w (reps t n i) p.x ∧ 1 + r < (P.bed b).w (reps t n i) p.y

variable {P b}

/-- Row-wise error: belongs to the bad kernel. -/
def Spoiled (l : Line U I R) (a c : HP I K) (t : HD I K) (z : U.ambient I) : Prop :=
  ∀ᶠ ω in T.env, ∀ i, T.rep z ω i ∈ Folio.bad (l.pen _) p.x p.y (p.brush.c _ i)
    (reps a _ i) (reps c _ i) (reps t _ i)

variable {p} {l : Line U I R} {a c : HP I K} {t : HD I K}
variable {z : U.ambient I}

private theorem Spoiled.joint (h : p.Spoiled l a c t z)
    (v : p.Valid R) (ht : p.Spacious P b a c t) (cb : p.ClearBill a c) :
    z ∈ U.take (fun n i => Folio.joint (l.pen n) p.x p.y
      (reps a n i) (reps c n i) (p.brush.c n i).P (reps t n i)) := by
  have m : z ∈ U.take (fun n i => Folio.bad (l.pen n) p.x p.y (p.brush.c n i)
      (reps a n i) (reps c n i) (reps t n i)) := (T.mem_lane _).mpr h
  refine l.absorb ht.high ?_ m
  unfold ClearBill at cb
  filter_upwards [cb, ht.room, ((draw t).high P b).mp ht.high, v.2.ok] with n hc r d ok i
  exact Folio.cost (l.signed n) l.glue v.1 (d i).1 (ok i).1 (r i)
    (hc i).1 (hc i).2 (blur_pos _).le (ok i).2.2.1

private theorem Spoiled.sat (h : p.Spoiled l a c t z)
    (v : p.Valid R) (ht : p.Spacious P b a c t) (cb : p.ClearBill a c) :
    z ∈ ((hw).sat U.w (t-p.wall) ⊔ (hw).sat U.w (t-mark p.x a) ⊔
      (hw).sat U.w (t-mark p.y c) : Submodule T.target.R (U.ambient I)) := by
  unfold wall
  rw [l.toOK.sat_w_eq _ _ ((draw t).sub ((draw p.edge).seam ..)),
      l.toOK.sat_w_eq _ _ ((draw t).sub ((draw a).mark _)),
      l.toOK.sat_w_eq _ _ ((draw t).sub ((draw c).mark _))]
  unfold Raw.take
  rw [← T.lane_sup, ← T.lane_sup]
  refine T.lane_mono ?_ (h.joint v ht cb)
  obtain ⟨_,_,box⟩ := v.2.short
  filter_upwards [((draw t).high P b).mp ht.high, v.2.ok, box] with n d ok bnd i
  have nd := (d i).1
  have k := Folio.ker_sat (l.signed n) v.1 nd l.test (p.brush.c n i).P _
    ⟨_,bnd i⟩ (ok i).2.1
  have pos : 0 ≤ (l.pen n).t.w := fun j => (l.pos j).le
  have m (x a) :=
    ((l.signed n).sat pos (nd.sub (P.null_mark x a))).ge
  exact sup_le_sup (sup_le_sup k (m ..)) (m ..)

theorem Spoiled.den (h : p.Spoiled l a c t z)
    (v : p.Valid R) (ht : p.Spacious P b a c t) (cb : p.ClearBill a c)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    {d} {m} {j : Dot m} (e : d + (hyperScore I K).bill j = t)
    {L} (f : p.wall ∈ L) (x : mark p.x a ∈ L) (y : mark p.y c ∈ L) :
    tap _ _ j z ∈ ((U.F I).den L d).space :=
  (sup_le (sup_le (U.tap_den e f v.wall_nonneg)
    (U.tap_den e x (mark_nonneg.mpr ha)))
    (U.tap_den e y (mark_nonneg.mpr hc))) (h.sat v ht cb)

end Entry
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
