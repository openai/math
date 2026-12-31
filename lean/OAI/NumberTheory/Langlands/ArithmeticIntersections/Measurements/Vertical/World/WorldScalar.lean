module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel

/-!
Val and scalars for the raw model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

theorem Val.live (h : w.Val t Z b) : w.Live t Z := h.1

theorem Val.read (h : w.Val t Z b) : w.Read (0,t) Z b := h.2

theorem Secured.read {A f} (h : w.Secured A Z f) :
    w.Read (A.site f.1) Z f.2 := h

theorem Full.val (h : w.Full (0,t) Z b) (hz : w.LiveAt t Z) :
    w.Val t Z b :=
  ⟨h.live hz,h.read⟩

theorem Val.congr (h : w.Val t Y b) (he : ∀ᶠ n in D.U, Y n = Z n) : w.Val t Z b :=
  ⟨h.live.congr he,h.read.congr he⟩

variable [Process] [Helpers]

theorem Val.full (h : w.Val t Z b) : w.Full (0,t) Z b :=
  h.read.full h.live

theorem val_iff :
    w.Val t Z b ↔ w.LiveAt t Z ∧ w.Full (0,t) Z b :=
  ⟨fun h => ⟨h.live.liveAt,h.full⟩,fun h => h.2.val h.1⟩

theorem val_zero : w.Val t 0 b := ⟨live_zero,read_zero⟩

theorem val_one : w.Val t 1 0 := ⟨live_one,read_one⟩

open Topology
variable {z : Ω → QpBar p} {c : Cp p}

theorem has_full_scalars (h : ∀ᶠ n in D.U, Grade (z n) b) :
    w.Has (D.full x (Raw.scalars z) b) := by
  apply has_full
  filter_upwards [w.visit h,w.market_good] with _ h hg
  exact .const hg h

theorem val_scalars (h : ∀ᶠ n in D.U, Grade (z n) b) :
    w.Val t (Raw.scalars z) b :=
  (has_full_scalars h).full.val (liveAt_scalars _)

omit [Process] [Helpers] in
private theorem eventually_grade
    (h : Tendsto (fun n => algebraMap _ _ (z n)) D.U (𝓝 c)) (hc : Grade c b) :
    ∀ᶠ n in D.U, Grade (z n) b := by
  filter_upwards [h.eventually (isOpen_grade.eventually_mem hc)] with n hn
  simpa [Grade] using hn

theorem has_full_sc (hc : Grade c b) : w.Has (D.full x (Raw.sc D.rank c) b) :=
  has_full_scalars (eventually_grade ((Raw.tendsto_approx c).comp D.tail) hc)

theorem read_sc (hc : Grade c b) : w.Read x (Raw.sc D.rank c) b :=
  (has_full_sc hc).full.read

theorem live_sc : w.Live t (Raw.sc D.rank c) :=
  (exists_grade c).elim fun _ hc => (has_full_sc hc).full.live (liveAt_scalars _)

theorem null_scalars
    (h : Tendsto (fun n => algebraMap _ (Cp p) (z n)) D.U (𝓝 0)) :
    w.Null t (Raw.scalars z) :=
  fun _ => val_scalars (eventually_grade h grade_zero)

theorem null_sc_sub
    (h : Tendsto (fun n => algebraMap _ _ (z n)) D.U (𝓝 c)) :
    w.Null t (Raw.sc D.rank c - Raw.scalars z) := by
  rw [Raw.sc,← map_sub]
  apply null_scalars
  simpa using (((Raw.tendsto_approx c).comp D.tail).sub h)

theorem null_sc_add (w : World D) (t) (b c : Cp p) :
    w.Null t (Raw.sc D.rank (b+c) - (Raw.sc D.rank b + Raw.sc D.rank c)) := by
  rw [Raw.sc.eq_1 D.rank b,Raw.sc.eq_1 D.rank c,← map_add]
  apply null_sc_sub
  simpa [Function.comp_def] using ((Raw.tendsto_approx b).add (Raw.tendsto_approx c)).comp D.tail

theorem null_sc_mul (w : World D) (t) (b c : Cp p) :
    w.Null t (Raw.sc D.rank (b*c) - (Raw.sc D.rank b * Raw.sc D.rank c)) := by
  rw [Raw.sc.eq_1 D.rank b,Raw.sc.eq_1 D.rank c,← map_mul]
  apply null_sc_sub
  simpa [Function.comp_def] using ((Raw.tendsto_approx b).mul (Raw.tendsto_approx c)).comp D.tail

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
