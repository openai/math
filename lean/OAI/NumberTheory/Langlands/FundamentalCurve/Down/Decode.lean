module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Paycheck
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.GramTools

/-!
Decode a valid Reel to Ward labels. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var RankUpper

variable {M : ModeAlg} {w : Tree}

def aimGrip (k : w.pos → Knob M) : Grip M w :=
  ⟨Knob.phase ∘ k,[Knob.vol ∘ k]⟩

def lance : (w.pos → M.Mat) →ₗ[ℝ] (w.channel → M.Mat) :=
  LinearMap.pi fun i => if i.2 = 0 then LinearMap.proj i.1 else 0

theorem lance_apply (x : w.pos → M.Mat) (i) :
    lance x i = if i.2 = 0 then x i.1 else 0 := by
  simp only [lance, LinearMap.pi_apply]
  split <;> rfl

theorem aim_force (k : w.pos → Knob M) :
    Phase.probe (Knob.phase ∘ k) (castRay 1 0 (Knob.vol ∘ k)) =
      lance (Knob.force ∘ k) := by
  funext i
  simp only [Phase.probe, castRay_apply, lance_apply]
  split <;> simp [Knob.force]

theorem aim_point (k : w.pos → Knob M) :
    (aim k).point = M.square (lance (Knob.force ∘ k)) := by
  simp [Ticket.point, aim, Ticket.hit, aim_force]

theorem aim_turn {k l : w.pos → Knob M} (u : unitary M.Mat)
    (h : ∀ i, (l i).force = (k i).force * u.val) :
    (aim l).point = (aim k).point := by
  rw [aim_point, aim_point]
  ext i j
  simp only [ModeAlg.square, ModeAlg.dyad, Matrix.of_apply, lance_apply,
    Function.comp_apply, h]
  split_ifs <;> simp [mul_assoc, ← mul_assoc u.val]

variable {p : Price M w}

theorem Balanced.read_turn (h : Balanced p) (k l : w.pos → Knob M)
    (x) (u : unitary M.Mat) (e : ∀ i, (l i).force = (k i).force * u.val) :
    p.read k x = p.read l x := by
  obtain ⟨g,hg⟩ := (h.legal (wall x)).exists
  rw [Price.read,Price.read,hg,hg,aim_turn u e]

theorem Balanced.vanish (h : Balanced p) (k : w.pos → Knob M)
    (x) (e : ∀ i, x i = 0 ∨ (k i).force = 0) :
    p.read k x = 0 := by
  let l := fun i => if x i = 0 then k i else 0
  have hkl (i) : (l i).force = (k i).force * (1 : unitary M.Mat).val := by
    change _ = _ * (1 : M.Mat)
    by_cases hi : x i = 0
    · simp [l,hi]
    · simp [l,hi,(e i).resolve_left hi]
  rw [h.read_turn k l x 1 hkl]
  apply h.across
  intro u hu i
  have : u = castRay 1 0 (Knob.vol ∘ l) := by simpa [aim, Ticket.hit] using hu
  subst u
  simp only [draw, bothRow, castRay_apply, Fin.sum_univ_two]
  by_cases hi : x i = 0
  · simp [hi]
  · simp [l,hi, show (0 : Knob M).vol = 0 from rfl]

theorem wall_eq (x : w.pos → ℤ) :
    wall x = Width.sq (bothRow (fun i => (x i : GaussRat)) 0) := by
  unfold wall
  congr
  funext i
  simp [draw, bothRow]

theorem Qualified.readable (h : Qualified p) : Readable p.read where
  turn := h.read_turn
  vanish := h.vanish
  quadratic x := by
    obtain ⟨Q,hQ⟩ := (h.legal (wall x)).quadratic
    exact ⟨Q.comp lance, fun k => by rw [Price.read, aim, hQ, aim_force]; rfl⟩
  model k := by
    obtain ⟨H,score,rank⟩ := h.gram (Knob.phase ∘ k) (Knob.vol ∘ k)
    refine ⟨realGram H, realGram_psd score.psd, ?_, fun x => ?_⟩
    · have : ((realGram H).rank : ℝ) ≤ 2 * (H.rank : ℝ) := by exact_mod_cast realGram_rank H
      linarith
    · rw [Gram.value, realGram_dot, Price.read, wall_eq]
      rw [show Complex.ofReal ∘ (fun i => (x i : ℝ)) =
        GaussRat.toComplex ∘ (fun i => (x i : GaussRat)) by funext i; simp]
      exact (score.val _ _).1

namespace Reel.Valid

variable [Division] {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A} [F.Still]
    {Ω : Type} [MeasurableSpace Ω] {r : Reel F Ω} (h : r.Valid)

include h

theorem aim (k : w.pos → Knob M) (W) :
    Rated r.m.measure (fun E => r.m.cell E W) (F.val (aim k) W)
      (fun ω => r.score ω (aim k) W) :=
  h.shot (aimGrip k) 1 0 W

theorem meas (k : w.pos → Knob M) (x) :
    Measurable (r.read k x) :=
  (h.aim k (wall x)).meas

variable {Λ : Type}

/-- Export the readings to a Ward label. -/
def decode (row : Ω → Record Λ w.pos) (ω : Ω) : Ward M Λ w.pos :=
  (row ω, ⟨(r.score ω).read,(h.qualified ω).readable⟩)

theorem decode_meas [MeasurableSpace Λ] {row : Ω → Record Λ w.pos}
    (s : Measurable row) :
    Measurable (h.decode row) := by
  refine s.prodMk (Measurable.subtype_mk ?_)
  exact measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun x => h.meas k x

end Reel.Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
