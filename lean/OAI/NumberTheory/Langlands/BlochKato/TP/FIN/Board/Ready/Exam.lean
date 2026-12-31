module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Exam
import Mathlib.Tactic.Linarith

/-!
Board-sized Exam detection.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP

namespace Board.Ready

variable {J : Finset ℕ} {b : Board} (r : b.Ready)
  {h : ℝ} {w : ℕ → ℝ} (card : J.card=4) (width : ∀ i ∈ J, w i=1) (short : 16*b.τ < h)

include r card width short

/-- Every total order increasing pair is among our edges.
The box uses dial positions spaced by the lag. -/
lemma tiled
    (P : (X : Fan) → (i j : ↥J) → X ≤ Fan.vertex i → X ≤ Fan.vertex j → Prop)
    (hp : ∀ e : Edge J, P (e.fan (b.win e)) e.x e.y (e.fan_x _) (e.fan_y _)) :
    TiledEdges w J h P := by
  let lo (i : ℕ) : ℝ := if hi : i ∈ J then dial (J := J) ⟨i,hi⟩ * b.L else 0
  have lo_eq (i : ↥J) : lo i = dial i * b.L := dite_eq_left i.prop
  refine ⟨lo,fun i => lo i + b.τ, fun _ => b.H/4, ?_, ?_⟩
  · intro i hi
    rw [width i hi]
    have high := (div_lt_iff₀ r.pos).mp r.high
    exact ⟨by linarith [r.pos],by linarith [r.pos],by linarith [r.hPos],by linarith⟩
  intro i j ij
  let e : Edge J := ⟨i,j,ij.ne⟩
  refine ⟨e.fan (b.win e),e.fan_x _,e.fan_y _,rfl,
    e.fan_short (r.short card e short),hp e,?_⟩
  intro x hx k hk
  rw [e.fan_leaves,Finset.mem_singleton] at hk
  subst k
  obtain ⟨ix,xi,ia⟩ := hx i ((Fan.le_vertex ..).mp (e.fan_x _))
  obtain ⟨jx,xj,ja⟩ := hx j ((Fan.le_vertex ..).mp (e.fan_y _))
  have dc : lo j - lo i = b.center e := by
    have step : dial j = dial i + e.step := by
      have di := dial_lt i
      have lt := dial_mono ij
      have mem := e.step_mem card
      have ey : dial j = (dial i + e.step)%4 := e.dial_y card
      omega
    rw [lo_eq,lo_eq,step,center,Nat.cast_add,add_mul]
    linarith
  have lag : |x.lag j i - b.center e| ≤ 7*b.τ := by
    rw [abs_le,Box.lag]
    constructor <;> linarith [r.pos]
  have lp : 0 < x.lag j i := by
    rw [abs_le] at lag
    linarith [r.small,r.center_lower card e,r.lBig]
  have ex : Real.exp (-x.lag j i) * x.a i ≤ x.a i :=
    mul_le_of_le_one_left (x.pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  change x.a j + Real.exp (-x.lag j i) * x.a i < b.win e (x.lag j i)
  rw [r.plateau card e lag]
  linarith [r.lo card e,r.hPos]


lemma exam {R : Type} [Ring R] {W : Nominal R} {A : Album W} (checks : A.Detects w)
    {M T : Coef} {a : Dye M} {l : Lens T M} {S : Finset VPlace} {v : ↥S}
    (scene : Scene S h) (dye : a.Good S) (lens : l.Good a v)
    (x : A.Paper S M T J) :
    x ∈ A.exam S h a v l J ↔ ∀ e : Edge J,
      A.score S a v l J (e.fan (b.win e)) e.x e.y (e.fan_x _) (e.fan_y _) x = 0 := by
  refine ⟨fun hx e => ?_, fun hx => checks scene dye lens card.ge x
    (r.tiled card width short _ hx)⟩
  rw [Album.mem_exam] at hx
  exact hx _ (e.fan_short (r.short card e short)) _ _ rfl _ _

end Board.Ready

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
