module
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rounds
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Probe
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shape
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Legal
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const

/-!
# Starter tokens for batch events

Pair each draw's y with its literal z. Starter events are clocks and
cone queries, replaced by falsehood on invalid inputs. Their price levels
are legal throughout sufficiently large widths (diagonals above half base).

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Cones

variable {D : Finset Draw} {t : Draw}
  {s : Finset ℕ} {A : HMat ℕ} {Λ : Type*}

/-- Axis pairing. -/
def mate (D : Finset Draw) (i : ℕ) : ℕ :=
  Classical.epsilon fun k => k ∈ legs D ∧ ∀ t ∈ D, t.y = i → t.z = k

def batchPair (D : Finset Draw) : Pairing Λ :=
  .same (eyes D) (mate D)

@[simp] theorem batchPair_s (D) : (batchPair D : Pairing Λ).s = eyes D := rfl
@[simp] theorem batchPair_j (D) : (batchPair D : Pairing Λ).j = mate D := rfl
theorem batchPair_tag (D) : (batchPair D : Pairing Λ).tag = fun _ g => g := rfl

theorem batchPair_signed [AddCommGroup Λ] (D) : (batchPair D : Pairing Λ).Signed :=
  fun _ _ => SignedTag.id

theorem Compatible.mate_y (h : Compatible D) (ht : t ∈ D) :
    mate D t.y = t.z := by
  have k : ∃ k ∈ legs D, ∀ u ∈ D, u.y = t.y → u.z = k :=
    ⟨_, in_legs ht, fun u hu e => congrArg Draw.z (h.y_inj hu ht e)⟩
  exact ((Classical.epsilon_spec k).2 t ht rfl).symm

theorem batchPair_singleton (t : Draw) : (batchPair {t} : Pairing Λ) = .one t.y t.z := by
  have e : mate {t} = fun _ => t.z := by
    funext i
    have k : ∃ k ∈ legs {t}, ∀ u ∈ ({t} : Finset Draw), u.y = i → u.z = k :=
      ⟨t.z, by simp⟩
    have := (Classical.epsilon_spec k).1
    exact Finset.mem_singleton.mp ((legs_singleton (t := t)) ▸ this)
  rw [batchPair, eyes_singleton, e]

theorem Plays.batchPair_valid (h : Plays D s A) : (batchPair D : Pairing Λ).Valid s (legs D) where
  left := h.eyes_sub
  right i hi := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    rw [batchPair_j, h.compatible.mate_y ht]
    exact in_legs ht
  inj := by
    intro i hi j hj e
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
    rw [batchPair_j, h.compatible.mate_y ht, h.compatible.mate_y hu] at e
    rw [h.compatible.z_inj ht hu e]

/-- Cone test for query. -/
def Ask.test (a : Ask) : Test := .const {a.t.y} a.e a.l

abbrev Ask.cone (a : Ask) : Event := .cone a.test

/-- Starter event token. -/
inductive Stone
  | clock (b : Box)
  | cone (a : Ask)

open Classical in
def Stone.event (B : Box) (D : Finset Draw) : Stone → Event
| .clock b => if b ≤ B then .box b else .bot
| .cone a => if a.Live B D then a.cone else .bot

/-- Interpreting positive expressions on stones. -/
def stoneExpr (B : Box) (D : Finset Draw) (e : PosExpr Stone) : Event :=
  e.bind (Stone.event B D)

variable {B : Box}

theorem Stone.event_valid (u : Stone) : (u.event B D).Valid B (eyes D) := by
  cases u with
  | clock b =>
    rw [event]
    split
    · rintro _ rfl
      assumption
    · exact fun _ hv => hv.elim
  | cone a =>
    rw [event]
    split
    · rename_i ha
      rintro _ rfl
      exact Test.valid_const (Finset.singleton_subset_iff.mpr (in_eyes ha.mem)) ha.legal.slope
    · exact fun _ hv => hv.elim

theorem stoneExpr_valid (e : PosExpr Stone) : (stoneExpr B D e).Valid B (eyes D) := by
  intro v hv
  obtain ⟨u,_,hv⟩ := (PosExpr.mem_vars_bind ..).mp hv
  exact u.event_valid _ hv

theorem Width.Legal.fit_tail {w : Width} {e l x y u : ℝ} (h : w.Legal B e l)
    (hx : (w.a : ℝ)/2 ≤ x) (hy : (w.c : ℝ)/2 ≤ y) (hu : u ∈ B.cc) :
    e < cap x y u := by
  have ha : 0 < (w.a : ℝ) := by exact_mod_cast w.a_pos
  have hc : 0 < (w.c : ℝ) := by exact_mod_cast w.c_pos
  rw [div_eq_inv_mul] at hx hy
  refine lt_of_lt_of_le ?_ (cap_mono (by positivity) (by positivity) hx hy hu.1)
  rw [cap_mul, ← div_lt_iff₀ (cap_pos ha hc _), div_eq_mul_inv, cap_inv ha hc]
  have k := h.small
  rw [one_div, one_div] at k
  exact k.trans (by norm_num)

namespace Plays

variable (h : Plays D s A)
include h

theorem stone_legal {M : HMat ℕ}
    (hm : ∀ i ∈ fieldAxes s D, (fieldBase A D).diagonal i / 2 < M.diagonal i)
    (u : Stone) : (u.event B D).Legal B (batchPair D : Pairing Λ) M := by
  cases u with
  | clock b =>
    rw [Stone.event]
    split
    · rintro _ rfl
      trivial
    · exact fun _ hv => hv.elim
  | cone a =>
    rw [Stone.event]
    split
    · rename_i ha
      rintro _ rfl i hi t ht
      obtain rfl : i = a.t.y := Finset.mem_singleton.mp hi
      have hy := hm _ (vfield (h.each ha.mem).y)
      have hz := hm _ (hfield (in_legs ha.mem))
      rw [h.field_y ha.mem] at hy
      rw [h.field_z ha.mem] at hz
      rw [batchPair_j, h.compatible.mate_y ha.mem]
      exact ha.legal.fit_tail hy.le hz.le ht
    · exact fun _ hv => hv.elim

theorem stones_tail (B) (e : PosExpr Stone) :
    tail (fieldAxes s D) (fieldBase A D) ⊆
      (stoneExpr B D e).tail (fieldAxes s D) B (batchPair D : Pairing Λ) := by
  apply Pen.dpHull_mono
  intro M _ hm v hv
  obtain ⟨u,_,hv⟩ := (PosExpr.mem_vars_bind ..).mp hv
  exact h.stone_legal hm u _ hv

end Plays
end OAI.NumberTheory.BSD.RADCOM.Trials
