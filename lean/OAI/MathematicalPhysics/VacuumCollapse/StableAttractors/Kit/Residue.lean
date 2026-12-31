module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Two balances for placement

Asymptotic shorthand for the proofs in Third.Kit. Also first-order
motions (`Move`).

Two gauges: up to ordinary bounded factors (`ₒ`), and up to subpowers of
`Ep.K` (`ₚ`). Compare a quantity to a scalar on the right (both in norm):
* `x ≲ₒ r`: big-O; `x ≲ₚ r`: domination up to subpowers.
* `x ≺ₒ r`, `x ≺ₚ r`: **strict** comparison (negation of reverse dominance,
  so in particular r nonzero); little-o, or smaller by a positive power.
* Thus `x ≺ₒ 1` means infinitesimal; `x ≺ₚ 1` means power-small.
* `x =ₚ y`: distance power-small, i.e., residue equality (`Close` in
  the Spacing API).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped Dominance

open Ep

abbrev Strict {E : ℋ (Type*)} [∀ [Cur], Norm E] (G : Gauge)
    (x : ℋ E) (r : ℋ ℝ) : Prop :=
  ¬ G.Dom r ‖x‖

abbrev UpTo {E : ℋ (Type*)} [∀ [Cur], Dist E] (x y : ℋ E) : Prop :=
  ¬ K.Lo 0 (dist x y)

scoped infix:50 " ≲ₒ " => Gauge.Dom ordinary
scoped infix:50 " ≺ₒ " => Strict ordinary
scoped infix:50 " ≲ₚ " => Gauge.Dom Ep.K.g
scoped infix:50 " ≺ₚ " => Strict Ep.K.g
scoped infix:50 " =ₚ " => UpTo

variable {E F : ℋ (Type*)}
  [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedAddCommGroup F]
  {G : Gauge} {x y z : ℋ E} {a b r : ℋ ℝ}

theorem Strict.add (hx : Strict G x r) (hy : Strict G y r) :
    Strict G (x + y) r := by dominance

theorem Strict.sub (hx : Strict G x r) (hy : Strict G y r) :
    Strict G (x - y) r := by dominance

theorem Strict.neg (hx : Strict G x r) : Strict G (-x) r := by dominance

theorem Strict.bound (hx : Strict G x r) : G.Dom x r := by dominance

theorem Strict.ne (hx : Strict G x r) : Ev (r ≠ 0) := by dominance

theorem Strict.ord (hx : Strict G x r) : x ≺ₒ r :=
  fun h => hx h.of_ordinary

theorem Strict.congr (hx : Strict G x r) (h : Ev (x = y)) : Strict G y r :=
  fun hy => hx (hy.congr_right (h.mono fun h => congrArg _ h.symm))

theorem Strict.zero (h : Ev (r ≠ 0)) : Strict G (0 : ℋ E) r := by dominance

theorem Strict.trans (hx : Strict G x r) (h : G.Dom r a) : Strict G x a :=
  fun h' => hx (h.trans h')

theorem Strict.smaller (h : Strict G a r) (hx : G.Dom x a) : Strict G x r :=
  fun h' => h ((h'.trans hx.norm).abs_right)

theorem Strict.norm (h : Strict G x a) : Strict G ‖x‖ a := by dominance

theorem Strict.mono {v : ℋ F} (h : Strict G x a) (le : Ev (‖v‖ ≤ ‖x‖)) :
    Strict G v a :=
  h.norm.smaller (Gauge.Dom.self_norm.mono_left le)

theorem Strict.of_eq (h : Ev (x = y)) (ne : Ev (r ≠ 0)) : Strict G (x - y) r :=
  (Strict.zero ne).congr (h.mono fun e => (sub_eq_zero.mpr e).symm)

theorem Strict.refl₁ : Strict G (x - x) 1 := Strict.of_eq (Ev.all rfl) (Ev.all one_ne_zero)

theorem Strict.flip (h : Strict G (x - y) r) : Strict G (y - x) r :=
  h.neg.congr (Ev.all (neg_sub ..))

theorem Strict.join (h : Strict G (x - y) r) (h' : Strict G (y - z) r) :
    Strict G (x - z) r :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem Strict.le (h : Strict G x r) : Ev (‖x‖ ≤ |r|) := by dominance

theorem Strict.smul [∀ [Cur], NormedSpace ℝ E] (h : Strict G a r) (g : G.Dom x 1) :
    Strict G (a • x) r := by dominance

section
variable {T : Type*} [NormedAddCommGroup T] {u v : ℋ T} {u₀ : T}

theorem Strict.cv (h : Strict G u 1) : Cv u 0 :=
  cv_zero_iff.mpr h.ord

theorem cv_tiny (h : Cv u u₀) : u - u₀ ≺ₒ 1 :=
  cv_zero_iff.mp (by simpa only [sub_self] using h.sub_const u₀)

theorem cv_offset (h : Cv u u₀) (h' : Strict G (v - u) 1) : Cv v u₀ := by
  have := h'.cv.add h
  simpa only [zero_add, sub_add_cancel] using this

end

/-! ## Residues -/

theorem upTo_iff : x =ₚ y ↔ x - y ≺ₚ 1 := by
  unfold UpTo
  simp only [dist_eq_norm]
  constructor <;> intro h <;> dominance

alias ⟨UpTo.tiny, Strict.upTo⟩ := upTo_iff

theorem UpTo.symm (h : x =ₚ y) : y =ₚ x := h.tiny.flip.upTo

theorem UpTo.trans (h : x =ₚ y) (h' : y =ₚ z) : x =ₚ z :=
  (h.tiny.join h'.tiny).upTo

theorem UpTo.of_eq (h : Ev (x = y)) : x =ₚ y :=
  upTo_iff.mpr (.of_eq h (Ev.all one_ne_zero))

theorem UpTo.refl : x =ₚ x := UpTo.of_eq (Ev.all rfl)

theorem UpTo.add (h : x =ₚ y) {v w : ℋ E} (h' : v =ₚ w) : x + v =ₚ y + w :=
  ((h.tiny.add h'.tiny).congr (Ev.all (fun [_] => by abel))).upTo

theorem UpTo.sub (h : x =ₚ y) {v w : ℋ E} (h' : v =ₚ w) : x - v =ₚ y - w :=
  ((h.tiny.sub h'.tiny).congr (Ev.all (fun [_] => by abel))).upTo

/-! ## Component bounds

Covers e.g. hyperfinite index sets. -/

section

variable {I : ℋ (Type*)} [∀ [Cur], Fintype I] {p : ℋ (I → E)}

theorem proj_dom (h : G.Dom p r) (i : ℋ I) : G.Dom (p i) r :=
  h.mono_left (Ev.all (norm_le_pi_norm p i))

theorem Strict.proj (h : Strict G p r) (i : ℋ I) : Strict G (p i) r :=
  h.mono (Ev.all (norm_le_pi_norm p i))

theorem UpTo.proj {q : ℋ (I → E)} (h : p =ₚ q) (i : ℋ I) : p i =ₚ q i :=
  (h.tiny.proj i).upTo

variable [∀ [Cur], Nonempty I]

theorem max_proj (p : ℋ (I → E)) : ∃ i : ℋ I, Ev (‖p‖ ≤ ‖p i‖) := by
  apply (Ev.exists_dep (r := fun i => ‖p‖ ≤ ‖p i‖)).mp
  evt []
  obtain ⟨i, _, h⟩ := Finset.exists_max_image Finset.univ (fun i => ‖p i‖)
    Finset.univ_nonempty
  exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => h j (Finset.mem_univ _)⟩

theorem pi_dom (h : ∀ i : ℋ I, G.Dom (p i) r) : G.Dom p r := by
  obtain ⟨i, hi⟩ := max_proj p
  exact (h i).mono_left hi

theorem Strict.pi (h : ∀ i : ℋ I, Strict G (p i) r) : Strict G p r := by
  obtain ⟨i, hi⟩ := max_proj p
  exact (h i).mono hi

end

section

variable {v : ℋ (E × F)} {w : ℋ F}

theorem fst_dom (h : G.Dom v r) : G.Dom v.1 r :=
  h.mono_left (Ev.all (norm_fst_le v))

theorem snd_dom (h : G.Dom v r) : G.Dom v.2 r :=
  h.mono_left (Ev.all (norm_snd_le v))

theorem Strict.fst (h : Strict G v r) : Strict G v.1 r :=
  h.mono (Ev.all (norm_fst_le v))

theorem Strict.snd (h : Strict G v r) : Strict G v.2 r :=
  h.mono (Ev.all (norm_snd_le v))

theorem prod_dom (h : G.Dom x r) (h' : G.Dom w r) : G.Dom (x, w) r :=
  (h.norm.max h'.norm).mono_left (Ev.all (le_abs_self _))

theorem Strict.prod (h : Strict G x r) (h' : Strict G w r) :
    Strict G (x, w) r :=
  (h.norm.add h'.norm).mono (Ev.all (max_le
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _))
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))))

variable {q : ℋ (E × F)}

theorem UpTo.fst (h : v =ₚ q) : v.1 =ₚ q.1 := h.tiny.fst.upTo
theorem UpTo.snd (h : v =ₚ q) : v.2 =ₚ q.2 := h.tiny.snd.upTo

theorem UpTo.prod (h : x =ₚ y) {w' : ℋ F} (h' : w =ₚ w') :
    (x, w) =ₚ (y, w') := upTo_iff.mpr (h.tiny.prod h'.tiny)

end

section

variable {n : ℕ} {p q : ℋ (X n)} {u v : ℋ (X (n + 1))}

theorem tail_dom (h : G.Dom u r) : G.Dom (X.tail u) r :=
  h.mono_left (Ev.all (X.norm_tail_le _))

theorem Strict.tail (h : Strict G u r) : Strict G (X.tail u) r :=
  h.mono (Ev.all (X.norm_tail_le _))

theorem UpTo.tail (h : u =ₚ v) : X.tail u =ₚ X.tail v :=
  h.tiny.tail.upTo

theorem cons_dom (h : G.Dom a r) (h' : G.Dom p r) : G.Dom (X.cons a p) r :=
  (prod_dom h h').mono_left (Ev.all (X.norm_cons _ _).le)

theorem Strict.cons (h : Strict G a r) (h' : Strict G p r) :
    Strict G (X.cons a p) r :=
  (h.prod h').mono (Ev.all (X.norm_cons _ _).le)

theorem UpTo.cons (h : a =ₚ b) (h' : p =ₚ q) : X.cons a p =ₚ X.cons b q :=
  ((h.tiny.cons h'.tiny).congr (Ev.all (X.cons_sub ..))).upTo

end

/-! ## Power-small steps and motions

Used in tangent tests. -/

/-- A positive, power-small step. -/
structure Step where
  h : ℋ ℝ
  tiny : h ≺ₚ 1
  pos : Ev (0 < h)

theorem Step.ne (s : Step) : Ev (s.h ≠ 0) := s.pos.mono fun h => h.ne'

variable [∀ [Cur], NormedSpace ℝ E]

/-- First-order motion from x to y with slope v (an equality in residue
after dividing the increment by the step). Slopes are of subpower cost,
not necessarily ordinarily bounded. -/
structure Move (s : Step) (x y v : ℋ E) : Prop where
  bd : v ≲ₚ 1
  rem : (y - x) - s.h • v ≺ₚ s.h

namespace Move
open scoped VDom

variable {s : Step} {v : ℋ E}

theorem bound (h : Move s x y v) : y - x ≲ₚ s.h := by vdom [h.bd, h.rem]

theorem close (h : Move s x y v) : x =ₚ y :=
  (s.tiny.smaller h.bound).flip.upTo

theorem zero_iff (h : Move s x y v) : v ≺ₚ 1 ↔ y - x ≺ₚ s.h := by
  constructor <;> intro a <;> vdom [h.rem, a, s.ne]

theorem still (a : y - x ≺ₚ s.h) : Move s x y 0 :=
  ⟨Gauge.Dom.zero, by vdom [a]⟩

theorem stop (h : Move s x y 0) : y - x ≺ₚ s.h :=
  h.zero_iff.mp (Strict.zero (Ev.all one_ne_zero))

theorem fixed (s : Step) (x : ℋ E) : Move s x x 0 :=
  still (Strict.of_eq (Ev.all rfl) s.ne)

theorem transfer {x' y' : ℋ E} (h : Move s x y v) (dx : x' - x ≺ₚ s.h)
    (dy : y' - y ≺ₚ s.h) : Move s x' y' v :=
  ⟨h.bd, by vdom [h.rem, dx, dy]⟩

section

variable {I : ℋ (Type*)} [∀ [Cur], Fintype I] {p q u : ℋ (I → E)}

theorem proj (h : Move s p q u) (i : ℋ I) : Move s (p i) (q i) (u i) :=
  ⟨proj_dom h.bd i, h.rem.proj i⟩

theorem pi [∀ [Cur], Nonempty I]
    (h : ∀ i : ℋ I, Move s (p i) (q i) (u i)) : Move s p q u :=
  ⟨pi_dom (fun i => (h i).bd), Strict.pi (fun i => (h i).rem)⟩

end

section

variable [∀ [Cur], NormedSpace ℝ F] {p q u : ℋ (E × F)}

theorem fst (h : Move s p q u) : Move s p.1 q.1 u.1 := ⟨fst_dom h.bd, h.rem.fst⟩
theorem snd (h : Move s p q u) : Move s p.2 q.2 u.2 := ⟨snd_dom h.bd, h.rem.snd⟩

theorem prod {a b w : ℋ F} (h : Move s x y v) (g : Move s a b w) :
    Move s (x, a) (y, b) (v, w) :=
  ⟨prod_dom h.bd g.bd, h.rem.prod g.rem⟩

end

theorem of_div (hb : v ≲ₚ 1) (hr : s.h⁻¹ • (y - x) - v ≺ₚ 1) : Move s x y v := by
  refine ⟨hb, ?_⟩
  have r : s.h • (s.h⁻¹ • (y - x) - v) ≺ₚ s.h := by dominance only [hr, s.ne]
  refine r.congr ?_
  evt [s.ne] with hs
  rw [smul_sub, smul_inv_smul₀ hs]

end Move

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
