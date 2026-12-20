module

public import OAI.NumberTheory.BSD.C11.F.Built.Basic
public import OAI.NumberTheory.BSD.C11.F.Opt.Bonus
import OAI.NumberTheory.BSD.Prob.Degree.Nested
import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]

namespace AsStep

variable {D : Degree L} {E : Degree M} {f : L → M} (h : D.AsStep E f)
include h

lemma mono : Monotone f := fun _ _ => h.le_iff.mpr

lemma inf (x y) : f (x ⊓ y) = f x ⊓ f y := by
  have hlo := le_inf (h.mono (inf_le_left (a := x) (b := y))) (h.mono inf_le_right)
  obtain ⟨z,he⟩ := h.convex hlo inf_le_left
  exact hlo.antisymm (by
    rw [← he,h.le_iff,le_inf_iff,← h.le_iff,← h.le_iff,he]
    exact ⟨inf_le_left,inf_le_right⟩)

lemma reg_bot : E.reg (f ⊥) := h.reg.mpr D.reg_bot

lemma isometry : Isometry f := by
  refine Isometry.of_dist_eq fun x y => ?_
  have g (a b : L) : gap (f a) (f b) = gap a b := by
    rw [gap, gap, ← h.inf, h.rank, h.rank (a ⊓ b), add_sub_add_left_eq_sub]
  rw [dist_eq_d1, dist_eq_d1, d1, d1, g, g]

lemma closed (he : E.Closed) : D.Closed := by
  rw [closed_iff_levels]
  intro s
  have e : {x | D.reg x ∧ s ≤ D.d x} = f ⁻¹' {y | E.reg y ∧ E.d (f ⊥) + s ≤ E.d y} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_preimage, h.reg]
    exact and_congr_right fun hx => by rw [h.d hx, add_le_add_iff_left]
  rw [e]
  exact (he.level _).preimage h.isometry.continuous

lemma bonus (s : ℝ) (K : L) : (D.bonus s K).AsStep (E.bonus s (f K)) f :=
  { h with
    d := fun {x} hx => by
      change D.reg x at hx
      rw [d_bonus _ _ _ (h.reg.mpr hx), d_bonus _ _ _ hx, d_bonus _ _ _ h.reg_bot,
        h.d hx, ← h.inf, inf_eq_left.mpr (h.mono bot_le), h.rank]
      ring }

end AsStep

/-- A closed sub-degree getting the exact call values. -/
structure ExactMinorant (D E : Degree L) : Prop where
  closed : D.Closed
  reg (x) : D.reg x → E.reg x
  d {x} (hx : D.reg x) : D.d x ≤ E.d x
  ge (t) : E.call t ≤ D.call t

namespace ExactMinorant

variable {D E : Degree L} (h : D.ExactMinorant E)
include h

lemma call : D.call = E.call := by
  ext t
  exact le_antisymm (D.call_le fun x hx =>
    (sub_le_sub_right (h.d hx) _).trans (E.le_call (h.reg x hx) t)) (h.ge t)

lemma d_opt {t x} (hx : D.Opt t x) : D.d x = E.d x :=
  le_antisymm (h.d hx.reg) (by
    have ht := E.le_call (h.reg _ hx.reg) t
    rw [← h.call, ← hx.eq] at ht
    cash only [ht])

lemma opt {t x} (hx : D.Opt t x) : E.Opt t x := by
  apply Opt.of_ge (h.reg _ hx.reg)
  rw [← h.call, ← h.d_opt hx, hx.eq]

lemma weak : D.weak = E.weak := by
  funext t
  refine le_antisymm (h.opt (h.closed.opt_weak t)).le_weak (sSup_le fun x hx => ?_)
  change E.Opt t x at hx
  exact ge_of_tendsto (h.closed.tendsto_weak_left t)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
      hx.le (h.opt (h.closed.opt_weak s)) hs)

lemma opt_weak (t : ℝ) : E.Opt t (E.weak t) := by
  rw [← h.weak]
  exact h.opt (h.closed.opt_weak t)

end ExactMinorant

section Penalty
variable {D E : Degree L} {A B : Degree M} {f : L → M}

private noncomputable def pen (A : Degree M) (f : L → M) (n : ℕ) : Degree M :=
  (A.bonus n (f ⊥)).bonus n (f ⊤)

private lemma pen_le {y : M} (hy : A.reg y) (n : ℕ) (t c : ℝ) :
    c + n * len (f ⊥) ≤ (pen A f n).d y - (t+n) * len y ↔
      c + n * (gap (f ⊥) y + gap y (f ⊤)) ≤ A.d y - t * len y := by
  rw [pen, d_bonus (A.bonus n (f ⊥)) _ _ hy, d_bonus _ _ _ hy, max_eq_left (Nat.cast_nonneg n),
    gap, gap, inf_comm (f ⊥) y]
  constructor <;> intro h <;> cash only [h]

private lemma pen_extract (ha : A.Closed) (t c : ℝ)
    (hc : ∀ n, c + n * len (f ⊥) ≤ (pen A f n).call (t+n)) :
    ∃ y : M, f ⊥ ≤ y ∧ y ≤ f ⊤ ∧ A.reg y ∧ c ≤ A.d y - t * len y := by
  have h := nested_compact_on_strike (pen A f)
    (fun _ => (ha.bonus ..).bonus ..) ⊤ (fun n => t+n) (fun n => c + n * len (f ⊥))
  obtain ⟨y, -, hy⟩ := h (by
    intro n m hnm y _ hy hcy
    change A.reg y at hy
    refine ⟨hy, (pen_le hy ..).mpr (le_trans ?_ ((pen_le hy ..).mp hcy))⟩
    gcongr
    exact add_nonneg (gap_nonneg ..) (gap_nonneg ..)) hc
  have hr : A.reg y := (hy 0).1
  have hi (n) := (pen_le hr ..).mp (hy n).2
  have hz : gap (f ⊥) y + gap y (f ⊤) ≤ 0 := by
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt
      ((A.d y - t * len y - c) / (gap (f ⊥) y + gap y (f ⊤)))
    rw [div_lt_iff₀ hp] at hn
    cash only [hi n, hn]
  refine ⟨y, gap_eq_zero.mp ?_, gap_eq_zero.mp ?_, hr, by simpa using hi 0⟩ <;>
    cash only [hz, gap_nonneg (f ⊥) y, gap_nonneg y (f ⊤)]

theorem AsStep.exactMinorant (hd : D.AsStep A f) (he : E.AsStep B f)
    (hb : A.d (f ⊥) = B.d (f ⊥))
    (hp : ∀ s : ℝ, ((A.bonus s (f ⊥)).bonus s (f ⊤)).ExactMinorant
      ((B.bonus s (f ⊥)).bonus s (f ⊤))) :
    D.ExactMinorant E := by
  have h : A.ExactMinorant B := by simpa using hp 0
  have hr (x) (hx : D.reg x) : E.reg x := he.reg.mp (h.reg _ (hd.reg.mpr hx))
  refine ⟨hd.closed h.closed, hr, ?_, ?_⟩
  · intro x hx
    have hy := h.d (hd.reg.mpr hx)
    rwa [hd.d hx, he.d (hr _ hx), hb, add_le_add_iff_left] at hy
  · intro t
    apply E.call_le
    intro x hx
    have fx : B.reg (f x) := he.reg.mpr hx
    obtain ⟨y,hlo,hhi,hy,hcy⟩ :=
      pen_extract (f := f) h.closed t (B.d (f x) - t * len (f x)) (by
        intro n
        refine le_trans (le_trans ?_ ((pen B f n).le_call fx _)) ((hp n).ge _)
        apply (pen_le fx ..).mpr
        rw [gap_eq_zero.mpr (he.mono bot_le), gap_eq_zero.mpr (he.mono le_top)]
        simp)
    obtain ⟨z,rfl⟩ := hd.convex hlo hhi
    have hz := hd.reg.mp hy
    rw [he.d hx, hd.d hz, he.rank x, hd.rank z, hb] at hcy
    cash only [hcy, D.le_call hz t]

end Penalty

end OAI.NumberTheory.BSD.Degree
