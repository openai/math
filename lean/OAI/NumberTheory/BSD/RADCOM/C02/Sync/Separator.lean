module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Console
public import OAI.NumberTheory.BSD.RADCOM.C02.RoomSep

/-!
# Synchronizing separating flags
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open OAI.NumberTheory.BSD.RADCOM.Sep

variable {F : Frame} [Copies F] {A : F}

/-- Good separation at units t. -/
def Flag {W : Web F} [Lat W] [Blocks W] (q : Request) (t : ℝ)
    (x : W (F.copy (slots q.D) ▣ A)) : Prop :=
  anchor (-20*t) ≤ x ∧ x ≤ anchor (20*t) ∧
    Meets q (fun k _ g => displ x k g / t)

namespace Passage
variable {σ : Type*} {U : σ → Web F} [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
variable {W : Web F} [Lat W] [Blocks W] {z : σ → ℝ}

lemma Rel.repped {p : Passage U W z} (I J : Slots)
    {x : W (F.copy J ▣ A)} {f} (hx : p.Rel f x) :
    p.Rel (fun i => repped I J (f i)) (repped I J x) :=
  (p.stack I fun _ => hx).act _

lemma Rel.flag {p : Passage U W z} {q : Request} {t : ℝ}
    {x : W (F.copy (slots q.D) ▣ A)} {f} (hx : p.Rel f x) (ht : 0 < t)
    (h : ∀ᶠ i in p.filter, Flag q (z i*t) (f i)) :
    Flag q t x := by
  refine ⟨(p.anchor _).le hx ?_, hx.le (p.anchor _) ?_, ⟨fun j => ?_, ?_⟩⟩
  · filter_upwards [h] with i hi
    rw [mul_left_comm]; exact hi.1
  · filter_upwards [h] with i hi
    rw [mul_left_comm]; exact hi.2.1
  · have e := hx.repped (slots (q.tests j).k) _
    rw [div_le_iff₀ ht]
    refine e.dist_le (e.mix _ _) ?_
    filter_upwards [h] with i hi
    rw [← div_le_iff₀ ht, div_div]
    exact hi.2.2.upper j
  · have e := hx.repped (slots q.D) _
    rw [le_div_iff₀ ht]
    refine e.le_dist (e.mix _ _) ?_
    filter_upwards [h] with i hi
    rw [← le_div_iff₀ ht, div_div]
    exact hi.2.2.lower

lemma join (p : Passage U W z) {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {x : α → W A} {f : α → ∀ i, U i A} (hx : ∀ j, p.Rel (f j) (x j)) :
    p.Rel (fun i => s.sup' hs fun j => f j i) (s.sup' hs x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hx j
  | cons j _ _ h ih =>
    simp only [Finset.sup'_cons h]
    exact (hx j).sup ih

end Passage

variable {W : Web F} [Lat W] [Blocks W] {q : Request}

lemma Flag.scaled {s t : ℝ} (hs : 0 < s)
    (x : W.scaled s⁻¹ (F.copy (slots q.D) ▣ A)) (h : Flag q (s*t) x.val) :
    Flag q t x := by
  have e := Rescale.factor_eq (inv_pos.mpr hs)
  refine ⟨?_, ?_, ?_⟩
  · change (anchor (-20*t) : W.scaled s⁻¹ _).val ≤ x.val
    rw [Scaled.val_anchor, e, div_inv_eq_mul, mul_assoc, mul_comm t]
    exact h.1
  · change x.val ≤ (anchor (20*t) : W.scaled s⁻¹ _).val
    rw [Scaled.val_anchor, e, div_inv_eq_mul, mul_assoc, mul_comm t]
    exact h.2.1
  · have d (k : ℕ) [NeZero k] (g : Mixer k q.D) :
        displ x k g / t = displ x.val k g / (s*t) := by
      change Rescale.factor s⁻¹ * displ x.val k g / t = _
      rw [e, ← div_div]; ring
    simp only [d]
    exact h.2.2

lemma Flag.join_scaled {s t : ℝ} (hs : 0 < s)
    {α : Type*} {u : Finset α} (hu : u.Nonempty)
    (x : α → W.scaled s⁻¹ (F.copy (slots q.D) ▣ A))
    (h : Flag q (s*t) (u.sup' hu fun j => (x j).val)) :
    Flag q t (u.sup' hu x) := by
  apply Flag.scaled hs
  let f : SupHom (W.scaled s⁻¹ (F.copy (slots q.D) ▣ A)) (W _) :=
    ⟨fun a => a.val, fun _ _ => rfl⟩
  change Flag _ _ (f _)
  rw [map_finset_sup']
  exact h

variable {S : Signals F} {P : Type} {ν : P → ℝ} {R : Rhythm ν} {r : R.Beat → Room S}

lemma Console.sep [Nonempty P] (c : Console r)
    {D₀ : ℕ → ℕ} (h : RoomSep D₀ r) :
    StageSep D₀ c.g.stage := by
  intro q hq
  obtain ⟨A, J, x, free, H⟩ := h q hq
  inhabit P
  let d := c.g.d default
  let w := c.wire default
  have loc (t : ℝ) (ht : 0 < t) :
      Flag q t (Finset.univ.sup' Finset.univ_nonempty fun j =>
        (c.localRoom default).play (x j) t) := by
    refine (w.p.join _ (fun j => w.rel (x j) ht.le)).flag ht ?_
    filter_upwards [((w.small.mul_const t).eventually
      (gt_mem_nhds (show 0*t < (1 : ℝ) by simp)))] with a ha
    rw [one_mul]
    exact Flag.join_scaled (R.pos _) _ _ (H (w.beat a) _ (mul_pos (R.pos _) ht) ha.le)
  let X := Finset.univ.sup' Finset.univ_nonempty (fun j => c.g.v (x j))
  have gen : Flag q 1 X := by
    refine (d.passage.join _ (fun j => d.rel (x j))).flag zero_lt_one ?_
    filter_upwards [d.passage.positive] with t ht
    rw [mul_one]
    exact loc t ht
  simp only [Flag, mul_one, div_one] at gen
  refine ⟨A, X, gen.1, gen.2.1, ?_, gen.2.2⟩
  refine Finset.sup'_induction (p := fun y => c.g.stage.h y = 0)
    _ _ (fun a ha b hb => ?_) (fun j _ => c.g.free _ (free j))
  exact le_antisymm ((c.g.stage.h_sup_le a b).trans (by rw [ha, hb, zero_add]))
    (c.g.stage.h_nonneg _)

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
