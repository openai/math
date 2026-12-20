module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Market

/-!
# Market requests and stamps

Two layers of independent stamps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

variable {c : Scale} (f : Focus c)

/-- Supply capacity; must not depend on arithmetic accuracies. -/
@[oom_hint] def spool := f.w * c.r0 ^ ⌜1000⌝

/-- Exponent and meter-log bounds in each phase. -/
@[oom_hint] def book₁ := f.w * c.r ^ ⌜1000⌝
@[oom_hint] def book₂ := f.w * c.S ^ ⌜1000⌝

namespace Data
variable (g : Data c) (f : Focus c)

/-- Geometry endpoint of a catalyst wire. -/
def rail (j : g.Rung) (a : Dir c.k) (t : Bool) : g.Vertex :=
  (g.level j a.1, bif t then g.F.minus a.2 else g.F.plus a.2)

@[oom_hint] def cap₁ := f.v * g.h

/-- At the first rung only: payload + catalysts. -/
abbrev order₁ : Request g.Vertex (Demand₁ c.k) where
  edge := Sum.elim
    (fun _ t => (g.level g.first t, g.F.center))
    (g.rail g.first)
  width := Sum.elim (fun _ => f.v) (fun _ => g.cap₁ f)
  mark := c.k * f.v

/-- Unit for bridge-color rounding. -/
@[oom_hint] def lot := f.w / g.P ^ ⌜100⌝

@[oom_hint] def stock (C : g.Color) (a : Dir c.k) := (C a).val * g.lot f

@[oom_hint] def cap₂ := f.v * g.F.h

/-- Chain: diagonal probes + catalysts. -/
abbrev order₂ (C : g.Color) : Request g.Vertex g.Demand₂ where
  edge := Sum.elim (fun p => g.diag p.2 p.1) (fun p => g.rail p.1 p.2)
  width := Sum.elim (fun p => g.stock f C p.1) (fun _ => g.cap₂ f)
  mark := 0

lemma capacity :
    g.layout.capacity f = f.b * (2 * g.cap₁ f + g.F.m * (2 * g.cap₂ f)) := by
  simp [layout, Layout.capacity, Focus.hop, cap₁, cap₂, f.v_eq]
  ring

@[oom_hint] lemma width₁ (i) : (g.order₁ f).width i ≤ f.w * g.P ^ ⌜500⌝ := by
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> oom [g.P_radix]

@[oom_hint] lemma width₂ (C) (i) : (g.order₂ f C).width i ≤ f.w * g.P ^ ⌜500⌝ := by
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> oom [g.P_radix]

@[oom_hint] lemma mass₁ : (g.order₁ f).mass ≤ f.w * g.P ^ ⌜700⌝ := by
  change (∑ i, (g.order₁ f).width i) + c.k * f.v ≤ _
  oom [g.P_k, g.P_radix]

@[oom_hint] lemma mass₂ (C) : (g.order₂ f C).mass ≤ f.w * g.P ^ ⌜700⌝ := by
  change (∑ i, (g.order₂ f C).width i) + 0 ≤ _
  oom [g.P_k]

def stamp₁ : Form g.Vertex g.Edge (g.order₁ f).width (spool f) (book₁ f) :=
  (g.off₁ (g.order₁ f) (spool f) (book₁ f) (by oom) (by oom)).choose

lemma sound₁ : Sound g.market (g.order₁ f) g.N (L1 c) (H1 c) g.B₁ (g.stamp₁ f) :=
  Exists.choose_spec _

def stamp₂ (C) : Form g.Vertex g.Edge (g.order₂ f C).width (spool f) (book₂ f) :=
  (g.off₂ (g.order₂ f C) (spool f) (book₂ f) (by oom) (by oom)).choose

lemma sound₂ (C) : Sound g.market (g.order₂ f C) g.N (L2 c) (H2 c) g.B₂ (g.stamp₂ f C) :=
  Exists.choose_spec _

@[oom_inline] abbrev K₁ := Key g.Edge (spool f) (book₁ f)
@[oom_inline] abbrev K₂ := Key g.Edge (spool f) (book₂ f)

lemma marked_eq {w b : ℕ} (K : Key g.Edge w b) :
    marked g.market K = ∑ a, (K.width (g.bridge a)).val := by
  change (∑ e : g.Edge, if g.cost e = 0 then (K.width e).val else 0) = _
  rw [Fintype.sum_sum_type]
  simp [fun a => (g.cost_pos a).ne', show ∀ a, g.cost (.inr a) = 0 from fun _ => rfl]

@[oom_hint, wire_rule] def beam (K : g.K₁ f) (a : Dir c.k) : ℕ :=
  (K.width (g.bridge a)).val

lemma beams (K : g.K₁ f) (v : (g.stamp₁ f).valid K) :
    ∑ a, g.beam f K a ≤ c.k * f.v := by
  have h := (g.sound₁ f).mark K v
  rw [g.marked_eq K] at h
  exact h

lemma no_bridge (C : g.Color) (K : g.K₂ f) (v : (g.stamp₂ f C).valid K)
    (a : Dir c.k) : (K.width (g.bridge a)).val = 0 := by
  have h := (g.sound₂ f C).mark K v
  rw [g.marked_eq K] at h
  simpa [order₂] using (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)).trans h

/-- Round each bridge width (per rung share) up; colors have fixed size. -/
def color (K : g.K₁ f) : g.Color :=
  fun a => ⟨min g.tints (g.beam f K a / (g.F.m * g.lot f) + 1), by omega⟩

lemma stocked (K : g.K₁ f) (v : (g.stamp₁ f).valid K) (a : Dir c.k) :
    g.beam f K a ≤ g.F.m * g.stock f (g.color f K) a := by
  have : g.beam f K a ≤ c.k * f.v :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans (g.beams f K v)
  unfold stock
  simp only [color]
  rw [mul_left_comm, min_eq_right]
  · rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add (by oom)).le
  · oom [g.P_k, g.P_radix]

@[oom_hint] def excess := 2 * (g.F.m * g.lot f)

def Safe (C : g.Color) : Prop :=
  ∑ a, g.F.m * g.stock f C a ≤ c.k * (f.v + g.excess f)

lemma safe (K : g.K₁ f) (v : (g.stamp₁ f).valid K) : g.Safe f (g.color f K) := by
  calc
    _ ≤ ∑ a, (g.beam f K a + g.F.m * g.lot f) := by
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [stock, color]
      rw [mul_left_comm]
      apply (Nat.mul_le_mul_right _ (min_le_right ..)).trans
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply (Nat.add_le_add_right (g.beams f K v) _).trans
      apply le_of_eq
      simp [Dir, excess]; ring

@[wire_rule] lemma color_gates :
    Gates (g.color f) (c.S ^ ⌜10000⌝) := by
  unfold color
  wire
  oom

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
