module

public import OAI.NumberTheory.BSD.C09.Rigid.API
public import OAI.NumberTheory.BSD.C08.Diag.Cost
public import OAI.NumberTheory.BSD.C08.Diag.Profile
import OAI.NumberTheory.BSD.C09.Center.Properties
import OAI.NumberTheory.BSD.C09.Width.Cells
import OAI.NumberTheory.BSD.C08.Diag.Exhaust
import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Width.Triple
open Filter Topology Sum

@[expose] public section

abbrev Two := Unit ⊕ Unit
abbrev Three := Two ⊕ Unit

abbrev i : Two := inl ()
abbrev j : Two := inr ()
abbrev y : Three := inl i
abbrev x : Three := inl j
abbrev z : Three := inr ()

/-- Left pair of vertices (y,x). -/
abbrev left : Two → Three := inl
/-- Right pair of vertices (y,z). -/
abbrev right : Two → Three := Sum.elim (inl ∘ inl) inr

def two (b u : ℝ) : Two → ℝ := Sum.elim (fun _ => b) (fun _ => u)
def three (b u w : ℝ) : Three → ℝ := Sum.elim (two b u) (fun _ => w)

def v2 (N : Numerics) (B : WGraph Two) (b u : ℝ) :=
  N.vol B (B.eff (two b u))

def v3 (N : Numerics) (B : WGraph Three) (b u w : ℝ) :=
  N.vol B (B.eff (three b u w))

/-- Three-vertex inequality at actual widths (b,u,w) → (b,u',w). -/
def Ordinary (N : Numerics) : Prop :=
  ∀ (B : WGraph Three) (b u u' w : ℝ), 0 < b → u ≤ u' →
    b * (v3 N B b u' w - v3 N B b u w) ≤
      (v2 N (B.sub left) b u' - v2 N (B.sub left) b u) *
        v2 N (B.sub right) b (w - (B x z).mass)

end

variable {N : Numerics}

lemma continuous_v2 (N : Numerics) [N.Basic] (B : WGraph Two) (b : ℝ) :
    Continuous (v2 N B b) := by
  unfold v2 Edges.eff
  refine (N.vol_continuous B).comp (Continuous.sub ?_ continuous_const)
  rw [continuous_pi_iff]
  rintro (_ | _)
  · exact continuous_const
  · exact continuous_id

lemma mono_of_steps (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ y s, 0 ≤ s → s ≤ δ → f (y - s) ≤ f y) : Monotone f := by
  intro u v huv
  obtain ⟨n, hn⟩ := exists_nat_gt ((v - u) / δ)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing v with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_neg] at hn
    exact (not_le_of_gt hn huv).elim
  | succ n ih =>
    rcases le_total (v - u) δ with h | h
    · simpa using step v _ (sub_nonneg.mpr huv) h
    · apply le_trans _ (step v δ hδ.le le_rfl)
      push_cast at hn
      exact ih (by linarith only [h]) (by linarith only [hn])

/--
Telescoping and exhaustion step. To prove `Ordinary`, suffices a step
estimate for any two slots forming a rectangle, implementing the change
in x by the first slot and the compensation at z by the second slot.
-/
public theorem ordinary_of_step [N.Basic] {G : PhaseGroup} {C : Cost G}
    (hc : C.Good) (r : WGraph Three → Profile G)
    (lsc : ∀ B, (r B).Lsc) (mass : ∀ B, (r B).mass = (B x z).mass)
    (step : ∀ (B : WGraph Three) (b t w : ℝ), 0 < b →
      ∀ (p q : Profile G), C.Regular p → C.Regular q → (r B).Rect p q →
        b * (v3 N B b t w - v3 N B b (t - p.mass) w) ≤
          (v2 N (B.sub left) b t - v2 N (B.sub left) b (t - p.mass)) *
            v2 N (B.sub right) b (w - q.mass)) :
    Ordinary N := by
  intro B b u u' w hb hu
  obtain ⟨q, hq, hi, -, pt⟩ := hc.exhaust (lsc B)
  have qm : Tendsto (fun n => (q n).mass) atTop (𝓝 ((B x z).mass)) := by
    rw [← mass B]
    exact Profile.tendsto_mass (Profile.tendsto_of_dominated (r B)
      (.of_forall fun n => (hi n).le) pt)
  apply ge_of_tendsto' ((((continuous_v2 N _ _).tendsto _).comp
    (qm.const_sub w)).const_mul _)
  intro n
  let c := v2 N (B.sub right) b (w - (q n).mass)
  change _ ≤ _ * c
  have switch (a b c d : ℝ) : a - b ≤ c - d ↔ d - b ≤ c - a := by
    constructor <;> intro h <;> linarith only [h]
  rw [mul_sub, sub_mul, switch]
  obtain ⟨δ, hδ, cell⟩ := hc.cell (fun _ : Unit => r B) (fun _ => q n) (fun _ => hi n)
  apply mono_of_steps (fun t => v2 N (B.sub left) b t * c - b * v3 N B b t w) hδ _ hu
  intro t s hs hs'
  obtain ⟨p, hp, rfl, hr⟩ := cell s hs hs'
  have h := step B b t w hb p (q n) hp (hq n) (hr ())
  rw [mul_sub, sub_mul] at h
  exact (switch ..).mp h

/-!
We set actual widths using just the *forward* masses. On centering in
order y,x,z, effective widths have vanishing discrepancies, even on
removing z or x (if removing x, we also compensate at z for the removed xz
edge, as in `Ordinary`).
-/

def widths2 (B : WGraph Two) (b u : ℝ) :=
  B.eff (two b (u + (B i j).mass))

def widths3 (B : WGraph Three) (b u w : ℝ) :=
  B.eff (three b (u + (B y x).mass) (w + (B y z).mass + (B x z).mass))

theorem Ordinary.widths (h : Ordinary N) (B : WGraph Three)
    {b u u' : ℝ} (w : ℝ) (hb : 0 < b) (hu : u ≤ u') :
    b * (N.vol B (widths3 B b u' w) - N.vol B (widths3 B b u w)) ≤
      (N.vol (B.sub left) (widths2 (B.sub left) b u') -
        N.vol (B.sub left) (widths2 (B.sub left) b u)) *
        N.vol (B.sub right) (widths2 (B.sub right) b w) := by
  have hh := h B b _ _ (w + (B y z).mass + (B x z).mass) hb
    (show u + (B y x).mass ≤ u' + (B y x).mass from add_le_add hu le_rfl)
  rw [add_sub_cancel_right] at hh
  exact hh

theorem widths2_eq (B : WGraph Two) (b u : ℝ) :
    widths2 B b u = two (b - (B i j).comass) u := by
  funext k
  cases k <;> simp [widths2, Edges.eff_apply, two, Edges.mass,
    Fintype.sum_sum_type, ← WaveSum.mass_star]

theorem widths3_eq (B : WGraph Three) (b u w : ℝ) :
    widths3 B b u w =
      three (b - (B y x).comass - (B y z).comass) (u - (B x z).comass) w := by
  funext k; rcases k with ((_ | _) | _)
  all_goals simp [widths3, Edges.eff_apply, three, two, Edges.mass,
      Fintype.sum_sum_type, ← WaveSum.mass_star, ← sub_sub]
  rw [sub_sub, add_assoc, add_sub_cancel_right]

theorem widths2_tendsto {B : ℕ → WGraph Two}
    (h : Tendsto (fun n => (B n i j).comass) atTop (𝓝 0)) (b u : ℝ) :
    Tendsto (fun n => widths2 (B n) b u) atTop (𝓝 (two b u)) := by
  simp only [widths2_eq]
  rw [tendsto_pi_nhds]
  rintro (_ | _)
  · simpa only [sub_zero] using! h.const_sub b
  · exact tendsto_const_nhds

theorem widths3_tendsto {B : ℕ → WGraph Three}
    (h : Tendsto (fun n => (B n y x).comass) atTop (𝓝 0))
    (h' : Tendsto (fun n => (B n y z).comass) atTop (𝓝 0))
    (h'' : Tendsto (fun n => (B n x z).comass) atTop (𝓝 0))
    (b u w : ℝ) :
    Tendsto (fun n => widths3 (B n) b u w) atTop (𝓝 (three b u w)) := by
  simp only [widths3_eq]
  rw [tendsto_pi_nhds]
  rintro ((_ | _) | _)
  · simpa only [sub_zero] using! (h.const_sub b).sub h'
  · simpa only [sub_zero] using! h''.const_sub u
  · exact tendsto_const_nhds

/-! ## Center limits -/

def order : Three → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

theorem order_inj : Function.Injective order := by
  rintro ((_ | _) | _) ((_ | _) | _) h <;> simp_all [order]

variable [N.CenterLimit]

theorem vol2_limit {B : ℕ → WGraph Two} {k : ℕ → Two → ℝ}
    {D : QHerm Two} {o : Two → ℕ}
    (hc : N.Centering atTop o B k D)
    (ho : o i ≤ o j) {b u : ℝ} (hw : N.width D = two b u) :
    Tendsto (fun n => N.vol (B n) (widths2 (B n) b u)) atTop (𝓝 (N.V 0 D)) := by
  have ht := widths2_tendsto (hc.forward ho) b u
  rw [← hw] at ht
  simpa only [zero_add] using N.V_tendsto 0 (hc.changeWidths ht (by simp))

theorem vol3_limit {B : ℕ → WGraph Three} {k : ℕ → Three → ℝ}
    {D : QHerm Three}
    (hc : N.Centering atTop order B k D)
    {b u w : ℝ} (hw : N.width D = three b u w) :
    Tendsto (fun n => N.vol (B n) (widths3 (B n) b u w)) atTop (𝓝 (N.V 0 D)) := by
  have ht := widths3_tendsto (B := B)
    (hc.forward (by decide)) (hc.forward (by decide)) (hc.forward (by decide)) b u w
  rw [← hw] at ht
  simpa only [zero_add] using N.V_tendsto 0 (hc.changeWidths ht (by simp))

omit [N.CenterLimit] in
theorem widths_left {D : QHerm Three} {b u w : ℝ} (hw : N.width D = three b u w) :
    N.width (D.submatrix left) = two b u := by rw [N.width_submatrix, hw]; rfl

omit [N.CenterLimit] in
theorem widths_right {D : QHerm Three} {b u w : ℝ} (hw : N.width D = three b u w) :
    N.width (D.submatrix right) = two b w := by
  rw [N.width_submatrix, hw]
  funext k; cases k <;> rfl

theorem Ordinary.center (h : Ordinary N) {D E : QHerm Three}
    (off : ∀ i j, i ≠ j → E i j = D i j)
    {b u u' w : ℝ} (hw : N.width D = three b u w) (hw' : N.width E = three b u' w)
    (hb : 0 < b) (hu : u ≤ u') :
    b * (N.V 0 E - N.V 0 D) ≤
      (N.V 0 (E.submatrix left) - N.V 0 (D.submatrix left)) * N.V 0 (D.submatrix right) := by
  have l : Function.Injective left := inl_injective
  have r : Function.Injective right := by rintro (_ | _) (_ | _) h <;> cases h <;> rfl
  have d := N.canon_spec D order_inj
  have e := d.reset E off
  apply le_of_tendsto_of_tendsto' (((vol3_limit e hw').sub (vol3_limit d hw)).const_mul b)
    (((vol2_limit (e.sub left l) (by decide) (widths_left hw')).sub
       (vol2_limit (d.sub left l) (by decide) (widths_left hw))).mul
       (vol2_limit (d.sub right r) (by decide) (widths_right hw)))
  exact fun n => h.widths _ _ hb hu

omit [N.CenterLimit] in
theorem right_pair (D : QHerm Two) (q : QCol Two) (T : ℝ) :
    (N.aug D q T).submatrix right =
      N.aug (D.submatrix inl) (q.submatrix inl id) T := by
  ext (_ | _) (_ | _) : 2 <;> rfl

public theorem Ordinary.triSlot (h : Ordinary N) : N.TriSlot where
  tri_slot D q hy _ := by
    intro s T hs _ E
    have off : ∀ i j, i ≠ j → (N.aug E q T) i j = (N.aug D q T) i j := by
      rintro (v | _) (w | _) ne
      · have vw : v ≠ w := fun eq => ne (congrArg inl eq)
        simp [E, vw]
      all_goals rfl
    have widths : N.width D = two (N.width D i) (N.width D j) := by
      funext k; cases k <;> rfl
    have hw : N.width (N.aug D q T) = three (N.width D i) (N.width D j) T := by
      rw [N.width_aug]
      exact congrArg (fun f => Sum.elim f (fun _ => T)) widths
    have hw' : N.width (N.aug E q T) = three (N.width D i) (N.width D j + s) T := by
      rw [N.width_aug, N.width_add, N.width_single]
      funext k; rcases k with ((_ | _) | _) <;> simp [three, two, i, j]
    rw [div_mul_eq_mul_div, le_div_iff₀' hy, ← right_pair]
    exact h.center off hw hw' hy (le_add_of_nonneg_right hs)

end OAI.NumberTheory.BSD.C09.Width.Triple
