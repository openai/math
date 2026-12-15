module

public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.JetBounds.Coefficients

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Profile Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

namespace ProbeCalculus.BProbe

variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]

/-- Reading a bounded probe on an atomic alphabet. -/
def read (P : BProbe L I X) (g : ∀ i, Z i → X i) :
    Read L (fun i => Env.atom I (Z i)) :=
  P.raw.read g

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] in
theorem atom_typed {g : ∀ i, Z i → X i} :
    ∀ᶠ i in u, (Env.atom I (Z i)).Typed I (g i) :=
  Eventually.of_forall fun _ => Env.typed_atom

theorem sees_read {W : World L} {z : W.Val Z} {P : BProbe L I X} {g : ∀ i, Z i → X i} :
    W.Sees (P.read g) z ↔
      W.Assigns (fun i => Env.atom I (Z i)) z ∧ W.Has P.raw (fun i w => g i (z i w)) :=
  World.sees_read atom_typed

theorem cost_read_id (P : BProbe L I X) :
    (P.read (fun _ => id)).cost = scale u I P.cap := by
  simpa only [read, Probe.cost_read_id, raw_bot, defect_bot] using
    (scale_defect P ⊥).symm

theorem read_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i → X i) :
    (P.pull f).read g = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W z hz => ?_
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hz
  rw [sees_read, sees_read, has_pull, World.has_tap, and_iff_right (ht.map g),
    and_iff_right (ha.map g)]

end ProbeCalculus.BProbe

namespace Jets

open ProbeCalculus.BProbe

variable {p : Nat.Primes} {b : Budget p}
variable {D : Band} {t E : ℝ} {f g k : Strip b}

namespace Curved

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Strip b → BProbe L I X}

theorem pull (h : Curved P) (e : ∀ i, Y i →+ X i) : Curved (fun g => (P g).pull e) := by
  intro t f g k hc Z _ _ z
  change Read.Interp t (read _ z) (read _ z) (read _ z)
  rw [read_pull, read_pull, read_pull]
  exact h hc _

theorem cap_convex (h : Curved P) (hc : Strip.Chord t f g k) :
    (P k).cap ≤ (1-t) * (P f).cap + t * (P g).cap := by
  rw [← scale_le u I, map_add, ← smul_eq_mul, map_smul, ← smul_eq_mul, map_smul,
    ← cost_read_id, ← cost_read_id, ← cost_read_id]
  exact (h hc _).cost hc.1

/-- If capacity is bounded by a multiple of area and saturates on
tiny rectangles covering a period, then it saturates on any profile
supported in a period. -/
theorem saturation (h : Curved P) (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (P g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (P g).cap)
    (hs : g.Simple) : (P g).cap = c * g.area := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, hc, hf, hl⟩ := Strip.reflect ho hE
  apply (upper g).antisymm
  by_contra! hlt
  refine lt_irrefl (c * k.area) <| calc
    _ ≤ (P k).cap := lower _ hd hf hl
    _ ≤ _ := h.cap_convex hc
    _ < (1-t) * (c * f.area) + t * (c * g.area) :=
      add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (upper _) (sub_nonneg.mpr hc.1.2))
        (mul_lt_mul_of_pos_left hlt ht)
    _ = _ := by rw [hc.area]; ring

end Curved

variable {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)

theorem cap_tap_prime (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (m : ℕ) (ht : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => ModO K (p.val ^ m))).cap =
      m * (Module.finrank ℚ K * (Real.log p.val * t)) := by
  rw [cap_tap ht, ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring

namespace Frame

variable (I)

theorem stable_F (g : Strip b) : (T.F I g).Stable := T.stable I g

@[simp] theorem F_bot : T.F I ⊥ = ⊥ := by rw [← cap_eq_zero]; simp [cap_F]

theorem F_sup (f g : Strip b) : T.F I (f ⊔ g) = T.F I f ⊔ T.F I g :=
  T.sup_F I (fun _ _ => rfl)

theorem F_mono : Monotone (T.F I) :=
  fun _ _ h => sup_eq_right.mp ((T.F_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))

theorem cap_split (hd : Disjoint f g) {A B : BProbe L I T.X}
    (ha : A ≤ T.F I f) (hb : B ≤ T.F I g) :
    (A ⊔ B).cap = A.cap + B.cap := by
  have hf := cap_modular (T.F I f) (T.F I g)
  rw [← F_sup, cap_F, cap_F, cap_F, Strip.area_sup hd, mul_add, mul_add,
    add_eq_left] at hf
  have := (cap_mono (inf_le_inf ha hb)).trans_eq hf
  rw [← cap_modular, this.antisymm (cap_nonneg _), add_zero]

theorem saturation {A : Strip b → BProbe L I T.X}
    (curved : Curved A)
    (sub : ∀ g, A g ≤ T.F I g) (sup : ∀ f g, A (f ⊔ g) = A f ⊔ A g)
    (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (A g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (A g).cap)
    (g : Strip b) : (A g).cap = c * g.area := by
  refine Strip.induction_simple (fun _ => curved.saturation c hE upper lower) ?_ g
  intro f g hd hf hg
  rw [sup, T.cap_split I hd (sub _) (sub _), hf, hg, Strip.area_sup hd, mul_add]

theorem cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.ghost s I g).cap = g.area := by
  rw [← one_mul g.area]
  exact T.saturation I (T.interp_ghost hs I) (T.ghost_le hs I)
    (fun _ _ => T.sup_ghost hs I fun _ _ => rfl) 1
    (div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) s.1))
    (fun g => (T.cap_ghost_le hs I g).trans_eq (one_mul _).symm)
    (fun g _ _ hd hf hl => (one_mul _).trans_le (T.le_cap_ghost hs I g hd hf hl)) g

theorem F_cool (g : Strip b) (ht : 0 ≤ t) :
    (T.F I g).cool t = T.F I (g.cool t) :=
  T.cool_F I ht (fun _ _ => g.cool_apply ht _)

theorem star_F {c : P.R} (s : Slot p K) (hc : P.isTeich c) (hn : c ≠ 0)
    (g : Strip b) :
    T.C.star c (T.F I g) = T.F I (g.tilt (P.w s c)) :=
  T.teich I s hc hn (fun _ hr => g.tilt_apply (P.w_nonneg ..) hr)

/-- Literal map (additively). -/
def lit (i : ι) : ModO K (p.val ^ b.n) →+ T.X i :=
  (T.literal i).toAddMonoidHom

theorem cap_lit_F (hs : g.Simple) :
    ((T.F I g).pull T.lit).cap = (T.F I g).cap := by
  rw [cap_F, ← mul_assoc]
  apply Curved.saturation (Curved.pull (T.interp_F I) T.lit) _ (log_prime_pos p) _ _ hs
  · intro g
    rw [mul_assoc, ← T.cap_F I]
    exact cap_pull_le ..
  · intro f D t hd hf hl
    have he : (T.F I f).pull T.lit = _ := T.saturate I f hd hf hl
    rw [he, cap_tap_prime K p b.n hf.1, hf.area, hd.len, mul_assoc]

variable {I}

theorem cap_lit {A : BProbe L I T.X} (hs : g.Simple) (ha : A ≤ T.F I g) :
    (A.pull T.lit).cap = A.cap :=
  cap_pull_sub _ ha (T.cap_lit_F I hs)

theorem lit_star (a : 𝓞 K) (A : BProbe L I T.X) :
    (T.C.star (P.of a) A).pull T.lit =
      (A.pull T.lit).pull (fun _ => .mulLeft (modO _ a)) := by
  rw [Coeff.star, pull_pull, pull_pull]
  refine pull_congr _ ?_
  filter_upwards [T.compatible a] with i h x
  change T.C.rep (P.of a) i * T.literal i x = T.literal i (modO _ a * x)
  rw [map_mul, h]

end Frame
end Jets
end OAI.NumberTheory.Beal
