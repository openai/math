module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Reader
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Linarith

/-!
# Generation by visible shifts in open seed regions

Sw-slopes S3 variant. The generated subfamily stays natural by splitting readers
down to small increments. At widths beyond a cutoff plus two step sizes, any seed
contribution is dominated by such a split; hence two shifts span.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

private theorem dec_nonneg {i : Bool} {a : ℝ} {e : Width} (ha : 0 < a)
    (he : 0 ≤ e) (hi : 2*a < e i) : 0 ≤ e - wp i a 0 := by
  rw [sub_nonneg, width_le_iff i, wp_self, wp_not]
  exact ⟨by linarith, he _⟩

private theorem step_induction {a : ℝ} (ha : 0 < a) {P : Width → Prop}
    (small : ∀ e, 0 ≤ e → (∀ i, e i ≤ 2*a) → P e)
    (step : ∀ e i, 0 ≤ e → 2*a < e i → P (e-wp i a 0) → P e)
    (e : Width) (he : 0 ≤ e) : P e := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((e false + e true) / a)
  rw [div_lt_iff₀ ha] at hn
  induction n generalizing e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    exact absurd hn (not_lt_of_ge (add_nonneg (he _) (he _)))
  | succ n ih =>
    by_cases h : ∀ i, e i ≤ 2*a
    · exact small e he h
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply step e i he hi
    apply ih _ (dec_nonneg ha he hi)
    rw [Nat.cast_succ] at hn
    cases i <;> simp [wp] <;> linarith

namespace Palette

variable {C : Canopy} {D : DivSys} {R : Reader C} (A : Palette C D)
variable {u v : Set Width} {x : C.Crown} {w : Width}

theorem gen_mono (h : u ⊆ v) (x) : A.gen u x ≤ A.gen v x :=
  iSup_mono fun _ => iSup_mono fun _ => C.mono _ (mask_mono h le_rfl)

theorem le_gen {p} (hp : 0 ≤ p) :
    C.shift (A.ink p) (mask u x) ≤ A.gen u x :=
  le_iSup₂ (f := fun q (_ : 0 ≤ q) => C.shift (A.ink q) (mask u x)) p hp

theorem mask_le_gen (u) (x) : mask u x ≤ A.gen u x := by
  simpa using A.le_gen (u := u) (x := x) le_rfl

theorem gen_full (hw : w ∈ u) (x) : x w ≤ A.gen u x w :=
  (mask_in hw x).symm.trans_le (A.mask_le_gen ..)

theorem gen_le (u) (hx : R.Natural x) : A.gen u x ≤ x :=
  iSup₂_le fun p _ => (C.mono _ (mask_le _ _)).trans (hx.shift_le (A.ink p))

theorem gen_spots (u) (x) :
    A.gen u x = ⨆ p, ⨆ (_ : 0 ≤ p), ⨆ w ∈ u, C.shift (A.ink p) (spot w x) := by
  rw [gen, ← spots_mask]
  simp only [C.shift_iSup]

theorem spot_le_gen (hw : w ∈ u) (x) : spot w x ≤ A.gen u x :=
  (spot_le_iff ..).mpr (A.gen_full hw x)

theorem shift_gen_le {p} (hp : 0 ≤ p) (u) (x) :
    C.shift (A.ink p) (A.gen u x) ≤ A.gen u x := by
  rw [gen, C.shift_iSup]
  refine iSup_le fun q => ?_
  rw [C.shift_iSup]
  refine iSup_le fun hq => ?_
  rw [← C.add, ← A.add hp hq]
  exact A.le_gen (add_nonneg hp hq)

private theorem read_seed (hA : A.Rich R) (hu : Room u) (hx : R.Natural x)
    (hw : w ∈ u) (e) (he : 0 ≤ e) : R.read e (spot w x) ≤ A.gen u x := by
  obtain ⟨a, ha, room⟩ := hu w hw
  refine step_induction ha (P := fun f => R.read f (spot w x) ≤ A.gen u x) ?_ ?_ e he
  · intro f hf hb
    have h : R.read f (spot w x) ≤ x :=
      ((OrderHomClass.mono (R.read f)) (spot_le _ _)).trans (hx hf)
    rw [(R.homogeneous f (here_spot w x)).le_iff]
    exact (h _).trans (A.gen_full (room hf hb) x)
  · intro f i hf hi ih
    obtain ⟨p,q,hp,hq,-,-,split⟩ := hA i ha
    refine (split hf hi _).trans (sup_le ?_ ?_)
    · exact (C.mono _ ih).trans (A.shift_gen_le hp u x)
    · exact (C.mono _ ih).trans (A.shift_gen_le hq u x)

theorem natural_gen (hA : A.Rich R) (hu : Room u) (hx : R.Natural x) :
    R.Natural (A.gen u x) := by
  intro e he
  conv_lhs => rw [gen_spots]; simp only [map_iSup, R.comm]
  exact iSup₂_le fun p hp => iSup₂_le fun w hw =>
    (C.mono _ (A.read_seed hA hu hx hw e he)).trans (A.shift_gen_le hp u x)

theorem gen_span (hn : R.Natural (A.gen u x))
    {i : Bool} {a : ℝ} (ha : 0 < a) {p q}
    (split : ∀ {e}, 0 ≤ e → 2*a < e i → R.Splits p q (wp i a 0) e)
    (v : Width) (hv : ∀ w ∈ u, w i + 2*a < v i) :
    A.gen u x v ≤ (C.shift p (A.gen u x) ⊔ C.shift q (A.gen u x)) v := by
  conv_lhs => rw [gen_spots]; simp only [iSup_apply]
  refine iSup₂_le fun r _ => iSup₂_le fun w hw => ?_
  let e := C.wt (A.ink r)
  by_cases h : v = w+e
  · have hi : 2*a < e i := by
      specialize hv w hw
      rwa [h, Pi.add_apply, add_lt_add_iff_left] at hv
    have he : 0 ≤ e := C.nonneg _
    have h₁ := (C.mono (A.ink r) (A.spot_le_gen hw x)).trans (R.dominates _ _)
    have h₂ := hn (dec_nonneg ha he hi)
    exact ((h₁.trans (split he hi _)).trans
      (sup_le_sup (C.mono p h₂) (C.mono q h₂))) v
  · rw [C.homogeneous _ (here_spot ..) h]
    exact bot_le

theorem gen_zero (i : Bool) (h : ∀ w ∈ u, w i ≤ 0) (x) : A.gen u x = ⊥ := by
  have hm : mask u x = ⊥ :=
    le_bot_iff.mp ((mask_le_iff ..).mpr fun w hw => (leaf_eq_bot _ _ _ (h w hw)).le)
  simp [gen, hm]

end Palette

def below (i : Bool) (t : ℝ) : Set Width := {w | w i < t}

theorem room_below (i t) : Room (below i t) := by
  intro w hw
  change w i < t at hw
  refine ⟨(t-w i)/3, by linarith, fun {e} _ hb => ?_⟩
  change w i + e i < t
  linarith [hb i]

theorem Room.inter {u v} (hu : Room u) (hv : Room v) : Room (u ∩ v) := by
  intro w hw
  obtain ⟨a,ha,ra⟩ := hu w hw.1
  obtain ⟨b,hb,rb⟩ := hv w hw.2
  refine ⟨min a b, lt_min ha hb, fun {e} he h => ⟨ra he ?_, rb he ?_⟩⟩
  · intro i; linarith [h i, min_le_left a b]
  · intro i; linarith [h i, min_le_right a b]

end OAI.NumberTheory.Langlands.BlochKato.Square
