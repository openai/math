module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Trio.Rounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow

/-!
# Thresholds for the first cells

Dovetail the thresholds in `Local.Aglow` with our boards filter. Apply
nominal detection and horizontal matching in vertex/double-edge
channels to start the consensus argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

open Function Filter Trio

open DC in
private lemma cycle_iso {X Y : DC R} (f : X ⟶d Y) (h : Bijective f.f) :
    Bijective (f.cycles 0) :=
  ⟨fun _ _ e => Subtype.ext (h.1 (congrArg Subtype.val e)),
   fun v => ⟨(f.inv h).cycles 0 v, Subtype.ext (by simp)⟩⟩

omit [Fact p.Prime] in
lemma entrance_iso : Bijective (entrance U p) := by
  refine Tower.Hom.L_bijective _ _ (fun n => ?_)
  exact (cycle_iso _ ((U.F n).rf_empty_bij _)).comp (U.Wcycles_bijective 0 n)

structure Gates (p : ℕ) (w : ℕ) (ρ L : ℝ) (b : Board) : Prop where
  high (i) : L ≤ b.q i
  tight (i) : ρ * b.q i ≤ b.q (i+1)
  short (i) : b.q (i+1) ≤ p * b.q i
  thick : b.Thick (2*w-1)

lemma after_gate (w : ℕ) {P : ∀ b, Rider p b → Prop}
    (h : ∀ ρ : ℝ, 1 < ρ → ρ ≤ p → ∃ L, ∀ b r, Gates p w ρ L b → P b r) :
    ∀ᶠ b in boards, ∀ r, P b r := by
  let f ρ L := ∀ b r, Gates p w ρ L b → P b r
  filter_upwards [boards_a (fun t _ => Classical.epsilon (f (Real.exp t))),
    Board.thick (2*w-1)] with b high th r
  let ρ := Real.exp b.τ

  have late : f ρ (Classical.epsilon (f ρ)) :=
    Classical.epsilon_spec (h ρ (Real.one_lt_exp_iff.mpr r.pos) r.ratio.le)
  apply late b r
  refine ⟨fun i => high.le.trans ?_, fun i => ?_, fun i => ?_, th⟩
  · rw [← b.q_zero]
    exact r.toReady.q_strictMono.monotone (Nat.zero_le _)
  · rw [b.q_succ, mul_comm]
  · rw [b.q_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right r.ratio.le (r.toReady.q_pos i).le

namespace BandSet

variable (B : BandSet U p ι)

abbrev LitCell (b) (r : Rider p b) (w : ℕ) (x : ↥B.J) (i : ℕ) :=
  hearCell B x (cell r w i)

abbrev First (x : ↥B.J) (w : ℕ) (b) (r : Rider p b) :=
  ∀ i, i < 2*b.m → ∀ t, micIn U p x t ∈ B.LitCell b r w x i → t = 0

abbrev Second (e : Edge B.J) (w : ℕ) (b) (r : Rider p b) :=
  ∀ d (T : Trio B b d), e.step = 1 → ∀ i j, b.Linked i j →
    ∀ u v, T.Match e (cell r w i) (cell r w j) u v →
      ∃ t, u - micIn U p e.x t ∈ B.LitCell b r w e.x i ∧
           v - micIn U p e.y t ∈ B.LitCell b r w e.y j

lemma starts
    (f : ∀ x w, 0 < w → ∀ᶠ b in boards, ∀ r, B.First x w b r)
    (g : ∀ e w, 0 < w → ∀ᶠ b in boards, ∀ r, B.Second e w b r) :
    ∀ᶠ b in boards, ∀ r d (T : Trio B b d) w, 0 < w → w ≤ B.kit.w → T.Starts r w := by
  have ff : ∀ᶠ b in boards, ∀ w : Set.Ioc 0 B.kit.w, ∀ x r, B.First x w b r :=
    eventually_all.mpr fun w => eventually_all.mpr fun x => f x w w.property.1
  have gg : ∀ᶠ b in boards, ∀ w : Set.Ioc 0 B.kit.w, ∀ e r, B.Second e w b r :=
    eventually_all.mpr fun w => eventually_all.mpr fun e => g e w w.property.1
  filter_upwards [ff, gg] with b f g r d T w hw wk
  let w' : Set.Ioc 0 B.kit.w := ⟨w, hw, wk⟩
  exact {
    uniq x i hi _ _ h := sub_eq_zero.mp (f w' x r i hi _ (by rw [map_sub]; exact h))
    link e i j s := g w' e r d T s i j
  }

end BandSet

omit [Fact p.Prime] in
private lemma one_power
    {A V : Type} [Semiring A] [AddCommMonoid V] [Module R V]
    (f : A →+* Module.End R V) (a) {w : ℕ} (hw : 0 < w) :
    LinearMap.range (f (a^w)) ≤ LinearMap.range (f a) := by
  cases w with
  | zero => omega
  | succ n =>
    rw [pow_succ', map_mul]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩

namespace BandSet

variable (S : Stage K) (B : BandSet (S.spools.warp p) p ι)

lemma first (detect : Aglow.Detect S B.g) (x : ↥B.J) (w) (hw : 0 < w) :
    ∀ᶠ b in boards, ∀ r, B.First x w b r := by
  refine after_gate w (P := B.First x w) (fun ρ lo hi => ?_)
  obtain ⟨L, _, f⟩ := detect x lo hi
  refine ⟨L, fun b r g i hi t mt => ?_⟩
  apply entrance_iso.injective
  rw [map_zero]
  have lit := (read_cue (B := B) (x := x) r hi w _).mp mt
  exact f (g.high i) (g.tight i) _
    (one_power (knob B.g (B.vertex x 0).sees) _ hw lit)

lemma second (card : B.J.card = 4) (horizontal : Aglow.Horizontal S B.g)
    (e : Edge B.J) (w) (hw : 0 < w) :
    ∀ᶠ b in boards, ∀ r, B.Second e w b r := by
  refine after_gate w (P := B.Second e w) (fun ρ lo hi => ?_)
  obtain ⟨L, _, f⟩ := horizontal e.val_ne lo hi
  refine ⟨L, fun b r g d T he i j ij u v h => ?_⟩
  have sash := r.sash card e K
  have nn : (0 : ℝ) ≤ 2*w-1 := by
    linarith [show (1 : ℝ) ≤ w by exact_mod_cast hw]
  obtain ⟨t', left, right⟩ := f (g.high i) (g.tight i) (g.short i)
    (g.high j) (g.tight j) (g.short j) hw sash.nonneg sash.compact
    (covers (B := B) r card he ij nn g.thick)
    (T.hears e 0) (T.lanes e 0).2 u v (T.played r ij h)
  obtain ⟨t, rfl⟩ := entrance_iso.surjective t'
  exact ⟨t, (read_cue r ij.1 w _).mpr left, (read_cue r ij.2.1 w _).mpr right⟩

end BandSet

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
