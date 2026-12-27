module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Gate.Gate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Loom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.OrCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Implementation of the vertical strand construction

The **cover** imposes all the digit (pin) constraints. As on the
charge side each negative score jump means a shift, on the tape
side it means passing a pin test modulo the better levels.
Thus the cover is woven in parallel with the charge.

Part of FullSha variant.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H

namespace BSD.FullSha.Terminal

variable {A : Arith} {V M : A.C}

namespace Strand

/-! ## Finitely many tests -/

def depths (f : SimpleScore (Cut V)) := f.op.grid.filter (0 < ·)

variable {f : SimpleScore (Cut V)}

lemma depth_pos {d : ℝ} (h : d ∈ depths f) : 0 < d :=
  (Finset.mem_filter.mp h).2

lemma depth_capture (f : SimpleScore (Cut V)) {d : ℝ} (hd : 0 < d) :
    f.strict (-d) = ⊤ ∨ ∃ u ∈ depths f, d ≤ u ∧ f.strict (-d) = f.strict (-u) := by
  rcases f.op.grid_grid.capture d with h | ⟨u, hu, h, e⟩
  · exact .inl h
  · exact .inr ⟨u, Finset.mem_filter.mpr ⟨hu, hd.trans_le h⟩, h, e⟩

lemma patch_inf [Bundle V] (v : Shift A) (hf : f.Rational) (hn : f ≤ 0) :
    v.patch f = (depths f).inf (fun d => sat (f.strict (-d)) ⊔ (v d).down V) := by
  refine le_antisymm (Finset.le_inf (fun d _ => ?_)) ((v.le_patch hf hn).mpr fun s => ?_)
  · simpa using v.patch_le_test hf (-d)
  obtain ⟨d, rfl⟩ : ∃ d, s = -d := ⟨-s, (neg_neg _).symm⟩
  rw [neg_neg]
  rcases le_or_gt d 0 with hd | hd
  · simp [v.of_nonpos hd]
  rcases depth_capture f hd with h | ⟨u, hu, h, e⟩
  · simp [h]
  rw [e]
  exact (Finset.inf_le hu).trans (sup_le_sup le_rfl (Depth.down_mono (v.monotone h) V))

/-! ## Cover -/

variable (T : Tape A) {K : Level} {p : Nat.Primes}

variable (F : Pins K p → SimpleScore (Cut V))

def cover (a : ℝ) : Cut (T.obj a ⊗ V) :=
  Finset.univ.inf fun v => (depths (F v)).inf fun d =>
    orCut (T.cut a (d • (Cell.place K v.val).pole)) ((F v).strict (-d))

lemma cover_le [T.Base] (a : ℝ) (v : Pins K p) {d : ℝ} (hd : 0 < d) :
    cover T F a ≤ orCut (T.cut a (d • (Cell.place K v.val).pole)) ((F v).strict (-d)) := by
  rcases depth_capture (F v) hd with h | ⟨u, hu, h, e⟩
  · simp [h, orCut]
  unfold cover
  rw [e]
  refine (Finset.inf_le (Finset.mem_univ v)).trans ((Finset.inf_le hu).trans (orCut_mono ?_ le_rfl))
  have hn := Cell.pole_nonneg (Cell.place K v.val)
  exact T.cut_antitone a (smul_nonneg hd.le hn) (smul_le_smul_of_nonneg_right h hn)

lemma lace_cover [Shifts A] [Neutral V]
    (hc : ∀ v, (F v).Clear) (hn : ∀ v, F v ≤ 0) (a : ℝ) :
    T.Lace K a ((Region.pins A K p).modify F) (cover T F a) := by
  rw [Region.modify_def, cover]
  refine Tape.Lace.finset_inf fun v _ => ?_
  rw [patch_inf _ (hc v).rational (hn v)]
  exact Tape.Lace.finset_inf fun _ hd => Tape.lace_pin v.val (depth_pos hd) ((hc v).strict _)

lemma preserves_meet {X : A.C} {u : Gate X M} {ι : Type*} {s : Finset ι} {B}
    (h : ∀ i ∈ s, u.Preserves (B i)) : u.Preserves (s.inf B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using u.preserves_top
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    exact (h _ (Finset.mem_insert_self ..)).inf (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma preserves_cover {u : Gate V M} (h : ∀ v, u.Fixes (F v)) (a : ℝ) :
    (u.before _).Preserves (cover T F a) :=
  preserves_meet fun v _ => preserves_meet fun _ _ =>
    (u.preserves_top.before _).sup (((h v).strict _).before _)

lemma pull_meet {X Y : A.C} {f : X ⟶ Y} {ι : Type*} {s : Finset ι} {B B'}
    (h : ∀ i ∈ s, pullCut f (B i) = B' i) : pullCut f (s.inf B) = s.inf B' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, pullCut_inf, h i (Finset.mem_insert_self ..),
        ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))]

lemma pull_cover [Shifts A] [H.Good A] [T.Good] [T.Detection] {q : Nat.Primes} (hq : q ≠ p) {a b : ℝ} (hab : a ≤ b) :
    pullCut (T.radix q a b ▷ V) (cover T F b) = cover T F a := by
  unfold cover
  refine pull_meet (fun v _ => pull_meet fun d hd => ?_)
  rw [← tensorHom_id, pullCut_orCut, pullCut_id, T.pull_radix_cut_place hab (depth_pos hd).le]
  rw [v.property]
  intro e
  apply hq
  exact Place.finite.inj e.symm

end Strand

open Strand

/-! ## Series attached to vertical data -/

structure VerticalData (T : Tape A) (K : Level) (p : Nat.Primes) (V : A.C) where
  Q : Pins K p → SimpleScore (Cut V)
  hc : ∀ v, (Q v).Clear
  L : ℝ
  hL : 0 ≤ L
  hlo : ∀ v, SimpleScore.const (-L) ≤ Q v
  hhi : ∀ v, Q v ≤ 0
  η : ℝ
  ε : ℝ
  z : ℝ
  hη : 0 < η
  hε : η ≤ ε
  hz : 0 < z

variable {K : Level} {p : Nat.Primes}

namespace VerticalData

variable {T : Tape A} (x : VerticalData T K p V)

/-- Scaled flags. -/
def F (v) := (x.Q v).scale x.z

lemma hr (v) : (x.Q v).Rational := (x.hc v).rational

lemma rat (v) : (x.F v).Rational := (x.hr v).scale _

lemma neg (v) : x.F v ≤ 0 :=
  (SimpleScore.scale_mono _ (x.hhi v)).trans_eq (SimpleScore.zero_scale _)

variable [Shifts A]

/-- Charged lattice. -/
def S := (Region.pins A K p).modify x.F

def D : Series T V where
  z := x.z
  flag := spend (Region.pins A K p) x.Q x.L x.η x.z
  lane a X := cover T x.F a ⊓ T.Γ a X
  toll := latticeDeg x.S

lemma E (s a) : x.D.E s a = cover T x.F a ⊓ T.Γ a (x.D.L s) := rfl

variable [Neutral V]

lemma full : liftCut x.S = ⊤ := Region.liftCut_modify ..

lemma tone_S : tone x.S = (Region.pins A K p).hn x.F :=
  (Region.hn_eq_tone _ x.rat x.neg).symm

lemma threshold (s : ℝ) :
    ∃ t, x.z * s ≤ t ∧ t ≤ x.z * (s + x.η) ∧ x.D.flag.level s = (tone x.S).level t := by
  rw [x.tone_S]
  exact spend_threshold _ _ (Region.sum_weight_pins ..) x.hr x.hlo x.hhi x.hη x.hz s

lemma rational : x.D.flag.Rational := by
  intro s
  obtain ⟨t, -, -, h⟩ := x.threshold s
  rw [h]
  exact rational_level_tone x.full _

lemma top : x.D.toll ⊤ = x.z * ∑ v, v.mass * (x.Q v).trace := by
  change latticeDeg x.S _ = _
  rw [latticeDeg_top, S, Region.subdeg_modify _ x.rat x.neg, Neutral.deg_zero, zero_add,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Region.weight_pins, F, SimpleScore.trace_scale _ x.hz.le, mul_left_comm]

lemma gap (s) :
    x.D.toll (x.D.L s) - x.D.toll (x.D.L (s-x.ε)) ≤
      x.z * (2*x.ε-s) * (size (x.D.L s) - size (x.D.L (s-x.ε))) := by
  obtain ⟨t, -, ht, e⟩ := x.threshold (-(s-x.ε))
  change x.D.L (s-x.ε) = _ at e
  have hr : Rational (x.D.L s) := x.rational _
  refine (latticeDeg_tone x.full e hr).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact ht.trans (mul_le_mul_of_nonneg_left (by linarith [x.hε]) x.hz.le)
  · exact sub_nonneg.mpr (size_mono (x.D.mono_L (sub_le_self _ (x.hη.le.trans x.hε))))

variable [H.Good A] [T.Good] [T.Detection]

omit [H.Good A] [T.Good] [T.Detection] in
lemma lace (a) : T.Lace K a x.S (cover T x.F a) :=
  lace_cover _ _ (fun v => (x.hc v).scale _) x.neg a

lemma core : x.D.flag.All (T.Core K) := by
  intro s
  obtain ⟨t, -, -, h⟩ := x.threshold s
  rw [h]
  exact (x.lace 0).core_tone _

lemma clear (s a) : Clear (x.D.E s a) := by
  rw [x.E]
  exact (x.lace a).clear.inf ((x.core _).clear_Γ _)

lemma wall {s a} {m : Profile} (hm : m.Regular K) (ha : x.z * min s x.L ≤ a - m.mu) :
    size (x.D.E s a ⊓ cylL (T.kernel a m) V) =
      (a - m.mu) * size (x.D.L s) + x.D.toll (x.D.L s) := by
  obtain ⟨t, ht, -, e⟩ := x.threshold (-min s x.L)
  have hl : x.D.L s = (tone x.S).level t :=
    (level_spend_min _ _ s).symm.trans e
  rw [mul_neg, neg_le] at ht
  exact (x.lace a).rank_tone hl hm (ht.trans ha)

lemma rules : x.D.Rules K p x.ε where
  z_pos := x.hz
  toll_bot := latticeDeg_bot _
  rational := x.rational
  core := x.core
  L_neg hs := level_spend_neg _ _ x.hL hs
  clear_E := x.clear
  mono_E h a := inf_le_inf_left _ ((x.core _).Γ_mono (x.core _) (x.D.mono_L h) a)
  le_Γ _ _ := inf_le_right
  pull_E hq _ _ _ hab s := by
    rw [x.E, x.E, pullCut_inf, pull_cover _ _ hq hab]
    have hl : T.Core K (x.D.L s) := x.core _
    rw [hl.pull_radix_Γ _ hab]
  size_E h _ := by
    have h' := (mul_le_mul_of_nonneg_left (min_le_left _ x.L) x.hz.le).trans h
    simpa [cylL] using x.wall .zero (by simpa using h')
  toll_gap := x.gap

lemma admits [Neutral M] {u : Gate V M} (hu : ∀ v, u.Fixes (x.Q v)) : x.D.Admits u := by
  have := tensorSlope_good A
  have hg (v) : u.Fixes (x.F v) := (hu v).scale _
  have hf : u.Fixes x.D.flag := by
    intro s
    obtain ⟨t, -, -, h⟩ := x.threshold s
    rw [h, x.tone_S]
    exact Gate.preserves_level_hn _ x.rat hg t
  refine ⟨hf, fun s a => ?_⟩
  rw [x.E]
  exact (preserves_cover _ _ hg a).inf ((hf _).Γ (x.core _) a)

lemma vertical : Vertical x.Q x.L x.η x.ε x.D where
  flag := rfl
  rules := x.rules
  admits := x.admits
  toll_top := x.top
  size_wall := x.wall
  pin s a v d hd := by
    rw [x.E]
    have h := cover_le T x.F a v (mul_pos x.hz hd)
    have he : (x.F v).strict (-(x.z * d)) = (x.Q v).strict (-d) := by
      rw [F, SimpleScore.strict_scale _ x.hz, neg_div, mul_div_cancel_left₀ _ x.hz.ne']
    rw [he] at h
    exact inf_le_left.trans h

end VerticalData

public theorem exists_vertical_impl (T : Tape A) [Shifts A] [H.Good A] [T.Good] [T.Detection]
    [Neutral V] (Q : Pins K p → SimpleScore (Cut V))
    (hc : ∀ v, (Q v).Clear) {L η ε z : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ v, SimpleScore.const (-L) ≤ Q v) (hhi : ∀ v, Q v ≤ 0)
    (hη : 0 < η) (hε : η ≤ ε) (hz : 0 < z) :
    ∃ D : Series T V, D.z = z ∧ Vertical Q L η ε D := by
  let x : VerticalData T K p V := ⟨Q, hc, L, hL, hlo, hhi, η, ε, z, hη, hε, hz⟩
  exact ⟨x.D, rfl, x.vertical⟩

end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
