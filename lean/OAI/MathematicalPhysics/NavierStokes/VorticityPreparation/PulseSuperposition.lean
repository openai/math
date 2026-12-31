module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
public import OAI.Analysis.AsymptoticField.Thicken

/-!
# Playing many pulses on a timeline

Common technology for:

* performances of words in the quiet-pulse construction;
* the stirring itself (III Nest), e.g., when playing a
  hyperfinite list of quiet pulses with priced prefixes;
* and other clients of unit-pulse repetition.

Given a timeline and a `Bar` (pulses and their cut maps),
`Bar.Fits.good` certifies the splice `Bar.mix`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Quiet
open Set
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol

/-! ## Whole-axis pulses and families -/

section

variable [Scale]
variable {W ε T : ℝ} {P : Play}

private lemma third {t : 𝓡} (ht : ‖t‖ < 1) : t ≤ 1 / 3 := by
  by_contra! h
  have := norm_mono (by norm_num) h.le
  rw [norm_div, norm_one, norm_ofNat_col, div_one] at this
  exact ht.not_ge this

lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Pulse.sound
    {e} (h : P.Pulse W ε T e) :
    Sound W ε T P where
  good := h.good
  before _ ht := h.before (ht.elim (fun a => a.trans (by norm_num))
    (fun a => third (a.trans_le h.good.time_le)))
  after {t} ht := by
    rw [(h.after (by norm_num)).f]
    apply h.after
    rcases ht with h' | h'
    · exact le_trans (by norm_num) h'
    · rw [norm_sub_rev] at h'
      linarith [third (h'.trans_le h.good.time_le)]

namespace Sound

lemma start (hp : Sound W ε T P) : P.f 0 = id := (hp.before (.inl le_rfl)).f

/-- Backwards. -/
def flip (P : Play) : Play :=
  (P.inTime 1 (-1)).pre (P.b 1) (P.f 1)

lemma finishFlip (hp : Sound W ε T P) : (flip P).f 1 = P.b 1 := by
  change P.f (1 + -1 * 1) ∘ P.b 1 = _
  rw [mul_one, add_neg_cancel, hp.start]; rfl

lemma backward_prefix [Play.Laws] (hp : Sound W ε T P)
    (hs : Play.Prefix 1 (P.b 1) (P.f 1)) :
    Sound W ε T (flip P) where
  good := by
    simpa only [mul_one, flip] using
      (hp.good.inTime 1 (b := -1) hp.good.time_pos le_rfl (by simp)).pre hs
  before {t} ht := by
    have h : P.Rest (1 + -1 * t) (P.f 1) := hp.after (by
      rcases ht with h | h
      · left; linarith
      · right; simpa)
    rw [← show P.f 1 ∘ P.b 1 = id from funext hs.left]
    exact h.inTime.pre _ _
  after {t} ht := by
    have h : P.Rest (1 + -1 * t) id := hp.before (by
      rcases ht with h | h
      · left; linarith
      · right; simpa only [neg_one_mul, ← sub_eq_add_neg, norm_sub_rev _ t])
    rw [hp.finishFlip]
    exact h.inTime.pre _ _

end Sound

variable {I J : Type} {I₀ J₀ : ℕ → Type} [Model I I₀] [Model J J₀]

/-- Family of whole-axis plays. -/
def Grouped (P : I → Play) (S : Set I := univ) : Prop := Play.Family P (S ×ˢ univ)

namespace Grouped

variable {P : I → Play} {S : Set I}

lemma iff : Grouped P ↔ Play.Family P univ := by simp [Grouped]

lemma fEnd (hp : Grouped P S) :
    NearlyInternalOn (fun p : I × AsymptoticVector3 => (P p.1).f 1 p.2) (S ×ˢ univ) :=
  (Play.Family.f hp).comp ((NearlyInternalOn.id.fst.prod (.const 1)).prod NearlyInternalOn.id.snd)
    (fun _ h => ⟨⟨h.1, trivial⟩, trivial⟩)

lemma bEnd (hp : Grouped P S) :
    NearlyInternalOn (fun p : I × AsymptoticVector3 => (P p.1).b 1 p.2) (S ×ˢ univ) :=
  (Play.Family.b hp).comp ((NearlyInternalOn.id.fst.prod (.const 1)).prod NearlyInternalOn.id.snd)
    (fun _ h => ⟨⟨h.1, trivial⟩, trivial⟩)

lemma flip (hp : Grouped P S) : Grouped (Sound.flip ∘ P) S :=
  Play.family_pre (Play.family_inTime hp (.const _) (.const _)) hp.bEnd hp.fEnd

lemma comp (hp : Grouped P S) {g : J → I} {T : Set J}
    (hn : NearlyInternalOn g T) (hm : MapsTo g T S) : Grouped (P ∘ g) T :=
  Play.Family.reindex hp hn hm

lemma via (hp : Grouped P) {g : J → I} {T : Set J} (hn : NearlyInternalOn g T) :
    Grouped (fun j => P (g j)) T :=
  hp.comp hn (mapsTo_univ ..)

end Grouped

end

/-! ## Splicing -/

variable [Scale] {W ε T T₀ L : ℝ} {a b t : 𝓡} {P : Play}

namespace Sound

/-- Play pulse `P` on the segment from a to b. -/
def retime (a b : 𝓡) (P : Play) : Play :=
  P.inTime (-a / (b - a)) (b - a)⁻¹

/-- Can retime from width `T₀` to width `T`. -/
structure Works (T T₀ : ℝ) (a b : 𝓡) : Prop where
  pos : 0 < T
  le : T ≤ T₀
  lt : a < b
  speed : ‖(b - a)⁻¹‖ * T ≤ T₀

lemma Works.unit (pos : 0 < T) (lt : a < b) (unit : ‖b - a‖ = 1) :
    Works T T a b :=
  ⟨pos, le_rfl, lt, by rw [norm_inv, unit, inv_one, one_mul]⟩

private lemma Works.small (r : Works T T₀ a b) {x : 𝓡} (hx : ‖x‖ < T) :
    ‖x / (b - a)‖ < T₀ := by
  rw [div_eq_mul_inv, mul_comm, norm_mul]
  have h := norm_pos_iff.mpr (inv_ne_zero (sub_pos.mpr r.lt).ne')
  exact (mul_lt_mul_of_pos_left hx h).trans_le r.speed

private lemma affine (a b t : 𝓡) :
    -a / (b - a) + (b - a)⁻¹ * t = (t - a) / (b - a) := by
  rw [mul_comm, ← div_eq_mul_inv, ← add_div, add_comm, sub_eq_add_neg t]

variable (h : Sound W ε T₀ P) (r : Works T T₀ a b)
include h r

lemma retime_good [Play.Laws] : (retime a b P).Good W ε T 1 univ :=
  h.good.inTime _ r.pos r.le r.speed

lemma retime_before (ht : t ∈ thicken T (Iic a)) :
    (retime a b P).Rest t id := by
  apply Play.Rest.inTime
  rw [affine]
  apply h.before
  exact ((mem_thicken_Iic r.pos).mp ht).imp
    (fun g => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) (sub_pos.mpr r.lt).le)
    r.small

lemma retime_after (ht : t ∈ thicken T (Ici b)) :
    (retime a b P).Rest t (P.f 1) := by
  apply Play.Rest.inTime
  rw [affine]
  apply h.after
  have pos := sub_pos.mpr r.lt
  rw [div_sub_one pos.ne', sub_sub_sub_cancel_right]
  exact ((mem_thicken_Ici r.pos).mp ht).imp
    (fun g => (one_le_div pos).mpr (sub_le_sub g le_rfl))
    r.small

end Sound

/-- Data for a splice with given prefixes. -/
structure Bar where
  pulse : Hyper ℕ → Play
  E : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3
  B : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3

namespace Bar

def piece (c : Bar) (A : Timeline) (j) :=
  (Sound.retime (A.t j) (A.t (j + 1)) (c.pulse j)).pre (c.E j) (c.B j)

/-- Splice the pulses. -/
def mix (c : Bar) (A : Timeline) := Play.splice A (c.piece A)

/-- Playability: each pulse sound and fitting into its slot;
prefixes with enough spatial width; joint near-internality. -/
structure Fits (c : Bar) (A : Timeline) (W ε T₀ T L : ℝ) : Prop where
  sound ⦃j⦄ : j < A.n → Sound W ε T₀ (c.pulse j)
  works ⦃j⦄ : j < A.n → Sound.Works T T₀ (A.t j) (A.t (j + 1))
  start : c.E 0 = id
  space_pos : 0 < L
  price ⦃j⦄ : j ≤ A.n → ∃ L', L ≤ L' ∧ Play.Prefix L' (c.E j) (c.B j)
  edge ⦃j⦄ : j < A.n → (c.pulse j).f 1 ∘ c.E j = c.E (j + 1)
  grouped : Grouped (c.piece A) (Iio A.n)

variable {c : Bar} {A : Timeline}

/-- Helper for the NI hypothesis (also for varying the score). -/
lemma grouped_piece {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set X} {c : X → Bar} {j : X → Hyper ℕ}
    (nj : NearlyInternalOn j S) (mj : MapsTo j S (Iio A.n))
    (g : Grouped (fun x => (c x).pulse (j x)) S)
    (ne : NearlyInternalOn (fun p => (c p.1).E (j p.1) p.2) (S ×ˢ univ))
    (nb : NearlyInternalOn (fun p => (c p.1).B (j p.1) p.2) (S ×ˢ univ)) :
    Grouped (fun x => (c x).piece A (j x)) S :=
  let nt := A.ni.comp nj (mj.mono_right Iio_subset_Iic_self)
  let nd := A.niOn_dur.comp nj mj
  have nz := fun x hx => (A.dur_pos (i := j x) (mj hx)).ne'
  Play.family_pre (Play.family_inTime g (nt.neg.div nd nz) (nd.inv nz)) ne nb

lemma grouped (g : Grouped c.pulse (Iio A.n))
    (ne : NearlyInternalOn (Function.uncurry c.E) (Iic A.n ×ˢ univ))
    (nb : NearlyInternalOn (Function.uncurry c.B) (Iic A.n ×ˢ univ)) :
    Grouped (c.piece A) (Iio A.n) :=
  grouped_piece (c := fun _ => c) NearlyInternalOn.id (mapsTo_id _) g
    (ne.mono (prod_mono Iio_subset_Iic_self .rfl)) (nb.mono (prod_mono Iio_subset_Iic_self .rfl))

namespace Fits

variable (h : Fits c A W ε T₀ T L) {j : Hyper ℕ}
include h

lemma pos : 0 < T := (h.works A.pos).pos

lemma fits : A.Fits T := by
  refine ⟨h.pos, fun j hj => ?_⟩
  have a : ‖(A.dur j)⁻¹‖ * T ≤ 1 :=
    (h.works hj).speed.trans (h.sound hj).good.time_le
  rwa [norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (A.dur_pos hj).ne'), mul_one] at a

private lemma left (hj : j < A.n) (ht : t ∈ thicken T (Iic (A.t j))) :
    (c.piece A j).Rest t (c.E j) :=
  ((h.sound hj).retime_before (h.works hj) ht).pre _ _

private lemma right (hj : j < A.n) (ht : t ∈ thicken T (Ici (A.t (j + 1)))) :
    (c.piece A j).Rest t (c.E (j + 1)) := by
  rw [← h.edge hj]
  exact ((h.sound hj).retime_after (h.works hj) ht).pre _ _

variable [Play.Laws]

private lemma row (hj : j < A.n) : (c.piece A j).Good W ε T L univ := by
  obtain ⟨_, le, p⟩ := h.price hj.le
  exact (((h.sound hj).retime_good (h.works hj)).pre p).space h.space_pos (by rwa [one_mul])

lemma matched : Play.Matches A (c.piece A) T := by
  intro j hj t ht
  have hj' := (lt_add_one j).trans hj
  exact (h.row hj').same_rest (h.row hj)
    (h.right hj' ⟨_, self_mem_Ici, ht⟩)
    (h.left hj ⟨_, self_mem_Iic, ht⟩)

lemma good : (c.mix A).Good W ε T L univ :=
  Play.good_splice h.fits (fun _ => h.row) h.grouped h.matched

private lemma same (hj : j < A.n) (ht : t ∈ thicken T (A.row j)) :
    (c.mix A).Same (c.piece A j) t :=
  Play.splice_same h.fits h.matched hj ht

lemma before (ht : t ∈ thicken T (Iic A.start)) : (c.mix A).Rest t id := by
  have sub : Iic A.start ⊆ A.row 0 :=
    fun _ hx => ⟨fun g => g.false.elim, fun _ => le_trans hx (A.step _ A.pos).le⟩
  rw [← h.start]
  exact (h.same A.pos (thicken_set_mono sub ht)).rest (h.left A.pos ht)

lemma after (ht : t ∈ thicken T (Ici A.stop)) :
    (c.mix A).Rest t (c.E A.n) := by
  obtain ⟨j, e⟩ : ∃ j, j + 1 = A.n := by
    have hp := A.pos
    transfer i [hp]
    exact ⟨_, Nat.succ_pred_eq_of_pos hp⟩
  have hj := (lt_add_one j).trans_eq e
  rw [Timeline.stop, ← e] at ht
  rw [← e]
  have sub : Ici (A.t (j + 1)) ⊆ A.row j :=
    fun _ hx => ⟨fun _ => (A.step _ hj).le.trans hx, fun g => (g.ne e).elim⟩
  exact (h.same hj (thicken_set_mono sub ht)).rest (h.right hj ht)

lemma cut (hj : j ≤ A.n) : (c.mix A).f (A.t j) = c.E j := by
  rcases hj.eq_or_lt with rfl | hj
  · exact (h.after (subset_thicken h.pos self_mem_Ici)).f
  exact ((h.same hj (subset_thicken h.pos (A.seg_row (A.left_mem hj)))).rest
    (h.left hj (subset_thicken h.pos self_mem_Iic))).f

lemma stamp (hj : j < A.n) (ht : t ∈ Icc 0 1) :
    (c.mix A).f (A.stamp j t) = (c.pulse j).f t ∘ c.E j ∧
    A.dur j • (c.mix A).cmd (A.stamp j t) = (c.pulse j).cmd t := by
  have nz := (A.dur_pos hj).ne'
  have s := h.same hj (subset_thicken h.pos (A.seg_row (A.stamp_mem hj ht)))
  rw [s.f, s.cmd]
  simp only [piece, Sound.retime, Play.pre, Play.inTime, Sound.affine]
  rw [← Timeline.dur, ← Timeline.phase, A.phase_stamp hj, smul_inv_smul₀ nz]
  exact ⟨rfl, rfl⟩

end Fits
end Bar

end VorticityPreparation.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
