module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirror
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds

/-!
# Passing through the augmented data scale

* Convergence `levelCv_iff` uses slots (finite dimensional) and wave-level convergence.
* Notation particularly for our high working level at the source.
* Packing periodic Cauchy data with slots; convergence via C^k convergence.

We call the model wave the *film* (see Radio); these are its data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology
open Aug HScale ER
open Wave (Y)
open Source (Config)

variable {c : Config}

lemma LevelCv.bounded {E : Type} [AddCommGroup E] [Module ℂ E]
    {S : HScale E} {u : ℋ E} {u₀ : E} {b : ℝ}
    (h : LevelCv S b u u₀) : ∃ r, Ev (S.Bd b u r) := by
  refine ⟨S.norm b u₀ + 1, ?_⟩
  evt [h.ev, h.norm.eventually (ge_mem_nhds (lt_add_one _))] with h hh
  exact h.bd.mono hh

lemma desk_iff {b : ℝ} {d : ℋ (Desk c ℂ)} {d₀} :
    LevelCv (deskScale c) b d d₀ ↔ Cv d d₀ :=
  let L := deskEquiv c b
  (lim_val_iff (x := L d₀) (f := fun i => L (@d i))).trans
    L.toHomeomorph.isInducing.tendsto_nhds_iff.symm

lemma levelCv_iff {b : ℝ} {x : ℋ (State c)} {x₀ : State c} :
    LevelCv (Aug.level c) b x x₀ ↔
      Cv x.slots x₀.slots ∧ LevelCv (Y IdS) b x.wave x₀.wave := by
  rw [← desk_iff (b := b)]
  constructor
  · intro h
    exact ⟨h.has.fst.lim_const.of_close
      (h.ev.mono fun _ hi => (hi.sub h.has).bd.fst) h.tendsto,
      h.has.snd.lim_const.of_close
        (h.ev.mono fun _ hi => (hi.sub h.has).bd.snd) h.tendsto⟩
  · rintro ⟨h, h'⟩
    have hi := h.tendsto.add h'.tendsto
    rw [add_zero] at hi
    refine (h.has.prod h'.has).lim_const.of_close ?_ hi
    filter_upwards [h.ev, h'.ev] with i h₁ h₂
    exact ((h₁.sub h.has).bd.prod (h₂.sub h'.has).bd)

variable {x y : State c} {z : ℋ (State c)}

lemma LevelCv.wave {b : ℝ} (h : LevelCv (Aug.level c) b z x) :
    LevelCv (Y IdS) b z.wave x.wave :=
  (levelCv_iff.mp h).2

lemma LevelCv.slots {b : ℝ} (h : LevelCv (Aug.level c) b z x) :
    Cv z.slots x.slots :=
  (levelCv_iff.mp h).1

namespace Mirage

/-! ## Source data levels -/

abbrev Hi (x : State c) := x.Has (workHi c)
abbrev Deep (x : State c) := (Aug.level c).Fast x

abbrev Sharp (z : ℋ (State c)) (x : State c) :=
  LevelCv (Aug.level c) (workHi c) z x

/-- One rung less than `Sharp`. Still suffices for the local readings. -/
abbrev Haze (z : ℋ (State c)) (x : State c) :=
  LevelCv (Aug.level c) (↑(workHi c - 1 : ℕ)) z x

lemma Deep.hi (hx : Deep x) : Hi x := hx _
lemma Hi.sharp (h : Hi x) : Sharp x x := HScale.Has.lim_const h

lemma nil_hi (c : Config) : Hi (0 : State c) := HScale.has_zero ..
lemma Hi.add (hx : Hi x) (hy : Hi y) : Hi (x + y) := HScale.Has.add hx hy
lemma Hi.sub (hx : Hi x) (hy : Hi y) : Hi (x - y) := HScale.Has.sub hx hy
lemma Hi.smul (hx : Hi x) (z : ℂ) : Hi (z • x) := HScale.Has.smul z hx

lemma Sharp.haze (h : Sharp z x) : Haze z x :=
  h.lower (Nat.cast_le.mpr (Nat.sub_le ..))

abbrev Panel (c : Config) := Desk c ℂ
abbrev Pair := Wave.Pair IdS ℂ

def twin (v : X 3 → Pair) : Wave.YData (Ten ℂ) := (fun z => (v z).1, fun z => (v z).2)

/-- Cauchy data of a state, wave component in physical variables. -/
def data (x : State c) : X 3 → Pair := x.wave.value

/-- Pack physical Cauchy data and slots into an augmented state. -/
def pack (v : X 3 → Pair) (a : Panel c) : State c := (a, (twin v).state)

lemma three : 3 ≤ workHi c := le_trans (by decide) five_workHi

lemma data_zero : data (0 : State c) = 0 := congrArg Prod.snd State.decode_zero

lemma data_add (hx : Hi x) (hy : Hi y) : data (x + y) = data x + data y :=
  congrArg Prod.snd (State.decode_add five_workHi hx hy)
lemma data_sub (hx : Hi x) (hy : Hi y) : data (x - y) = data x - data y :=
  congrArg Prod.snd (State.decode_sub five_workHi hx hy)
lemma data_smul (hx : Hi x) (z : ℂ) : data (z • x) = z • data x :=
  congrArg Prod.snd (State.decode_smul five_workHi hx _)

lemma Hi.pack (hx : Hi x) : pack (data x) x.slots = x :=
  Prod.ext rfl (Wave.State.state_fields (State.has_wave hx) three)

lemma Hi.ext (hx : Hi x) (hy : Hi y) (hs : x.slots = y.slots) (hd : data x = data y) :
    x = y := by
  rw [← hx.pack, hd, hs, hy.pack]

/-! ## Coating -/

/-- Physical Cauchy data with C^n regularity, on the torus. -/
def Coated (n : ℕ) (f : X 3 → Pair) : Prop :=
  Torus.Per f ∧ ∀ y, CAt n f y

namespace Coated
open Wave
variable {n : ℕ} {v : X 3 → Pair}

private lemma costing (n : ℕ) :
    ∃ C > 0, ∀ {f : X 3 → Pair}, Torus.Per f → ∀ {M},
      (∀ x ∈ Metric.closedBall 0 Real.pi, JetBound n f x M) →
      YHas n (twin f) ∧ ynorm n (twin f) ≤ C * M := by
  obtain ⟨C, hC, h⟩ := yHas_of_jetBound (Ten ℂ) n
  refine ⟨C, hC, fun hp _ hm => ?_⟩
  have hu := Energy.Wrap.cube_bound hp hm
  exact h (hp.comp Prod.fst) (hp.comp Prod.snd)
    (fun x => (hu x).fst) (fun x => (hu x).snd.lower (Nat.sub_le ..))

private lemma filmHas (h : Coated n v) : YHas n (twin v) := by
  obtain ⟨_, _, hc⟩ := costing n
  obtain ⟨_, hm⟩ := exists_jetBound_of_isCompact (isCompact_closedBall 0 Real.pi)
    (fun x _ => h.2 x)
  exact (hc h.1 hm).1

lemma has (h : Coated n v) (hn : 3 ≤ n) (a : Panel c) : (pack v a).Has n :=
  State.has_iff_wave.mpr (h.filmHas.state (by omega))

lemma packed (h : Coated (workHi c) v) (a : Panel c) : data (pack v a) = v :=
  congrArg YData.value (h.filmHas.fields_state three)

private lemma jet_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 3 → E)} {x : ℋ (X 3)} {y} (h : CvJet n f x (fun _ => 0) y)
    {ε : ℝ} (he : 0 < ε) :
    Ev (JetBound n f x ε) := by
  have hp : 0 < (↑(3 : ℕ) : ℝ) ^ n := by positivity
  have hb (w : TapeIdx (Fin 3) n) := (h.cv w.1 (Nat.cast_le.mpr w.2)).norm.eventually
    (gt_mem_nhds (by rw [pds_zero, _root_.norm_zero]; exact div_pos he hp))
  evt [eventually_all.mpr hb, h.uc n le_rfl] with hb hu
  rw [← mul_div_cancel₀ ε hp.ne']
  exact JetBound.of_pds (by decide) hu (fun w hw => (hb ⟨w, hw⟩).le)

/-- Jet convergence of sufficiently regular torus data gives sharp convergence. -/
lemma converge {f : ℋ (X 3 → Pair)} {g} {a : ℋ (Panel c)} {b}
    (hf : Ev (Coated (workHi c) f)) (hg : Coated (workHi c) g) (ha : Cv a b)
    (hc : ∀ {z : ℋ (X 3)} {y}, Cv z y → CvJet (workHi c) f z g y) :
    Sharp (pack f a) (pack g b) := by
  have hn : 1 ≤ workHi c := le_trans (by decide) three
  apply levelCv_iff.mpr
  refine ⟨ha, hg.filmHas.state hn, hf.mono fun h => h.filmHas.state hn, ?_⟩
  obtain ⟨C, hC, h⟩ := costing (workHi c)
  obtain ⟨D, hD, hd⟩ := ynorm_comparison IdS
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hb : Ev (∀ z ∈ Metric.closedBall 0 Real.pi,
      JetBound (workHi c) (f - g) z (ε / 2 / D / C)) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    obtain ⟨y, _, hz⟩ := exists_cv_mem (isCompact_closedBall _ _) hz
    have hh := (hc hz).sub (CvJet.fixed (hg.2 _) hz)
    simp only [sub_self] at hh
    exact jet_small hh (by positivity)
  filter_upwards [hf, hb] with i hf hb
  obtain ⟨hh, hle⟩ := h (hf.1.sub hg.1) hb
  rw [Real.dist_0_eq_abs, abs_of_nonneg (HScale.norm_nonneg ..)]
  change (Y IdS).norm _ ((twin _).state - (twin _).state) < _
  rw [← hf.filmHas.state_sub hg.filmHas]
  refine ((hd _ hn hh).1.trans (mul_le_mul_of_nonneg_left hle hD.le)).trans_lt ?_
  rw [mul_div_cancel₀ _ hC.ne', mul_div_cancel₀ _ hD.ne']
  exact half_lt_self he

end Coated
end Mirage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
