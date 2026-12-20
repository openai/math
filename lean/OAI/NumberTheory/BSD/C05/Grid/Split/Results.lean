module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Core
public import OAI.NumberTheory.BSD.C05.Grid.Propagate.Target
import OAI.NumberTheory.BSD.C05.Grid.Sect.Volume
import OAI.NumberTheory.BSD.C05.Grid.Split.Image

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)] [∀ j, Finite (σ j)]
variable {C : Stage} {k : C.Scalars Kalg} {m : ℝ}

/-! ## Two width lemmas -/

namespace DWidth

open Filter Topology

/-- Induction from costs of points. -/
theorem le_on_pd {f g : DWidth ι → ℝ}
    (h : ∀ p : DFace ι, p.Point → f p.cost ≤ g p.cost)
    {U : DWidth ι} (hU : U.PD)
    (hf : ContinuousAt f U) (hg : ContinuousAt g U) : f U ≤ g U := by
  by_contra! he
  obtain ⟨V,hV,hv⟩ := (mem_closure_iff_frequently.mp (dense_rational U))
     |>.and_eventually (hU.eventually.and (hg.eventually_lt hf he))
     |>.exists
  obtain ⟨p,hp,rfl⟩ := PD.exists_cost hv.1 hV
  exact hv.2.not_ge (h p hp)

end DWidth

variable (s : DSplit ι κ σ)

theorem DIso.cofinal_color {U : DWidth ι} {V : DWidth κ} (b : Bool)
    (hU : U.PD) (hV : V.PD)
    (W : DWidth σ) (h : W b = s.joinWidth U V b) :
    ∃ U' : DWidth ι, ∃ V' : DWidth κ, U'.PD ∧ V'.PD ∧ U' b = U b ∧ W ≤ s.joinWidth U' V' := by
  obtain ⟨r,hr,hW⟩ := (s.pd_joinWidth.mpr ⟨hU,hV⟩).exists_le_smul W
  rw [← s.joinWidth_smul] at hW
  refine ⟨(fun j => if j = b then U j else (r • U) j),
    (fun j => if j = b then V j else (r • V) j), ?_, ?_, by simp, ?_⟩
  · intro j; dsimp only; split
    · exact hU j
    · exact hU.smul hr j
  · intro j; dsimp only; split
    · exact hV j
    · exact hV.smul hr j
  · intro j
    by_cases hj : j = b
    · rw [hj,h]; simp
    · simpa [hj] using hW j

variable [C.Full] [SectionAPI] [GridMassAPI]

/-! ## Continuity for iterated sections -/

namespace BiRep.Grid

variable {B : BiG M ι κ C} (h : B.Grid k m)

theorem cont_iter_left (V) : Continuous fun U => (h.ready.iter U V).vol := by
  obtain ⟨_,hg⟩ := h.row V
  exact hg.vol_continuous ⊥

theorem cont_iter_right (U) : Continuous fun V => (h.ready.iter U V).vol :=
  (h.flip.cont_iter_left U).congr (fun V => (h.again.fubini h.flip.again U V).symm)

private theorem iter_left {U : DWidth ι} (hU : ¬ U.PD) (V) :
    (h.ready.iter U V).vol ≤ 0 := by
  obtain ⟨_,hg⟩ := h.row V
  exact (hg.vol_le ⊥ U).trans_eq
    (by rw [DFace.cap_bot, DWidth.delta_of_not hU, mul_zero])

theorem iter_nonpos {U : DWidth ι} {V : DWidth κ} (h' : ¬ (U.PD ∧ V.PD)) :
    (h.ready.iter U V).vol ≤ 0 := by
  rcases not_and_or.mp h' with a|b
  · exact h.iter_left a _
  · rw [h.again.fubini h.flip.again]
    exact h.flip.iter_left b _

end BiRep.Grid

/-! ## Freezing is good -/

namespace Rep.Good

variable {P : DPairing ι} {Q : DPairing κ} {d : GDiag M σ C}
variable (h : d.Good k m (s.joinPair P Q))

include h

theorem freeze {q : DFace κ} (hq : q.Point) (V) :
    (d.freeze s hq V).Good k (m * s.factor q) P where
  toGrid := h.toGrid.freeze s hq V
  ortho := (h.toGrid.freezeProps s hq V).ortho h.ortho
  grows U hU b ε hε := by
    let ho := h.onSplit s
    obtain ⟨W,-,e,lt⟩ := h.grows _
      (s.pd_joinWidth.mpr ⟨hU,DWidth.pd_one⟩) b (ε / s.factor q) (div_pos hε (s.factor_positive q))
    obtain ⟨U',V',hU',hV',eu,hw⟩ := s.cofinal_color _ hU DWidth.pd_one W e
    have hi := (lt.trans_le (h.toGrid.rvol_monotone _ hw)).trans_le (ho.upper hU' hV')
    rw [ho.frozen_eq U' hq V, lt_div_iff₀ (s.factor_positive q), sub_mul,
      div_mul_cancel₀ _ (s.factor_positive q).ne'] at hi
    exact ⟨U',hU',eu,hi⟩

/-! ## Split comparison -/

variable [SplitCompatible]

local notation "hb" => OnSplit.bi (h.onSplit s)

private theorem cost_iter_le {p : DFace ι} {q : DFace κ} (hp : p.Point) (hq : q.Point) :
    ((hb).ready.iter p.cost q.cost).vol ≤ d.vol ⊥ (s.joinWidth p.cost q.cost) := by
  let T := (hb).ready.tuple p.cost q.cost
  obtain ⟨f,hf⟩ := SplitCompatible.extend h s
    (fun y hy => ⟨_, (h.onSplit s).splitLeft ⟨y,hy.tiny⟩ _⟩)
    (fun x hx => ⟨_, (h.onSplit s).splitRight ⟨x,hx.tiny⟩ _⟩)
    hp hq rfl rfl rfl T.app (by
      intro x x' y y' hx hy
      rw [d.sres_trans (s.joinFace_mono (show x.val ≤ x'.val from hx) (le_refl y.val))
        (s.joinFace_mono (le_refl x'.val) (show y.val ≤ y'.val from hy)),
        Obj.Hom.assoc, ← d.res_bi_left s hx y, T.compat_left,
        ← d.res_bi_right s x' hy, T.compat_right])
  refine Obj.Hom.vol_le_of_injective (f := f) (fun x y e => ?_)
  have hi : Function.Injective (T.app ⟨p,hp.tiny⟩ ⟨q,hq.tiny⟩) :=
    (hb).ieval_injective hp.critical.large hq.critical.large
  apply hi
  rw [← hf _ _ hp hq]
  exact congrArg (d.sres (g := s.joinFace p q) bot_le _) e

private theorem iter_le {U : DWidth ι} {V : DWidth κ} (hU : U.PD) (hV : V.PD) :
    ((hb).ready.iter U V).vol ≤ d.vol ⊥ (s.joinWidth U V) := by
  refine DWidth.le_on_pd (f := fun U => ((hb).ready.iter U V).vol)
    (g := fun U => d.vol ⊥ (s.joinWidth U V)) ?_ hU ((hb).cont_iter_left V).continuousAt
    (((h.toGrid.vol_continuous ⊥).comp
      (s.continuous_joinWidth continuous_id' (continuous_const (y := V)))).continuousAt)
  intro p hp
  exact DWidth.le_on_pd (f := fun V => ((hb).ready.iter p.cost V).vol)
    (g := fun V => d.vol ⊥ (s.joinWidth p.cost V)) (fun _ hq => h.cost_iter_le s hp hq)
    hV ((hb).cont_iter_right p.cost).continuousAt
    (((h.toGrid.vol_continuous ⊥).comp
      (s.continuous_joinWidth (continuous_const (y := p.cost)) continuous_id')).continuousAt)

theorem split_bijective (U V) :
    Function.Bijective ((hb).again.split U V) := by
  have i := (h.onSplit s).split_injective U V
  refine ⟨i, Obj.Hom.rk_eq_tgt.mp (le_antisymm (Obj.Hom.rk_le_tgt _) ?_)⟩
  rw [Obj.Hom.rk_of_injective i]
  by_cases hv : U.PD ∧ V.PD
  · exact h.iter_le s hv.1 hv.2
  · exact ((hb).iter_nonpos hv).trans (Obj.vol_nonneg _)

theorem iter_eq (U V) :
    d.vol ⊥ (s.joinWidth U V) = ((hb).ready.row V).vol ⊥ U :=
  Obj.Hom.vol_eq (h.split_bijective s U V)

omit h [SectionAPI] [GridMassAPI] [SplitCompatible] in
private theorem normalize {a b m f k l r : ℝ}
    (h : b * k * l - f ≤ m * k * l - a * l * k)
    (hr : k * l = r) (hp : 0 < r) :
    a + b - m ≤ f / r := by
  rw [mul_right_comm a, mul_assoc a, mul_assoc m, mul_assoc b, hr] at h
  rw [le_div_iff₀ hp, sub_mul, add_mul]
  linarith only [h]

private theorem lower_cost {U : DWidth ι} (hU : U.PD) {q : DFace κ} (hq : q.Point) :
    d.frozen s U + d.frozen s.swap q.cost - m ≤
      d.rvol ⊥ (s.joinWidth U q.cost) := by
  have hi := (hb).ready.spot_injective h.toGrid.hasSections hq
    ((hb).eval_injective hq.critical.large)
  have hr := ((h.onSplit s).row _).deficit_sub (h.toGrid.freeze s hq q.cost) hi ⊥ U
  rw [deficit, DFace.cap_bot, deficit, DFace.cap_bot,
    ← h.iter_eq s, (h.onSplit s).vol_frozen, mul_assoc _ q.cost.delta s.scale,
    hq.delta_cost, mul_comm q.b, ← DIso.factor] at hr
  rw [rvol, DFace.cap_bot]
  exact normalize hr (by rw [s.delta_joinWidth, hq.delta_cost, DIso.factor,
    mul_assoc, mul_comm U.delta])
    (s.pd_joinWidth.mpr ⟨hU,hq.pd_cost⟩).delta_pos

theorem lower {U : DWidth ι} {V : DWidth κ} (hU : U.PD) (hV : V.PD) :
    d.frozen s U + d.frozen s.swap V - m ≤ d.rvol ⊥ (s.joinWidth U V) := by
  refine DWidth.le_on_pd (f := fun V => d.frozen s U + d.frozen s.swap V - m)
    (g := fun V => d.rvol ⊥ (s.joinWidth U V))
    (fun _ hq => h.lower_cost s hU hq) hV ?_ ?_
  · refine (continuousAt_const.add ?_).sub continuousAt_const
    obtain ⟨p,hp⟩ := DFace.exists_point (ι := ι)
    have e : d.frozen s.swap = fun V =>
        (d.freeze s.swap hp U).rvol ⊥ V / s.swap.factor p :=
      funext fun V => (h.onSplit s).swap.frozen_eq V hp U
    rw [e]
    exact ((h.toGrid.freeze s.swap hp U).rvol_continuousAt
      (DFace.bot_pd_iff.mpr hV).cap_pos.ne').div_const _
  · exact (h.toGrid.rvol_continuousAt
      (DFace.bot_pd_iff.mpr (s.pd_joinWidth.mpr ⟨hU,hV⟩)).cap_pos.ne').comp
      (s.continuous_joinWidth (continuous_const (y := U)) continuous_id').continuousAt

theorem splitProps : d.SplitProps k m s P where
  good := h.freeze s
  frozen_eq := (h.onSplit s).frozen_eq
  test := (h.onSplit s).test
  upper := (h.onSplit s).upper
  lower := h.lower s

end Rep.Good

end OAI.NumberTheory.BSD.C05
