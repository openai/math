module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Evaluates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Link.LinkApplies
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.RestrictedUnique
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.PV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Retract.Whole


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

open BSDSpec.Ports _root_.CategoryTheory CategoryTheory Disk
open P3 Vol Paired Depth Fold OpenPort DockBridge JumpBridge BSD.Bound Filter

namespace Link

variable {C : Context}

open SD

variable {Q : Paired.Pair (E C) ℤ}

lemma applies_of {g} (hq : Fold.Strict Ban.rank Q) (M : SD.Lift Q g)
    (h : RapidBounds M.pair) (A)
    (k : FixedPair (promote (dock C) Q) (can C) g A) : Applies A := by
  rw [k.unique (M.fixed hq)]
  exact applies _ M.pair h

public lemma plays {g} (M : SD.Lift Q g) (t i) :
    Play ((delta Q).get t i) (rad (g i) _) (rad (g (t.dst i)) _)
      ((M.blocks - Blocks.basic _).get t i) := by
  cases t
  · exact (M.acts .a i).sub .zero
  · exact (M.acts .b i).sub .zero
  · exact (M.acts .c i).sub .zero
  · exact (M.acts .p i).sub .id

/-! ## Linear speeds -/

public structure Active (m : ℕ) (s : ℤ → ℝ) : Prop where
  sched : LinearSchedule m s
  inv_poly : ∃ n : ℕ, ∀ i : ℤ, (s i)⁻¹ ≤ (2 + |(i : ℝ)|)^n

lemma active_pos {m s} (hs : Active m s) (i) : 0 < s i := (hs.sched.1 i).1

open P8 P8.Retract

public lemma linear_bounds (hQ : ReadyPair C Q) :
    ∀ᶠ m in atTop, ∀ s, Active m s → ∀ M : SD.Lift Q (Lin s),
      PairBounds M.pair (depthPile hQ.slender.thin_log) 5 := by
  have rays : P8.Retract.Rays Q := by
    obtain ⟨k,hk⟩ := hQ.ticks
    exact ⟨strict_of_ticks hQ.nonneg hQ.slender hk, fun t => ⟨k,hk t⟩⟩
  filter_upwards [(Ramp.eventually_iff.mp (train rays)).2] with m hm s hs M
  let u i : Speed := ⟨_,active_pos hs i⟩
  have hu : Ramp.Written m u := by
    obtain ⟨n,h⟩ := hs.inv_poly
    refine ⟨hs.sched, Poly.of_le' (f := fun i => (2 + |Ramp.idx i|)^n) (by growth_bound) (fun i => ?_)⟩
    rw [abs_of_pos (inv_pos.mpr (u i).pos)]
    exact h i
  have k := hm u hu
  have rad_eq i : ball (.lin u) .base i (Q.R i) = rad (Lin s i) _ :=
    funext fun x => Lv.geo_linear _ (Int.cast_nonneg (hQ.nonneg _ x))
  have e : M.blocks = k.blocks .base := by
    apply Paired.Blocks.get_ext
    intro t i
    have g := k.play .base t i
    rw [rad_eq, rad_eq] at g
    exact (M.acts t i).eq g rfl
  suffices ∀ b d, b = k.blocks .base →
      PairBounds (Paired.Pair.mk _ b d) (depthPile hQ.slender.thin_log) 5 from this _ _ e
  rintro _ _ rfl
  exact k.bounds _

public lemma linear (hQ : ReadyPair C Q) :
    ∀ᶠ m in atTop, ∀ s, Active m s →
      SD.Ready Q s ∧ ∀ M : SD.Lift Q (Lin s), RapidBounds M.pair := by
  filter_upwards [SD.all_tags hQ, linear_bounds hQ] with m hr hb s hs
  exact ⟨hr s hs.sched, fun M => (hb s hs M).rapidBounds⟩

end Link

public theorem links (C : Context) :
    Links (dock C) (spray C.R.q.up) := by
  refine ⟨result _, fun Q hQ => ?_⟩
  have h := jumps_strict C Q hQ
  refine ⟨fun t ht => Link.applies_of h (SD.sqLift h ⟨t, ht⟩) (h.rapidBounds ⟨t, ht⟩), ?_⟩
  obtain ⟨m, hm⟩ := (Link.linear ((jumps_iff C Q).mp hQ)).exists
  refine ⟨m, fun s hs hi => ?_⟩
  obtain ⟨r, hr⟩ := hm s ⟨hs, hi⟩
  obtain ⟨M⟩ := SD.linLift h r
  exact Link.applies_of h M (hr M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof
