module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Show.Thematic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Batch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
# Rolling in the full requests as legs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open scoped NNRat
variable {c : LocalScene p N} {H T B : Type} [Finite L]

namespace Show

variable (sh : Show c L H T)

abbrev varying (u : H → QpBar p) (s : T → ℝ) : Set (Offer c.s p N L) :=
  {a | ∃ r ∈ sh.lines, a ∈ r.fleet c u s}

lemma varying_roll {u s} {w} (hw : UsesStock (sh.varying u s) w) :
    ∃ (J : Type) (_ : Fintype J) (q : J → Query sh),
      (batch (fun j => ((q j).offer u s).token)).Same (roll w .one) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨Empty, inferInstance, Empty.elim, batch_empty _⟩
  | append_singleton w a ih =>
    obtain ⟨hw,ha⟩ := usesStock_append.mp hw
    obtain ⟨J,_,q,h⟩ := ih hw
    obtain ⟨r,hr,e,rfl⟩ := ha a (by simp)
    refine ⟨Unit ⊕ J, inferInstance, Sum.elim (fun _ => ⟨r,hr,e⟩) q, ?_⟩
    rw [roll_append]
    exact (batch_sum _).trans ((batch_unique _).pair h)

end Show

variable {sh : Show c L H T}
variable (u : B → H → QpBar p) (s : B → T → ℝ) (a : B)

lemma Focus.stack (f : Focus sh) :
    ((f.theme.stamp (s a)).pair (batch (fun j => ((f.query j).offer (u a) (s a)).token))).Same
      ((f.snap u s a).draw a) := by
  refine ⟨?_, .refl _, fun _ _ _ => .rfl, fun _ => rfl, fun l t => funext fun i => ?_⟩
  · exact ((Rack.Same.refl _).join (batchRack_nil _ (fun _ => rfl))).trans (.join_nil ..)
  · simp only [Stamp.pair, batch, Pi.mul_apply, Finset.prod_apply]
    rfl

lemma Show.from_roll (bg : c.D.data.Fam L) (cap : Caps)
    {w} (hw : UsesStock (sh.kit (u a) (s a)).stock w) :
    ∃ f : Focus sh, f.bg = bg ∧ f.cap = cap ∧ sh.Rolled f.theme ∧
      (roll w (sh.stamp (s a))).Same ((f.snap u s a).draw a) := by
  change UsesStock (sh.simple (s a) ∪ sh.varying (u a) (s a)) w at hw
  obtain ⟨l,v,hl,hv,e⟩ := hw.union_split
  obtain ⟨Θ,h,eq⟩ := sh.theme_roll hl
  obtain ⟨J,_,q,hq⟩ := sh.varying_roll hv
  let f : Focus sh := ⟨J,q,Θ,bg,cap⟩
  refine ⟨f,rfl,rfl,h,(roll_perm e _).trans ?_⟩
  rw [roll_append, ← eq]
  exact (roll_packet ..).trans (((Stamp.Same.refl _).pair hq.symm).trans (f.stack ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
