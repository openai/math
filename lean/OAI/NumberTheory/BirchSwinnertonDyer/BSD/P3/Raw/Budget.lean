module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Coins

/-! Depth budget at the rational Laurent station -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw
open Common

private lemma coins (F : P2.Level) (v : Place ℚ) :
    ∃ β : Stable.Budget G, β.cross = Payout F v :=
  by exact Payout.coins F v

/-- A budget uniform over all sheets and models.
Controls travel on the Laurent system at the rational atlas
for global finite coefficients. -/
lemma rational.has_budget {S} (M : FRep (GalS ℚ S)) (v : Place ℚ) :
    ∃ β : Stable.Budget G,
      ∀ {C : P4.Context} (D : Sheet C) {a b : Wheel C (.laur v)} (s : a.val ≤ b.val)
        {d t : ℝ} (_ : β.Covers a.val b.val d t),
        D.depth a M.ab d ≤ (D.depth b M.ab t).pull
          ((move (le_refl D) le_rfl s).app M.ab ≫ D.act b
            ((Route.refl ((rational S).L M v)).turn b.val.face a.val.root b.val.root)) := by
  obtain ⟨F,h⟩ := lc_level (M.lc_spin.comp_continuous
    ((GalS.proj ℚ S).continuous.comp continuous_inv))
  let φ := Function.extend F.res
    (fun x => M.spin (GalS.proj ℚ S (x⁻¹))) (fun _ => 0)
  obtain ⟨β,bill⟩ := coins F v
  refine ⟨β, ?_⟩
  intro C D a b s d t hc
  have eq :
      (Route.refl ((rational S).L M v)).turn b.val.face a.val.root b.val.root =
      (fun x => φ (F.res (x a.val.root * (x b.val.root)⁻¹))) := by
    funext x
    rw [rational.laur_turn _ _ (s.1 a.val.root_mem) b.val.root_mem]
    simpa only [φ, mul_inv_rev, inv_inv, Function.comp_apply] using!
      (h.extend_apply (fun _ => 0) (x a.val.root * (x b.val.root)⁻¹)).symm
  rw [eq]
  exact (Payout.travel D β (fun _ _ _ p => by rwa [bill] at p) s φ hc).le_pull


lemma exists_tint (F : P2.Level) (v : Place ℚ) {w : P4.Spoke} (h : w.Valid) :
    ∃ q, Tint F v w q := by
  exact Tint.some F v h

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
