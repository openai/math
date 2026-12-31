module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Large safe sets
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Filter

private lemma ev_qi : ∀ᶠ v : FinPlace ℚ in cofinite, v.Unram GField.qi := by
  have h := eventually_cofinite.mp (FinPlace.eventually_ramIdx ℚ GField.qi)
  refine eventually_cofinite.mpr ((h.image (fun w => w.restrict (algebraMap ..))).subset ?_)
  intro v hv
  by_contra hc
  exact hv (fun w hw => by_contra fun hn => hc ⟨w, hn, hw⟩)

lemma eventually_safe (p : ℕ) : ∀ᶠ S in atTop, Safe p S := by
  classical
  have ht : Tendsto (fun v : FinPlace ℚ => v.p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Subtype.val_injective.comp FinPlace.p_injective).tendsto_cofinite
  have hl : Tendsto (fun v : FinPlace ℚ => logPrime v.p) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  let Good : Place ℚ → Prop
    | .finite v => p < v.p.val ∧ 4 < logPrime v.p ∧ v.Unram GField.qi
    | .infinite _ => False
  have hg : ∀ᶠ v in cofinite, Good v := Place.eventually_iff_finite.mpr <|
    (ht.eventually (eventually_gt_atTop p)).and <|
      (hl.eventually (eventually_gt_atTop 4)).and ev_qi
  have hh := eventually_cofinite.mp hg
  filter_upwards [eventually_ge_atTop hh.toFinset] with S hS

  have hv : ∀ v ∉ S, Good v :=
    fun v hv => by_contra fun hn => hv (hS (hh.mem_toFinset.mpr hn))
  exact ⟨fun v e => by_contra fun hn => (hv (.finite v) hn).1.ne' e,
    fun v => by_contra fun hn => hv (.infinite v) hn,
    fun v hn => (hv (.finite v) hn).2.1, fun v hn => (hv (.finite v) hn).2.2⟩
