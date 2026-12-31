module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasChart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Strip-local compactness

`capture`: Sobolev bounds in every fixed strip give convergence in lower local regularity.

The compactness part is on taps (`DSS.exists_cvJet`). For gas, the tap limit is
itself a packed representative: choosing a good ratio of radii we can recover
values at fixed spacetime (or space) and momentum from values of the tap.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts

set_option autoImplicit false

open Filter Gear
open scoped FastAdditive

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]

/-- Closure of the encoding by taps, even under pointwise convergence. -/
class Closed (F : Type) [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F] : Prop where
  unpack {f : ℋ F} (hf : Ev (Rep f)) (g : ∀ i : Tap F, X (ch i).d → (ch i).E)
    (hc : ∀ i y, Cv (tap i f y) (g i y)) : ∃ w : F, Rep w ∧ ∀ i, tap i w = g i

namespace Closed

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

instance : Closed (X d → E) where
  unpack hf g hc :=
    ⟨g (), ⟨tendsto_nhds_unique (hc () _) (tendsto_const_nhds.congr' (hf.mono fun a => a.1.symm)),
      trivial⟩, fun _ => rfl⟩

instance [Closed F] {G : Type} [Gear G] [AddCommGroup G] [Module ℝ G] [Lawful G] [Closed G] :
    Closed (F × G) where
  unpack hf g hc := by
    obtain ⟨w, rw, ew⟩ := unpack (hf.mono fun a => a.fst) _ (fun i => hc (.inl i))
    obtain ⟨v, rv, ev⟩ := unpack (hf.mono fun a => a.snd) _ (fun i => hc (.inr i))
    exact ⟨(w, v), rw.prod rv, Sum.rec ew ev⟩

open Red

open Red.Sheath (unpackAt unpackAt_pack unpackAt_rep)

private lemma gas {n : ℕ} {f : ℋ (X d → X 3 → ℝ)} (hf : Ev (RepGas n f))
    {g : X (d+3) → ℝ} (hc : ∀ y, Cv (pack f y) (g y)) :
    ∃ w, RepGas n w ∧ pack w = g := by
  obtain ⟨t, ht, hw⟩ := exists_window
  let project (v : X (d+3) → ℝ) := (window t)⁻¹ • unpackAt n t v
  have e : Ev (project (pack f) = f) := by
    evt [hf]
    unfold project
    rw [unpackAt_pack hf (one_pos.trans ht), inv_smul_smul₀ hw]
  refine ⟨project g, (unpackAt_rep ..).smul _, funext fun y => ?_⟩
  have cv (x p) : Cv (f x p) (project g x p) := by
    refine Cv.congr_ev ?_ (e.mono fun h => congrFun (congrFun h x) p)
    suffices Cv (unpackAt n t (pack f) x p) (unpackAt n t g x p) from this.const_mul _
    unfold unpackAt
    split
    · exact tendsto_const_nhds
    · exact (hc _).const_mul _
  exact tendsto_nhds_unique ((cv _ _).const_mul _) (hc y)

instance : Closed Br where
  unpack hf _ hc :=
    let ⟨w, r, e⟩ := gas (hf.mono fun a => a.1) (hc ())
    ⟨w, ⟨r, trivial⟩, fun _ => e⟩

instance : Closed GasDir where
  unpack hf _ hc :=
    let ⟨w, r, e⟩ := gas (hf.mono fun a => a.1) (hc ())
    ⟨w, ⟨r, trivial⟩, fun _ => e⟩

end Closed

/-- Compactness when bounded in each standard strip. -/
lemma capture [Closed F] [Thin F] {k : ℋ ℕ} {f : ℋ F} {s : ℝ} {n : ℕ}
    (hn : 4 + (n : ℝ) < s) (hf : Ev (Has k s f))
    (hb : ∀ i, ∃ M : ℝ, Ev (strip i s f ≤ M)) : ∃ g, Freeze n f g := by
  have aux (i : Tap F) : ∃ v, v 0 = 0 ∧ Red.Frost n (tap i f) v := by
    refine Exists.elim (DSS.exists_cvJet (u := tap i f)
      ((add_le_add_left (Thin.half i) _).trans_lt hn) ?_)
      (fun v ⟨z, c⟩ => ⟨v, z, fun _ ne _ => c _ _ ne⟩)
    intro j
    obtain ⟨M, h⟩ := hb j
    refine ⟨M, ?_⟩
    evt [hf, h]
    exact ⟨(hf.tap i).loc DSS.window_χ j, (strip_tap ..).trans h⟩
  choose v z c using aux
  have r := hf.mono fun a => a.rep
  suffices hc : ∀ i y, Cv (tap i f y) (v i y) by
    obtain ⟨g, rg, e⟩ := Closed.unpack r v hc
    simp_rw [← e] at c
    exact ⟨g, hf.mono fun a => a.c hn, c_iff.mpr ⟨rg, fun i _ ne =>
      (c i _ ne _ tendsto_const_nhds).reg⟩, c⟩
  intro i y
  by_cases h : y = 0
  · rw [h, z]
    exact tendsto_const_nhds.congr' (r.mono fun a => (origin a i).symm)
  exact (c i y h _ tendsto_const_nhds).val

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts
