module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate

/-! # Basic properties of the integrated peak gap -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR Filter Real MeasureTheory

variable {E : Curve} {g : ℕ} {s : Play E g}

lemma weight_pos [Bins] (h : s.Ready) (todo) :
    0 < s.weight todo :=
  mul_pos (mul_pos (by exact_mod_cast h.pos) (Bins.bounds s h).price_pos)
    (Finset.prod_pos (fun i _ => K_pos h.pos s.j i))

lemma hit_anti (h : s.Ready) (a : s.A.X) :
    Antitone (fun z => s.hit z a) := by
  intro z z' hz
  exact antitone_cut _ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right hz (T_pos g s.n).le)) (sd_pos h.pos s.j).le)

lemma peak_anti (h : s.Ready) (deck) : Antitone (s.peak deck) :=
  fun _ _ hz => Finset.sup_mono_fun fun a _ => hit_anti h a hz

lemma hcut_anti (f : s.A.X) : Antitone (s.hcut f) := antitone_cut (s.H f)

lemma gap_mono_hcut (U : s.B.L) (f : s.A.X) :
    Monotone (fun t => gap U (s.hcut f t)) :=
  fun _ _ ht => gap_mono le_rfl (hcut_anti f ht)

lemma watch_anti [Bins] (h : s.Ready) (p : s.Panel) (u : ℝ) :
    Antitone (fun z => s.watch p z u) := by
  intro z z' hz
  refine div_le_div_of_nonneg_right ?_ (weight_pos h _).le
  exact intervalIntegral.integral_mono (by simp) (gap_mono_hcut ..).intervalIntegrable
    (gap_mono_hcut ..).intervalIntegrable
    (fun _ => gap_mono (peak_anti h _ hz) le_rfl)

open scoped Topology in
lemma tendsto_watch (p : s.Panel) (z : ℝ) :
    Tendsto (s.watch p z) atTop (𝓝 (len (s.peak p.deck z) / s.weight p.todo)) := by
  let U := s.peak p.deck z
  let f := fun t => gap U (s.hcut p.test t)
  have hend : gap U ⊥ = len U := by simp [gap_eq]
  have ht : Tendsto f atTop (𝓝 (len U)) := by
    rw [← hend]
    exact tendsto_const_nhds.gap (tendsto_cut_top (s.H p.test))
  have mono : Monotone f := gap_mono_hcut ..
  apply Tendsto.div_const
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro u
    have : (∫ _ in u..u+1, f u) ≤ ∫ t in u..u+1, f t :=
      intervalIntegral.integral_mono_on (by simp) intervalIntegrable_const
        mono.intervalIntegrable fun _ ht' => mono ht'.1
    simpa using this
  · intro u
    have : (∫ t in u..u+1, f t) ≤ ∫ _ in u..u+1, len U :=
      intervalIntegral.integral_mono (by simp) mono.intervalIntegrable
        intervalIntegrable_const fun _ => (gap_mono le_rfl bot_le).trans hend.le
    simpa using this

end OAI.NumberTheory.BSD.RADCOM.Find.Play
