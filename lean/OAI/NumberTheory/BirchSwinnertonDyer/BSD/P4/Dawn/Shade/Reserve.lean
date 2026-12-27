module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade
open Snake SharedCat P2 Filter
open scoped Cut
variable {T : Theme} {e : Edge ℝ}


lemma cost_high (g : Cut Seam) (c : g.val.Capped) (a : Cut ℝ) :
    ∀ᶠ b : Cut ℝ in atTop, ∀ k ≥ b,
      costPin g.val (toe a).val (toe k).val := by
  obtain ⟨b,h⟩ := RefinesPole.exists_costPin Pole g c (.infinite ratInf) a
  change costPin _ (toe a).val (toe b).val at h
  obtain ⟨hn,hp,h⟩ := (Seam.costPin_pole ..).mp h
  filter_upwards [eventually_ge_atTop b] with b' hb k hk
  exact (Seam.costPin_pole ..).mpr
    ⟨hn,hp,h.mono (smul_le_smul_of_nonneg_right (hb.trans hk) Pole.H_nonneg)
      (Pole.isPin_H.smul _)⟩

-- Padding guard: g subtracts from E, of mass difference exactly b.
lemma fill_eventually (s : T.b < (T.clock e).mass) :
    ∀ᶠ k : Cut ℝ in atTop, ∃ g, Fill T e g k := by
  let d := (T.clock e).mass - T.b
  have hd : 0 < d := sub_pos.mpr s
  let p := (T.clock e).seam
  let g := p.padUpper d 0

  have ng : 0 ≤ g := Seam.padUpper_nonneg p d 0
  have cg : g.Capped := ⟨_, fun _ h => Seam.padUpper_below h⟩
  filter_upwards [cost_high ⟨g,ng⟩ cg (size T)] with k h
  refine ⟨⟨g,ng⟩, ?_, ?_, h k le_rfl⟩
  · change p - g ∈ nulls Seam
    rw [← neg_sub]
    exact (nulls Seam).neg_mem (p.padUpper_nulls ..)
  · change mass (p - g) = _
    rw [map_sub]
    have mg : mass g = d := p.padUpper_mu _ _ hd
    have mp : mass p = (T.clock e).mass := by rfl
    rw [mg,mp]; exact sub_sub_cancel _ _

def Pace (T : Theme) (e : Edge ℝ) (a b : Cut ℝ) : Prop :=
  (∀ n ∈ Finset.range (T.A.card + 1),
    costPin (T.clock e).seam (toe ((n+1) • a)).val (toe ((n+1) • b)).val) ∧
  (T.b < (T.clock e).mass → ∃ g, Fill T e g b)

lemma covered (T : Theme) (e : Edge ℝ) : (T.clock e).seam.Capped := by
  refine ⟨T.τ, fun z hz => (T.support e.1 e.2 _ ?_).2⟩
  rw [T.clock_seam] at hz
  exact ((T.W ..).nonneg _).lt_of_ne (Ne.symm hz)

lemma pace (T : Theme) (e : Edge ℝ) (a : Cut ℝ) :
    ∀ᶠ b in atTop, Pace T e a b := by
  apply Eventually.and
  · rw [eventually_all_finset]
    intro n _
    filter_upwards [cost_high ⟨_, (T.clock e).seam_nonneg⟩ (covered T e)
      ((n+1) • a)] with b h
    apply h
    exact le_self_nsmul b.property (Nat.succ_ne_zero _)
  · rw [eventually_imp_distrib_left]
    apply fill_eventually

public lemma exists_reserve (T : Theme) : ∃ bonus, 0 ≤ bonus ∧ Reserve T bonus := by
  obtain ⟨r,-,p⟩ := wait_long_enough T.all atTop (fun _ _ => True)
    (fun x a y b => Pace T (x,y) a b)
    (fun _ _ => eventually_true _) (fun _ _ _ _ _ => pace _ _)
  refine ⟨fun x => (((T.A.card+1) • r x).val), fun _ => (Subtype.prop _), r, ?_, ?_⟩
  · intro n h
    exact ⟨fun x _ => nsmul_le_nsmul_left (r x).property (Nat.succ_le_succ h),
      fun hx hy lt => (p _ hx _ hy lt).1 _ (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))⟩
  · intro e h
    exact (p _ h.tail _ h.head h.lt).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade
