module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spin

/-!
# Rephasing phase actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PhaseActions

open CategoryTheory Limits SharedCat SharedCat.QSlot P2 _root_.MeasureTheory MeasureTheory Filter Common.Hodge

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} {S C : Type*} [Category* C] [Preadditive C] [HasCokernels C]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {X : Twist I (RefinedPole p) S ⥤ C}
variable (A : PhaseActions p n X) (i : I)

open TowerEnd

lemma actC_centralize {ps} (a : TowerEnd X ps) (h : ∀ b, Comm (A.act i b) a)
    (x : CA p n) : Comm (A.actC i x) a := by
  intro qs l l'
  obtain ⟨k,hk⟩ := exists_exp i qs l
  obtain ⟨b,hb⟩ := x.exists_near k
  rw [A.actC_of_near i l k hk hb]
  exact h b qs l l'


lemma actC_loc {qs} (l : Live X [expPin p i 1] qs) (k : ℕ)
    (hk : Killed (QSlot X qs) (expPin p i k))
    (x y : CA p n) (s) (h : ∀ᵐ q, q ∈ s → WInt.z p n ^ k ∣ x q - y q) :
    slot qs l (A.actC i x * A.event i s) = slot qs l (A.actC i y * A.event i s) := by
  by_cases hs : MeasurableSet s
  · obtain ⟨v,hv,h⟩ := eventually_iff_exists_mem.mp h
    obtain ⟨u,hu,m,null⟩ := exists_measurable_superset_of_null (show volume vᶜ = 0 from hv)
    have e : s =ᵐ[volume] (s ∩ uᶜ : Set (Phase p)) := by
      filter_upwards [show ∀ᵐ q, q ∉ u by simpa [ae_iff] using null] with q hq
      change (q ∈ s) = (q ∈ s ∧ _)
      simp [hq]
    rw [A.event_ae i hs (hs.inter m.compl) e, ←A.actC_indicator i (hs.inter m.compl),
      ← map_mul, ← map_mul]
    apply A.actC_congr i qs l k hk
    rw [← sub_mul,CA.z_pow_dvd_iff]
    intro q
    simp only [CA.mul_apply,CA.sub_apply,CA.indicator_apply n (hs.inter m.compl)]
    by_cases a : q ∈ s ∩ uᶜ
    · rw [Set.indicator_of_mem a,mul_one]
      exact h q (Set.compl_subset_comm.mp hu a.2) a.1
    · rw [Set.indicator_of_notMem a,mul_zero]
      exact dvd_zero _
  · rw [Events.not_measurable _ hs,mul_zero,mul_zero]


variable {g : Phase p → Gp p} (hg : Measurable g)

lemma v_tilt_smul (h : Gp p) (a : TiltInt p) :
    Tilt.v (h • a).val = Tilt.v a.val := by
  have e : ‖h • a.val‖ = ‖a.val‖ := by simpa using dist_smul h a.val 0
  exact le_antisymm ((valp_le_valp_iff p).mpr e.ge) ((valp_le_valp_iff p).mpr e.le)

lemma duration_spin (b : SimpleFunc (Phase p) (TiltInt p)) (hb : ∀ᵐ q, b q ≠ 0) :
    (A.actC i (CA.spin hg (CA.simple (b.map (WInt.teich p n))))).Duration
      (durationPin i (Duration.valuationCut b)) := by
  intro j
  obtain ⟨k,hk⟩ := exists_exp i _ (.level X _ j)
  obtain ⟨s,hs⟩ := exists_simple_near hg
    (fun u v => ∀ x ∈ Set.range b,
      WInt.z p n ^ k ∣ v • WInt.teich p n x - u • WInt.teich p n x)
    (fun _ => (eventually_all_finite b.finite_range).mpr (fun _ _ => WInt.eventually_z_pow_dvd ..))
  let c := (s.pair b).map (fun x => x.1 • x.2)
  have hc : ∀ᵐ q, c q ≠ 0 := by
    filter_upwards [hb] with q h e
    apply h
    change s q • b q = 0 at e
    rw [← inv_smul_smul (s q) (b q), e, smul_zero]
  have eq : Duration.valuationCut c = Duration.valuationCut b := by
    apply Subtype.ext; apply Lp.ext
    refine (Duration.valuationCut_ae c).trans (EventuallyEq.trans ?_ (Duration.valuationCut_ae b).symm)

    exact Eventually.of_forall (fun q => congrArg (fun v => WithTop.untopD 0 v * q.delta)
      (v_tilt_smul (s q) (b q)))
  unfold atLevel
  rw [A.actC_of_near i _ k hk (b := c.map (WInt.teich p n))]
  · have a := A.duration i c hc
    rw [eq] at a
    exact a j
  · rw [CA.z_pow_dvd_iff]
    intro q
    have h := hs q _ (Set.mem_range_self q)
    rw [WInt.smul_teich (s q)] at h
    simp only [CA.sub_apply,CA.spin_apply,CA.simple_apply]
    exact h
lemma turn_flip {ps qs} {a : TowerEnd X ps} {b : TowerEnd X qs} (h : Comm a b) : Comm b a :=
  fun rs l k => (h rs k l).symm


def turn : PhaseActions p n X where
  toPhaseEvents := A.toPhaseEvents
  act i := (A.actC i).comp ((CA.spin hg).comp CA.simple)
  act_on i s _ x y h := slot_ext (fun qs l => by
    obtain ⟨k,hk⟩ := exists_exp i _ l
    apply A.actC_loc i l k hk
    filter_upwards [h] with q h hs
    simp [h hs])
  duration i := A.duration_spin i hg
  act_comm i j _ _ := A.actC_centralize i _ (fun _ =>
    turn_flip (A.actC_centralize j _ (fun _ => A.act_comm _ _ _ _) _)) _
  joint_act_comm _ _ _ _ := turn_flip (A.actC_centralize _ _ (fun _ => turn_flip (A.joint_act_comm _ _ _ _)) _)

lemma turn_rephased (W : (i : I) → WindowActions p (TowerEnd X [window p i 1]))
    (h : ∀ i x, A.scalar i x = restrict (fun _ => live_expPin_iff.mp) ((W i).t x)) :
    (A.turn Phase.measurable_adjust).Rephased W := by
  intro i qs l k hk b x s near

  have e := A.actC_loc i l k hk (CA.spin Phase.measurable_adjust (CA.simple b))
    (CA.simple (SimpleFunc.const _ (WInt.map p n x))) s (by simpa)
  rw [map_mul,map_mul,actC_simple] at e
  refine e.trans (congrArg (· * _) (congrArg (slot qs l) (h i x)))
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PhaseActions
