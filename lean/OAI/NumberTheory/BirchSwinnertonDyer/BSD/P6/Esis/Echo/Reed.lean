module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Concentration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules

/-!
## Signal concentration: smooth reduction

Signal lands on the signed part (or the fresh part at t=0),
so transforms low-degree closed forms into boundaries by
`Book.concentrate`. The same applies with compact supports.
The signal is self-adjoint for integration (`strike_beat`).
Thus images of high-degree closed forms pair to zero with tests of
complementary degree, so also are boundaries by Poincaré duality.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

namespace Echo

/-- Test = compact support. -/
abbrev Test (a : tones X) := (hall X).Test a.val

abbrev gong (X : QP ℚ) : tones X →ₗ[ℂ] ℂ :=
  (X.scene here).integral.comp (hall X).dRVal.toLinearMap

private lemma test_mul {a : tones X} (ha : Test a) (u : tones X) :
    Test (a * u) :=
  ha.mul_of_good fun x _ => (hall X).dR_good u x

private lemma gong_d_mul {a : tones X} (ha : Test a) {u : tones X}
    (hu : (tones X).Cycle u) :
    gong X ((tones X).d a * u) = 0 := by
  have h : gong X ((tones X).d (a * u)) = 0 :=
    (X.scene here).integral_d (test_mul ha u)
  rwa [Stage.dR_d_mul, hu.eq, mul_zero, add_zero] at h

private lemma test_row (f : X ⟶ X) [IsIso f] {a : tones X} (ha : Test a) :
    Test (row f a) ∧ gong X (row f a) = gong X a := by
  let e := (QP.toScene here).mapIso (asIso f)
  have hp : (X.scene here).orientation.Preserves
      (X.scene here).orientation (f.pt here) :=
    fun x => (SceneCat.localIso e x).preservesAt
  have hb : Function.Bijective (f.pt here) :=
    ConcreteCategory.bijective_of_isIso e.hom
  have w : (hall X).Window (hall X) (f.pt here) :=
    ⟨hb.injective, fun x => (hp x).localIso⟩
  exact ⟨w.test_pull ha (fun x _ => hb.surjective x),
    Stage.Orientation.integral_pull _ _ w hp ha (fun x _ => hb.surjective x)⟩

lemma test_beat (h : Flash b l) {a : tones X} (ha : Test a) :
    Test (beat l a) := by
  unfold Test
  rw [beat_sum, Stage.dR_sum_val]
  refine Stage.test_sum fun i _ => ?_
  have := h.spot_isIso i
  rw [Stage.dR_zsmul_val, ← Int.cast_smul_eq_zsmul ℂ]
  exact (test_row (l.spot i) ha).1.smul _

open Edge

private lemma reversible (h : Flash b l) :
    ∃ e : Equiv.Perm l.I, ∀ i, l.weight (e i) = l.weight i ∧
      l.spot i ≫ l.spot (e i) = 𝟙 X := by
  cases h with
  | positive ht fam =>
      refine ⟨Equiv.inv (Signed t), fun g => ?_⟩
      change (Signed.sign (g⁻¹)).val = (Signed.sign g).val ∧
        fam.turn g ≫ fam.turn (g⁻¹) = _
      simp [← fam.turn_mul]
  | zero ht d =>
      refine ⟨(Equiv.inv (Step D)).optionCongr, ?_⟩
      change ∀ i : Option (Step D), _
      intro i
      cases i with
      | none => exact ⟨rfl, Category.id_comp _⟩
      | some g =>
          refine ⟨rfl, ?_⟩
          change d.deck g ≫ d.deck g⁻¹ = _
          simp [← d.deck_mul]

/-- Signal is self-adjoint (compact neighbor first). -/
lemma strike_beat (h : Flash b l) {a : tones X} (ha : Test a) (u : tones X) :
    gong X (a * beat l u) = gong X (beat l a * u) := by
  obtain ⟨e, hw⟩ := reversible h
  rw [beat_sum, beat_sum, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have := h.spot_isIso i
  rw [(hw i).1, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul,
    ← (test_row (l.spot i) (test_mul ha _)).2, row_mul, row_row, (hw i).2, row_id]

lemma low (h : Flash b l) (hD : 4 ≤ D) {n : ℤ} (hn : n < t+1)
    (u : tones X) (du : (tones X).Deg n u) (hu : (tones X).Cycle u) :
    ∃ v, (tones X).d v = beat l u ∧ (Test u → Test v) := by
  obtain ⟨v, hv, he, _, _, hw⟩ := b.concentrate hD (beat l u).val
    ((hall X).dR_good _) ((hall X).dR_cycle.mp ((beat l).cycle hu))
    ((hall X).dR_deg.mp ((beat l).deg₀ du)) hn (beat_range h _).1 (beat_range h _).2
  exact ⟨⟨v,hv⟩, Subtype.ext he, fun ht => ⟨hv, hw (test_beat h ht).compact⟩⟩

lemma high (h : Flash b l) (hD : 4 ≤ D) {n : ℤ} (hn : t+1 < n)
    (u : tones X) (hu : (tones X).Cycle u)
    (a : tones X) (ha : Test a) (ca : (tones X).Cycle a)
    (da : (tones X).Deg (2*(t+1)-n) a) :
    gong X (a * beat l u) = 0 := by
  obtain ⟨v,hv,ht⟩ := low h hD (by omega) a da ca
  rw [strike_beat h ha, ← hv, gong_d_mul (ht ha) hu]

/-- The property supplied by Poincaré duality. -/
def Vibrates (X : QP ℚ) (m : ℤ) : Prop :=
  ∀ (n : ℤ) (u : tones X), (tones X).Cycle u → (tones X).Deg n u →
    (∀ a : tones X, Test a → (tones X).Cycle a → (tones X).Deg (m-n) a →
      gong X (a*u) = 0) → (tones X).Boundary u

lemma concentrates (h : Flash b l) (hD : 4 ≤ D) (hV : Vibrates X (2*(t+1)))
    (x : (tones X).H) : (tones X).H.Deg (t+1) ((beat l).H x) := by
  induction x using DG.induction with
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | deg n x dx =>
      rcases eq_or_ne n (t+1) with rfl|hne
      · exact (beat l).H.deg₀ dx
      suffices (beat l).H x = 0 by rw [this]; exact DG.deg_zero ..
      obtain ⟨u,hu,du,rfl⟩ := dx.exists_cl
      rw [DG.Hom.H_cl, DG.cl_eq_zero]
      rcases hne.lt_or_gt with hn|hn
      · obtain ⟨v,hv,_⟩ := low h hD hn u du hu
        exact ⟨v,hv⟩
      · exact hV n _ ((beat l).cycle hu) ((beat l).deg₀ du) (high h hD hn u hu)

lemma beatH_word (l : Lantern X) (x : (tones X).H) :
    (beat l).H x = l.signalWord.run (fun f => (row f).H x) :=
  listenH_word music _ x

lemma accent_class (fam : Family X b) {n : ℤ} (x : (tones X).H)
    (dx : (tones X).H.Deg n x)
    (hx : ∀ g, (row (fam.turn g)).H x = (Signed.sign g : ℤ) • x) :
    ∃ (u : tones X) (hu : (tones X).Cycle u),
      (tones X).Deg n u ∧ b.Accent u.val ∧ (tones X).cl u hu = x := by
  have e : (beat fam.lantern).H x = (fam.lantern.mass:ℂ) • x := by
    rw [beatH_word, Nat.cast_smul_eq_nsmul]
    exact fam.run_signalWord_lantern _ hx
  obtain ⟨u, hu, du, rfl⟩ := dx.exists_cl
  refine ⟨(fam.lantern.mass:ℂ)⁻¹ • beat fam.lantern u,
    ((beat _).cycle hu).smul _, ((beat _).deg₀ du).smul _, ?_, ?_⟩
  · rw [Stage.dR_smul_val]
    exact (accent_beat fam u).smul _
  · rw [DG.Hom.H_cl] at e
    rw [DG.cl_smul ((beat fam.lantern).cycle hu), e, inv_smul_smul₀]
    exact_mod_cast fam.lantern.pos.ne'

end Echo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
