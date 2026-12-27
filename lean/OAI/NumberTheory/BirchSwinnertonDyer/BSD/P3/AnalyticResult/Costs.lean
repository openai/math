module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.PriceDisk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Deform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Semict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Blocks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SpecScalar

/-! # Perturbations and Jensen formula: specification proofs -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec
open scoped ENNReal Topology
open Vol Ban Det _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Jensen
open P4.Spec Ports.Appendix

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (q : B.Privacy)
variable {k : Type} [RCLike k]

section

variable {I : Type} [Finite I] (X : I → Ban k P)

private def e : bpi X ≅ pi X where
  hom := liftPi (bπ X)
  inv := bliftPi (π X) (canLiftPi_of_ocost_zero (ocost_π X))
  hom_inv_id := bpi_ext fun i => by simp
  inv_hom_id := pi_ext fun i => by simp

@[reassoc]
private lemma e_π (i : I) : (e X).hom ≫ π X i = bπ X i := rfl

@[reassoc]
private lemma inv_bπ (i : I) : (e X).inv ≫ bπ X i = π X i := rfl

private lemma e_cost : ocost (e X).hom 0 = 0 := ocost_liftPi_eq_zero.mpr (ocost_bπ X)

private lemma e_cost_inv : ocost (e X).inv 0 = 0 :=
  (ocost_bliftPi_eq_zero _).mpr (ocost_π X)

end

private lemma triangular {n : ℕ} {X : Fin n → Ban k P} {F : bpi X ⟶ bpi X}
    (b : ∀ i j, X i ⟶ X j)
    (ht : ∀ j, F ≫ bπ X j = bπ X j + ∑ i ∈ Finset.Iio j, bπ X i ≫ b i j)
    (hf : Pivot F) : D F = 0 := by
  have block (i j) (h : j ≤ i) :
      ι X i ≫ ((e X).inv ≫ F ≫ (e X).hom) ≫ π X j = ι X i ≫ π X j := by
    rw [Category.assoc, Category.assoc, e_π, ht]
    simp only [Preadditive.comp_add, Preadditive.comp_sum, inv_bπ, inv_bπ_assoc]
    rw [Finset.sum_eq_zero, add_zero]
    intro r hr
    rw [ι_π_ne_assoc _ ((Finset.mem_Iio.mp hr).trans_le h).ne', zero_comp]
  rw [← D_conjugate hf (e X), D_triangular (f := fun i => 𝟙 (X i)) (hf.conjugate _)]
  · simp
  · intro i; rw [block _ _ le_rfl, ι_π_self]
  · intro i j h; rw [block _ _ h.le, ι_π_ne _ h.ne']
  · infer_instance

public lemma perturbs_iff {X : Ban k P} {f : X ⟶ X} :
    Perturbs (B := gBoard q k) f ↔ Pivot f :=
  nuclear_iff q

private lemma finite_cost {I : Type} [Finite I] {X : I → Ban k P}
    {f : ∀ i, X i ⟶ X i} (h : ∀ i, Pivot (f i)) : JointCost (B := gBoard q k) f := by
  classical
  have b (s : Finset I) :
      ∃ p : Growth, ∀ t : ℝ, 0 ≤ t →
        ∑ i ∈ s, ocost (f i - 𝟙 _) (-t) ≤ ENNReal.ofReal (p t) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ => by simp⟩
    | insert i s hi ih =>
      obtain ⟨p, hp⟩ := h i
      obtain ⟨g, hg⟩ := ih
      refine ⟨p+g, fun t ht => ?_⟩
      rw [Finset.sum_insert hi, Growth.add_apply, ENNReal.ofReal_add (p.nonneg _) (g.nonneg _)]
      exact add_le_add (hp t ht) (hg t ht)
  cases nonempty_fintype I
  obtain ⟨p, hp⟩ := b Finset.univ
  obtain ⟨n, hn⟩ := p.power
  refine ⟨n, fun t ht => ?_⟩
  rw [tsum_fintype]
  exact (hp t ht).trans (ENNReal.ofReal_le_ofReal (hn t ht))

open NuclearDisk

public theorem detRules : DetRules (gBoard q k) where
  price _ hf := (priceable_iff q).mpr ((perturbs_iff q).mp hf)
  width := widthRule q
  width_error {X} f _ T hf hn hc R hR := by
    obtain ⟨U, hU, h₁, h₂⟩ := fromTest T f hn hc
    have hR' : 0 ≤ R := zero_le_one.trans hR
    have de : dyadicWidth T f R = (widths f U).dyadic R := by
      change dyadicSum (fun x => T.width f (x * (16 * R))) = _
      apply dyadicSum_congr
      intro x hx
      have hr : 0 ≤ x * (16 * R) := by positivity
      simp only [widths, μ, h₂, max_eq_right hr, ENNReal.ofReal_toReal ((hU.image f).h_ne_top hr)]
    have ae : T.average f R = (widths f U).diff R := by
      rw [hU.diff_eq hR']
      simp only [Ports.Board.Test.average, h₁, h₂, avg]
    rw [de, ae]
    obtain ⟨_, hg⟩ := hU.good
    exact ⟨lt_top_iff_ne_top.mpr (hg.dyadic_ne_top hR), hU.error ((perturbs_iff q).mp hf) hR⟩
  inv_rule f _ hf :=
    have p := (perturbs_iff q).mp hf
    ⟨(perturbs_iff q).mpr p.inv, D_inv p⟩
  conjugate f g hf :=
    have p := (perturbs_iff q).mp hf
    ⟨(perturbs_iff q).mpr (p.conjugate _), D_conjugate p _⟩
  comp f g hf hg :=
    have p := (perturbs_iff q).mp hf
    have b := (perturbs_iff q).mp hg
    ⟨(perturbs_iff q).mpr (p.comp b), D_comp_any p b⟩
  finite _ h t := lt_top_iff_ne_top.mpr (((nuclear_iff q).mp h).omegaCost_ne_top t)
  finite_lift f _ hf t ht := by
    have h := liftCost_ne_top ((perturbs_iff q).mp hf) ht
    rw [liftCost_iso] at h
    exact lt_top_iff_ne_top.mpr h
  bound _ _ hf := abs_D_add_omega ((perturbs_iff q).mp hf)
  perturb f g _ _ hf hg t ht := by
    have p := (perturbs_iff q).mp hf
    have b := (perturbs_iff q).mp hg
    have h := D_perturb_omega p b ht
    rw [liftCost_iso, liftCost_iso] at h
    exact ⟨(nuclear_iff q).mpr (b.sub p), h⟩
  usc f g hf hg h _ hc := D_usc_omega ((perturbs_iff q).mp hg)
    (.of_forall (fun i => (perturbs_iff q).mp (hf i))) h hc
  finite_sum f hf := finite_cost q (fun i => (perturbs_iff q).mp (hf i))
  product f h := by
    obtain ⟨n, h⟩ := h
    obtain ⟨F, hf, hp⟩ := exists_pivot_bpi (f := f) (q := (2 + Growth.id)^n) fun t ht => by
      simpa [ht] using h t ht
    exact ⟨F, hf, (perturbs_iff q).mpr hp, hasSum_D_bpi hf hp⟩
  unitriangular X F b h hp := triangular b h ((perturbs_iff q).mp hp)

section

private lemma bound {X Y V W : Ban k P} {f : X ⟶ V} {g : W ⟶ Y}
    (hf : ocost f 0 = 0) (hg : ocost g 0 = 0) (h : V ⟶ W) (t : ℝ) :
    ocost (f ≫ h ≫ g) t ≤ ocost h t := by
  have := ocost_comp f (h ≫ g) 0 t
  rw [hf, zero_add, zero_add] at this
  refine this.trans ?_
  simpa [hg] using ocost_comp h g t 0

variable {X V : Ban ℂ P} (g : V ≅ X) (a : Series X X) (n : ℕ)

public abbrev slotMap :=
  mapPi (fun _ => g.hom) ≫ (jet n).map (𝟙 _ + a)

variable [IsIso (slotMap g a n)]

private def wrapped : bpi (fun _ : Fin n => V) ≅ bpi (fun _ : Fin n => X) :=
  e _ ≪≫ asIso (slotMap g a n) ≪≫ (e _).symm

private lemma wrapped_isJet :
    IsJet (B := gBoard q ℂ) g a n (wrapped g a n) := by
  intro j
  change ((e _).hom ≫ (mapPi _ ≫ (jet n).map (𝟙 _ + a)) ≫ (e _).inv) ≫ bπ _ j = _
  simp only [Category.assoc, inv_bπ]
  erw [Functor.map_add, CategoryTheory.Functor.map_id, Preadditive.add_comp, Category.id_comp,
      Preadditive.comp_add, Preadditive.comp_add, mapPi_π, e_π_assoc, jet_π]
  simp only [Preadditive.comp_sum, mapPi_π_assoc, e_π_assoc]
  congr 1
  rw [← Finset.sum_subset (s₁ := Finset.Iic j) (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [toe, _root_.ite_eq_left (Finset.mem_Iic.mp hi)]
  · intro i _ hi
    rw [toe, _root_.ite_eq_right (mt Finset.mem_Iic.mpr hi), comp_zero, comp_zero]

public theorem exists_jet : ∃ J, IsJet (B := gBoard q ℂ) g a n J :=
  ⟨_, wrapped_isJet q g a n⟩

public theorem jetCost_eq (t : ℝ) :
    jetCost (B := gBoard q ℂ) g a n t = liftCost (slotMap g a n) t := by
  rw [liftCost_iso]
  trans ocost (wrapped g a n).inv t
  · apply le_antisymm
    · refine iSup_le fun J => iSup_le fun h => ?_
      have he : J = wrapped g a n := Iso.ext (bpi_ext fun i =>
        (h i).trans (wrapped_isJet q g a n i).symm)
      subst J; exact le_rfl
    · exact le_iSup₂_of_le _ (wrapped_isJet q g a n) le_rfl
  simp only [wrapped, Iso.trans_inv, Iso.symm_inv, asIso_inv, Category.assoc]
  refine le_antisymm (bound (e_cost _) (e_cost_inv _) _ _) ?_
  simpa using bound (e_cost_inv _) (e_cost _)
    ((e _).hom ≫ inv (slotMap g a n) ≫ (e _).inv) t

end

open JImpl

variable {X V : Ban ℂ P}

private lemma to_law {r : ℕ} {a : Series X X} {g : V ≅ X} {d : ℝ}
    (h : Law r (X := V) (Y := X) (slotMap g a) (ENNReal.ofReal d)) :
    JetLaw (B := gBoard q ℂ) g a d r := by
  have i := h.iso
  refine ⟨fun n => exists_jet q g a n, ?_, ?_, ?_, ?_⟩
  all_goals try unfold jetRate
  all_goals simp only [jetCost_eq]
  · exact h.fixed
  · exact h.iterated
  · exact h.log (by norm_num)
  · exact h.moving

private lemma to_disk {r : ℕ} {a : Series X X}
    (h : DiskIdentity r a) (hc : D (pivotValue a 0) ≠ ⊥) :
    DiskLaw (B := gBoard q ℂ) a r := by
  have f := h.formula (c := 0) (d := fun z => D (pivotValue a z))
    (R := 1) one_pos (by simp) hc
  exact ⟨f.leMean.ae.mono fun _ hx => hx.2, f.leMean.integrable, sub_nonneg.mpr f.leMean.le,
    fun g => to_law q (f.law g.hom)⟩

public theorem diskRules : DiskRules (gBoard q ℂ) where
  identity {X W} a g C r h := by
    have b := disk_identity (r := r) (X := X) (W := W) a g.hom h.cost ⟨C, h.nonneg, h.bound⟩
    exact ⟨fun z hz => ⟨b.summable z hz, (perturbs_iff q).mpr (b.pivot z hz)⟩,
      b.usc, to_disk q b⟩
  affine {X n} f a := by
    dsimp only
    simp only [perturbs_iff, nuclear_iff, logDet_eq, subharmonic_iff]
    have forward (h : ∀ z : Fin n → ℂ, Pivot (f + ∑ i, z i • a i)) :
        Pivot f ∧ ∀ i, Nuclear (a i) := by
      have p : Pivot f := by simpa using h 0
      exact ⟨p, fun i => by
        simpa [ite_smul] using (h (fun j => if j = i then 1 else 0)).sub p⟩
    exact ⟨⟨forward, fun h => (D_affine h.1 h.2).1⟩, fun h =>
      (D_affine (forward h).1 (forward h).2).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
