module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Meter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Reed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth

/-!
## Concentration in Betti cohomology

* The signal lands in the middle degree, by smooth concentration
  and Poincaré duality followed by change of coefficients.
* Slant pulls back to zero: by Künneth, cup-product expansion
  and signal concentration this follows from top-degree vanishing.
* Finding an accent representative of a signed Betti class by
  averaging over the margins.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

open Sing

namespace Echo

omit [NeZero D] in
private lemma vibrates (b : Book D t (X.scene here)) :
    Vibrates X (2*(t+1)) := by
  intro n u hu du h
  rw [← DG.cl_eq_zero hu]
  apply (hall X).per_bijective.injective
  rw [map_zero, ← Stage.period_val]
  let o : (hall X).Orientation := (X.scene here).orientation
  apply (o.duality b.dim ℂ).injective
  rw [map_zero]
  apply LinearMap.ext
  intro y
  change o.pd ℂ y ((hall X).period u.val) = 0
  have us := (hall X).holds_val hu
  have ud := (hall X).period_deg us ((hall X).dR_deg.mp du)
  let i : ℤ := 2*(t+1)-n
  rw [← ud.eq, ← o.pdOver_parts b.dim (i := i) (by dsimp [i]; omega)]
  obtain ⟨a,ha,da,e⟩ := (hall X).periodCompact_rep_deg (DG.deg_part _ i y)
  rw [← e, o.pd_period b.dim ha us]
  exact h ha.holds.form ha.test ha.holds.cycle ((hall X).dR_deg.mpr da)

private lemma signal_complex (h : Flash b l) (hD : 4 ≤ D)
    (x : Betti (X.pt here) ℂ) :
    (Betti (X.pt here) ℂ).Deg ((t:ℤ)+1) ((l.signal.pt here).B ℂ x) := by
  obtain ⟨y,rfl⟩ := (hall X).per_bijective.surjective x
  rw [← per_natural]
  exact (hall X).per.deg₀ (concentrates h hD (vibrates b) y)

variable {K : Type} [Field K]

private lemma deg_detect {Y : Type} [TopologicalSpace Y] [CharZero K]
    (n : ℤ) (z : Betti Y K)
    (h : ∀ u : K →+ ℂ, (Betti Y ℂ).Deg n (bCoeff Y u z)) :
    (Betti Y K).Deg n z := by
  rw [DG.Deg, ← sub_eq_zero]
  apply (bEval_bijective_of_rat Y K).injective
  rw [map_zero]
  refine DG.dualOver.ext fun w => (Module.forall_dual_apply_eq_zero_iff ℚ _).mp (fun v => ?_)
  let u := (algebraMap ℚ ℂ).toAddMonoidHom.comp v.toAddMonoidHom
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero]
  change u _ = _
  rw [← bEval_bCoeff, map_sub, ← DG.Hom.part_apply₀, (h u).eq, sub_self, map_zero]
  rfl

lemma signal_degree_impl (h : Flash b l) (hD : 4 ≤ D) [CharZero K]
    (x : Betti (X.pt here) K) :
    (Betti (X.pt here) K).Deg ((t:ℤ)+1) ((l.signal.pt here).B K x) := by
  refine deg_detect _ _ fun u => ?_
  change DG.Deg _ _ (((Dia.of X).pt here).coeff u _)
  rw [Dia.coeff_B]
  exact signal_complex h hD _

private abbrev stereo (X : QP ℚ) :
    ((X ×ᶜ X).pt here) ≃ₜ ((X.pt here) × (X.pt here)) :=
  X.space.prodHomeo X.space here

private abbrev radio {Y : QP ℚ} (f : X ⟶ Y) :
    (Betti (Y.pt here) K).Hom (Betti (X.pt here) K) :=
  bPull (f.hol_pt here).continuous K

private lemma radio_pair (f g : X ⟶ X) (a b : Betti (X.pt here) K) :
    radio (ProdCat.fork f g)
      (bPull (stereo X).continuous K (bOuter _ _ K a b)) =
      bCup _ _ (radio f a) (radio g b) := by
  erw [radio, bPull_bPull, bPull_bOuter]
  rfl

private lemma radio_word {Y : QP ℚ} (w : Word (X ⟶ Y)) (a : Betti (Y.pt here) K) :
    ((Dia.ofWord w).pt here).B K a = w.run (fun f => radio f a) :=
  listenH_word ((Sing K).pre (QP.ptFunctor here)) w a

private lemma slant_outer (l : Lantern X) (a b : Betti (X.pt here) K) :
    (l.slant.pt here).B K
      (bPull (stereo X).continuous K (bOuter _ _ K a b)) =
      bCup _ _ ((l.signal.pt here).B K a) ((l.signal.pt here).B K b) := by
  rw [Lantern.slant, radio_word, Lantern.signal, radio_word, radio_word]
  exact l.slant_product (fun x y => bCup (X.pt here) K x y)
    (by simp) (by simp) _ _ _ (fun f g => radio_pair f g a b)

lemma slant_eq_zero_impl (h : Flash b l) (hD : 4 ≤ D) [CharZero K]
    (x : Betti ((X ×ᶜ X).pt here) K) :
    (l.slant.pt here).B K x = 0 := by
  have hb : Function.Bijective (bPull (stereo X).continuous K) :=
    pull_qi_homeomorph (stereo X) K
  obtain ⟨x,rfl⟩ := hb.surjective x
  induction x using ((X.finiteType_pt here).kunneth (X.pt here) K).induction with
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | pair a c =>
    change (l.slant.pt here).B K (bPull _ K (bOuter _ _ K a c)) = _
    refine (slant_outer l a c).trans ?_
    exact b.betti_zero (by omega)
      ((bCup _ _).deg (signal_degree_impl h hD a) (signal_degree_impl h hD c))

open Edge

lemma exists_accent_impl (fam : Family X b) {n : ℤ} (x : Betti (X.pt here) ℂ)
    (dx : (Betti (X.pt here) ℂ).Deg n x)
    (hx : ∀ g, bPull ((fam.turn g).hol_pt here).continuous ℂ x =
      (Signed.sign g : ℤ) • x) :
    ∃ a, (hall X).Holds a ∧ (hall X).Deg n a ∧ b.Accent a ∧
      (hall X).period a = x := by
  obtain ⟨y,rfl⟩ := (hall X).per_bijective.surjective x
  have hy g : (row (fam.turn g)).H y = (Signed.sign g : ℤ) • y := by
    apply (hall X).per_bijective.injective
    rw [row, Stage.per_dRPull, map_zsmul]
    exact hx g
  obtain ⟨a,ha,da,aa,rfl⟩ := accent_class fam y
    ((hall X).per.deg_of₀ (hall X).per_bijective.injective dx) hy
  exact ⟨a.val, (hall X).holds_val ha, (hall X).dR_deg.mp da, aa, (hall X).period_val ha⟩

end Echo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
