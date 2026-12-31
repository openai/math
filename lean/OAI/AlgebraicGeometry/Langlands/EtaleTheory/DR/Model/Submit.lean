module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model.Stage
public import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen

/-! Standard charts on Rose. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space QC


open ProjSpace

variable {K : Type} [Field K] {d : ℕ} {A : CommAlgCat.{0} ℤ}
  (k : Fin d)

lemma thread_fac {X Y : Space ℤ} {M : QC X} {f : Y ⟶ X} {c : M ⟶ QC.unit X}
    (r : Blowup.Route c f) (x : Y.obj A) (m) :
    r.s.e.app x (r.q.app x m) = c.app (f.app x) m :=
  congrArg (fun g => QC.Hom.app g x m) r.fac

lemma thread_coord (x : (B K d).obj A) :
    (stamp K d).e.app x ((coord (Y K d) k).eval x.1) = x.1.base.2 k :=
  (thread_fac (Rose.route (c K d)) x
    ((freeGen (Y K d) k).eval x.1.base)).trans
    (freeLift_app (AffSpace.coord (spec K)) x.1.base k)

variable {k} in
lemma stamp_value (x : (Chart (Y K d) k).obj A)
    (h : (Rose.locus (c K d)).mem ((chart (Y K d) k).app x)) :
    (stamp K d).e.app ⟨_,h⟩ (Chart.frame x).vec = x.1.2 k := by
  have t := thread_coord k (⟨_,h⟩ : (B K d).obj A)
  refine (congrArg ((stamp K d).e.app ⟨_,h⟩) ?_).trans t
  exact (Chart.frame x).coeff_injective
    ((Line.Frame.coeff_vec _).trans (Chart.coeff_frame_self x).symm)

variable {k} in
lemma chart_mem (x : (Chart (Y K d) k).obj A) :
    (Rose.locus (c K d)).mem ((chart (Y K d) k).app x) ↔
      ∀ l, (Chart.coord (Y K d) k l).eval x * x.1.2 k = x.1.2 l := by
  constructor
  · intro h l
    rw [← Chart.coeff_frame x l, ← stamp_value x h]
    let f : _ →ₗ[A] A := (stamp K d).e.appL ⟨_,h⟩
    refine (map_smul f ((Chart.frame x).coeff _) (Chart.frame x).vec).symm.trans ?_
    rw [Line.Frame.coeff_smul_vec]
    exact thread_coord l ⟨_,h⟩
  · intro h
    rw [Rose.mem,← Grass.ker_q]
    let q := (Grass.q (free (Y K d) (Fin d)) 1).appL ((chart _ k).app x)
    have e : ((Chart.frame x).coeffL.toLinearMap.smulRight (x.1.2 k)).comp q =
        (c K d).appL x.1 := by
      apply (freeBasis (Fin d) x.1).ext
      intro l
      exact (congrArg (· * x.1.2 k) (Chart.coeff_frame x l)).trans
        ((h l).trans (freeLift_app (AffSpace.coord (spec K)) x.1 l).symm)
    change q.ker ≤ ((c K d).appL x.1).ker
    rw [← e]
    intro r hr
    change ((Chart.frame x).coeffL.toLinearMap.smulRight (x.1.2 k)) (q r) = 0
    rw [show q r = 0 from hr,map_zero]

/-- Chart parameterized by d coordinates t. -/
def ratios (K : Type) [Field K] {d : ℕ} (k : Fin d) :
    Y K d ⟶ Chart (Y K d) k where
  app x := ((x.1,fun l => if l = k then x.2 k else x.2 l * x.2 k),fun l => x.2 l.val)
  naturality φ x := Prod.ext (Prod.ext rfl (funext fun l => by
    symm
    change φ.hom (if l = k then _ else _) = (if l = k then _ else _ * _)
    split
    · rfl
    · exact map_mul φ.hom _ _)) rfl

lemma ratios_self (x : (Y K d).obj A) : ((ratios K k).app x).1.2 k = x.2 k :=
  ite_eq_left rfl

lemma ratios_mem (x : (Y K d).obj A) :
    (Rose.locus (c K d)).mem ((chart (Y K d) k).app ((ratios K k).app x)) := by
  rw [chart_mem]
  intro l
  by_cases h : l = k
  · rw [h,Chart.eval_coord_self]
    exact one_mul _
  · rw [Chart.coord_ne h,ratios_self]
    exact (ite_eq_right h).symm

lemma ratios_inj : Function.Injective ((ratios K k).app (A:=A)) := by
  intro x y e
  refine Prod.ext (congrArg (fun z => z.1.1) e) (funext fun l => ?_)
  by_cases h : l = k
  · rw [h,← ratios_self k x,← ratios_self k y,e]
  · exact congrArg (fun z => z.2 ⟨l,h⟩) e

lemma ratios_surj (x : (Chart (Y K d) k).obj A)
    (h : (Rose.locus (c K d)).mem ((chart (Y K d) k).app x)) :
    ∃ y, (ratios K k).app y = x := by
  refine ⟨(x.1.1,fun l => if g : l ≠ k then x.2 ⟨l,g⟩ else x.1.2 k),
    Prod.ext (Prod.ext rfl (funext ?_)) (funext fun l => dite_eq_left l.property)⟩
  intro l
  change (if _ then (if _ : k ≠ k then _ else _) else
    (if _ : l ≠ k then _ else _) * (if _ : k ≠ k then _ else _)) = _
  rw [dite_eq_right (not_not_intro rfl)]
  by_cases e : l = k
  · rw [ite_eq_left e,e]
  · rw [ite_eq_right e,dite_eq_left e]
    have := (chart_mem x).mp h l
    rw [Chart.coord_ne e] at this
    exact this

def slot (K : Type) [Field K] {d : ℕ} (k : Fin d) : Y K d ⟶ B K d :=
  Subsp.lift _ (ratios K k ≫ chart (Y K d) k) (ratios_mem k)

lemma pul : IsPullback (slot K k) (ratios K k) (touch K d) (chart (Y K d) k) := by
  refine isPullback_of_app rfl (fun _ _ _ _ e => ratios_inj k e) ?_
  rintro A ⟨y,h⟩ x (e : y = _)
  subst y
  obtain ⟨z,rfl⟩ := ratios_surj _ _ h
  exact ⟨z,rfl,rfl⟩

lemma open_slot : OpenImm (slot K k) := (openImm_chart ..).base (pul k).flip


lemma chart_range {Z : Space ℤ} (x : (ProjSpace Z (Fin d)).obj A)
    (e : (O1 _ _).Frame x) :
    (∃ y, (chart Z k).app y = x) ↔ IsUnit (e.coeff ((coord Z k).eval x)) := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [← (Chart.frame y).scale_ratio e, Line.Frame.coeff_scale,
      Chart.coeff_frame_self, mul_one]
    exact Units.isUnit _
  · rintro ⟨u,h⟩
    exact ⟨_,chart_app_of_frame (e.scale u) (by rw [Line.Frame.coeff_scale,← h,Units.inv_mul])⟩

lemma slot_hit (l : Fin d) (x : (Y K d).obj A) :
    (∃ y, (slot K l).app y = (slot K k).app x) ↔
      (l ≠ k → IsUnit (x.2 l)) := by
  by_cases e : l = k
  · subst l; exact iff_of_true ⟨_,rfl⟩ (fun h => (h rfl).elim)
  have u := chart_range l _ (Chart.frame ((ratios K k).app x))
  rw [Chart.coeff_frame_ne _ e] at u
  constructor
  · rintro ⟨y,h⟩ _
    exact u.mp ⟨(ratios K l).app y,congrArg Subtype.val h⟩
  · intro h
    obtain ⟨y,z⟩ := u.mpr (h e)
    obtain ⟨t,h,_⟩ := (pul l).exists_app ((slot K k).app x) y z.symm
    exact ⟨t,h⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model
