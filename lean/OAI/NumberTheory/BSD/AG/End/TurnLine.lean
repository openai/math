module
public import OAI.NumberTheory.BSD.AG.End.Turn
public import OAI.NumberTheory.BSD.AG.End.Frob
import OAI.NumberTheory.BSD.AG.Curve.Lift

/-!
# θ under rotation and Frobenius

We compute pullback by comparing weighted sections
(cf. the similar calculation for inversion in `Curve.exists_neg_iso`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

set_option autoImplicit false
open RankCircuits.EC (Geo)
variable [CoordAPI] [ThetaAPI] {S : Space}

private theorem exists_iso {E : Geo} (g : Hom S (Curve E)) (L : Line S)
    (r : Val S) (hu : ∀ q : Point S, IsUnit (r q.x))
    (h : Weighted L (r * g.val (Z E)) (r^2 * g.val (X E)) (r^3 * g.val (Y E))) :
    ∃ e : Line.Iso ((θ E).pull g) L, e.val = r := by
  refine ⟨.mk' r (((weighted E).pull g).section_ratio ?_ hu h) hu, rfl⟩
  intro q
  rw [or_iff_not_imp_left]
  intro hn
  exact ⟨((coord (g q.x)).nonunit hn).1, (coord (g q.x)).raw.isUnit_y hn⟩

local notation "M" => auxCurve

theorem exists_rot_iso [TurnAPI] {u : O S} (hu : u^2 = -1) (f : Hom S (Curve M)) :
    ∃ e : Line.Iso ((θ M).pull (rot u f)) ((θ M).pull f),
      e.val * (rot u f).val (Z M) = u.val * f.val (Z M) ∧
      e.val^2 * (rot u f).val (X M) = f.val (X M) ∧
      e.val^3 * (rot u f).val (Y M) = f.val (Y M) ∧
      e.val^4 = 1 ∧
      ∀ ⦃R : LR⦄ (p : S R), (IsUnit (Z M (f p)) → e.val p = u.val p) ∧
        (¬ IsUnit (Z M (f p)) → e.val p = 1) := by
  classical
  let r : Val S := ⟨fun p => if IsUnit (Z M (f p)) then u.val p else 1⟩
  have specs {R : LR} (p : S R) :
      r p * Z M (rot u f p) = u.val p * Z M (f p) ∧
      r p ^ 2 * X M (rot u f p) = X M (f p) ∧
      r p ^ 3 * Y M (rot u f p) = Y M (f p) ∧
      r p ^ 4 = 1 := by
    rw [rot_apply hu]
    have hsq : (u.val p)^2 = -1 := congrArg (fun v : O S => v.val p) hu
    simp only [r]
    split
    · rename_i hz
      have h4 : (u.val p)^4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hsq]; simp
      obtain ⟨h₁,h₂,h₃⟩ := (isTurn hsq (f p)).unit hz
      rw [h₁, h₂, h₃, hsq, ← mul_assoc ((u.val p)^3), ← pow_succ, h4]
      simp
    · rename_i hz
      obtain ⟨h₁,h₂,h₃⟩ := (isTurn hsq (f p)).nonunit hz
      rw [h₁, h₂, h₃]
      simp
  have ez : r * (rot u f).val (Z M) = u.val * f.val (Z M) :=
    Val.ext _ _ (fun p => (specs p).1)
  have ex : r^2 * (rot u f).val (X M) = f.val (X M) :=
    Val.ext _ _ (fun p => (specs p).2.1)
  have ey : r^3 * (rot u f).val (Y M) = f.val (Y M) :=
    Val.ext _ _ (fun p => (specs p).2.2.1)
  have h4 : r^4 = 1 := Val.ext _ _ (fun p => (specs p).2.2.2)
  have hr (q : Point S) : IsUnit (r q.x) :=
    (isUnit_pow_iff (by decide : (4:ℕ) ≠ 0)).mp (by rw [(specs q.x).2.2.2]; exact isUnit_one)
  obtain ⟨e,he⟩ := exists_iso (rot u f) ((θ M).pull f) r hr (by
    rw [ez, ex, ey]
    refine ⟨?_, section_pull_X f, section_pull_Y f⟩
    simpa only [zero_add] using (Line.zero_section_iff.mpr u.reg).mul (section_pull_Z f))
  refine ⟨e, ?_⟩
  rw [he]
  exact ⟨ez, ex, ey, h4, fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩

theorem exists_frob_iso (E : Geo) (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ e : Line.Iso ((θ E).pull (frob E K p)) (p • θOver E (Spec K)), e.val = 1 := by
  let g := Hom.snd (Spec K) (Curve E)
  refine exists_iso _ _ 1 (fun _ => isUnit_one) ?_
  have ez : (frob E K p).val (Z E) = (g.val (Z E))^p := Val.ext _ _ (fun x => Z_frob E K p x)
  have ex : (frob E K p).val (X E) = (g.val (X E))^p := Val.ext _ _ (fun x => X_frob E K p x)
  have ey : (frob E K p).val (Y E) = (g.val (Y E))^p := Val.ext _ _ (fun x => Y_frob E K p x)
  simp only [ez, ex, ey, one_pow, one_mul]
  exact ⟨(section_pull_Z g).pow p, by rw [smul_comm]; exact (section_pull_X g).pow p,
    by rw [smul_comm]; exact (section_pull_Y g).pow p⟩

end OAI.NumberTheory.BSD.AG.Curve
