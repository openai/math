module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bracket
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Thick
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAssociated
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin

/-! Unary pencils and difference wall: vanishing tests. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open AG Space Filter CategoryTheory

variable {E : Curve} {R : LR KB} {i j : ℕ} {r s : ℚ}

namespace Coord
variable (d : Coord) {x y : Option KB}

lemma un_mem (x) : d.un E x ∈ (d.deg • E.theta KB).sects :=
  Submodule.smul_of_tower_mem _ _ (d.lin_mem E x)

lemma un_label (P : E.Point KB) (x) :
    d.un E x (R := LR.self KB) P.toProj = 0 ↔ d.label P = x := by
  rw [un, Fn.smul_apply, d.label_iff, smul_eq_zero, or_iff_right (d.factor_ne E x)]

lemma ell_bpf (hne : x ≠ y) (D : ℕ) (z : E.world (LR.self KB)) :
    d.ell E i x r D z ≠ 0 ∨ d.ell E i y s D z ≠ 0 := by
  obtain ⟨P,hP⟩ := (E.project KB).surjective (E.projE i z)
  simp only [ell_apply, form, Fn.pow_apply, Hom.comap_apply]
  rw [← hP]
  by_cases h : d.label P = x
  · exact Or.inr (pow_ne_zero _ (mt (d.un_label ..).mp (h ▸ hne)))
  · exact Or.inl (pow_ne_zero _ (mt (d.un_label ..).mp h))


variable [Arithmetic] {p : Nat.Primes}

lemma ell_small (hi : color i = .E) (hr : 0 ≤ r) (w : Abs (some p)) :
    ∀ᶠ D in divFilter, (E.dLine D (d.width i r)).Small w (d.ell E i x r D) := by
  rw [width_eq]
  exact (eventually_nice_bake (d.standard_baseWidth i) (d.nice_form E x hi) hr).mono
    fun _ h => h.small w

lemma ell_unit (hi : color i = .E) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : E.Good p) (w : Abs (some p)) :
    ∀ᶠ D in divFilter, ∀ z,
      (E.dLine D (d.width i r)).size w (d.ell E i (basic false) r D) z = 1 ∨
      (E.dLine D (d.width i s)).size w (d.ell E i (basic true) s D) z = 1 := by
  filter_upwards [eventually_k_smul hr (d.baseWidth i), eventually_k_smul hs (d.baseWidth i)]
    with D h k z
  rw [ell_apply, ell_apply, width_eq, width_eq, Curve.dLine, Curve.dLine, ← h, ← k,
    E.wLine_nsmul (d.standard_baseWidth i), E.wLine_nsmul (d.standard_baseWidth i),
    Line.size_pow, Line.size_pow, ← pencil, ← pencil]
  obtain ⟨_ | _, hx⟩ := d.pencil_good_unit E hi hp w z
  · left; rw [hx, one_pow]
  · right; rw [hx, one_pow]

end Coord

private lemma thick_one {X : Space KB} {L M : Line X} {u v : X.Fn}
    (hu : u ∈ L.sects) (hv : v ∈ M.sects)
    (hz : ∀ ⦃S⦄ (x : X S), u x = 0 → v x = 0)
    (x : X R) {n : ℕ} (hx : (u x)^n = 0) :
    (v x)^n = 0 :=
  Kernel.thick (s := Finset.univ (α := Unit)) (L := fun _ => L) (u := fun _ => u)
    (d := fun _ => n) (fun _ _ => hu) hv
    (fun _ z h => hz z (h () (Finset.mem_univ _))) (by simp)
    (.inl Finset.univ_nonempty) (fun _ _ => hx)

variable {v : QRow ℕ} {P : E.Point KB}

lemma param_sections : ∃ L : Line E.world, param E .E v P ∈ L.sects := by
  rw [param_eq]
  exact ⟨_, Line.comap_mem _ _ (E.zAt_mem _)⟩

lemma param_unitRow_eq_zero (z : E.world R) :
    param E .E (QMat.unitRow i) P z = 0 ↔
      E.projE i z = Curve.Proj.map (algebraMap KB R) P.toProj := by
  rw [param_eq, E.row_unitRow_any, Hom.comap_apply]
  exact E.zAt_eq_zero _ _

lemma intRow (hi : color i = .E) :
    (QMat.unitRow i).Integral True (fun _ => .E) color :=
  hi ▸ QMat.Graded.unitRow _

lemma param_diff_eq_zero (hj : color j = .E) (z : E.world R) :
    param E .E (QMat.unitRow i - QMat.unitRow j) 0 z = 0 ↔
      E.projE i z = E.projE j z := by
  rw [param_eq, E.row_sub _ (intRow hj), E.row_unitRow_any, E.row_unitRow_any,
    Hom.comap_apply, Hom.sub_apply, Curve.zAt_eq_zero]
  have zz : Curve.Proj.map (algebraMap KB R) (0 : E.Point KB).toProj =
      (0 : E.X KB R) := Curve.Proj.map_zero _
  change E.projE i z - E.projE j z = (_ : E.X KB R) ↔ _
  erw [zz]
  exact sub_eq_zero

variable [Arithmetic]

lemma kill_wall_pow (hv : v.Integral True (fun _ => .E) color)
    (hp : IsOfFinAddOrder P) (hr : 0 ≤ r) {M : Line E.world} {f}
    (hf : f ∈ M.sects) (hz : ∀ ⦃R⦄ (z : E.world R), param E .E v P z = 0 → f z = 0) :
    ∀ᶠ D in divFilter, ∀ {R} (z : E.world R),
      wall E .E v P r D z = 0 → (f z)^k r D = 0 := by
  obtain ⟨_,h⟩ := param_sections (v := v) (P := P)
  filter_upwards [wall_associated E hv hp hr] with D hD R z hw
  exact thick_one h hf hz z (Kernel.nil_of_wall hD hw)



lemma kill_wall_flip (hi : color i = .E) (hj : color j = .E) (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, ∀ {R} (z : E.world R),
      wall E .E (QMat.unitRow i - QMat.unitRow j) 0 r D z = 0 →
      wall E .E (QMat.unitRow j - QMat.unitRow i) 0 r D z = 0 := by
  obtain ⟨_,h⟩ := param_sections (E := E) (v := QMat.unitRow j - QMat.unitRow i) (P := 0)
  filter_upwards [kill_wall_pow ((intRow hi).sub (intRow hj)) .zero hr h
    (fun _ z hz => (param_diff_eq_zero hi z).mpr ((param_diff_eq_zero hj z).mp hz).symm),
    wall_associated E ((intRow hj).sub (intRow hi)) .zero hr] with D k l R z hz
  exact Kernel.zero_pow_dvd l.symm.dvd (k z hz)

namespace Coord
variable (d : Coord)

lemma kill_wall_label (hi : color i = .E) (hp : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, ∀ {R} (z : E.world R),
      wall E .E (QMat.unitRow i) P r D z = 0 →
      d.ell E i (d.label P) r D z = 0 := by
  refine kill_wall_pow (intRow hi) hp hr
    (Line.comap_mem _ (E.projE i) (d.un_mem (d.label P))) ?_
  intro R z hz
  rw [form, Hom.comap_apply, (param_unitRow_eq_zero z).mp hz]
  exact (Kernel.eq_zero_map_iff (d.un_mem _) (R := LR.self KB) (Algebra.ofId KB R)
    P.toProj).mpr (by rw [(d.un_label ..).mpr rfl, map_zero])

lemma kill_wall_bracket (hi : color i = .E) (hj : color j = .E) (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, ∀ {R} (z : E.world R),
      wall E .E (QMat.unitRow i - QMat.unitRow j) 0 r D z = 0 →
      d.bracket E i j 1 r D z = 0 := by
  rw [bracket_one]
  have hi' := d.nice_pencil E hi
  have hj' := d.nice_pencil E hj
  refine kill_wall_pow ((intRow hi).sub (intRow hj)) .zero hr
    (M := E.wLine (d.baseWidth i) + E.wLine (d.baseWidth j)) ?_ ?_
  · exact Submodule.sub_mem _
      (Line.mul_mem (hi' _).mem (hj' _).mem) (Line.mul_mem (hi' _).mem (hj' _).mem)
  · intro R z hz
    simp only [brkt, Fn.sub_apply, Fn.mul_apply, pencil, form, Hom.comap_apply,
      (param_diff_eq_zero hj z).mp hz]
    exact sub_eq_zero.mpr (mul_comm ..)

end Coord

end OAI.NumberTheory.BSD.RADCOM.LitMult
