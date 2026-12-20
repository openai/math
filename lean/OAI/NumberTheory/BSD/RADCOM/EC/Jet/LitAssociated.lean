module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Bpf
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API

/-!
# Wall parameter arithmetic

Relation of literal wall to the parameter used for vanishing tests.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open AG Filter

theorem Curve.bpf_zAt_field (E : Curve) {K : Type} [Field K] [E.Smooth K]
    {P Q : E.Proj K} (hne : P ≠ Q) : Bpf (E.zAt P) (E.zAt Q) := by
  rw [bpf_iff_no_common_zero (E.zAt_mem _) (E.zAt_mem _)]
  intro R x h h'
  rw [E.zAt_eq_zero] at h h'
  exact hne (Curve.Proj.map_injective (algebraMap K R).injective (h.symm.trans h'))

namespace LitMult
variable (E : Curve) (a : Color) (v : QRow ℕ)

theorem param_eq (P : (a.curve E).Point KB) :
    param E a v P = (E.row kbI a color v).comap ((a.curve E).zAt P.toProj) := rfl

variable {a v} {P Q : (a.curve E).Point KB}

theorem bpf_param (hne : P ≠ Q) : Bpf (param E a v P) (param E a v Q) := by
  rw [param_eq, param_eq]
  exact ((a.curve E).bpf_zAt_field (((a.curve E).project KB).injective.ne hne)).comap _

theorem eventually_bpf_wall [Arithmetic] {r s : ℚ}
    (hv : v.Integral True (fun _ => a) color)
    (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hne : P ≠ Q) :
    ∀ᶠ D in divFilter, Bpf (wall E a v P r D) (wall E a v Q s D) := by
  filter_upwards [wall_associated E hv hP hr, wall_associated E hv hQ hs] with D h k
  exact ((bpf_param E hne).pow _ _).of_dvd h.dvd k.dvd

class SingleWall : Prop where
  imgLE {E : Curve} {A L : HMat ℕ} {m : LitMult E}
    {a : Color} {v : QRow ℕ} {P : (a.curve E).Point KB} {r : ℚ}
    (hA : A.Allowed) (hL : L.Allowed)
    (hv : v.Integral True (fun _ => a) color)
    (hv1 : ∃ i, v () i = 1) (hP : IsOfFinAddOrder P) (hr : 0 ≤ r)
    (hm : ∀ᶠ D in divFilter, m D ∈ (E.dLine D L).sects)
    (h : ∀ᶠ D in divFilter, ∀ {R : LR KB} (x : E.world R),
      wall E a v P r D x = 0 → m D x = 0) :
    ImgLE A L m (fun _ : Unit => r • v.sq) (fun _ => wall E a v P r)

end LitMult
end OAI.NumberTheory.BSD.RADCOM
