module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.RatScale
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Adele
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! Trajectory change-of-account lemma. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Matrix.GeneralLinearGroup
local notation "sc" => Matrix.GeneralLinearGroup.scalar

def pwr (p : Nat.Primes) (k : ℤ) : (ℚ_[p.val])ˣ :=
  (Units.mk0 p.val (by exact_mod_cast p.property.ne_zero) : (ℚ_[p.val])ˣ) ^ k

lemma scalar_same {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [NormedField K]
    (x : Kˣ) (hx : ‖x.val‖ = 1) (g : GL ι K) :
    Same (sc ι x * g) g := by
  rw [scalar_commute, ←mul_one g, mul_assoc, one_mul, same_mul_left]
  constructor
  · rw [mul_one, ←map_inv]
    change Whole (gdiag (fun _ : ι => x⁻¹))
    exact whole_gdiag.mpr (by simp [hx])
  · rw [inv_one, one_mul]
    change Whole (gdiag (fun _ : ι => x))
    exact whole_gdiag.mpr (by simp [hx])

namespace Post
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : Nat.Primes} {k : ℤ} {y : Idele ℚ} {q : ℚˣ} {g h : GL ι (Adele ℚ)}
variable (hy : Compensated p k y)
variable (he : sc ι (Idele.principal ℚ q) * g = sc ι y * h)
include he

lemma fin (r : Nat.Primes) :
    castQ _ (sc ι q) * (fromAdele g).fin r.val = sc ι (pee r y) * (fromAdele h).fin r.val := by
  have hh := congrArg (map (Adele.padic r.val)) he
  rw [map_mul, map_mul, map_scalar, map_scalar] at hh
  rw [castQ, map_scalar]
  have : pee r (Idele.principal ℚ q) = Units.map (algebraMap _ _).toMonoidHom q :=
    Units.ext (pee_principal r q)
  erw [←this]
  exact hh

include hy

lemma gauge : (fromAdele g).Gauge (fromAdele h) p.val (sc ι q) := by
  constructor
  · intro l lp hl
    let r : Nat.Primes := ⟨l, lp.out⟩
    have hr : r ≠ p := fun h => hl (congrArg Subtype.val h)
    rw [fin he r, ←same_iff_lat_eq]
    exact scalar_same _ (hy.away r hr) _
  · have hh := congrArg (map Adele.real) he
    rw [map_mul, map_mul, map_scalar, map_scalar] at hh
    change sc ι (ree _) * _ = sc ι (ree y) * _ at hh
    rw [hy.arch, map_one, one_mul] at hh
    rw [Period.trans, castQ, map_scalar]
    have : ree (Idele.principal ℚ q) = Units.map (algebraMap _ _).toMonoidHom q :=
      Units.ext (ree_principal q)
    erw [←this]
    change (map Adele.real h)⁻¹ * _ * (map Adele.real g)⁻¹⁻¹ = _
    rw [inv_inv, mul_assoc, hh, inv_mul_cancel]

lemma here : Same (castQ _ (sc ι q) * (sc ι (pwr p k) * (fromAdele g).fin p.val))
    ((fromAdele h).fin p.val) := by
  rw [←mul_assoc, ←scalar_commute (pwr p k), mul_assoc, fin he p, ←mul_assoc, ←map_mul]
  apply scalar_same
  simpa [pwr] using hy.here

open Fr

lemma fully (w : GL ι ℚ_[p.val]) (hw : Same ((fromAdele h).fin p.val) w)
    (T T' : Traj p ι) (V : ℝ → Fr p.val ι)
    (hT : T.Λ = fromAdele g) (hT' : T'.Λ = fromAdele h)
    (hm : ∀ u, T.M u = V u * rat (sc ι (pwr p k) * (fromAdele g).fin p.val))
    (hm' : ∀ u, T'.M u = V u * rat w) : T.Fully T' 1 := by
  intro D
  obtain ⟨ha, ht⟩ := gauge hy he
  rw [←hT, ←hT'] at ha ht
  refine ⟨_, ⟨ha, ?_, ?_⟩, ht⟩
  all_goals
    intro u _
    dsimp only
    rw [hm, hm']
    have : Commute (rat (castQ _ (sc ι q))) (V u) := by
      rw [castQ, Fr.rat, map_scalar, map_scalar]
      exact scalar_commute _ _
    rw [this.left_comm, ←map_mul]
    apply SubAt.left
    have e := (same_iff_lat_eq _ _).mp ((here hy he).trans hw)
  · exact subAt_rat e.le
  · exact subAt_rat e.ge

end Post
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
