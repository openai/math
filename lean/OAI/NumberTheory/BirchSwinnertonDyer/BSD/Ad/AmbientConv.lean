module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Convolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BAmbient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Native
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Metric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Bridge

/-!
# Mixed response in the completed cloud; convolution
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
namespace Conv
open H2 Cloud

variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {x w : Program e A} {y z : Program e B}

private lemma payoff_by {f : ℝ → Program e A} {p q : Cloud e A}
    (adm : ∀ t, (f t).Admitted) (eq : ∀ t, ofProg (f t) = p ⊔ shift t q) :
    Payoff A.own f (exercise p q) := by
  intro t
  rw [← vol_ofProg (adm t), ← vol_ofProg (adm 0), eq, eq, shift_zero, exercise, map_sub]

private lemma payoff (hx : x.Admitted) (hw : w.Admitted) :
    Payoff A.own (fun t => x ⊔ w.shift t) (exercise (ofProg x) (ofProg w)) := by
  apply payoff_by (fun t => hx.sup (hw.shift t))
  intro t
  rw [ofProg_sup hx (hw.shift t), ofProg_shift hw]

private lemma response (he : Ignites e) (hx : x.Admitted) (hw : w.Admitted)
    (hy : y.Admitted) (hz : z.Admitted) :
    Response (exercise (ofProg x) (ofProg w)) (exercise (ofProg y) (ofProg z))
      (exercise ((ofProg w).ten (ofProg y) ⊔ (ofProg x).ten (ofProg z) ⊔
          (ofProg x).ten (ofProg y)) ((ofProg w).ten (ofProg z))) := by
  apply he.response_pp hx.nice hw.nice hy.nice hz.nice (payoff hx hw) (payoff hy hz)
  rw [← H.Row.Shape.own_mul]
  have a := fun t => hy.sup (hz.shift t)
  apply payoff_by (fun t => (hx.ten (a _)).sup (hw.ten (a _)))
  intro t
  rw [ofProg_sup (hx.ten (a _)) (hw.ten (a _)),
    ofProg_ten hx (a _), ofProg_ten hw (a _), ofProg_sup hy (hz.shift _),
    ofProg_sup hy (hz.shift _), ofProg_shift hz, ofProg_shift hz,
    shift_zero, ten_sup, ten_sup, ten_shift]
  ac_rfl

private def core (e : Env) (A : Slot) [Live A] :=
  ofProg '' {x : Program e A | x.Admitted}

private lemma core_shift {p : Cloud e A} (t : ℝ) : p ∈ core e A → shift t p ∈ core e A := by
  rintro ⟨x, hx, rfl⟩
  exact ⟨_, Program.Admitted.shift hx t, ofProg_shift hx t⟩

private lemma cross (he : Ignites e) :
    Cross (core e A) (core e B) ten where
  massX := mass_eq
  massY := mass_eq
  massZ := mass_eq
  shiftS := core_shift
  shiftU := core_shift
  shiftL t _ _ := shift_ten t
  shiftR t _ _ := ten_shift t
  volTen := vol_ten
  positive := by
    rintro _ _ _ _ ⟨_, hx, rfl⟩ ⟨_, hw, rfl⟩ ⟨_, hy, rfl⟩ ⟨_, hz, rfl⟩
    exact response he hx hw hy hz

private lemma has_conv (he : Ignites e) : HasConv e where
  dist_sq_ten := (cross he).equality dense_ofProg dense_ofProg dist_ten_right dist_ten_left

end Conv

public theorem ambientConv (a : Ambient) : HasConv a.env :=
  Conv.has_conv (Conv.ignites a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
