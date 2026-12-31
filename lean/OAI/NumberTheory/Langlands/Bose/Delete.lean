module

public import OAI.NumberTheory.Langlands.Bose.Insert
import OAI.NumberTheory.Langlands.Bose.MaskGrade

/-! # Deleting a normalized mask -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor _root_.MeasureTheory

theorem Gap.excess_chain {f g h} (k : Gap g h) (l : Gap f h) (le : g ≤ f) (b) :
    excess b f h = excess b g h + excess b f (h ⊔ g) := by
  have d : Gap f (h ⊔ g) := ⟨l.fst, l.snd.max k.fst, l.lt.trans_le (le_max_left ..)⟩
  rw [excess, excess, excess, ← integral_add (k.int b) (d.int b)]
  congr 1; ext z
  simp only [delta, Pi.sup_apply]
  specialize le z; grind

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {σ : Stage Space K} {s : Back Space K A} {x : Sheet Space A} {y : A}

namespace Mask

variable {m : Mask Space}

/-- A route and a newly-installed mask combine. -/
theorem pair (hd : σ.Euclidean) {C : Route} (h : C.Has σ s x y) :
    Read σ s (x * m.sheet σ.b y) y (C.prof ⊔ m.profile) := by
  obtain ⟨_, _, _, _, _, _, push, pull, k⟩ := m.unpack σ s x y
  simpa using pull.read ((push.has h).pair hd k)

/-- A fresh variable paying pure-fan price on top of installed taps must
also pay for an added mask. -/
private theorem lower (hd : σ.Euclidean)
    {C : Route} (h : C.Has σ s x y)
    (l : Gap m.profile C.prof)
    (d : Under σ.p s 1 (m.sheet σ.b y))
    (exactFee : ∀ F : Fan Space, Gap F.prof C.prof →
      bill σ.p s x + ↑(excess σ.b F.prof C.prof) ≤ bill σ.p s (x * F.sheet σ.b y)) :
    bill σ.p s x + ↑(excess σ.b m.profile C.prof) ≤ bill σ.p s (x * m.sheet σ.b y) := by
  obtain ⟨i, e⟩ := m.route.exists_eq 0
  rw [route_prof] at e
  let F := m.route.f i
  have le : m.profile ≤ F.prof := by simpa using m.route.prof_le i
  have gap : Gap F.prof C.prof := ⟨F.pl, C.pl, e.symm.trans_lt l.lt⟩
  have hp := ((pair (m := m) hd h).fan (F := F) (gap.lt.trans_le (le_max_left ..))).le
  have lo := (exactFee F gap).trans ((d.del_right x) _)
  rw [l.excess_chain gap le, EReal.coe_add, ← add_assoc] at lo
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (lo.trans hp)


open MvPolynomial

theorem del (hd : σ.Euclidean) (v : m.Valid) :
    Under σ.p s 1 (m.sheet σ.b y) := by
  induction m generalizing A with
  | base c => rw [fan]; exact c.fan.del σ s y
  | clip m c ih =>
    refine Under.trans ?_ (Mask.face σ s _ y)
    intro z
    rw [one_mul, mul_comm, clip_bill, map_zero, zero_add]
    have ⟨vm, _, hc⟩ := valid_clip.mp v
    have hp : (Route.single c.fan).Has σ (c.root.extend σ.b s)
        (z.map C * c.fan.sheet σ.b (X ())) (X ()) :=
      .single (Covers.self.left _)
    have lo := lower (m := m) hd hp (by simpa using v.gap) (ih vm)
    rw [Route.prof_single] at lo
    refine le_trans ?_ (add_le_add (lo ?_) le_rfl)
    · rw [hc.peak.bill σ s z hd, add_assoc _ (_ : EReal) (↑(excess σ.b m.profile _) : EReal),
        ← EReal.coe_add, ← v.normer, add_assoc, ← EReal.coe_add, add_neg_cancel]
      simp
    · intro F gap
      rw [mul_assoc, ← Fan.sheet_max, (hc.peak.max gap.lt).bill σ s z hd, hc.peak.bill σ s z hd,
        hc.peak.excess_max gap, EReal.coe_add, add_assoc]

end Mask
end OAI.NumberTheory.Langlands.Bose
