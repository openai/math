module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Repay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Repay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Returns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros

/-!
# Undoing a cutoff increase
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Fax.Msg
open P2 SharedCat

variable (m : Msg)

def degree := (Letter.plus m.A).height

def fare (s : Cut ℝ) (c z : ℝ) :=
  m.p.val ^ (repay m.p c z s.val * m.degree)

lemma fare_pos (s c z) : 0 < m.fare s c z :=
  pow_pos m.p.property.pos _

variable {C : Context} {W : WX C} [Subsingleton W.α]
    (i : W.I) (s : Cut ℝ) {c z : ℝ}

private lemma repays (le : c ≤ z) :
    ∃ q : Log.Toll W.b, W.station.Repays (m.line i s).ps q
      (fun _ => WOp.cutoff (.plus m.A) i c z) ∧ ∀ k, q.val k = m.fare s c z := by
  have ch : Affordable W.b (fun _ => c) (fun _ => z)
      ⟨Ctrl.const _ s.val,fun _ => s.2⟩ :=
    { light := W.b.light_finite
      lin_c := .const ..
      lin_d := .const ..
      poly := .const _ (s.val / Real.exp (min c z)) }
  have := W.standard
  have := W.ports
  have := W.returns
  refine ⟨_,repay_cutoff (S := W.station) (.const _ m.p) (.plus m.A) i ch
    (fun _ => le) ((m.line i s).solid (m.word i c)).valid ((m.line i s).solid _).valid,fun k => ?_⟩
  simp [fare,pow_mul,degree]

lemma return_cut (le : c ≤ z) (t : W.T) :
    ∃ g, ((m.line i s).rig t (m.word i z)).Lift ((m.line i s).rig t (m.word i c)) g ∧
      m.cut (m.line i s) i t c z ≫ g = m.fare s c z • 𝟙 _ ∧
      g ≫ m.cut (m.line i s) i t c z = m.fare s c z • 𝟙 _ := by
  obtain ⟨q,h,eq⟩ := m.repays i s le
  obtain ⟨g,l,e,w⟩ := refund h ((m.line i s).solid _) ((m.line i s).solid _) t
  have p (X : Seen C.R W.b W.B) : q.seen.app X = m.fare s c z • 𝟙 _ := by
    funext v
    rw [q.seen_app,eq,natCast_zsmul]
    rfl
  exact ⟨g,l,e.trans (p _),w.trans (p _)⟩

end BSD.P4.Fax.Msg

end OAI.NumberTheory.BirchSwinnertonDyer
