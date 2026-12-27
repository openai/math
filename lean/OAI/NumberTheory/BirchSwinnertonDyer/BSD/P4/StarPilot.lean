module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm.Legal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PilotImpl

/-!
# Pilots on primary stars
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P3.Stars

variable {C : Context} {X Y : Ribbon}

namespace Ribbon.Valid

noncomputable def pilot (hx : X.Valid C) (A : Primary) : (hx.calm A).QPilot := by
  exact PilotImpl.pilot hx A

/-- Readings annihilate the interval twist. Together with the
spanning property (see [Sound](Forge/Sound.lean)),
this determines them uniquely. -/
@[reassoc]
lemma mu_pilot (hx : X.Valid C) (A : Primary) {q r : ℝ} (h : q ≤ r)
    (t : ℝ) {a b} (ha : (((X.prim A t).minus q r A.height).wide C).High a)
    (hb : ((X.prim A t).wide C).High b)
    (hf : ((X.prim A t).mu C q r A.height).Allows a b) :
    (Shore.rat C.R).map (((X.prim A t).mu C q r A.height).onE ha hb hf) ≫
      ((hx.pilot A).read h).atE t hb = 0 := by
  exact PilotImpl.mu_pilot hx A h t ha hb hf

/-- Characterization. -/
theorem eq_read (hx : X.Valid C) (A : Primary)
    {q r} (h : q ≤ r)
    (R : (hx.calm A).rational.Form ((Shore.rat C.R).obj ((hx.calm A).step q r)))
    (lo : ∀ {a} (ha : ((hx.calm A).X q).High a), R.atE q ha = 0)
    (kill : ∀ t {a b} (ha : (((X.prim A t).minus q r A.height).wide C).High a)
      (hb : ((hx.calm A).X t).High b) hf,
      (Shore.rat C.R).map (((X.prim A t).mu C q r A.height).onE ha hb hf) ≫ R.atE t hb = 0)
    (eq : R.atE r ((hx.calm A).berth' (Log.Raw.pack _) h).hr =
      (Shore.rat C.R).map ((hx.calm A).berth' (Log.Raw.pack _) h).π) :
    R = (pilot hx A).read h := by
  exact PilotImpl.eq_read hx A h R lo kill eq

lemma legal_coeff (hx : X.Valid C) {A B : Primary} (f : A ⟶ B) :
    Calm.Legal (hx.pilot A) (hx.pilot B) (hx.coeff f) := by
  exact PilotImpl.legal_coeff hx f

lemma legal_steer (hx : X.Valid C) (hy : Y.Valid C) (h : X.Steer Y) (A : Primary) :
    Calm.Legal (hx.pilot A) (hy.pilot A) (hx.steer hy h A) := by
  exact PilotImpl.legal_steer hx hy h A

end Ribbon.Valid

lemma Branch.Run.legal_prune {b : Branch} (h : b.Run C X Y) (A : Primary) :
    Calm.Legal (h.src.pilot A) (h.tgt.pilot A) (h.prune A) := by
  exact PilotImpl.legal_prune h A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
