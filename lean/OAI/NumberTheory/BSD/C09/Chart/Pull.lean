module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut

/-!
# Pullback of degree along an isomorphism

Strict precomposition of regularity and degree. Stage variant uses the
isomorphism in the direction from new object to old object.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

section
variable {L M : Type*} [RankLat L] [RankLat M] (D : Degree M)

def pullIso (e : L ≃o M) : Degree L where
  reg x := D.reg (e x)
  d x := D.d (e x)
  reg_bot := by simp
  reg_top := by simp
  reg_inf hx hy := by rw [map_inf]; exact D.reg_inf hx hy
  reg_sup hx hy := by rw [map_sup]; exact D.reg_sup hx hy
  d_bot := by simp
  supermod hx hy := by rw [map_inf, map_sup]; exact D.supermod hx hy
  bdd := by
    obtain ⟨C,h⟩ := D.bdd
    exact ⟨C,fun x => h (e x)⟩
  d_eq_zero := D.d_eq_zero

variable (e : L ≃o M)

@[simp] lemma reg_pullIso (x) : (D.pullIso e).reg x ↔ D.reg (e x) := Iff.rfl
@[simp] lemma d_pullIso (x) : (D.pullIso e).d x = D.d (e x) := rfl
@[simp] lemma extd_pullIso (x) : (D.pullIso e).extd x = D.extd (e x) := rfl

lemma Closed.pullIso {D : Degree M} (h : D.Closed) (hc : Continuous e) :
    (D.pullIso e).Closed :=
  h.isClosed.preimage ((hc.comp continuous_fst).prodMk continuous_snd)
end

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
variable {G : Stage} [G.Full] {X Y : G.Obj} (D : Degree Y.Cut)

def pull (e : X ≅ₒ Y) : Degree X.Cut :=
  D.pullIso e.cut

variable (e : X ≅ₒ Y)

@[simp] lemma reg_pull (U) : (D.pull e).reg U ↔ D.reg (e.cut U) := Iff.rfl
@[simp] lemma d_pull (U) : (D.pull e).d U = D.d (e.cut U) := rfl
@[simp] lemma extd_pull (U) : (D.pull e).extd U = D.extd (e.cut U) := rfl

lemma Closed.pull {D : Degree Y.Cut} (h : D.Closed) (e : X ≅ₒ Y) :
    (D.pull e).Closed :=
  h.pullIso e.cut e.continuous_cut

end OAI.NumberTheory.BSD.Degree
