module
public import OAI.NumberTheory.BSD.C06.Decor.Core
public import OAI.NumberTheory.BSD.C10.Reactor.D
public import OAI.NumberTheory.BSD.C03.Place.Bare
public import OAI.NumberTheory.BSD.Prob.Crop.Basic
public import OAI.NumberTheory.BSD.C09.Chart.Subquot
import OAI.NumberTheory.BSD.C06.Decor.Strict
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {A : AC} {X Y : A.G.Obj} {L : A.Form X} {M : A.Form Y}
variable {f : X ⟶ₒ Y} {q : X.Subquot Y}

namespace Form

/-- `L.Restricts M q`: restricting the form `L` to the subquotient `q`
is possible and gives `M`. -/
def Restricts (L : A.Form X) (M : A.Form Y) (q : X.Subquot Y) : Prop :=
  ∃ K : A.Form q.span, K.Embeds L q.incl ∧ K.Projects M q.proj

theorem Embeds.crops (h : L.Embeds M f) :
    M.D.Crops f.map L.D 0 :=
  h.integral.lift.crops_map h.strict.lift h.injective_lift

theorem Projects.crops (h : L.Projects M f) :
    L.D.Crops f.comap M.D 0 :=
  h.integral.lift.crops_comap h.surjective_lift

theorem Restricts.crops (h : L.Restricts M q) : L.D.Crops q.pull M.D 0 := by
  obtain ⟨_, hi, hp⟩ := h
  exact (zero_add (0 : ℝ)) ▸ hi.crops.trans hp.crops

theorem Restricts.eq {M' : A.Form Y}
    (h : L.Restricts M q) (h' : L.Restricts M' q) : M = M' := by
  obtain ⟨K, hi, hp⟩ := h
  obtain ⟨K', hi', hp'⟩ := h'
  obtain rfl := hi.eq hi'
  exact hp.eq hp'

end Form

variable (v : A.ShiftDatum) (t : ℝ)

theorem ShiftDatum.D_shift (L : A.Form X) :
    (v.shift t L).D = L.D.shift (v.n * t) := by
  refine Degree.ext _ _ (v.good_shift t L) ?_
  intro x hx
  have hx' : L.D.reg x := (v.good_shift t L x).mp hx
  rw [L.D.d_shift hx']
  exact v.price_shift t L hx'

theorem Form.Restricts.crops_shift (h : L.Restricts M q) :
    L.D.Crops q.pull (v.shift t M).D (v.n * t) := by
  rw [v.D_shift]
  simpa only [zero_add] using h.crops.shift (v.n * t)

end OAI.NumberTheory.BSD.AC
