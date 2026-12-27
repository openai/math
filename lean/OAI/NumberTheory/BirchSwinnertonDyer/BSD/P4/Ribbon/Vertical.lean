module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shed.Hoist

/-!
# Vertical coefficient splittings

Primary designated sequence, at any fixed geometry and cutoff.
Splittings on high sections (any common high pole). Supported.
Thus `ESES`, also giving splittings on all bands.
Tame even for growing arity.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {M N O : Primary} {f : M.obj ⟶ N.obj} {g : N.obj ⟶ O.obj}

section
variable {X : Ribbon} (hx : X.Valid C) (h : Coeff.Designated f g) (c : ℝ)

/-- High section splitting. -/
noncomputable def primary_split (hx : X.Valid C) (h : Coeff.Designated f g) (c : ℝ)
    {a} (m : ((X.prim M c).wide C).High a) (n : ((X.prim N c).wide C).High a)
    (o : ((X.prim O c).wide C).High a) :
    Wide.Splitting
      ((arrow C (X.prim M c) (X.prim N c) f.matrix).onE m n ((primary_arrow_fits hx f c).refl a))
      ((arrow C (X.prim N c) (X.prim O c) g.matrix).onE n o ((primary_arrow_fits hx g c).refl a)) := by
  exact Shed.split (D := ⟨X,hx,c⟩) (a := a) h ⟨m,n,o⟩

lemma primary_split_over {a} (m : ((X.prim M c).wide C).High a) (n) (o) :
    (primary_split hx h c m n o).Over (C.inBlock (X.axes C)) := by
  exact Shed.split_over (D := ⟨X,hx,c⟩) (a := a) h ⟨m,n,o⟩

/-- High section SES structure; threshold the maximum of the three.
The splittings are the same as `primary_split`. -/
@[expose] noncomputable def primary_eses (hx : X.Valid C) (h : Coeff.Designated f g) (c : ℝ) :
    Wide.ESES
      (arrow C (X.prim M c) (X.prim N c) f.matrix)
      (arrow C (X.prim N c) (X.prim O c) g.matrix) where
  first := primary_arrow_fits hx f c
  second := primary_arrow_fits hx g c
  ceil := max ((X.prim M c).ceil C) (max ((X.prim N c).ceil C) ((X.prim O c).ceil C))
  x := le_max_left ..
  y := le_max_of_le_right (le_max_left ..)
  z := le_max_of_le_right (le_max_right ..)
  split _ := primary_split hx h c _ _ _

end

variable {I : Type} {u : I → ℝ}

namespace Ctrl

variable {X : I → Ribbon} {c : I → ℝ}

lemma primary_split_tame (hx : Ctrl C u X) (h : Coeff.Designated f g) (hc : Lin u c)
    {a} (ha : Wide.PoleCtrl u a)
    (m : ∀ i, (((X i).prim M (c i)).wide C).High (a i))
    (n : ∀ i, (((X i).prim N (c i)).wide C).High (a i))
    (o : ∀ i, (((X i).prim O (c i)).wide C).High (a i)) :
    Wide.Splitting.Tame C.tame u
      (fun i => primary_split (hx.valid i) h (c i) (m i) (n i) (o i)) := by
  exact Shed.split_tame (D := fun i => ⟨_,hx.valid i,c i⟩) h ⟨hx,hc⟩ ha.smallPole (fun i => ⟨m i,n i,o i⟩)

lemma primary_eses_tame (hx : Ctrl C u X) (h : Coeff.Designated f g) (hc : Lin u c) :
    Wide.ESES.Tame C.tame Place.sizeR u
      (fun i => primary_eses (hx.valid i) h (c i)) := by
  intro K v r hr
  constructor
  · exact ((hx.prim M hc).tame r hr).ceil.max
      (((hx.prim N hc).tame r hr).ceil.max ((hx.prim O hc).tame r hr).ceil)
  · intro a ha hi
    obtain ⟨_,p,s,t⟩ := ((boost_poly v).and (hr.boost.and ha.boost)).exists
    let hm i := primary_eses (hx.valid (r i)) h (c (r i))
    obtain ⟨tr,ts⟩ := (hx.reindex r s).primary_split_tame h ((hc.comp r).mono s)
      t (fun i => (hm i).x.trans (hi i))
      (fun i => (hm i).y.trans (hi i)) (fun i => (hm i).z.trans (hi i))
    exact ⟨tr.mono p,ts.mono p⟩

end Ctrl

lemma primary_eses_tame {X : Ribbon} (hx : X.Valid C) (h : Coeff.Designated f g) (c : ℝ)
    (u : I → ℝ) :
    Wide.ESES.Tame C.tame Place.sizeR u
      (fun _ => primary_eses hx h c) :=
  (Ctrl.const u hx).primary_eses_tame h (.const u c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
