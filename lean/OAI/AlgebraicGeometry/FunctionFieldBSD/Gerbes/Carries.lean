module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.LocalCycle

/-!
# A flexible comparison

For any complex mapping to unit-coefficient cochains, we compare its
second cohomology with strict gerbes by the readout on representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Function

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

universe u v

variable {C : Cx.{u}} {D : Cx.{v}} {X Y : Scheme.{0}}

/-- Reading out a cocycle. -/
def Carries (j : C ⟶ₖ U X) (g : X.Gerb) (x : C.H 2) : Prop :=
  ∃ c, C.Cycle c ∧ C.cl c = x ∧ trace2 (j.f 2 c) = g.unit

namespace Carries

variable {j : C ⟶ₖ U X} {g g' : X.Gerb} {x x' : C.H 2}

lemma exists_gerb (j : C ⟶ₖ U X) (x : C.H 2) : ∃ g, Carries j g x := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj x
  exact ⟨Gerb.mk _ ((cycle_iff _).mp (hc.map j)),c,hc,rfl,rfl⟩

lemma unique (inj : Injective (j.f 2)) (h : Carries j g x) (h' : Carries j g x') :
    x = x' := by
  obtain ⟨c,-,rfl,e⟩ := h
  obtain ⟨d,-,rfl,f⟩ := h'
  rw [inj (trace2_bijective.1 (e.trans f.symm))]

lemma one : Carries j 1 0 :=
  ⟨0, by simp, by simp, by simp⟩

lemma mul (h : Carries j g x) (h' : Carries j g' x') :
    Carries j (g*g') (x+x') := by
  obtain ⟨c,hc,rfl,e⟩ := h
  obtain ⟨d,hd,rfl,f⟩ := h'
  exact ⟨_,hc.add hd,Cx.cl_add hc hd, by rw [map_add,trace2_add,e,f,map_mul]⟩

lemma inv (h : Carries j g x) : Carries j g⁻¹ (-x) := by
  obtain ⟨c,hc,rfl,e⟩ := h
  exact ⟨_,hc.neg,Cx.cl_neg hc, by rw [map_neg,trace2_neg,e,map_inv]⟩

lemma div (h : Carries j g x) (h' : Carries j g' x') :
    Carries j (g/g') (x-x') := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul h'.inv

lemma pow (h : Carries j g x) (m : ℕ) : Carries j (g^m) (m • x) := by
  induction m with
  | zero => simpa using (one (j := j))
  | succ m ih => rw [pow_succ,succ_nsmul]; exact ih.mul h

lemma pull (h : Carries j g x) (f : Y ⟶ X) {j' : D ⟶ₖ U Y}
    (k : C ⟶ₖ D) (e : j'.comp k = (uPull f).comp j) :
    Carries j' (f.gerbMap g) (k.H 2 x) := by
  obtain ⟨c,hc,rfl,w⟩ := h
  rw [k.H_cl hc]
  refine ⟨_,hc.map k,rfl,?_⟩
  change trace2 ((j'.comp k).f 2 c) = _
  rw [e]
  change trace2 ((uPull f).f _ _) = _
  rw [trace2_pull,w]
  rfl

lemma map (h : Carries j g x) {j' : D ⟶ₖ U X} (k : C ⟶ₖ D) (e : j'.comp k = j) :
    Carries j' g (k.H 2 x) := by
  subst j
  obtain ⟨c,hc,rfl,w⟩ := h
  rw [k.H_cl hc]
  exact ⟨_,hc.map k,rfl,w⟩

lemma br_zero_iff (h : Carries j g x) :
    j.H 2 x = 0 ↔ ∃ T : X.TL, T.curv = g := by
  obtain ⟨c,hc,rfl,w⟩ := h
  rw [j.H_cl hc,Cx.cl_eq_zero (hc.map j), bdry_iff,w]
  exact exists_congr fun _ => ⟨fun e => Subtype.ext e,congrArg Gerb.unit⟩

lemma of_zero (h : Carries j g 0) :
    ∃ c : C.E 1, (trace1 (j.f 1 c)).curv = g := by
  obtain ⟨c,hc,h,w⟩ := h
  rw [Cx.cl_eq_zero hc,Cx.bdry_iff (i := 1) (by decide)] at h
  obtain ⟨t,rfl⟩ := h
  refine ⟨-t,Subtype.ext ?_⟩
  change X.curb (trace1 _) = g.unit
  rw [curb_trace,map_neg,map_neg,neg_neg,d12,j.comm,w]

lemma by_boundary (c : C.E 1) :
    Carries j (trace1 (j.f 1 c)).curv 0 := by
  refine ⟨d12 C (-c), C.cycle_d _ _, C.cl_d _ _,?_⟩
  change _ = X.curb (trace1 _)
  rw [curb_trace, d12, d12, j.comm,map_neg,map_neg]

end Carries

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge
