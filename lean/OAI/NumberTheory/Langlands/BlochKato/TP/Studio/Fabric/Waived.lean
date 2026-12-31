module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Carried operators discounted on a slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open DC
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H : Fabric R D} {K L : Set D} {a b c d r s : D}
variable {f f' : F.A ⟶d G.A} {g : G.A ⟶d H.A}

namespace CarryOp

theorem weaken (hf : F.Carries G f r) (h : r ≤ s) : F.Carries G f s :=
  fun _ => hf.w (add_le_add_right h _)

theorem pay (hf : F.Carries G f r) (h : r ≤ s) (hs : F.Carries G f s) :
    (hf.op K).pay h = hs.op K := Op.ext_rf (fun _ _ _ _ => rfl)

omit [IsOrderedAddMonoid D] in
theorem comp (hg : G.Carries H g s) (hf : F.Carries G f r) :
    F.Carries H (g.comp f) (r+s) :=
  fun d _ hx => hg.w (add_assoc d r s).le (hf d hx)

theorem op_comp (hg : G.Carries H g s) (hf : F.Carries G f r)
    (h : F.Carries H (g.comp f) (r+s)) :
    h.op K = (hg.op K).comp (hf.op K) := Op.ext_rf (fun _ _ _ _ => rfl)

section
omit [IsOrderedAddMonoid D]

theorem zero : F.Carries G 0 r :=
  fun _ _ _ => zero_mem (G.w _).space

theorem add (hf : F.Carries G f r) (hf' : F.Carries G f' r) :
    F.Carries G (f+f') r :=
  fun d _ hx => add_mem (show _ ∈ (G.w (d+r)).space from hf d hx)
    (show _ ∈ (G.w (d+r)).space from hf' d hx)

theorem id : F.Carries F F.A.id 0 :=
  fun d _ hx => F.mono (add_zero d).symm.le hx

end

theorem op_add (hf : F.Carries G f r) (hf' : F.Carries G f' r)
    (h : F.Carries G (f+f') r) :
    h.op K = hf.op K + hf'.op K := by
  apply Op.ext_rf
  intro c d k x
  rw [Op.add_map, Hom.add_f, LinearMap.add_apply, Carries.op_map, Carries.op_map,
    Carries.op_map, Carries.map_rf, Carries.map_rf, Carries.map_rf, ← map_add]
  rfl

theorem op_zero (h : F.Carries G 0 r) : h.op K = 0 := by
  apply Op.ext_rf
  intro c d k x
  exact map_zero (G.rf K d).f

theorem op_id (h : F.Carries F F.A.id 0) : h.op K = 1 :=
  Op.ext_rf (fun _ _ _ _ => rfl)

end CarryOp

/-- Carryable through some waiver; representation canonically determined
after discounting on slot K. -/
def Waived (F G : Fabric R D) (K : Set D) (f : F.A ⟶d G.A) (r : D) : Prop :=
  ∃ a, G.Waive K a ∧ F.Carries G f (r+a)

theorem Carries.waived (h : F.Carries G f r) : F.Waived G K f r :=
  ⟨0,Waive.zero .., CarryOp.weaken h (add_zero r).symm.le⟩

namespace Waived

variable (hf : F.Waived G K f r)
include hf

theorem weaken (h : r ≤ s) : F.Waived G K f s := by
  obtain ⟨a,w,t⟩ := hf
  exact ⟨a,w,CarryOp.weaken t (add_le_add_left h _)⟩

theorem restrict (i : G.Covers K L) : F.Waived G L f r := by
  obtain ⟨a,w,t⟩ := hf
  exact ⟨a,w.restrict i,t⟩

theorem op_exists :
    ∃ x : F.Op G K r, ∀ {a} (w : G.Waive K a) (t : F.Carries G f (r+a)),
      x.pay (le_add_of_nonneg_right w.nonneg) = t.op K := by
  obtain ⟨b,u,h⟩ := hf
  obtain ⟨x,hx⟩ := (u.pay_bij (le_add_of_nonneg_right u.nonneg) le_rfl).2 (h.op K)
  refine ⟨x,fun {a} w t => ?_⟩
  have i : r+a ≤ r+a+b := le_add_of_nonneg_right u.nonneg
  have j : r+b ≤ r+a+b := add_le_add_left (le_add_of_nonneg_right w.nonneg) _
  apply (u.pay_bij i le_rfl).1
  simp only [Op.pay_pay]
  rw [CarryOp.pay t i (CarryOp.weaken t i), ← CarryOp.pay h j, ← hx, Op.pay_pay]

@[no_expose] def op : F.Op G K r := hf.op_exists.choose

theorem pay_back (w : G.Waive K a) (t : F.Carries G f (r+a)) :
    hf.op.pay (le_add_of_nonneg_right w.nonneg) = t.op K :=
  hf.op_exists.choose_spec w t

theorem op_carries (h : F.Carries G f r) : hf.op = h.op K := by
  have w := Waive.zero G K
  have i := (add_zero r).symm.le
  exact (w.pay_bij i le_rfl).1 ((hf.pay_back w (CarryOp.weaken h i)).trans
    (CarryOp.pay h i _).symm)

theorem pay (i : r ≤ s) (hs : F.Waived G K f s) : hf.op.pay i = hs.op := by
  obtain ⟨a,w,t⟩ := _root_.id hf
  apply (w.pay_bij (le_add_of_nonneg_right w.nonneg) le_rfl).1
  have j := add_le_add_left i a
  simp only [Op.pay_pay]
  rw [hs.pay_back w (CarryOp.weaken t j), ← CarryOp.pay t j, ← hf.pay_back w, Op.pay_pay]

theorem op_restrict (i : G.Covers K L) (hl : F.Waived G L f r) :
    hf.op.restrict i = hl.op := by
  obtain ⟨a,w,t⟩ := _root_.id hf
  apply ((w.restrict i).pay_bij (le_add_of_nonneg_right w.nonneg) le_rfl).1
  change (_ : F.Op G L r).pay _ = hl.op.pay _
  rw [← Op.restrict_pay,hf.pay_back w t,Carries.restrict_op,hl.pay_back (w.restrict i) t]

theorem pair (k : F.Waived G K f' r) :
    ∃ a, G.Waive K a ∧ F.Carries G f (r+a) ∧ F.Carries G f' (r+a) := by
  obtain ⟨a,w,t⟩ := hf
  obtain ⟨b,u,s⟩ := k
  exact ⟨_,w.add u, CarryOp.weaken t (add_le_add_right (le_add_of_nonneg_right u.nonneg) _),
    CarryOp.weaken s (add_le_add_right (le_add_of_nonneg_left w.nonneg) _)⟩

theorem add (k : F.Waived G K f' r) : F.Waived G K (f+f') r := by
  obtain ⟨a,w,t,u⟩ := hf.pair k
  exact ⟨a,w,CarryOp.add t u⟩

theorem op_add (k : F.Waived G K f' r) (h : F.Waived G K (f+f') r) :
    h.op = hf.op + k.op := by
  obtain ⟨a,w,t,u⟩ := hf.pair k
  apply (w.pay_bij (le_add_of_nonneg_right w.nonneg) le_rfl).1
  dsimp only
  rw [h.pay_back w (CarryOp.add t u), Op.pay_add, hf.pay_back w t, k.pay_back w u]
  apply CarryOp.op_add

omit hf

theorem op_zero (h : F.Waived G K 0 r) : h.op = 0 :=
  (h.op_carries CarryOp.zero).trans (CarryOp.op_zero _)

theorem op_id (h : F.Waived F K F.A.id 0) : h.op = 1 :=
  (h.op_carries CarryOp.id).trans (CarryOp.op_id _)

theorem comp_aux (hg : G.Waived H K g s)
    (w : H.Waive K a) (tf : F.Carries G f (r+a)) :
    F.Waived H K (g.comp f) (r+s) := by
  obtain ⟨b,u,t⟩ := hg
  exact ⟨_, w.add u, CarryOp.weaken (CarryOp.comp t tf) (add_add_add_comm ..).le⟩

theorem op_comp_aux (hg : G.Waived H K g s) (hf : F.Waived G K f r)
    (w : G.Waive K a) (w' : H.Waive K a) (tf : F.Carries G f (r+a))
    (h : F.Waived H K (g.comp f) (r+s)) :
    h.op = hg.op.comp hf.op := by
  obtain ⟨b,u,t⟩ := _root_.id hg
  have k : (r+a)+(s+b) ≤ r+s+(a+b) := (add_add_add_comm ..).le
  have v := w'.add u
  apply (v.pay_bij (le_add_of_nonneg_right v.nonneg) le_rfl).1
  dsimp only
  rw [h.pay_back v (CarryOp.weaken (CarryOp.comp t tf) k), ← CarryOp.pay _ k,
    CarryOp.op_comp t tf, ← hg.pay_back u, ← hf.pay_back w,
    Op.comp_pay, Op.pay_comp, Op.pay_pay, Op.pay_pay]
  exact CarryOp.comp t tf

theorem comp {g : G.A ⟶d G.A} (hg : G.Waived G K g s) (hf : F.Waived G K f r) :
    F.Waived G K (g.comp f) (r+s) := by
  obtain ⟨a,w,t⟩ := hf
  exact hg.comp_aux w t

theorem op_comp {g : G.A ⟶d G.A} (hg : G.Waived G K g s) (hf : F.Waived G K f r)
    (h : F.Waived G K (g.comp f) (r+s)) : h.op = hg.op.comp hf.op := by
  obtain ⟨a,w,t⟩ := _root_.id hf
  exact hg.op_comp_aux hf w w t h

theorem op_eq (hf : F.Waived G K f r) (hf' : F.Waived G K f' r) (e : f = f') :
    hf.op = hf'.op := by subst e; rfl

theorem op_comp_pay {g : G.A ⟶d G.A} (hg : G.Waived G K g s) (hf : F.Waived G K f r)
    (i : r+s ≤ d) (h : F.Waived G K (g.comp f) d) :
    (hg.op.comp hf.op).pay i = h.op := by
  rw [← hg.op_comp hf (hg.comp hf), (hg.comp hf).pay i h]

variable {f g : DC.End F.A}

theorem op_comm (hf : F.Waived F K f r) (hg : F.Waived F K g s) (c : Commute f g) :
    hf.op.comp hg.op = (hg.op.comp hf.op).pay (add_comm r s).le := by
  rw [← hf.op_comp hg (hf.comp hg),
    hg.op_comp_pay hf _ ((hg.comp hf).weaken (add_comm r s).le)]
  exact op_eq _ _ c

theorem commute (hf : F.Waived F K f 0) (hg : F.Waived F K g 0) (c : Commute f g) :
    Commute hf.op hg.op := by
  unfold Commute SemiconjBy
  rw [Op.mul_eq,Op.mul_eq,hf.op_comm hg c,Op.pay_pay]

def hom {S : Type*} [Ring S] (φ : S →+* DC.End F.A)
    (h : ∀ x, F.Waived F K (φ x) 0) :
    S →+* F.Op F K 0 where
  toFun x := (h x).op
  map_zero' := by
    have hw : F.Waived F K 0 0 := map_zero φ ▸ h 0
    rw [(h 0).op_eq hw (map_zero φ), hw.op_zero]
  map_one' := by
    have hw : F.Waived F K (1 : DC.End F.A) 0 := map_one φ ▸ h 1
    exact (op_eq _ hw (map_one φ)).trans hw.op_id
  map_add' x y :=
    ((h _).op_eq ((h x).add (h y)) (map_add φ x y)).trans ((h x).op_add (h y) _)
  map_mul' x y := by
    have hw := ((h x).comp (h y)).weaken (add_zero 0).le
    rw [Op.mul_eq,(h x).op_comp_pay (h y) _ hw]
    exact op_eq _ _ (map_mul φ x y)
