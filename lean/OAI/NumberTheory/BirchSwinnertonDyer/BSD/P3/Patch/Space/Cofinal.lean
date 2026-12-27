module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.WindowAction

/-!
# Cofinal cuts on a space

`X.Cofinal a b` if powers of `b` tend to zero for the `a`-topology.
Then we can
* map `b`-completion to `a`-completion,
* restrict window operators from `b` to `a`,
keeping degree and durations. If each direction is cofinal
with respect to the other, we can switch freely.

On an edge quotient, propagation gives both cofinalities.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function BSD.SharedCat
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch.Space
universe u v w

variable {C : Type} [Preorder C] {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {a b c : Cut T} {ps : List (Cut T)}

/-- A cut acts nilpotently. -/
def IsNil (X : Space C T) (a : Cut T) : Prop :=
  ∃ n : ℕ, X.shift (n • a) = 0

lemma IsNil.complete (ha : X.IsNil a) : X.Complete a :=
  let ⟨_,h⟩ := ha
  complete_of_killed h

lemma isNil_of_zero (ha : X.shift a = 0) : X.IsNil a :=
  ⟨1,by rw [one_nsmul,ha]⟩

lemma IsSlot.isNil {f : Map X Y} (h : IsSlot ps f) (n : ℕ) (ha : n • a ∈ ps) : Y.IsNil a :=
  ⟨n,h.shift ha⟩

lemma isNil_slot (X : Space C T) (a : Cut T) (n : ℕ) : (X.slot [n • a]).IsNil a :=
  (X.isSlot_π _).isNil n (by simp)

lemma Map.shift_zero_of_surjective (f : Map X Y) (hf : Surjective f) (ha : X.shift a = 0) :
    Y.shift a = 0 := by
  ext y
  obtain ⟨x,rfl⟩ := hf y
  rw [← f.map_shift, ha, zero_apply, map_zero]; rfl

lemma IsNil.surj (h : X.IsNil a) (f : Map X Y) (hf : Surjective f) : Y.IsNil a :=
  h.imp fun _ ↦ f.shift_zero_of_surjective hf

lemma IsNil.slot (h : X.IsNil a) (ps : List _) : (X.slot ps).IsNil a :=
  h.surj _ (X.surjective_π _)

lemma shift_zero_larger (h : X.shift a = 0) (hle : a ≤ b) : X.shift b = 0 := by
  rw [← Cut.add_diff hle, shift_add,h,zero_mul]

lemma IsNil.mono (h : X.IsNil a) (hle : a ≤ b) : X.IsNil b :=
  h.imp fun _ ha ↦ shift_zero_larger ha (nsmul_le_nsmul_right hle _)

/-- `b` is nilpotent modulo every power of `a`. -/
def Cofinal (X : Space C T) (a b : Cut T) : Prop :=
  ∀ n : ℕ, (X.slot [n • a]).IsNil b

lemma IsNil.cofinal (h : X.IsNil b) : X.Cofinal a b := fun _ ↦ h.slot _

namespace Cofinal

lemma refl (X : Space C T) (a) : X.Cofinal a a := X.isNil_slot a

lemma of_le (h : a ≤ b) : X.Cofinal a b := fun _ ↦ (X.isNil_slot _ _).mono h

lemma of_le_nsmul {n : ℕ} (h : a ≤ n • b) : X.Cofinal a b := by
  intro m
  refine ⟨n*m, ?_⟩
  rw [mul_nsmul]
  exact shift_zero_larger (a := m • a) (slot_shift_zero _ (by simp)) (nsmul_le_nsmul_right h m)

lemma surj (h : X.Cofinal a b) (f : Map X Y) (hf : Surjective f) : Y.Cofinal a b :=
  fun n ↦ (h n).surj _ (Map.surjective_slot hf _)

lemma isNil (h : X.Cofinal a b) (ha : X.IsNil a) : X.IsNil b := by
  obtain ⟨n,hn⟩ := ha
  let hk : ∀ d ∈ [n • a], ∀ x, (Map.id X) (X.shift d x) = 0 := by simp [hn]
  apply (h n).surj ((X.isSlot_π _).desc _ hk)
  exact fun x ↦ ⟨X.π _ x, (X.isSlot_π _).desc_apply ..⟩

lemma slot (h : X.Cofinal a b) (ps : List _) : (X.slot ps).Cofinal a b :=
  h.surj _ (X.surjective_π _)

lemma trans (h : X.Cofinal a b) (k : X.Cofinal b c) : X.Cofinal a c :=
  fun n ↦ (k.slot _).isNil (h n)

/-- Change of completion along cofinality. -/
def map (h : X.Cofinal a b) : Map (X.compAt b) (X.compAt a) :=
  compLift (fun n ↦ (h n).complete.desc (X.π _)) fun m n le z ↦ by
    refine Map.congr_fun (f := (X.res (.nsmul a le)).comp _) (?_) z
    apply (h m).complete.separated.hom_ext
    simp

lemma degree_map (h : X.Cofinal a b) : h.map.Degree 0 :=
  degree_compLift (fun n ↦ (h n).complete.degree_desc (degree_π ..)) _

@[simp] lemma ev_map (h : X.Cofinal a b) (n) (z) :
    X.ev a n (h.map z) = (h n).complete.desc (X.π _) z :=
  ev_compLift ..

@[simp] lemma map_toComp (h : X.Cofinal a b) (x : X) :
    h.map (X.toComp b x) = X.toComp a x :=
  comp_ext fun _ ↦ by simp

lemma separated (h : X.Cofinal a b) (ha : X.Separated a) : X.Separated b :=
  fun _ _ he ↦ ha (by rw [← h.map_toComp, ← h.map_toComp, he])

lemma compAt (h : X.Cofinal a b) : (X.compAt a).Cofinal a b :=
  fun n ↦ (h n).surj _ (X.bijective_slot_toComp a n).2

lemma complete (h : X.Cofinal a b) (ha : X.Complete a) : X.Complete b := by
  refine ⟨h.separated ha.separated, fun z ↦ ?_⟩
  let f : Map (X.compAt b) X := ((X.toComp a).inverse ha).comp h.map
  refine ⟨f z, Map.congr_fun (g := Map.id _) (f := (X.toComp b).comp f) ?_ z⟩
  exact (X.complete_compAt b).separated.hom_ext (by simp [f])

lemma complete_comp (h : X.Cofinal a b) : (X.compAt a).Complete b :=
  h.compAt.complete (X.complete_compAt a)

@[simp] lemma map_self (h : X.Cofinal a a) : h.map = Map.id _ :=
  (X.complete_compAt a).separated.hom_ext (by simp)

@[simp] lemma map_map (h : X.Cofinal a b) (k : X.Cofinal b c) (z) :
    h.map (k.map z) = (h.trans k).map z :=
  Map.congr_fun (f := h.map.comp k.map)
    ((h.trans k).complete_comp.separated.hom_ext (by simp)) z

@[simp] lemma map_inv (h : X.Cofinal a b) (k : X.Cofinal b a) (z) :
    h.map (k.map z) = z := by simp

lemma bijective_map (h : X.Cofinal a b) (k : X.Cofinal b a) :
    Bijective h.map :=
  ⟨(show LeftInverse _ _ from map_inv k h).injective,
    (show RightInverse _ _ from map_inv h k).surjective⟩

lemma map_nat (f : Map X Y) (h : X.Cofinal a b) (k : Y.Cofinal a b) (z) :
    f.compAt a (h.map z) = k.map (f.compAt b z) :=
  Map.congr_fun (f := (f.compAt a).comp h.map) (g := k.map.comp (f.compAt b))
    (k.complete_comp.separated.hom_ext (by simp)) z

def opAux (h : X.Cofinal a b) (g : X.WOp b) : X.WOp a :=
  opMk (fun n ↦ (X.isSlot_π _).eval (h n).complete g) fun _ _ le ↦
    IsSlot.eval_factor _ _ _ _ (X.res (.nsmul a le)) (res_π _) g

private lemma eval_opAux (h : X.Cofinal a b) (g : X.WOp b) (n) :
    X.opEv a n (h.opAux g) = (X.isSlot_π _).eval (h n).complete g :=
  opEv_opMk ..

/-- Change window operator along cofinality. -/
def op (h : X.Cofinal a b) : X.WOp b →+* X.WOp a where
  toFun := h.opAux
  map_one' := opEv_ext (by simp [eval_opAux])
  map_zero' := opEv_ext (by simp [eval_opAux])
  map_add' _ _ := opEv_ext (by simp [eval_opAux])
  map_mul' _ _ := opEv_ext (by simp [eval_opAux])

lemma opEv_op (h : X.Cofinal a b) (g : X.WOp b) (n) :
    X.opEv a n (h.op g) = (X.isSlot_π _).eval (h n).complete g :=
  eval_opAux h g n

lemma degree_op (h : X.Cofinal a b) {g : X.WOp b} {d : T} (hd : g.Degree d) :
    (h.op g).Degree d := by
  rw [degree_op_iff]
  intro n
  rw [opEv_op]
  exact IsSlot.degree_eval _ _ hd

lemma op_map (h : X.Cofinal a b) (g : X.WOp b) (z) :
    h.op g (h.map z) = h.map (g z) := by
  refine comp_ext fun n ↦ ?_
  rw [← opEv_ev, opEv_op, ev_map, ev_map, IsSlot.eval_desc]

@[simp] lemma op_toComp (h : X.Cofinal a b) (g : X.WOp b) (x : X) :
    h.op g (X.toComp a x) = h.map (g (X.toComp b x)) := by
  rw [← op_map, map_toComp]

@[simp] lemma op_self (h : X.Cofinal a a) (g : X.WOp a) : h.op g = g :=
  (X.complete_compAt a).separated.hom_ext (by simp)

@[simp] lemma op_op (h : X.Cofinal a b) (k : X.Cofinal b c) (g : X.WOp c) :
    h.op (k.op g) = (h.trans k).op g :=
  (X.complete_compAt a).separated.hom_ext (by simp)

@[simp] lemma op_shift (h : X.Cofinal a b) (c) :
    h.op ((X.compAt b).shift c) = (X.compAt a).shift c :=
  opEv_ext (by simp [opEv_op])

lemma op_hasDuration (h : X.Cofinal a b) {g : X.WOp b} (hg : g.HasDuration c) :
    (h.op g).HasDuration c := by
  obtain ⟨v,hv,hd,rfl⟩ := hg
  rw [map_mul, op_shift]
  rw [← Map.isUnit_iff] at hv
  exact ⟨_, (Map.isUnit_iff _).mp (hv.map h.op), h.degree_op hd,rfl⟩

lemma op_nat (f : Map X Y) (h : X.Cofinal a b) (k : Y.Cofinal a b)
    (g : X.WOp b) (g' : Y.WOp b)
    (he : ∀ z, f.compAt b (g z) = g' (f.compAt b z)) (z) :
    f.compAt a (h.op g z) = k.op g' (f.compAt a z) := by
  refine Map.congr_fun (f := (f.compAt a).comp _) (g := (k.op g').comp _)
    ((Y.complete_compAt a).separated.hom_ext fun x ↦ ?_) z
  rw [Map.comp_apply, op_toComp, map_nat f h k, he]
  simp

lemma restrict_op {f : Map X Y} (hf : IsSlot ps f) (h : X.Cofinal a b) (g : X.WOp b) :
    hf.restrict a (h.op g) = (h.surj f hf.surjective).op (hf.restrict b g) := by
  ext y
  obtain ⟨x,rfl⟩ := Map.surjective_compAt hf.surjective a y
  rw [IsSlot.restrict_compAt]
  exact op_nat f _ _ _ _ (fun _ ↦ (hf.restrict_compAt g _).symm) _

lemma eval_op {f : Map X Y} (hf : IsSlot ps f) (h : X.Cofinal a b) (ha : Y.Complete a)
    (hb : Y.Complete b) (g : X.WOp b) :
    hf.eval ha (h.op g) = hf.eval hb g := by
  have e : (ha.desc f).comp h.map = hb.desc f :=
    hb.separated.hom_ext (by simp)
  ext y
  obtain ⟨x,rfl⟩ := hf.surjective y
  rw [hf.eval_apply ha, op_toComp, ← Map.comp_apply,e,hf.eval_apply]

end Cofinal

variable {R : Type*} [Semiring R]

/-- Change tower along cofinality. -/
def WAct.change (w : WAct X b R) (h : X.Cofinal a b) : WAct X a R :=
  ⟨h.op.comp w.act, fun r ↦ h.degree_op (w.degree r)⟩

lemma WAct.change_act (w : WAct X b R) (h : X.Cofinal a b) (r) :
    (w.change h).act r = h.op (w.act r) := rfl

lemma WAct.Duration.change {w : WAct X b R} {r} (hw : w.Duration r c) (h : X.Cofinal a b) :
    (w.change h).Duration r c :=
  h.op_hasDuration hw

@[simp] lemma WAct.atSlot_change (w : WAct X b R) (h : X.Cofinal a b)
    {f : Map X Y} (hf : IsSlot ps f) (ha : Y.Complete a) :
    (w.change h).atSlot hf ha = w.atSlot hf ((h.surj f hf.surjective).complete ha) :=
  RingHom.ext fun _ ↦ h.eval_op hf ha _ _

lemma WAct.Joint.change_left {w : WAct X b R} {S : Type*} [Semiring S] {v : WAct X c S}
    (he : w.Joint v) (h : X.Cofinal a b) : (w.change h).Joint v := by
  rw [joint_iff]
  intro r s n m
  dsimp only
  rw [atSlot_change]
  obtain ⟨k,hk⟩ := (h.slot [n • a, m • c]).isNil ((X.isSlot_π _).isNil n (by simp))
  exact he.atSlot _ hk (slot_shift_zero X (a := m • c) (by simp)) _ _

@[simp] lemma WAct.restrict_change (w : WAct X b R) (h : X.Cofinal a b)
    {f : Map X Y} (hf : IsSlot ps f) :
    (w.change h).restrict hf = (w.restrict hf).change (h.surj f hf.surjective) :=
  WAct.ext fun _ ↦ h.restrict_op hf _

@[simp] lemma WAct.change_change (w : WAct X c R) (h : X.Cofinal a b) (k : X.Cofinal b c) :
    (w.change k).change h = w.change (h.trans k) :=
  WAct.ext fun _ ↦ h.op_op k _

@[simp] lemma WAct.change_self (w : WAct X a R) (h : X.Cofinal a a) :
    w.change h = w :=
  WAct.ext fun _ ↦ h.op_self _

end BSD.P3.Patch.Space

end OAI.NumberTheory.BirchSwinnertonDyer
