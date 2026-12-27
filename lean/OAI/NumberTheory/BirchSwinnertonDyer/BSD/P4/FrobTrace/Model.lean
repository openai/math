module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RankProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixBeacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.Extract

/-!
# The arithmetic model

We work at a fixed plot on two axes. As in [LiftImpl](../TLift/LiftImpl.lean),
we can read out an integer by testing an arithmetic endomorphism on
a positive-mass scalar slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace

open P2 P3 SharedCat
open scoped SharedCat.Cut
open _root_.CategoryTheory CategoryTheory Log BSD.Bound

lemma exists_cx : Nonempty Context := ⟨(Context.exists 1 zero_lt_one).choose⟩
def cx := Classical.choice exists_cx
def b : Budget Unit := .basic 0
def axes : I ↪ cx.model.axes :=
  (⟨fun i => i.val, fun _ _ h => Fin.ext (Nat.cast_injective h)⟩ : I ↪ ℝ).trans
    cx.model.continuum.some

def block : AxBlock ℝ I :=
  cx.model.block (axes.trans (Function.Embedding.subtype _))
abbrev blocks : Unit → AxBlock ℝ I := fun _ => block
abbrev T := OTb b I
abbrev D := Dial.ord b I
abbrev S := cx.model.station b blocks
abbrev Tap := Sonde cx.R b blocks
abbrev tap (p : Nat.Primes) (n : ℕ) : Tap := ⟨(),p,n⟩

abbrev word (α : Wrd I) : Unit → Wrd I := fun _ => α

lemma valid (α : Wrd I) : cx.model.Valid b blocks (word α) :=
  cx.model.valid_point b (cx.model.allows_block fun i => (axes i).prop) α

/-! ## Edge alone and edge with a pin -/

variable {p : Nat.Primes} {E : Cut Seam} {α : Wrd I} {ps : List (Cut T)}

/-- Constant on the plot. -/
def here {P : Type} [AddCommGroup P] [PartialOrder P] [Controls P]
    (p : Cut P) : Cut (Ctrl b.u P) :=
  ⟨.const _ p.val,fun _ => p.prop⟩

def fee : Cut Pole →+o Cut T where
  toFun d := unaryCut x (here d)
  monotone' := fun d e le => Twist.unary_mono _ (show (here d).val ≤ (here e).val from fun _ => le)
  map_add' d e := Subtype.ext (Twist.unary_add _ (here d).val (here e).val)
  map_zero' := Subtype.ext (Twist.unary_zero x)

abbrev band (E : Cut Seam) : Cut T := seamCut y x (here E)
abbrev both (E : Cut Seam) (P : Cut Pole) := [fee P, band E]
abbrev gate (E : Cut Seam) : Gate b I := .edge y x (here E)

lemma wf (c : E.val.Compact) : (gate E).WF := ⟨yx,.const _ c⟩

lemma test_fee (s : Tap) (P : Cut Pole) :
    (s.tw D).cut (fee P) = root s.p P :=
  s.tw_cut_unaryCut D x (here P)

lemma test_band (s : Tap) (E : Cut Seam) :
    (s.tw D).cut (band E) = edge s.p E := by
  have h := s.cuts_gate (gate E) D
  exact (List.cons.inj h).1

abbrev test (s : Tap) (ps : List (Cut T)) := s.cuts D ps

lemma test_both (s : Tap) (E : Cut Seam) (P : Cut Pole) :
    test s (both E P) = [root s.p P, edge s.p E] := by
  simp [test,Sonde.cuts,both,test_band,test_fee]

/-- Regular slots across the model at every word. -/
def Safe (ps : List (Cut T)) :=
  ∀ α : Wrd I, S.Slot ps (word α)

lemma safe_both (c : E.val.Compact) (P : Cut Pole) : Safe (both E P) := by
  intro α
  refine ⟨valid α,?_,fun s => ?_⟩
  · have h : Contact (band E) (fee P) := by
      rw [band, ← seamCut_rev]
      exact Contact.seam xy _ _
    exact ((cx.model.frame (valid α)).regular_contact
      (cx.model.isPMat (valid α)).toIsSheaf h).subperm (List.Perm.swap ..).subperm
  · rw [show s.cuts D _ = _ from test_both ..]
    exact regular s.sense c P α

lemma safe_edge (c : E.val.Compact) : Safe [band E] :=
  fun α => cx.model.gate (valid α) (wf c)

/-- From the band impose also the fee. -/
lemma impose (E P) : S.Restr [band E] (both E P) :=
  S.restr (by simp [both])

lemma hears (s : Tap) (h : S.Restr [band E] ps) :
    s.sense.Killed (test s ps) (edge s.p E) := by
  simpa [Sonde.cuts,test_band] using h s

lemma hears_pin (s : Tap) (E P) :
    s.sense.Killed (test s (both E P)) (root s.p P) := by
  rw [test_both]
  exact s.sense.killed List.mem_cons_self

abbrev joint (Z : Picture p) := both Z.E Z.U.point

lemma safe_joint (Z : Picture p) : Safe (joint Z) :=
  safe_both Z.e_compact _

lemma imposeE (Z : Picture p) : S.Restr [band Z.E] (joint Z) :=
  impose _ _

lemma imposeG (Z : Picture p) : S.Restr [band Z.G] (joint Z) := by
  intro s
  show s.sense.Restr _ (test s (both ..))
  rw [test_both]
  simp [Sonde.cuts,test_band]
  exact (Z.through s.sense).res (s.sense.restr (List.Perm.swap ..).subset)

abbrev slot (ps : List (Cut T)) (α : Wrd I) := S.slot (word α) ps

/-! ## Reading out an integer -/

variable (Z : Picture p)

abbrev base := slot (joint Z) 1
abbrev page := Γ (base Z)

private lemma pruning (s : Tap) :
    ∃ c > 0, Sense.Pruning (test s (joint Z)) ∅ c := by
  rw [joint,test_both,root,STw.ordPin_apply]
  have := Sense.Pruning.nil.pin (Finset.mem_univ x)
    ((TMap.ofHom (ordinary (RefinedPole s.p))).cut Z.U.point)
  rw [one_mul] at this
  change Sense.Pruning _ _ (mass (ordinary _ _)) at this
  rw [RefinesPole.mass_ordinary] at this
  have := (this.seam (i := y) (j := x) (by decide) (by decide) Z.E
    (.of_edge Z.e_compact)).perm (List.Perm.swap ..)
  rw [show (Finset.univ.erase x).erase y = ∅ by decide] at this
  exact ⟨_,mul_pos (Pole.width_pos (Z.U.point.prop.lt_of_ne Z.U.point_ne.symm))
    (Seam.mu_pos (Z.E.prop.lt_of_ne Z.mass.symm)),this⟩

private lemma extract {d : T} (rep : (reps _).essImage ((page Z).obj d))
    (f : (page Z).obj d ⟶ (page Z).obj d) :
    ∃ z : ℤ, ∀ (s : Tap) (k : ℤ),
      (Obj.change s.change).map f = k • 𝟙 _ →
      (z : ZMod (s.p.val ^ s.n)) = k := by
  obtain ⟨v,⟨r⟩⟩ := RepBy.exists_repBy rep
  refine (Sonde.extract (r.change (VP.eval ())) ?_ f).imp fun z hz s k h =>
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hz s.p s.n k h)
  let s := tap ⟨2,Nat.prime_two⟩ 1
  obtain ⟨c,pos,h⟩ := pruning Z s
  rw [s.rank_len _ _ (r.change _) _ (((safe_joint Z 1).test s).app d) one_ne_zero,
    s.sense.len_slot_full _ one_ne_zero h]
  exact div_pos (mul_pos (by change 0 < (Fintype.card Unit : ℝ); positivity) pos)
    (pow_pos cx.R.b_pos _)

/-- A noninterfering fee. -/
def Far (U : Tile p) (d : Cut T) : Prop :=
  ∃ P : Cut Pole, apart P.val U.point.val ∧ d = fee P

lemma Far.add {U : Tile p} {d e} (h : Far U d) (k : Far U e) : Far U (d+e) := by
  obtain ⟨P,h,rfl⟩ := h
  obtain ⟨Q,k,rfl⟩ := k
  refine ⟨P+Q,fun z => or_iff_not_imp_right.mpr fun hz => ?_,(map_add fee _ _).symm⟩
  change P.val z + Q.val z = 0
  rw [(h z).resolve_right hz, (k z).resolve_right hz,add_zero]

private lemma isIso_Γ_map {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Limits.HasLimitsOfShape (Chart I) C] (X : Sh I T C) (d : Cut T)
    {a b : T} (eq : b = a + d.val) (le : a ≤ b) (h : IsIso (QSlot.inc X d b)) :
    IsIso ((Γ X).map (homOfLE le)) := by
  obtain rfl : a = b - d.val := (sub_eq_iff_eq_add.mpr eq).symm
  exact (sections I C).map_isIso (QSlot.inc X d b)

/-- Cancel the fee at any twist. -/
private lemma iso {d : Cut T} (h : Far Z.U d) (a b : T) (eq : b = a + d.val)
    (le : a ≤ b) : IsIso ((page Z).map (homOfLE le)) := by
  obtain ⟨P,h,rfl⟩ := h
  have ac : SlotAcyclic (RΓ (S.X (word 1))) [fee Z.U.point,fee P] :=
    (cx.model.frame (valid 1)).cr x
      (show apart (here Z.U.point).val (here P).val from fun _ z => (h z).symm)
  have := (safe_joint Z 1).reg.iso_of_mem (cx.model.isPMat (valid 1)).toIsSheaf
    List.mem_cons_self ac b
  exact isIso_Γ_map (base Z) (fee P) eq le this

abbrev Safe.txn (h : Safe ps) (s : Tap) (α : Wrd I) := (h α).test s

abbrev jointTest (s : Tap) := (safe_joint Z).txn s 1

private lemma map_scalar
    {T U C K : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* C] [Abelian C] [Category* K] [Abelian K]
    {F : C ⥤ K} [F.Additive] {τ : TMap T U} {X : Sh I T C} {Y : Sh I U K}
    {d : Cut T} {e : Cut U} (t : Txn F τ X Y)
    (f : Sat X X d.val) (k : ℤ) {a : T} (le : a ≤ a + d.val)
    [IsIso ((Γ X).map (homOfLE le))]
    (rel : t.Rel t f (k • (Sat.id _).relax e.prop)) :
    F.map (f.Γ.app a _ le_rfl ≫ inv ((Γ X).map (homOfLE le))) = k • 𝟙 _ := by
  have rel' := ((Txn.Rel.id t).relax d.prop e.prop rel.fee).zsmul k
  have read : F.map (f.Γ.app a _ le_rfl) =
      k • F.map ((Γ X).map (homOfLE le)) := by
    have eq := (cancel_mono _).mp
      ((rel.comm a _ le_rfl).trans (rel'.comm a _ le_rfl).symm)
    rw [eq, Sat.Γ_app, Sat.zsmul_app, Functor.map_zsmul]
    change F.map (k • (Γ X).map (homOfLE le)) = _
    rw [F.map_zsmul]
  rw [Functor.map_comp,read,Preadditive.zsmul_comp,← Functor.map_comp,
    IsIso.hom_inv_id,F.map_id]

private lemma calibrate_room {X : Room cx.R blocks D} {Y : ∀ s : Tap, s.Room}
    (scan : Scan D X Y) {d : Cut T}
    (isoX : ∀ a (le : a ≤ a+d.val), IsIso ((Γ X).map (homOfLE le)))
    (ex : ∀ a, (reps _).essImage ((Γ X).obj a) →
      ∀ f : (Γ X).obj a ⟶ (Γ X).obj a,
        ∃ z : ℤ, ∀ (s : Tap) (k : ℤ),
          (Obj.change s.change).map f = k • 𝟙 _ →
          (z : ZMod (s.p.val ^ s.n)) = k)
    (f : Sat X X d.val) :
    ∃ z : ℤ, ∀ (s : Tap) (k : ℤ) (e : Cut (STw s.p I)),
      (scan.test s).Rel (scan.test s) f (k • (Sat.id _).relax e.prop) →
      (z : ZMod (s.p.val ^ s.n)) = k := by
  obtain ⟨a,ha⟩ := RayData.nonempty_high scan.pm.repr_high
  have le : a ≤ a + d.val := le_add_of_nonneg_right d.prop
  have := isoX a le
  obtain ⟨z,hz⟩ := ex a ha (f.Γ.app a _ le_rfl ≫ inv ((Γ X).map (homOfLE le)))
  exact ⟨z,fun s k _ rel => hz s k (map_scalar (scan.test s) f k le rel)⟩

/-- Scalar integer extraction on the joint slot, simultaneously at
*any* sensors where an integer is read. -/
lemma calibrate {d} (h : Far Z.U d) (f : Sat (base Z) (base Z) d.val) :
    ∃ z : ℤ, ∀ (s : Tap) (k : ℤ) (e : Cut (STw s.p I)),
      (jointTest Z s).Rel (jointTest Z s) f (k • (Sat.id _).relax e.prop) →
      (z : ZMod (s.p.val ^ s.n)) = k := by
  exact (calibrate_room (d := d) (safe_joint Z 1).scan
    (fun a => iso Z h a _ rfl) (fun _ => extract Z) f :)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace
