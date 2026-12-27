module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SonFi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRebase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace P2.Txn

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {r : RayData I A T} {s : RayData J B U}
variable {F F' : C ⥤ D} {i : C ⥤ E} {G : E ⥤ D} {τ τ' : TMap T U}
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh I T E}

theorem Same.of_pt [HasVectors C] [HasVectors D] [VectorSpan C] [VectorSpan D]
    [Vec.Push F] [Vec.Push F'] [Vec.SpanPush F]
    {S : Txn F τ X Y} {S' : Txn F' τ' X Y}
    (rays : τ.Rays r s) (hx : r.SpannedHigh X) (hy : s.IsWeak Y)
    (same : Vec.SamePush F F') (e : ∀ x, S.pt x = S'.pt x) :
    S.Same S' := by
  cases same
  have : τ = τ' := TMap.ext fun d => congrArg Pt.deg (e ⟨d,0⟩)
  subst τ'
  exact .of_eq (ext_pt rays hy hx e)

theorem factor (S : Txn F τ X Y) (u : Txn i (.id _) X Z)
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : i ⋙ G = F)
    (rays : τ.Rays r s) (hx : r.ConcentratedHigh (RΓ X)) (hy : s.IsWeak Y) (hz : r.IsWeak Z) :
    ∃ v : Txn G τ Z Y, (u.trans v).Same S := by
  subst F
  let sq : i ⋙ G ≅ i ⋙ G ⋙ 𝟭 D := .refl _
  let h := S.transfers_rebase u (.id _) sq rays hz hy hx
  refine ⟨S.rebase u (.id _) sq h, .of_eq ?_⟩
  ext x
  refine (S.rebase_app u (.id _) sq h x).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

end P2.Txn

namespace P4.WX

attribute [local instance] Vec.pushComp

variable {C : Context} {W : WX C}

namespace Tray

variable (x : W.Tray) (p : Nat.Primes)

abbrev slotFi := x.slotG (.towerIntPlus _ p)
abbrev slotF := x.slotG (.towerPlus _ p)

/-- Clear→Fi comparison. -/
abbrev enterFi : Txn ((Glass.towerIntPlus C.R p).change W) (.id _) x.slot (x.slotFi p) :=
  x.moreSlot (.clear _) (Glass.towerIntPlus _ p)

namespace Solid

variable {x}

opaque testPayload (h : x.Solid) (p) (i) (n) :
    { t : Txn (Obj.change (W.FiTest p i n)) ((probe% W p i n).tw W.dial)
        (x.slotFi p) (x.probeSlot (probe% W p i n)) //
      ((x.enterFi p).trans t).Same (h.test (probe% W p i n)) } := by
  apply Classical.indefiniteDescription
  exact Txn.factor _ _
    ((Obj.change_comp ..).symm.trans (Obj.change_congr (W.same_FiTest_clear p i n).eq))
    ((probe% W p i n).rays_tw _) h.scan.pm.conc_high (h.scan.pmSense _).toIsWeak
    (h.blank.more (Glass.towerIntPlus _ p)).pm.toIsWeak

variable (h : x.Solid) (p : Nat.Primes) (i : W.α) (n : ℕ)

/-- Sensor comparison at integral finite tower. -/
def testFi : Txn (Obj.change (W.FiTest p i n)) ((probe% W p i n).tw W.dial)
    (x.slotFi p) (x.probeSlot (probe% W p i n)) :=
  (h.testPayload p i n).val

lemma testFi_clear : ((x.enterFi p).trans (h.testFi p i n)).Same (h.test (probe% W p i n)) :=
  (h.testPayload p i n).property

end Solid
end Tray

end P4.WX

local notation "SAME " f:max g:max =>
  @Vec.SamePush _ _ _ _ _ _ f (@inferInstance (Vec.Push f) _) g (@inferInstance (Vec.Push g) _)

namespace P4.Sonde

open Log
attribute [local instance] Vec.pushComp

variable {R : Realization} [R.World]
variable {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}
variable (s : Sonde R b B) {m} (hm : m ≤ s.n)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Vec.to_pair
    {P Q S : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} S]
    [Preadditive P] [Preadditive Q] [Preadditive S]
    [HasVectors P] [HasVectors Q] [HasVectors S]
    (H : P ⥤ S) (F : P ⥤ Q) (G : Q ⥤ S)
    [H.Additive] [F.Additive] [G.Additive] [Vec.Push H] [Vec.Push F] [Vec.Push G]
    (h : Vec.SamePush (F ⋙ G) H) :
    Vec.SamePush (Obj.change H) (Obj.change F ⋙ Obj.change G) :=
  h.symm.change.trans (.change_comp F G)

lemma same_power :
    SAME (s.change ⋙ s.sense.redOver hm) (s.power m).change :=
  same_eval_comp (fun _ => R.red_reduce _ _)

end P4.Sonde

namespace P4.WX.Tray.Solid

attribute [local instance] Vec.pushComp

variable {C : Context} {W : WX C} {x : W.Tray} (h : x.Solid)

lemma same_red (s : W.Probe) {m} (hm : m ≤ s.n) :
    ((h.test s).trans (h.redSlot s hm)).Same (h.test (s.power m)) := by
  apply Txn.Same.symm
  refine Txn.Same.of_pt ((s.power m).rays_tw _) h.scan.pm.spannedHigh
    (h.scan.pmSense (s.power m)).toIsWeak ?_ ?_
  · exact Vec.to_pair (s.power m).change s.change (s.sense.redOver hm) (s.same_power hm)
  · intro x
    rw [Txn.pt_trans]
    exact (h.red s hm).pt x

variable (p : Nat.Primes) (i : W.α) {n m : ℕ} (hm : m ≤ n)

lemma testFi_red :
    ((h.testFi p i n).trans (h.redSlot (probe% W p i n) hm)).Same (h.testFi p i m) := by
  apply Txn.Same.cancel (x.enterFi p) (fun x => ⟨x,rfl⟩)
  · refine (Obj.change_comp (W.FiTest p i n) ((probe% W p i n).sense.redOver hm)).symm.trans ?_
    exact @Obj.change_congr _ _ _ _ _ _ _ _ (_) (_)
      (@Vec.SamePush.eq _ _ _ _ _ _ _ _ (_) (_) (W.same_FiTest_red p i n hm))
  · refine (Txn.Same.assoc ..).symm.trans ?_
    refine ((h.testFi_clear p i n).post _).trans ?_
    exact (h.same_red (probe% W p i n) hm).trans (h.testFi_clear p i m).symm

lemma pt_testFi_clear (n : ℕ) (v : Pt x.slot) :
    (h.testFi p i n).pt ((x.enterFi p).pt v) = (h.test (probe% W p i n)).pt v := by
  refine (Txn.pt_trans (x.enterFi p) (h.testFi p i n) v).symm.trans ?_
  refine (h.testFi_clear p i n).pt ?_ _
  refine ((Vec.SamePush.change_comp ..).symm).trans ?_
  exact (W.same_FiTest_clear p i n).change

lemma pt_testFi_red (v : Pt (x.slotFi p)) :
    (h.redSlot (probe% W p i n) hm).pt ((h.testFi p i n).pt v) =
      (h.testFi p i m).pt v := by
  refine (Txn.pt_trans (h.testFi p i n) (h.redSlot (probe% W p i n) hm) v).symm.trans ?_
  apply -synthAssignedInstances Txn.Same.pt
  · exact h.testFi_red p i hm
  apply -synthAssignedInstances Vec.SamePush.symm
  apply -synthAssignedInstances Vec.to_pair
  exact W.same_FiTest_red p i n hm

end P4.WX.Tray.Solid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
