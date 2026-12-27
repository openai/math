module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.FiTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FiSections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt

/-!
# Scalar detection and pointwise transfer through Fi
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

variable {C : Context} {W : WX C} {p : Nat.Primes}

section Scalar
open scoped ObjLinear

private lemma scalar_mem (z : ℤ_[p]) (a b : C.R.Fi p)
    (h : ∀ n, C.R.redF p n a = z.appr n • (C.R.redF p n b)) :
    (a : C.R.F p) = (z : ℚ_[p]) • (b : C.R.F p) := by
  suffices e : a = C.R.scalarF p z * b by
    rw [e,Algebra.smul_def]
    rfl
  refine C.R.redF_ext p fun n => ?_
  have v : (PadicInt.toZModPow n z).val = z.appr n :=
    ZMod.val_natCast_of_lt (z.appr_lt n)
  rw [map_mul, C.R.redF_scalarF, v, h, nsmul_eq_mul]

private lemma raw_nsmul {R : Type} [Ring R] {S : Subring R} {X Y : RawOver S}
    (n : ℕ) (f : X ⟶ Y) (i j) :
    (n • f).raw.matrix i j = n • f.raw.matrix i j :=
  map_nsmul ({ toFun := fun a => a.raw.matrix i j
               map_zero' := rfl
               map_add' := fun _ _ => rfl } : (X ⟶ Y) →+ R) _ _


private lemma scalar_vp (z : ℤ_[p]) {X Y : W.vpG (.towerIntPlus _ p)}
    (a b : X ⟶ Y)
    (h : ∀ i n, (W.FiTest p i n).map a = z.appr n • (W.FiTest p i n).map b) :
    ((Glass.towerIncPlus C.R p).pushVP W).map a =
      (z : ℚ_[p]) • ((Glass.towerIncPlus C.R p).pushVP W).map b := by
  refine VP.Hom.ext fun i => Proj.Hom.ext_matrix (Matrix.ext fun u v => ?_)
  rw [VP.Hom.raw_smul,Proj.Hom.matrix_smul, Matrix.smul_apply]
  apply scalar_mem
  intro n
  exact (congrArg (fun f => f.raw.matrix u v) (h i n)).trans (raw_nsmul ..)

namespace Tray.Solid
open Filter

variable {x : W.Tray}

lemma traceF_scalar_impl (h : x.Solid) {f : x.slotF p ⟶ x.slotF p} (z : ℤ_[p])
    (a : h.TraceF h f (fun _ n => z.appr n • 𝟙 _)) :
    f = (z : ℚ_[p]) • 𝟙 _ := by
  obtain ⟨b,u,v⟩ := a
  have t := (h.blank.push (.towerPlus _ p)).pm.toIsSheaf
  apply t.ext_high t
  filter_upwards [(h.pmFi p).repr_high] with d hd
  obtain ⟨X, ⟨r⟩⟩ := RepBy.exists_repBy hd
  change (Γmap f).app ((TMap.id W.T) d) = (Γmap _).app ((TMap.id W.T) d)
  apply (RepBy.send_inj (r.viaTxn (x.exitFi p)) (r.viaTxn (x.exitFi p))).mp
  rw [Txn.viaTxn_send _ _ _ _ (u.comm d), Γmap_smul, NatTrans.app_smul, Γmap_id,
    NatTrans.id_app, RepBy.send_smul, RepBy.send_id]
  rw [← ((Glass.towerIncPlus C.R p).pushVP W).map_id X]
  apply scalar_vp
  intro i n
  have e (k : ℕ) :
      Γmap (k • 𝟙 (x.probeSlot (probe% W p i n))) = k • Γmap (𝟙 _) :=
    Functor.map_nsmul (sectionsFunctor ..)
  rw [← Txn.viaTxn_send _ _ _ _ ((v i n).comm d), e, NatTrans.app_nsmul,
    Γmap_id, NatTrans.id_app, (W.FiTest p i n).map_id X]
  let s := r.viaTxn (h.testFi p i n)
  exact (map_nsmul (s.equiv s) _ _).trans (congrArg _ s.send_id)

end Tray.Solid
end Scalar

attribute [local instance] Vec.pushComp Vec.spanPush_comp

variable {U : WX C}

namespace Step

/-- A unary comparison coherent on windows (for a stack, freeze
the right input at an unpushed point). -/
structure Shuttle (s : W.Step U) {x : W.Tray} {u : U.Tray}
    (hx : x.Solid) (hu : u.Solid) where
  act (g : Glass C.R) : Pt (x.slotG g) → Pt (u.slotG g)
  test (t : U.Probe) : Pt (x.probeSlot (s.probe t)) → Pt (u.probeSlot t)
  act_push (g) (a : Pt x.slot) :
    act g ((x.pushSlot g).pt a) = (u.pushSlot g).pt (act (.clear _) a)
  test_push (t) (a : Pt x.slot) :
    test t ((hx.test (s.probe t)).pt a) = (hu.test t).pt (act (.clear _) a)
  flow (g) : Pt.Flow W.rays U.rays (act g)
  flow_test (t) : Pt.Flow (s.probe t).sense.rays t.sense.rays (test t)
  linear (g) : Pt.Linear (s.obsG g) (act g)
  linear_test (t) : Pt.Linear (Obj.change (s.probePull t)) (test t)

namespace Shuttle

section
variable {I J : Type*} [Finite I] [Finite J]
variable {T T' : Type*} [Preorder T] [Preorder T']
variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasVectors D] [HasVectors E]
variable {X X' : Sh I T D} {Y : Sh J T' E}
variable {F G : D ⥤ E} [Vec.Push F] [Vec.Push G] {f : Pt X → Pt Y}


lemma same (h : Vec.SamePush F G) (hf : Pt.Linear G f) : Pt.Linear F f := by
  cases h; exact hf

lemma pre (hf : Pt.Linear F f) (j : X' ⟶ X) :
    Pt.Linear F (fun a => f (a.ap j)) := by
  intro d
  obtain ⟨e,k,h⟩ := hf d
  refine ⟨e,F.map ((Γmap j).app d) ≫ k, fun v => ?_⟩
  rw [Vec.ap_comp, Vec.push_ap]
  exact h _

omit [HasVectors D] in
private lemma appNat (n : ℕ) (X : Sh I T D) (d) :
    (Γmap (n • 𝟙 X)).app d = n • 𝟙 _ := by
  rw [show Γmap _ = n • Γmap (𝟙 X) from (sectionsFunctor ..).map_nsmul,
    NatTrans.app_nsmul, Γmap_id, NatTrans.id_app]

private lemma viaNat [F.Additive] (hf : Pt.Linear F f) (n : ℕ) (a : Pt X) :
    (f a).ap (n • 𝟙 Y) = f (a.ap (n • 𝟙 X)) := by
  obtain ⟨d,v⟩ := a
  obtain ⟨e,k,h⟩ := hf d
  rw [h]
  dsimp only [Pt.ap]
  rw [h, appNat, appNat, ← Vec.push_ap, Functor.map_nsmul, F.map_id,
    ← Vec.ap_comp, ← Vec.ap_comp, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.comp_id, Category.id_comp]

private lemma cancelNat (K : Type*) [Field K] [CharZero K] [Linear K E] {n : ℕ}
    (hn : n ≠ 0) :
    Function.Injective (Pt.ap (n • 𝟙 Y)) := by
  refine Function.LeftInverse.injective (g := Pt.ap ((n : K)⁻¹ • 𝟙 Y)) fun y => ?_
  rw [← Pt.ap_comp, Linear.comp_smul, Category.comp_id,
    ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn), Pt.ap_id]

end

/-- probePull at the literal probes. -/
def pullProbe (s : W.Step U) (p : Nat.Primes) (i n) :
    (probe% W p (s.r i) n).sense.P ⥤ (probe% U p i n).sense.P :=
  s.probePull (probe% U p i n)

local instance (s : W.Step U) (p : Nat.Primes) (i n) : (pullProbe s p i n).Additive :=
  @inferInstance (s.probePull (probe% U p i n)).Additive _

local instance (s : W.Step U) (p : Nat.Primes) (i n) : Vec.Push (pullProbe s p i n) :=
  @inferInstance (Vec.Push (s.probePull (probe% U p i n))) _

private lemma test_aux
    {R Q : Type} [Ring R] [Ring Q] {I J : Type} {L : Plot R}
    {A : I → Subring R} {B : J → Subring R}
    {a : Budget I} {b : Budget J}
    {S T : Subring Q} {φ : R →+* Q}
    (r : J → I) (le : (a.comp r).Le b)
    (h : ∀ j, A (r j) ≤ B j) (j)
    (u : ∀ x ∈ A (r j), φ x ∈ S) (v : ∀ x ∈ B j, φ x ∈ T)
    (g : S ≤ T) :
    Vec.SamePush (VP.pull (L := L) r le h ⋙ VP.evalOver j ⋙ RawOver.baseChange φ v)
      ((VP.evalOver (r j) ⋙ RawOver.baseChange φ u) ⋙ RawOver.enlarge g) :=
  .of_unit rfl .rfl

private lemma test_sq (s : W.Step U) (p : Nat.Primes) (i n) :
    Vec.SamePush
      (s.obsG (.towerIntPlus _ p) ⋙ Obj.change (U.FiTest p i n))
      (Obj.change (W.FiTest p (s.r i) n) ⋙ Obj.change (pullProbe s p i n)) := by
  refine (Vec.SamePush.change_comp ..).symm.trans
    ((Vec.SamePush.change ?_).trans (.change_comp ..))
  exact test_aux s.r _ _ i _ _ _


variable {s : W.Step U} {x y : W.Tray} {u v : U.Tray}
variable {hx : x.Solid} {hy : y.Solid} {hu : u.Solid} {hv : v.Solid}
variable (A : s.Shuttle hx hu) (B : s.Shuttle hy hv)

abbrev integral (A : s.Shuttle hx hu) (p) := A.act (.towerIntPlus _ p)
abbrev rational (A : s.Shuttle hx hu) (p) := A.act (.towerPlus _ p)

abbrev check (A : s.Shuttle hx hu) (p) (i n) :
    Pt (x.probeSlot (probe% W p (s.r i) n)) → Pt (u.probeSlot (probe% U p i n)) :=
  A.test (probe% U p i n)

lemma station (i n) (a : Pt (x.slotFi p)) :
    (hu.testFi p i n).pt (A.integral p a) =
      A.check p i n ((hx.testFi p (s.r i) n).pt a) := by
  have m := hu.scan.pmSense (probe% U p i n)
  have lt : Pt.Linear (Obj.change (pullProbe s p i n)) (A.check p i n) :=
    A.linear_test _
  have ft : Pt.Flow (probe% W p (s.r i) n).sense.rays (probe% U p i n).sense.rays
      (A.check p i n) := A.flow_test (probe% U p i n)
  refine Pt.eq_rebase (x.enterFi p) hx.scan.pm.spannedHigh m.toIsWeak m.spannedHigh
    ((A.flow _).trans ((hu.testFi p i n).flow ((probe% U p i n).rays_tw _)))
    ((A.linear _).trans (hu.testFi p i n).linear)
    (((hx.testFi p (s.r i) n).flow ((probe% W p _ n).rays_tw _)).trans
      ft)
    (same (test_sq s p i n) ((hx.testFi p (s.r i) n).linear.trans lt))
    ?_ a
  intro b
  change (hu.testFi p i n).pt (A.act _ ((x.pushSlot _).pt b)) = _
  rw [A.act_push]
  refine (hu.pt_testFi_clear p i n _).trans ?_
  rw [hx.pt_testFi_clear]
  exact (A.test_push _ b).symm

lemma to_rat (a : Pt (x.slotFi p)) :
    (u.exitFi p).pt (A.integral p a) = A.rational p ((x.exitFi p).pt a) := by
  have m := (hu.blank.push (.towerPlus _ p)).pm
  refine Pt.eq_rebase (x.enterFi p) hx.scan.pm.spannedHigh m.toIsWeak m.spannedHigh
    ((A.flow _).trans ((u.exitFi p).flow (.id _)))
    ((A.linear _).trans (u.exitFi p).linear)
    (((x.exitFi p).flow (.id _)).trans (A.flow _))
    (same (s.same_obs_more (.towerIntPlus _ p) (Glass.towerIncPlus _ p))
      ((x.exitFi p).linear.trans (A.linear (.towerPlus _ p)))) ?_ a
  intro b
  rw [Tray.pt_exitFi, A.act_push]
  rw [A.act_push]
  exact u.pt_exitFi p _


lemma transfer {f : x.slotF p ⟶ y.slotF p} {f' : u.slotF p ⟶ v.slotF p}
    {g : Tray.Tip x y p} {g' : Tray.Tip u v p}
    (h : hx.TraceF hy f g) (h' : hu.TraceF hv f' g')
    (deg : ∀ a b, a.deg = b.deg → (A.integral p a).deg = (B.integral p b).deg)
    (c : ∀ i n a, (A.check p i n a).ap (g' i n) = B.check p i n (a.ap (g (s.r i) n)))
    (a : Pt (x.slotF p)) :
    (A.rational p a).ap f' = B.rational p (a.ap f) := by
  obtain ⟨j,hj,t⟩ := h
  obtain ⟨j',hj',t'⟩ := h'
  have m := (hv.blank.push (.towerPlus _ p)).pm
  refine Pt.eq_rebase (x.exitFi p) (hx.pmFi p).spannedHigh m.toIsWeak m.spannedHigh
    ((A.flow _).trans (Pt.flow_ap _ _)) ((A.linear _).ap _)
    ((Pt.flow_ap _ _).trans (B.flow _)) (pre (B.linear _) _) ?_ a
  intro b
  change (A.rational p _).ap _ = B.rational p _
  rw [hj.pt, ← to_rat, ← to_rat, hj'.pt]
  refine congrArg (v.exitFi p).pt (hv.eq_of_testFi (deg _ _ rfl) fun i n => ?_)
  rw [← (t' i n).pt, station, station, ← (t (s.r i) n).pt, c]

open scoped ObjLinear

lemma of_traceF {f : x.slotF p ⟶ y.slotF p} {f' : u.slotF p ⟶ v.slotF p}
    {g : Tray.Tip x y p} {g' : Tray.Tip u v p}
    {k : ℕ} (hk : k ≠ 0)
    (h : hx.TraceF hy (k • f) g) (h' : hu.TraceF hv (k • f') g')
    (deg : ∀ a b, a.deg = b.deg → (A.integral p a).deg = (B.integral p b).deg)
    (c : ∀ i n a, (A.check p i n a).ap (g' i n) = B.check p i n (a.ap (g (s.r i) n)))
    (a : Pt (x.slotF p)) :
    (A.rational p a).ap f' = B.rational p (a.ap f) := by
  apply cancelNat ℚ_[p] hk
  rw [viaNat (B.linear _), ← Pt.ap_comp, ← Pt.ap_comp,
    Preadditive.comp_nsmul, Category.comp_id, Preadditive.comp_nsmul, Category.comp_id]
  exact A.transfer B h h' deg c a

end Shuttle

variable (s : W.Step U) {x y : W.Tray} {u v : U.Tray}

private def asShuttle (hx : x.Solid) (hu : u.Solid) (m : s.MatchTray x u) :
    s.Shuttle hx hu where
  act g := (s.slotTxnG (hx.blank.push g) (hu.blank.push g) m).pt
  test t := (s.probeSlotTxn hx hu m t).pt
  act_push g := s.pt_slot_more (g := .clear _) g hx.blank hu.blank m
  test_push t a := ((s.push_slotTxn hx hu m t).pt a).symm
  flow _ := Txn.flow _ s.rays
  flow_test t := Txn.flow _ (s.push_slotTxn hx hu m t).rays'
  linear _ := Txn.linear _
  linear_test _ := Txn.linear _

variable {hx : x.Solid} {hy : y.Solid} {hu : u.Solid} {hv : v.Solid}

lemma of_traceF_impl (m : s.MatchTray x u) (r : s.MatchTray y v)
    {f : x.slotF p ⟶ y.slotF p} {f' : u.slotF p ⟶ v.slotF p}
    {g : Tray.Tip x y p} {g' : Tray.Tip u v p}
    {k : ℕ} (hk : k ≠ 0)
    (h : hx.TraceF hy (k • f) g)
    (h' : hu.TraceF hv (k • f') g')
    (c : ∀ i n,
      (s.probeSlotTxn hx hu m (probe% U p i n)).NatRel
      (s.probeSlotTxn hy hv r (probe% U p i n)) (g (s.r i) n) (g' i n)) :
    (s.slotTxnG (hx.blank.push (.towerPlus _ p)) (hu.blank.push _) m).NatRel
    (s.slotTxnG (hy.blank.push _) (hv.blank.push _) r) f f' := by
  refine Txn.natRel_pt s.rays ((hv.blank.push _).pm.toIsWeak)
    (hx.blank.push _).pm.spannedHigh (hy.blank.push _).pm.spannedHigh ?_
  exact (s.asShuttle hx hu m).of_traceF (s.asShuttle hy hv r) hk h h'
    (fun _ _ e => congrArg s.tm e)
    (fun i n a => by
      have e := (c i n).pt
      exact e a)

end Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
