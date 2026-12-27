module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Bearing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RollWorks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Rises as leg multiplications, and inserting a Tate pair
-/

section
variable {T A : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {X Y : Deck T A} {ps qs : List (Cut T)} {p : Cut T}

lemma dip_wraps {f : Sat (X.slot ps) (Y.slot ps) 0}
    (e : Press ps qs) (h : f.Wraps p) :
    (dip e f).Wraps p := by
  obtain ⟨_,rfl,_,i⟩ := h
  rw [dip_relax]
  exact ⟨_,rfl,_,dip_inverted e i⟩

variable {U V : T ⥤ A} {f : U ⟶ V}

omit [Abelian A] in
lemma wraps_app (h : (Sat.ofNat f).Wraps p) (d) :
    ∃ i : U.obj d ≅ V.obj (d-p), i.hom ≫ inc V p d = f.app d := by
  simpa only [show (Sat.ofNat f).now d = f.app d from
    NatTrans.congr_app (Sat.nat_ofNat f) d] using h.cut d

lemma wraps_dead (h : (Sat.ofNat f).Wraps p) (k : Killed V p) : f = 0 := by
  ext d
  obtain ⟨i,e⟩ := wraps_app h d
  rw [← e,k d]
  simp

omit [Abelian A] in
lemma wraps_up (h : (Sat.ofNat f).Wraps p) (u : UnitCut V p) :
    IsIso f := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun d => ?_
  obtain ⟨i,e⟩ := wraps_app h d
  rw [← e]
  have := u.inc_iso d
  infer_instance

end

variable {C : Context} {W : WX C}
    {w : W.α → Wrd W.I}

section
variable (x : W.I)

private abbrev single (a : W.α → ℝ) := fun i => Wrd.ins tplus x (a i)
private abbrev unroll (a b) : W.Recipe (single x a) (single x b) :=
  fun i => WOp.rollFee tplus x (b i) (a i) tplus.height

private lemma paid {a b} (light : W.b.Light) (ha : Lin W.b.u a) (hb : Lin W.b.u b) :
    W.station.Works .glob (oneLeg x (ClosedLeg.run light tplus hb ha)) (unroll x a b) :=
  (W.works_height light tplus x hb ha (.inr rfl)).relax
    (by rw [show tplus.height = 1 from Primary.height_tate, one_smul])

variable (J : Sep.Band W.b)

private lemma swing :
    W.Exchange (-(legCut x J.cut).val) (legCut x J.cut).val
      (unroll x J.lo J.hi) (unroll x J.hi J.lo) := by
  refine ⟨(paid x J.light J.lin_lo J.lin_hi).relax ?_,
    paid x J.light J.lin_hi J.lin_lo, (neg_add_cancel _).ge,?_,?_⟩
  · have eq : ClosedLeg.run J.light tplus J.lin_hi J.lin_lo = -J.cut.val :=
      ClosedLeg.ext (funext fun _ => (Leg.neg_band ..).symm)
    rw [eq,map_neg]
    exact le_rfl
  · intro; intros
    rw [unroll,unroll,WOp.mat_rollFee,WOp.mat_rollFee,Matrix.one_mul]
  · intro; intros
    rw [unroll,unroll,WOp.mat_rollFee,WOp.mat_rollFee,Matrix.one_mul]

private lemma send_wraps
    {w' : W.α → Wrd W.I} {p : Cut W.T}
    {f g : W.Recipe w w'} {r : W.Recipe w' w}
    (h : W.Exchange (-p.val) p.val f r)
    (k : W.station.Works .glob 0 g)
    (eq : ∀ i t s, (f i).mat t s = (g i).mat t s) :
    (call [] 0 g).Wraps p := by
  have l := neg_nonpos.mpr p.property
  have m : (W.evalG (.rat _) [] 0 g).Wraps p :=
    ⟨_,(WX.evalG_relax _ h.works.has l).trans
      (WX.evalG_eq _ (h.works.relax l) k (fun i t s _ => eq i t s)),
      _,h.invertedG _⟩
  exact m.map _

end

namespace Voyage

variable (v : Voyage W)
    {a b : Tide W.b.u} {x : W.I}
    {ps : List (Cut W.T)}

/-- The leg band of a cutoff change. -/
abbrev band (l : a ≤ b) : Sep.Band W.b :=
  ⟨a,b,l,a.lin,b.lin,v.light⟩

abbrev leg (x : W.I) (l : a ≤ b) : Cut W.T :=
  legCut x (v.band l).cut

lemma wraps (x : W.I) (l : a ≤ b) :
    (Sat.ofNat (v.rise x a b ps)).Wraps (v.leg x l) := by
  rw [ofNat_rise]
  refine dip_wraps _ (send_wraps ((swing x (v.band l)).right v.valid) (v.tilt_works x l) ?_)
  intro i p s
  rw [tilt,Ratio.rise,WOp.mat_right,WOp.mat_right,unroll,WOp.mat_rollFee,WOp.mat_cutoff]

lemma wraps_dusk (x : W.I) (l : a ≤ b) (N) :
    (Sat.ofNat (dusk N (v.rise x a b ps))).Wraps (v.leg x l) :=
  (fog_ofNat ..) ▸ ((v.wraps x l).map _)

lemma simply {p} (k : Mark true x p) (n : x ≠ v.root) (hw : W.Valid w) :
    Reg ((sky W w).slot v.rim) p := by
  have f : W.Rooted true v.rim [v.root] := .mark (.pin _)
  exact (W.loose_rat.regular hw (f.cons_mark k (by simpa)).forest).head.push _

lemma rise_send (x : W.I) (l : a ≤ b) (ps d) :
    ∃ i, Iso.hom i ≫ inc (Γ ((sky W (v.word x b)).slot ps)) (v.leg x l) d =
      send (v.rise x a b ps) d := by
  have h := (v.wraps x l (ps:=ps)).Γ
  rw [Sat.Γ_ofNat] at h
  exact wraps_app h d

lemma mono_rise (x : W.I) (l : a ≤ b) (n : x ≠ v.root) (d) :
    Mono (send (v.rise x a b v.rim) d) := by
  have k : Mark true x (v.leg x l) := .leg _ rfl
  obtain ⟨i,e⟩ := v.rise_send x l v.rim d
  rw [← e]
  have := (v.simply k n (v.ok x b)).sections d
  infer_instance

lemma dead (x : W.I) (l : a ≤ b) (h : v.leg x l ∈ ps) :
    v.rise x a b ps = 0 :=
  wraps_dead (v.wraps x l) ((sky W _).killed h)

end Voyage

private lemma braid {w' : W.α → Wrd W.I}
    (hw : W.Valid w) (hw' : W.Valid w')
    (s : ∀ i, WW.Weave (w i) (w' i)) :
    W.Exchange 0 0 (fun i => WOp.weave (s i)) (fun i => WOp.weave (s i).symm) := by
  refine ⟨W.station.weave hw hw' _, W.station.weave hw' hw _, by simp, ?_,?_⟩
  all_goals
    intro i t l
    rw [WOp.mat_weave,WOp.mat_weave,← Matrix.castInt_mul]
    simp

private lemma rig
    {w' : W.α → Wrd W.I} {f : W.Recipe w w'} {g : W.Recipe w' w}
    {p q : W.T} (h : W.Exchange p q f g) (hp : p = 0) (hq : q = 0) (N ps) :
    Nonempty ((sea W N w).slot ps ≅ (sea W N w').slot ps) := by
  subst p; subst q
  have k : (run N [] 0 f).IsInvertible :=
    (((h.invertedG (.rat _)).map _).map _).isInvertible_of_zero (add_zero _).le
  have := (dip_iso (qs:=ps) .nil k).nat
  exact ⟨asIso (dip .nil (run N [] 0 f)).nat⟩

/-- Insert a cancelling pair at cutoff a. -/
lemma ballast (light : W.b.Light) (x : W.I) (a : Tide W.b.u) (hw : W.Valid w) :
    ∃ w₀, W.Valid w₀ ∧ ∀ N ps, Nonempty
      ((sea W N w).slot ps ≅ (sea W N (pack x a w₀)).slot ps) := by
  let u := fun i => w i * Wrd.ins (Letter.minus Primary.tate) x (a i)
  have hu : W.Valid u :=
    hw.mul (.ins light W.allows (C.model.mem_alphabet _) _ a.lin)
  refine ⟨u,hu,fun N ps => ?_⟩
  let s : W.Stair := ⟨x,a,a,light,a.lin,a.lin,le_rfl⟩
  have z : s.cut.val = 0 :=
    (congrArg (oneLeg x)
      (show s.band.val = 0 from ClosedLeg.ext (funext fun i => Leg.band_self _))).trans
       (map_zero _)
  have b := braid (s.coat.valid hw) (valid_pack light x a.lin hu)
    (fun _ => (WW.Weave.assoc ..).symm.trans (.swap ..))
  have k := WX.exchange_peel s.coat hw
  rw [s.coat_fee,z,neg_zero,neg_zero] at k
  exact rig (k.symm.comp b) (zero_add _) (zero_add _) N ps

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
