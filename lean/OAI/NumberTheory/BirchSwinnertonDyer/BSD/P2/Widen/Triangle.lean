module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Measure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Absolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cancel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Hits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RuleShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestThin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.HighTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingTail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

@[expose] public section
noncomputable section

/-!
# Loss: Length-continuity of wide sections in a sensor
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Filter Subobject Twist WidthVol
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {I P S : Type*} [Finite I]
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [SeamSite S]
variable [Mass P ℝ] [Mass S ℝ]

variable {G : Rules (Twist I P S)} {V : WideTwist P S (0 : I → ℝ) ⥤ C}

variable (V) in
def Fill {d e : WideTwist P S (0 : I → ℝ)} (i : d ≤ e) : Subobject (V.obj e) :=
  imageSubobject (V.map (homOfLE i))

namespace Loss

variable {d d' e f u : WideTwist P S (0 : I → ℝ)}

lemma fill_push {C : Type*} [Category* C] [Abelian C] [Length C] {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Apart S] [Nulls S] [SeamSite S]
    [Mass P ℝ] [Mass S ℝ] {V : WideTwist P S (0 : I → ℝ) ⥤ C}
    {d e u : WideTwist P S (0 : I → ℝ)} (i : d ≤ e) (j : e ≤ u) :
    (Fill V i).push (V.map (homOfLE j)) = Fill V (i.trans j) := by
  rw [Fill, ← image_comp, ← V.map_comp]; rfl

lemma fill_le (l : d' ≤ d) (i : d ≤ u) :
    Fill V (l.trans i) ≤ Fill V i := by
  rw [← fill_push l i]
  exact (push_mono _ le_top).trans (push_top _).le

omit [SeamSite S] [Mass P ℝ] [Mass S ℝ] in
lemma size_fill [SeamSite S] [Mass P ℝ] [Mass S ℝ] {G : Rules (Twist I P S)}
    {V : WideTwist P S (0 : I → ℝ) ⥤ C} {d u : WideTwist P S (0 : I → ℝ)}
    (h : IsProjectiveFrame 0 0 G V) (i : d ≤ u) :
    size (Fill V i) = len (V.obj d) := by
  have := h.split (homOfLE i)
  exact rk_of_mono (V.map (homOfLE i))

variable (h : IsProjectiveFrame 0 0 G V)
include h

lemma dist_fill (l : d' ≤ d) (i : d ≤ u) :
    dirDist (Fill V i) (Fill V (l.trans i)) = len (V.obj d) - len (V.obj d') := by
  rw [dirDist,inf_eq_right.mpr (fill_le l i),size_fill h,size_fill h]

variable {a b : Cut (Twist I P S)} (t : Contact a b)
include t

structure Rect (a b : Cut (Twist I P S)) where
  d : WideTwist P S (0 : I → ℝ)
  e : WideTwist P S (0 : I → ℝ)
  f : WideTwist P S (0 : I → ℝ)
  u : WideTwist P S (0 : I → ℝ)
  left : d.1 + a.val = e.1
  right : d.1 + b.val = f.1
  both : e.1 + b.val = u.1

namespace Rect
variable (r : Rect a b)

omit h t in section
lemma de {I P S : Type*} [Finite I] [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [Apart P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Apart S] [Nulls S] [SeamSite S] [Mass P ℝ] [Mass S ℝ] {a b : Cut (Twist I P S)}
    (r : Rect a b) : r.d ≤ r.e := by
  change r.d.1 ≤ r.e.1; rw [← r.left]; exact le_add_of_nonneg_right a.2

lemma df {I P S : Type*} [Finite I] [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [Apart P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Apart S] [Nulls S] [SeamSite S] [Mass P ℝ] [Mass S ℝ] {a b : Cut (Twist I P S)}
    (r : Rect a b) : r.d ≤ r.f := by
  change r.d.1 ≤ r.f.1; rw [← r.right]; exact le_add_of_nonneg_right b.2

lemma eu {I P S : Type*} [Finite I] [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [Apart P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Apart S] [Nulls S] [SeamSite S] [Mass P ℝ] [Mass S ℝ] {a b : Cut (Twist I P S)}
    (r : Rect a b) : r.e ≤ r.u := by
  change r.e.1 ≤ r.u.1; rw [← r.both]; exact le_add_of_nonneg_right b.2

lemma fu {I P S : Type*} [Finite I] [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [Apart P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Apart S] [Nulls S] [SeamSite S] [Mass P ℝ] [Mass S ℝ] {a b : Cut (Twist I P S)}
    (r : Rect a b) : r.f ≤ r.u := by
  change r.f.1 ≤ r.u.1
  rw [← r.both, ← r.right, ← r.left, add_right_comm r.d.1 a.val]
  exact le_add_of_nonneg_right a.2
lemma du : r.d ≤ r.u := r.de.trans r.eu

lemma pull {C : Type*} [Category* C] [Abelian C] [Length C] {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Apart S] [Nulls S] [SeamSite S]
    [Mass P ℝ] [Mass S ℝ] {G : Rules (Twist I P S)} {V : WideTwist P S (0 : I → ℝ) ⥤ C}
    (h : IsProjectiveFrame 0 0 G V) {a b : Cut (Twist I P S)} (t : Contact a b)
    (r : Rect a b) : IsPullback (V.map (homOfLE r.de)) (V.map (homOfLE r.df))
    (V.map (homOfLE r.eu)) (V.map (homOfLE r.fu)) :=
  (h.pullback (fun _ h => h.cartSq_H0 t) r.left r.right r.both _ _ _ _).isPullback
end

lemma inf_fill :
    Fill V r.eu ⊓ Fill V r.fu = Fill V r.du := by
  rw [← fill_push r.de r.eu, Fill, ← push_pull]
  have j := push_pull_of_isPullback (r.pull h t).flip ⊤
  rw [pull_top,push_top,push_top] at j
  rw [Fill, ← j]; rfl

lemma inf_fill' (i : r.u ≤ u) :
    Fill V (r.eu.trans i) ⊓ Fill V (r.fu.trans i) = Fill V (r.du.trans i) := by
  have := h.split (homOfLE i)
  rw [← fill_push r.eu i, ← fill_push r.fu i, ← push_inf, inf_fill h t, fill_push]

lemma bound (s : Rect a b) (j : s.d ≤ r.d) :
    len (V.obj r.d) - len (V.obj s.d) ≤ len (V.obj r.e) - len (V.obj s.e) +
      (len (V.obj r.f) - len (V.obj s.f)) := by
  change s.d.1 ≤ r.d.1 at j
  have i : s.e ≤ r.e := show s.e.1 ≤ r.e.1 by simpa [r.left,s.left] using add_le_add_left j a.val
  have k : s.f ≤ r.f := show s.f.1 ≤ r.f.1 by simpa [r.right,s.right] using add_le_add_left j b.val
  have l : s.u ≤ r.u := show s.u.1 ≤ r.u.1 by
    simpa [r.both,s.both] using add_le_add_left (show s.e.1 ≤ r.e.1 from i) b.val
  rw [← dist_fill h (show s.d ≤ r.d from j) r.du, ← dist_fill h i r.eu,
    ← dist_fill h k r.fu, ← r.inf_fill h t, ← s.inf_fill' h t l]
  exact dirDist_inf_le ..

end Rect
end Loss

variable (V) in
def OnNull : Prop :=
  ∃ r : ℝ, ∀ {D : Twist I P S} (d : D.Wide), D.Null →
    len (V.obj ⟨D,d⟩) = vol r D.width

/-- Null pad, costs bounded also by one for convenience. -/
structure Pad (v : Cut (Twist I P S)) (δ : ℝ) : Prop where
  null : v.val.Null
  small (i : I) : v.val.width i ≤ δ
  one : v.val.width ≤ 1

namespace Loss
variable {D : Twist I P S}

abbrev up (d : D.WideWith 1) : WideTwist P S (0 : I → ℝ) :=
  ⟨_,d.mono zero_le_one⟩

variable {v : Cut (Twist I P S)} {δ : ℝ}

lemma pad_wide {I P S : Type*} [Finite I] [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] [Apart S] [Nulls S] [SeamSite S] [Mass P ℝ]
    [Mass S ℝ] {D : Twist I P S} {v : Cut (Twist I P S)} {δ : ℝ}
    (d : D.WideWith 1) (h : Pad v δ) : (D - v.val).Wide := by
  apply d.big.change
  · intro i _ j _
    simpa [sub_right_comm] using (nulls S).neg_mem (h.null i j)
  intro i _
  rw [width_sub, Pi.sub_apply,Pi.zero_apply, sub_zero]
  exact sub_le_sub_left (h.one i) _

abbrev dn (d : D.WideWith 1) (h : Pad v δ) : WideTwist P S (0 : I → ℝ) :=
  ⟨_,pad_wide d h⟩

lemma mono {I P S : Type*} [Finite I] [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] [Apart S] [Nulls S] [SeamSite S] [Mass P ℝ]
    [Mass S ℝ] {v : Cut (Twist I P S)} {δ : ℝ} (h : Pad v δ) {t} (le : δ ≤ t) : Pad v t :=
  ⟨h.null, fun i => (h.small i).trans le, h.one⟩

variable (V) in
def Quiet (d : D.WideWith 1) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v (h : Pad v δ),
    len (V.obj (up d)) - len (V.obj (dn d h)) ≤ ε

lemma quiet_null (k : OnNull V) (d : D.WideWith 1) (n : D.Null) : Quiet V d := by
  obtain ⟨r,k⟩ := k
  intro ε pos
  cases nonempty_fintype I
  have cont : Continuous (vol (I := I) r) := by
    unfold vol
    simp_rw [finprod_eq_prod_of_fintype]
    fun_prop
  obtain ⟨δ,p,c⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := D.width)) ε pos
  refine ⟨δ/2, half_pos p, fun v h => ?_⟩
  unfold up dn
  rw [k _ n,k _ (n.sub h.null)]
  refine (le_abs_self _).trans ?_
  rw [← Real.dist_eq, dist_comm]
  refine (c ((dist_pi_lt_iff p).mpr fun i => ?_)).le
  rw [width_sub,Pi.sub_apply, dist_comm, Real.dist_eq, sub_sub_cancel,
    abs_of_nonneg (width_nonneg v.2 i)]
  exact (h.small i).trans_lt (half_lt_self p)

lemma step (k : IsProjectiveFrame 0 0 G V)
    {a b : Cut (Twist I P S)} (t : Contact a b)
    (d : D.WideWith 1) {e : (D+a.val).WideWith 1} {f : (D+b.val).WideWith 1}
    (g : (D+a.val+b.val).WideWith 1) (p : Quiet V e) (q : Quiet V f) :
    Quiet V d := by
  intro ε pos
  obtain ⟨x,xp,X⟩ := p _ (half_pos pos)
  obtain ⟨y,yp,Y⟩ := q _ (half_pos pos)
  refine ⟨min x y, lt_min xp yp, fun v h => ?_⟩
  let r : Rect a b := ⟨up d, up e, up f, up g, rfl, rfl, rfl⟩
  let s : Rect a b := ⟨dn d h, dn e h, dn f h, dn g h,
    sub_add_eq_add_sub .., sub_add_eq_add_sub .., sub_add_eq_add_sub ..⟩
  exact (r.bound k t s (sub_le_self D v.2)).trans
    ((add_le_add (X v (mono h (min_le_left ..))) (Y v (mono h (min_le_right ..)))).trans
      (add_halves ε).le)

lemma quiet (k : IsProjectiveFrame 0 0 G V) (n : OnNull V) (d : D.WideWith 1) :
    Quiet V d := by
  induction D,d using WideWith.cancel_induction with
  | null _ d h => exact quiet_null n d h
  | step D d i j hij _ a b s _ _ e f g p q =>
    exact step k (.separated (s:=a) (t:=b) hij s) d (e:=e) (f:=f) g p q

variable {e : WideTwist P S (0 : I → ℝ)}

lemma fill_limit (k : IsProjectiveFrame 0 0 G V) (n : OnNull V)
    (d : D.WideWith 1) (i : up d ≤ e) (U : Subobject (V.obj e))
    (z : ∀ δ : ℝ, 0 < δ → ∃ v, ∃ h : Pad v δ, ∀ m : dn d h ≤ e, Fill V m ≤ U) :
    Fill V i ≤ U := by
  rw [← dirDist_eq_zero]
  apply le_antisymm _ (dirDist_nonneg ..)
  refine le_of_forall_pos_le_add (fun ε pos => ?_)
  obtain ⟨δ,p,q⟩ := quiet k n d ε pos
  obtain ⟨v,h,l⟩ := z δ p
  have j : dn d h ≤ up d := sub_le_self D v.2
  rw [zero_add]
  refine (dirDist_mono le_rfl (l (j.trans i))).trans ?_
  rw [dist_fill k j i]; exact q v h

end Loss

def Robust {B : Type*} [Category* B] [Abelian B]
    (X : ChDiagram (Twist I P S) B) : Prop :=
  ∀ {a b g}, SlotNonneg X [a,b] →
    (∀ δ : ℝ, 0 < δ → ∃ v, Pad v δ ∧ IsGuard X [a,b] (g+v)) →
    IsGuard X [a,b] g

variable {B : Type*} [Category* B] [Abelian B]
variable {X : ChDiagram (Twist I P S) B} (F : C ⥤ B)
variable [F.Additive] [F.Faithful] [PreservesFiniteColimits F]

private lemma fill_guard {C : Type*} [Category* C] [Abelian C] [Length C] {I P S : Type*}
    [Finite I] [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Apart S]
    [Nulls S] [SeamSite S] [Mass P ℝ] [Mass S ℝ] {V : WideTwist P S (0 : I → ℝ) ⥤ C}
    {B : Type*} [Category* B] [Abelian B] {X : ChDiagram (Twist I P S) B} (F : C ⥤ B)
    [F.Additive] [F.Faithful] [PreservesFiniteColimits F]
    {a b g} (u : Outputs (V ⋙ F) X) (j : IsGuard X [a,b] g)
    {d : Twist I P S} (hd : d.Wide) (ha : (d-a.val).Wide) (hb : (d-b.val).Wide)
    (z : Thin X (d-a.val-b.val))
    {e : WideTwist P S (0 : I → ℝ)} (l : e ≤ ⟨_,hd⟩)
    (eq : d-g.val = e.val) :
    Fill V l ≤ part V hd a ha ⊔ part V hd b hb := by
  obtain ⟨_,p⟩ := e
  cases eq
  exact (hit_iff_part F u hd ha hb p).mp (j.incidence d 0 (z 1 (by decide)))

open Loss

/-- Closedness of incidence in a sensor calculation. -/
lemma robust (k : IsProjectiveFrame 0 0 G V) (n : OnNull V)
    (u : Calculates (V ⋙ F) X) (A : Atlas P) :
    Robust X := by
  intro a b g nn h
  let r := A.rays I S
  have s := u.sound A
  apply (guard_iff_hits F u.toOutputs s nn (A.wideWith_high 0)).mpr
  filter_upwards [(high_sub r a.val).eventually ((high_sub r b.val).eventually s.high),
    (high_sub r g.val).eventually (A.wideWith_high 1)] with d z w hd ha hb hg
  have i : up w ≤ ⟨_,hd⟩ := sub_le_self d g.2
  refine fill_limit k n w i _ (fun δ p => ?_)
  obtain ⟨v,j,l⟩ := h δ p
  exact ⟨v,j,fun _ => fill_guard F u.toOutputs l hd ha hb (Thin.iff.mpr z)
    _ (sub_add_eq_sub_sub ..)⟩

end Widen
end BSD.P2

/-!
# Triangle: Triangles via detection
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Filter Twist Subobject
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type} [Finite I]

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {ρ : RayData I ℝ T} {X : ChDiagram T C}
variable {a b c p q g : Cut T}

/-- At a marking c of the common vertex. -/
lemma local_triangle (h : ρ.Sound X) (nn : SlotNonneg X [c,a,b]) (nab : SlotNonneg X [a,b])
    (l : IsGuard X [a,c] p) (r : IsGuard X [b,c] q) (u : IsGuard X [p,q] g) :
    IsGuard X [c,a,b] g := by
  let Y := H0 (KSlot X [a,b])
  let Z := H0 (KSlot X [c,a,b])
  let e := slotLES X [a,b] c
  let n : Y ⟶ Z := e.π 0
  let m := project X a b ≫ n
  apply h.guard nn
  filter_upwards [high_cover h a b,(high_sub ρ c.val).eventually (h.slot nab).high,
    (high_plus ρ g.val).eventually (((hit_of_guard h l).and (hit_of_guard h r)).and
      (hit_of_guard h u))] with d cov t hits
  have := cov.epi
  have : Epi (n.app d) := (e.les d).epi_g 0 ((Thin.iff.mpr t) 1 (by decide))
  have : Epi (m.app d) := epi_comp ..
  rw [← cancel_epi (m.app d), comp_zero]
  let z := d + g.val
  change m.app d ≫ Z.map (stepR ..) = _
  rw [← m.naturality,
    show stepR d g = eqToHom (add_sub_cancel_right ..).symm ≫ backStep z g from rfl,
    Functor.map_comp, assoc]
  have mc : (H0 X).map (backStep z c) ≫ m.app z = 0 := by
    unfold m
    erw [NatTrans.comp_app, (project X a b).naturality_assoc, ((e.les z).exact₂ 0).zero, comp_zero]
  rcases hits with ⟨⟨hl,hr⟩,hg⟩
  rw [hg.block _ (hl.block _ _ mc) (hr.block _ _ mc), comp_zero]
  · erw [NatTrans.comp_app, ← assoc, project_a, zero_comp]
  · erw [NatTrans.comp_app, ← assoc, project_b, zero_comp]

variable {Y : T ⥤ C}

lemma inc_zero (Y : T ⥤ C) (d) : incImage Y d 0 = ⊤ := by
  have : IsIso (backStep d 0) := (eqToIso (sub_zero d)).isIso_hom
  rw [incImage_eq]
  exact image_eq_top_iff.mpr inferInstance

lemma inc_add (h : CartSq Y p q) (d) :
    incImage Y d (p+q) = incImage Y d p ⊓ incImage Y d q := by
  let f := eqToHom (sub_right_comm d q.val p.val) ≫ backStep (d-p.val) q
  have t := push_pull_of_isPullback
    (h.at' (sub_add_cancel ..) (by rw [sub_right_comm,sub_add_cancel]) (sub_add_cancel ..)
      (backStep _ p) f (backStep d q) (backStep d p)).flip ⊤
  rw [pull_top] at t
  rw [← push_inc Y (sub_add_cancel ..) (backStep d q), incImage,t,push_pull,
    ← incImage_eq, inf_comm]
  rfl

lemma guard_detect (h : ρ.Sound X) {ps} (nn : SlotNonneg X ps)
    (z : ∀ d, incImage (H0 (KSlot X ps)) d g = ⊥) :
    IsGuard X ps g := by
  let Y := H0 (KSlot X ps)
  refine h.guard nn (Eventually.of_forall fun d => ?_)
  change Y.map (stepR ..) = _
  have k := z (d+g.val)
  rw [incImage_eq,image_eq_bot_iff] at k
  rw [show stepR d g = eqToHom (add_sub_cancel_right ..).symm ≫ backStep (d+g.val) g
      from rfl,Y.map_comp,k,comp_zero]

end

variable {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P]
variable [LatticeApart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
variable {X : ChDiagram (Twist I P Seam) C}

namespace Triangle

variable (P) in
abbrev anchor {a : Pole} (n : 0 ≤ a) : Cut P := ⟨_, map_nonneg (ordinary P) n⟩

variable (P) in
lemma anchor_cells (r : TickRun) :
    Cells (fun i => anchor P (r.tick i).nonneg) (anchor P r.nonneg) where
  sum := by
    apply Subtype.ext
    erw [coe_cut_sum]
    exact (map_sum (ordinary P) (fun i => (r.tick i).pole) _).symm
  disj := fun _ _ h => RefinesPole.apart_ordinary ((Pole.apart_iff (Tick.nonneg _) (Tick.nonneg _)).mpr (r.disj h))

variable (h : IsFrame 0 0 CompactRule X) {i : I} {ps : List (Cut (Twist I P Seam))} {vs : List I}
variable {g : Cut (Twist I P Seam)}
include h

lemma detect (f : EdgeRooted (fun s => edge s.val) ps vs) (hi : i ∉ vs)
    (F : Level) {δ : ℝ} (pos : 0 < δ)
    (t : ∀ x : Tick, F ≤ x.cell.F → x.Thin δ →
      IsGuard X (unaryCut i (anchor P x.nonneg)::ps) g) :
    IsGuard X ps g := by
  apply guard_detect (h.sound (Classical.arbitrary _)) (h.forest .of_site f.forest).ge
  intro d
  obtain ⟨w,u⟩ := h.toInertia.eventual.root_zero (h.allows .of_site) f hi d
  obtain ⟨r,eq,_,fine⟩ := TickRun.exists_thin_after F pos 0 w.2
  let Y := H0 (KSlot X ps)
  let M (p : Cut P) := incImage Y d g ≤ incImage Y d (unaryCut i p)
  let p := anchor P r.nonneg
  suffices M p from eq_bot_iff.mpr (le_trans this (by
    have z : ((KSlot X ps).obj (d-(unaryCut i p).val)).IsGE 1 := by
      exact u p.val (by simp [p,RefinesPole.mass_ordinary,eq])
    have z' : IsZero (Y.obj (d-(unaryCut i p).val)) :=
      CochainComplex.isZero_of_isGE _ 1 0
    rw [incImage_eq, eq_bot_iff.symm,image_eq_bot_iff]
    exact z'.eq_of_src ..))
  refine (anchor_cells P r).fold (Q := M) ?_ ?_ (fun n =>
    (t _ (fine n).1.ge (fine n).2).image_cons d 0)
  · intro a b _ o x y
    have c : CartSq Y (unaryCut i a) (unaryCut i b) := SlotNonneg.cartSq_cons_clean
      (h.forest .of_site (f.unary hi a).forest).ge
      (SlotAcyclic.subperm (h.cr i o) (List.sublist_append_left ..).subperm).nonneg
    unfold M
    rw [show unaryCut (S:=Seam) i (a+b) = unaryCut i a + unaryCut i b from Subtype.ext (unary_add ..),inc_add c]
    exact le_inf x y
  · unfold M
    rw [show unaryCut (S:=Seam) i (0 : Cut P) = 0 from Subtype.ext (unary_zero ..),inc_zero]; exact le_top

lemma thick {j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {a b g : Cut Seam}
    (ha : edge a.val) (hb : edge b.val) (hg : edge g.val)
    (t : Triangles.triangle a.val b.val g.val) :
    ∃ s : Seam, ∃ hs : 0 ≤ s, ∀ ε : ℝ, ∀ hp : 0 < ε,
      IsGuard X [seamCut i j a, seamCut i k b]
        (seamCut j k g + seamCut j k ⟨_, smul_nonneg hp.le hs⟩) := by
  obtain ⟨s,hs,cs,T⟩ := Profile.Triangle.thin t ha hb g.val.smooth.continuous
  refine ⟨s,hs,fun ε hp => ?_⟩
  let v : Cut Seam := ⟨_, smul_nonneg hp.le hs⟩
  rw [← show seamCut (P:=P) j k (g+v) = seamCut j k g + seamCut j k v from
    Subtype.ext (pair_add ..)]
  obtain ⟨F,δ,pos,G⟩ := T ε hp
  have f : EdgeRooted (P:=P) (fun s => edge s.val)
      [seamCut i j a, seamCut i k b] [j,k] :=
    .center ij ik jk (ForestSite.rev_edge P ℝ ha) (ForestSite.rev_edge P ℝ hb)
  have hi : i ∉ [j,k] := by simp [ij,ik]
  apply detect h f hi F pos
  intro x xf xt
  obtain ⟨J,K,jp,kp,m,n,z⟩ := G x xf xt
  refine local_triangle (p := unaryCut j (anchor P jp)) (q := unaryCut k (anchor P kp))
    (h.sound (Classical.arbitrary _)) (h.forest .of_site (f.unary hi _).forest).ge
    (h.forest .of_site f.forest).ge
    (h.guard (.side ij ha ⟨_,_,rfl,rfl,x.nonneg,jp,m⟩))
    (h.guard (.side ik hb ⟨_,_,rfl,rfl,x.nonneg,kp,n⟩))
    (h.guard (.covers jk ?_ ⟨_,_,rfl,rfl,jp,kp,z⟩))
  exact Profile.Compact.add hg (cs.smul _)

end Triangle

namespace Finish
variable {i j : I}

lemma pad {I : Type} [Finite I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Apart P] [LatticeApart P] [Mass P ℝ] [Controls P]
    [HasOrdinary P] [RefinesPole P] {i j : I}
    (ij : i ≠ j) (s : Cut Seam) (sn : s.val ∈ nulls Seam)
    {δ : ℝ} (p : 0 < δ)
    (m : s.val.mu ≤ min δ 1) (n : s.val.nu ≤ min δ 1) :
    Pad (seamCut (P:=P) i j s) δ := by
  classical
  have l (k : I) : (seamCut (P:=P) i j s).val.width k ≤ min δ 1 := by
    erw [width_pair ij, Seam.mass_rev]
    split
    · exact m
    split
    · exact n
    positivity
  exact ⟨.pair i j sn,fun k => le_of_le_min_left (l k),fun k => le_of_le_min_right (l k)⟩

variable (h : IsFrame 0 0 CompactRule X) (r : Robust X)
include h r

lemma tail (ij : i ≠ j) {a : Cut Seam} {b c : Cut P} (q : costPin a.val b.val c.val) :
    IsGuard X [seamCut i j a,unaryCut i b] (unaryCut j c) := by
  have z := (h.contact (.seam ij a b)).ge
  refine r z (fun δ p => ?_)
  let T := a.val.tailTime (min δ 1)
  let x : Cut Seam := ⟨_,Seam.cut_nonneg a.2 T⟩
  have l : x ≤ a := Seam.cut_le a.2 T
  let y := Cut.diff l
  let s : Cut Seam := ⟨_,y.val.nullUpper_nonneg⟩
  have m : y.val.Small (min δ 1) := a.val.small_tail (by positivity) le_rfl
  refine ⟨_,pad ij s y.val.nullUpper_nulls p m.nullUpper_mu m.nullUpper_nu, ?_⟩
  have e : seamCut (P:=P) i j x + seamCut i j y = seamCut i j a :=
    (show _ = seamCut i j (x+y) from Subtype.ext (pair_add ..).symm).trans
      (congrArg _ (Cut.add_diff l))
  have m : seamCut (P:=P) i j y ≤ seamCut i j s := pair_mono i j y.val.le_nullUpper
  rw [← e] at z ⊢
  refine IsGuard.mono
    ((trim (h.sound (Classical.arbitrary _)) z).mpr
      (h.guard (.costPin ij (a.val.cut_compact T) ?_))) (add_le_add_right m _)
  obtain ⟨u,v,eu,ev,un,up,k⟩ := q
  exact ⟨_,_,eu,ev,un,up,k.weaken ((Rx.ofSeam_le_ofSeam ..).mpr l) le_rfl⟩

omit h r in
lemma reduce (s : Seam) {δ : ℝ} (p : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ (ε • s).mu ≤ δ ∧ (ε • s).nu ≤ δ := by
  let M := max (max s.mu s.nu) 1
  have h : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have l {x : ℝ} (e : x ≤ max s.mu s.nu) : δ / M * x ≤ δ := calc
    _ ≤ δ / M * M := by gcongr; exact e.trans (le_max_left ..)
    _ = δ := div_mul_cancel₀ _ h.ne'
  exact ⟨_, div_pos p h, (Profile.mu_smul ..).trans_le (l (le_max_left ..)),
    (Profile.nu_smul ..).trans_le (l (le_max_right ..))⟩

lemma upgrade : IsFrame 0 0 FrameRule X := by
  apply h.of_compact
  intro a b g u
  have z := (h.frame_rule_pair u).ge
  cases u with
  | costPin ij q => exact tail h r ij q
  | costEdges ij l m n t => exact h.guard (.costEdges ij l m n t)
  | covers ij l t => exact h.guard (.covers ij l t)
  | side ij l t => exact h.guard (.side ij l t)
  | @triangle i j k ij ik jk a b g ha hb hg t =>
    obtain ⟨s,hs,G⟩ := Triangle.thick h ij ik jk ha hb hg t
    refine r z (fun δ p => ?_)
    obtain ⟨ε,hε,m,n⟩ := reduce s.nullUpper (lt_min p zero_lt_one)
    let v : Cut Seam := ⟨_,smul_nonneg hε.le s.nullUpper_nonneg⟩
    refine ⟨_,pad jk v (Seam.smul_mem_nulls ε s.nullUpper_nulls) p m n,
      (G ε hε).mono (add_le_add_right ?_ _)⟩
    exact pair_mono j k (smul_le_smul_of_nonneg_left s.le_nullUpper hε.le)

end Finish
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
