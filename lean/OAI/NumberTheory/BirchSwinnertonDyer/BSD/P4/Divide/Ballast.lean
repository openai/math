module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Comb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Bearing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Mass and detection

Use vanishing after subtracting teeth mass at y. With the
very late tail, sections at the total pattern lift to bare sections
(vanishing by subtracting the total, counting both axes). And,
with x marked, individual tooth restrictions jointly detect sections.
-/

section
variable {J : Type} {A B : Type*} [Category* A] [Category* B]
    {X : A} {Y : J → A} {f : ∀ j, X ⟶ Y j}

def Sees (f : ∀ j, X ⟶ Y j) : Prop :=
  ∀ ⦃M⦄ (a b : M ⟶ X), (∀ j, a ≫ f j = b ≫ f j) → a = b

lemma Sees.before (s : Sees f) {W} (h : W ⟶ X) [Mono h] :
    Sees (fun j => h ≫ f j) := by
  intro M a b t
  exact (cancel_mono h).mp (s _ _ (fun j => by rw [Category.assoc,Category.assoc,t]))

lemma Sees.after (s : Sees f) {Z : J → A} (h : ∀ j, Y j ⟶ Z j) [∀ j, Mono (h j)] :
    Sees (fun j => f j ≫ h j) := by
  intro M a b t
  exact s _ _ (fun j => by rw [← cancel_mono (h j),Category.assoc,Category.assoc,t])

variable [Abelian A] [Abelian B] [Fintype J]
attribute [local instance] Abelian.hasFiniteBiproducts

lemma Sees.mono (s : Sees f) : Mono (biproduct.lift f) :=
  ⟨fun a b e => s a b (fun j => by
    simpa using congrArg (· ≫ biproduct.π Y j) e)⟩

lemma lift_sum (f : ∀ j, X ⟶ Y j) :
    biproduct.lift f = ∑ j, f j ≫ biproduct.ι _ j := by
  rw [← Category.comp_id (biproduct.lift f),← biproduct.total,Preadditive.comp_sum]
  simp

lemma Sees.map (s : Sees f) (F : A ⥤ B) [F.PreservesMonomorphisms] [F.Additive] :
    Sees (fun j => F.map (f j)) := by
  intro M a b h
  have := s.mono
  rw [← cancel_mono (F.map (biproduct.lift f)),lift_sum,F.map_sum,
    Preadditive.comp_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [F.map_comp, ← Category.assoc,h,Category.assoc])

variable {I T : Type*} [Finite I] [Preorder T]
    {X : Sh I T A} {Y : J → Sh I T A}

lemma Sees.push (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    {f : ∀ j, X ⟶ Y j} {d}
    (s : Sees (fun j => send (f j) d)) :
    Sees (fun j => send ((Sh.push F).map (f j)) d) := by
  simp_rw [send,pushed_Γmap]
  have t : ∀ j, Mono (X:=F.obj _) ((Sh.Γpush F (Y j)).hom.app d) :=
    fun j => inferInstanceAs (Mono ((Sh.Γpush F (Y j)).hom.app d))
  have : Mono (Y:=F.obj _) ((Sh.Γpush F X).inv.app d) :=
    inferInstanceAs (Mono ((Sh.Γpush F X).inv.app d))
  exact ((s.map F).after (fun j => (Sh.Γpush F (Y j)).hom.app d)).before _

lemma Sees.deck_push [AddCommGroup T] [IsOrderedAddMonoid T]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {D : Deck T (Chart I ⥤ A)}
    {ps : List (Cut T)} {qs : J → List (Cut T)}
    {e : ∀ j, Press ps (qs j)} {d}
    (s : Sees (fun j => send (D.drop (e j)) d)) :
    Sees (fun j => send ((D.push F).drop (e j)) d) :=
  s.push F

end

section
variable {I T A : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {J : Type} {X : Sh I T A} {p : J → Cut T}
    (r : ∀ j, Reg X (p j))
    (sep : ∀ i j, i ≠ j → Reg (QSlot X [p j]) (p i))

include r sep

private lemma vanish (s : Finset J) {d : T}
    (low : IsZero ((Γ X).obj (d - ∑ j ∈ s, (p j).val)))
    {M : A} (f : M ⟶ (Γ X).obj d)
    (zero : ∀ j ∈ s, f ≫ send (QSlot.π X [p j]) d = 0) : f = 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.sum_empty,sub_zero] at low
    exact low.eq_of_tgt ..
  | @insert i s h ih =>
    rw [Finset.sum_insert h,← sub_sub] at low
    have t := (r i).exact_sections d
    have m := (r i).sections d
    let g := t.lift f (zero i (Finset.mem_insert_self ..))
    have gf : g ≫ inc (Γ X) (p i) d = f := t.lift_f ..
    rw [← gf,ih low g, zero_comp]
    intro j hj
    have := (sep i j (by rintro rfl; exact h hj)).sections d
    rw [← cancel_mono (inc _ (p i) d), Category.assoc,
      ← send_naturality, ← Category.assoc,gf, zero j (Finset.mem_insert_of_mem hj),
      zero_comp]

lemma sees_π [Fintype J] {d : T}
    (low : IsZero ((Γ X).obj (d - ∑ j, (p j).val))) :
    Sees (fun j => send (QSlot.π X [p j]) d) := by
  intro M a b h
  apply sub_eq_zero.mp
  refine vanish r sep _ low _ (fun j _ => ?_)
  rw [Preadditive.sub_comp,h,sub_self]


omit r sep in
lemma sees_drop [Fintype J] {d : T} {ps : List (Cut T)}
    (r : ∀ j, Reg (QSlot X ps) (p j))
    (sep : ∀ i j, i ≠ j → Reg (QSlot X (p j::ps)) (p i))
    (low : IsZero ((Γ (QSlot X ps)).obj (d - ∑ j, (p j).val))) :
    Sees (fun j => send ((Deck.plain X).drop (Press.more (p:=p j) (ps:=ps))) d) := by
  intro M a b h
  refine sees_π r sep low a b (fun j => ?_)
  have e : (Deck.plain X).drop (Press.more (p:=p j) (ps:=ps)) =
      QSlot.π (QSlot X ps) [p j] := QSlot.res_cons_pi ..
  dsimp only
  rw [←e]; exact h j

end

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

lemma Comb.apart {α : Type} {u : α → ℝ} (c : Comb u) {j k} (h : j ≠ k) :
    apart (c.edge j).val (c.edge k).val := by
  intro i z
  by_contra! d
  obtain ⟨lo,hi⟩ := c.times j i (Seam.mem_times
    (lt_of_le_of_ne ((c.edge j).prop i z) d.1.symm))
  obtain ⟨lo',hi'⟩ := c.times k i (Seam.mem_times
    (lt_of_le_of_ne ((c.edge k).prop i z) d.2.symm))
  exact (c.tooth_gap h i).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

namespace Voyage
variable {v : Voyage W} {a b : Tide W.b.u} {c : Comb W.b.u}
    {d : W.T}

private lemma rule_unit (hw : W.Valid w)
    {p q g : Cut (Twist W.I W.P W.S)}
    (rule : FrameRule p q g) {ps : List (Cut W.T)}
    (base : UnitCut (QSlot (W.XQ w) ps) (plainCut g)) :
    UnitCut (QSlot (W.XQ w) ((plainCut q)::ps)) (plainCut p) := by
  have pm := (W.isPMatG (.rat _) hw).toIsSheaf
  have sl := (W.frameG (.rat _) hw).sliced
  have r := pm.regular (sl.clean_guard rule)
  have m := pm.killed_qslot r (sl.guarded rule).2
  exact (base.res (Press.more.restrict _)).of_slides
    ((Sat.Slides.of_killed r.head m).descend (Press.head.restrict _))

lemma earth_unit (v : Voyage W) (hw : W.Valid w) {z} (pin : White z) :
    UnitCut (QSlot (W.XQ w) v.rim) (pinCut v.root z) := by
  refine apart_unit hw _ ?_
  rintro i (x|x)
  · exact .inl (v.mark.anchor i x)
  · exact .inr (pin i x)

lemma lane_separate (m : Lane W) (hw : W.Valid w)
    {p q : Edge W.b.u} (hp : Seam.Short W.b.u p.val.val)
    (hq : Seam.Short W.b.u q.val.val) (k : apart p.val q.val)
    {ps : List (Cut W.T)}
    (f : ∀ z, White z → UnitCut (QSlot (W.XQ w) ps) (pinCut m.x z)) :
    UnitCut (QSlot (W.XQ w) (m.e q :: ps)) (m.e p) := by
  obtain ⟨z,t⟩ := RefinesPole.exists_costEdges_ctrl Pole hp hq k
  exact rule_unit hw (FrameRule.costEdges m.ne hp hq k t)
    (f z (fun i => ((Seam.costEdges_pole ..).mp (t i)).pin))

lemma Out.separate (o : v.Out) (hw : W.Valid w)
    {p q : Edge W.b.u} (hp : Seam.Short W.b.u p.val.val)
    (hq : Seam.Short W.b.u q.val.val) (k : apart p.val q.val) :
    UnitCut (QSlot (W.XQ w) (v.e q :: v.rim)) (v.e p) :=
  lane_separate v.toLane hw hp hq k (fun _ white => o ▸ v.earth_unit hw white)

variable (v b d)

/-- Required teeth cash on y. -/
abbrev need : Ctrl W.b.u ℝ :=
  W.margins (v.okY b) d.leg v.y + d.twist.width v.y + Ctrl.const _ 1

lemma y_slack {p : Edge W.b.u} (h : v.need b d ≤ mass p.val) :
    let t := d - (v.e p).val
    W.margins (v.okY b) t.leg v.y + Ctrl.const _ 1 ≤ -t.twist.width v.y := by
  intro t
  rw [show t.leg = d.leg from sub_zero _,
    show t.twist = d.twist - Twist.pair v.y v.x p.val from rfl,
    Twist.width_sub,Pi.sub_apply,Twist.width_pair v.ne,ite_eq_left rfl,neg_sub,
    le_sub_iff_add_le, add_right_comm]
  exact h

namespace Out
variable {v b d} (o : v.Out)
include o

lemma y_ne : v.y ≠ v.root := fun h => v.ne (h.trans o)

lemma sees_earth (hc : c.Usable a b) (h : v.need b d ≤ c.cash) :
    Sees (fun j => send ((earth W (v.Y b)).drop
      (Press.more (p:=v.e (c.edge j)) (ps:=v.rim))) d) := by
  refine sees_drop (fun j =>
    ((v.focus (hc.piece j).short).clean (v.okY b)).regular.head)
    (fun i j k => (o.separate (v.okY b) (hc.piece i).short (hc.piece j).short
      (c.apart k)).reg) ?_
  have e : (v.e c.teeth).val = ∑ j, (v.e (c.edge j)).val :=
    map_sum (Nonneg.coeAddMonoidHom.comp v.eHom.toAddMonoidHom) c.edge _
  rw [← e]
  exact Γ_zero_iff.mpr ((W.loose_ord _).lower_slack (v.okY b) v.rooted _
    (Away.nil.pin o.y_ne _) (by simp [o.y_ne])
    ⟨1,zero_lt_one,v.y_slack b d (h.trans c.cash_le)⟩)

lemma sees_sky (hc : c.Usable a b) (h : v.need b d ≤ c.cash) :
    Sees (fun j => send ((sky W (v.Y b)).drop
      (Press.more (p:=v.e (c.edge j)) (ps:=v.rim))) d) :=
  (o.sees_earth hc h).deck_push _

lemma sees_sea (N) (hc : c.Usable a b) (h : v.need b d ≤ c.cash) :
    Sees (fun j => send ((sea W N (v.Y b)).drop
      (Press.more (p:=v.e (c.edge j)) (ps:=v.rim))) d) :=
  (o.sees_sky hc h).deck_push _

end Out

/-! ### Buoy lifts -/

variable {v b d}
private lemma fits_pair {z : SeamTuple W.I W.S} {a b}
    (h : Allowance (z v.y v.x) a b) {d} (ha : a ≤ d v.y) (hb : b ≤ d v.x) :
    z.Fits {v.y,v.x} d := by
  let c := fun i j => if i = j then 0 else if i = v.y then a else b
  refine SeamTuple.Bill.fits_of_le (c:=c)
    (.mk_of_finite (Set.toFinite _) ?_) ?_
  · simp [c,v.ne,v.ne.symm,h]
    simpa using h.rev
  · have due i : SeamTuple.due {v.y,v.x} c i = c i v.y + c i v.x := by
      simpa [v.ne] using SeamTuple.due_finset {v.y,v.x} c i
    simp [due,c,v.ne,v.ne.symm,ha,hb]

private lemma spread {p : Edge W.b.u} (hp : v.need b d ≤ mass p.val) :
    ∀ᶠ k : Ctrl W.b.u ℝ in atTop,
      let x := d - (v.e (p+buoy k)).val
      (-x.twist).BigOn {v.y,v.x} (W.margins (v.okY b) x.leg) := by
  filter_upwards [floats (p.val - d.twist.seam v.y v.x)
    (d.twist.width v.x + W.margins (v.okY b) d.leg v.x)]
    with k ⟨a,e,h,ha,hb⟩
  intro x
  let r := p + buoy k
  have mr i : v.need b d i ≤ mass r.val i :=
    (hp i).trans (OrderHomClass.monotone mass (le_add_of_nonneg_right (buoy k).property) i)
  have xt : x.twist = d.twist - Twist.pair v.y v.x r.val := rfl
  rw [Twist.BigOn,Twist.width_neg]
  refine fits_pair (a:=a) (b:=e) ?_ ?_ ?_
  · rw [xt,neg_sub]
    simp only [Twist.seam_sub,Twist.seam_pair,SeamTuple.sub_apply,
      SeamTuple.pair_apply,ite_eq_right v.ne]
    rw [sub_add_eq_add_sub] at h
    exact h
  · exact le_sub_iff_add_le'.mpr
      (le_trans (add_le_add le_rfl (show a ≤ Ctrl.const _ 1 from ha))
        (v.y_slack b d mr))
  · rw [show x.leg = d.leg from sub_zero _,xt,Twist.width_sub,neg_sub,
      Pi.sub_apply,Pi.sub_apply,Twist.width_pair v.ne,
      ite_eq_right v.ne.symm,ite_eq_left rfl, sub_sub,le_sub_iff_add_le']
    exact hb.trans (OrderHomClass.monotone mass (OrderHomClass.monotone rev (le_add_of_nonneg_left p.property)))

lemma iso_sea {ps qs : List (Cut W.T)} {e : Press ps qs} (N)
    (h : IsIso ((earth W w).pass e d)) : IsIso ((sea W N w).pass e d) :=
  @isIso_of_mono_of_epi _ _ _ _ _ _ (mono_sea _ (by infer_instance))
    (epi_sea _ (by infer_instance))

lemma afloat (h : v.need b d ≤ c.cash) (p) (N) :
    ∀ᶠ k in atTop,
      IsIso (send ((sea W N (v.Y b)).drop
        (Press.nil (ps:=[v.e (∑ j, c.collection p k j)]))) d) := by
  have k : v.need b d ≤ mass (c.teeth + p).val :=
    (h.trans c.cash_le).trans (OrderHomClass.monotone mass (le_add_of_nonneg_right p.property))
  filter_upwards [spread k] with q m
  have low : ((RΓ (W.XQ (v.Y b))).obj
      (d - (v.e (c.teeth + p + buoy q)).val)).IsGE 2 := by
    have := (W.flex_ord (.rat _) (v.okY b)).lower m
    rw [Set.ncard_pair v.ne] at this
    exact this
  rw [c.collection_sum]
  apply iso_sea (e:=Press.nil)
  rw [Deck.pass,drop_more]
  exact (W.reg_edge (.rat _) (v.okY b) _ _ _).iso_sections
    (Γ_zero_iff.mpr (CochainComplex.isGE_of_ge _ 1 2 (by decide)))
    (CochainComplex.isZero_of_isGE _ 2 1)

/-! ### Enough cash at large b -/

def size (C : Context) : ℕ := ⌈(C.model.cost tplus + 1) / 0.006⌉₊

variable (v b d)

lemma need_add_x (z) :
    v.need b (d + (pinCut v.x z).val) = v.need b d := by
  have l : (d + (pinCut v.x z).val).leg = d.leg := add_zero _
  have t : (d + (pinCut v.x z).val).twist = d.twist + Twist.unary v.x z.val := rfl
  rw [need,l,t,Twist.width_add,Pi.add_apply,Twist.width_unary_ne v.ne,add_zero]

abbrev baseline : Ctrl W.b.u ℝ :=
  W.margins v.valid d.leg v.y + d.twist.width v.y + Ctrl.const _ 1

lemma need_eq (i) :
    v.need b d i = C.model.cost tplus * exp (b i) + v.baseline d i := by
  simp [need,baseline,WX.margins,Y,word,pack, WW.margin_mul, WW.margin_ins]
  ring

lemma plentiful (a) :
    ∀ᶠ b : Tide W.b.u in atTop,
      v.need b d ≤ (Comb.close a b (size C)).cash := by
  filter_upwards [eventually_ge_atTop (⟨_,(v.baseline d).expLin.ell⟩ : Tide W.b.u)]
    with b h i
  have low : v.baseline d i ≤ exp (b i) :=
    (show v.baseline d i ≤ exp (ell (v.baseline d i)) by
      rw [exp_ell]; linarith [le_abs_self (v.baseline d i)]).trans
        (exp_le_exp.mpr (h i))
  have e : C.model.cost tplus + 1 ≤ size C * 0.006 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.006)).mp (Nat.le_ceil _)
  rw [need_eq]
  exact (mul_le_mul_of_nonneg_right e (exp_nonneg _)).trans' (by rw [add_mul,one_mul]; gcongr)

end Voyage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
