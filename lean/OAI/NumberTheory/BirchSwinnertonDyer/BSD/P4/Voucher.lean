module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Loop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sliced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.LoopRatio

/-!
# Descending a scaled left inverse

Suppose we want to invert on a slot at some twist. Move to a
joint slot, with a further twist increase. Suppose that this
detects sections. Suppose on that slot we have another lifted
move (now allowing fee) which sensors witness to reverse the
original up to toll. Then get toll-scaled left inverse;
indeed two-sided if at those sensors it must be.

Applied to the two-leg return. Includes its edge detection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound Log

variable {I α : Type} {R : Realization} [R.World] {b : Budget α}
variable {B : α → AxBlock ℝ I}

namespace Rig

variable {X Y U V Z : Seen R b B}
variable {x : Rig (saw ..) X} {y : Rig (saw ..) Y} {u : Rig (saw ..) U}
variable {v : Rig (saw ..) V} {z : Rig (saw ..) Z}
variable {P : Sonde R b B → Prop}

lemma voucher (q : Toll b)
    (hit : Sonde.Hits P) (rx : x.Represented) (ry : y.Represented)
    (f : x.rep ⟶ y.rep) (g : u.rep ⟶ v.rep) (h : v.rep ⟶ z.rep)
    (i : x.rep ⟶ u.rep) (j : y.rep ⟶ v.rep) (k : u.rep ⟶ z.rep)
    (sq : f ≫ j = i ≫ g) (split : IsSplitMono (i ≫ k))
    (epi : ∀ s, P s → Epi (x.ap y f s))
    (ratio : ∀ s, P s → u.ap v g s ≫ v.ap z h s = q.val s.i • u.ap z k s) :
    q.center.onObj.Invertible f := by
  let r := retraction (i ≫ k)
  have e : x.ap u i ≫ u.ap z k ≫ z.ap x r = 𝟙 _ := by
    rw [← Category.assoc, ← ap_comp, ← ap_comp]
    simp [r,ap_id]
  apply invertible_of_left q hit ry epi (j ≫ h ≫ r)
  rw [← Category.assoc, sq, Category.assoc, ← Category.assoc g]
  apply jointly_ap hit rx rx
  intro s hs
  rw [ap_comp _ u,ap_comp u z,ap_comp u v,ap_toll,Toll.seen_app]
  change _ ≫ (u.ap v g s ≫ v.ap z h s) ≫ _ = _
  rw [ratio s hs, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact congrArg _ (congrFun e s)

end Rig

variable [Finite I] [LinearOrder I]
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D}

namespace Station.Has

variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (x i)}
variable {ps qs : List (Cut T)} {d a c : T} {P : Sonde R b B → Prop}

lemma voucher (q : Toll b)
    (hf : S.Has [] 0 f) (hx : S.Slot ps x) (hy : S.Slot ps y)
    (rx : (hx.rig a).Represented) (ry : (hy.rig a).Represented)
    (r : S.Restr ps qs) (hg : S.Has qs d g)
    (le : a ≤ c) (fee : a + d ≤ c)
    (up : Mono ((Γ (S.slot x ps)).map (homOfLE le)))
    (read : Mono ((Γmap (hg.tgt.res r)).app c))
    (hit : Sonde.Hits P)
    (epi : ∀ s, P s → Epi (hf.actSlot hx hy a s))
    (ratio : ∀ s, P s → hf.actSlot hg.tgt hg.src a s ≫ hg.arrow.app a c fee s =
        q.val s.i • Scan.up _ _ le s) :
    q.center.onObj.Invertible ((Γmap (QSlot.map ps (S.evalX0 f))).app a) := by
  refine Rig.voucher (u := hg.tgt.rig a) (v := hg.src.rig a) (z := hg.tgt.rig c)
    q hit rx ry _ ((Γmap (QSlot.map qs (S.evalX0 f))).app a)
    ((S.eval qs d g).Γ.app a c fee) ((Γmap (hg.tgt.res r)).app a)
    ((Γmap (hg.src.res r)).app a) ((Γ (S.slot x qs)).map (homOfLE le)) ?_ ?_ ?_ ?_
  · have e : QSlot.map ps (S.evalX0 f) ≫ hg.src.res r =
        hg.tgt.res r ≫ QSlot.map qs (S.evalX0 f) := by
      unfold Slot.res
      rw [← cancel_epi (QSlot.π _ ps)]
      simp
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Γmap_comp, ← Γmap_comp,e]
  · rw [← NatTrans.naturality]
    exact hg.tgt.scan.pm.splitMono rx _
  · rw [hf.ap_actSlot]; exact epi
  · rw [hf.ap_actSlot,hg.ap_app,hg.tgt.scan.ap_up]; exact ratio

end Station.Has
end BSD.P4

namespace BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {α I : Type} {b : Budget α}
variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}
namespace Loop

variable (u : Loop b I)
variable {w : α → Wrd I} (l : Load M b B w)

variable {P : Type*} [Category* P] [Preadditive P]
variable {δ : I → Ctrl b.u ℝ} {X : Sh I (OTb b I) (Obj P)}

/-- A pin on x; sections vanish whenever y runs negative. -/
lemma pin_void {x y : I} (ne : x ≠ y) (p : Cut (Ctrl b.u Pole))
    (hw : Paired δ X) (a : OTb b I)
    (h : ∀ i, a.width y i + δ y i ≤ -1) :
    IsZero ((Γ (QSlot X [unaryCut x p])).obj a) := by
  obtain ⟨c,bill,cost⟩ := Broad.cheap (b := b) (.const _ 0) a.seam y
  let n := SeamTuple.due Set.univ c
  let gain := n x + δ x + a.width x
  let budget := fun t : OTb b I => unitVec x gain - t.width - δ
  have fit : a.seam.Fits {x,y} (budget a) := by
    apply (bill.fits.subset (Set.subset_univ _)).mono
    rintro v (rfl|rfl)
    · simp [budget,gain,n]
    · simp [budget,ne.symm]
      apply cost.trans
      intro i
      have := h i
      simp at *
      linarith
  apply (hw.single _).Γ_zero (hw.frame.toInertia.lower_move
    (hw.frame.free_mark x p gain) (U := {x,y}) ?_) (by simp [ne])
  simp only [Corners.cons,Corners.nil]
  refine ⟨fit,?_⟩
  rw [Twist.seam_sub]
  change (_ - (Twist.unary ..).seam).Fits _ _
  rw [Twist.seam_unary, sub_zero]
  exact fit.mono (fun _ _ => sub_le_sub (sub_le_sub le_rfl
    (Twist.width_mono (sub_le_self _ (unaryCut x p).property) _)) le_rfl)

omit [M.Full] in
lemma restr :
    (M.station b B).Restr [u.pin u.x] u.joint :=
  (M.station b B).restr (List.subset_cons_of_subset _ (.refl _))

/-- Size to beat by outbound edge y-mass, for detecting the pin slot. -/
def Quota (a : OTb b I) (δ : I → Ctrl b.u ℝ) :=
  ∀ i, a.width u.y i + δ u.y i + 1 ≤ Real.exp (u.H i) * mass (rev Swoop.phi)

lemma detect (a : OTb b I) (hw : Paired δ X) (h : u.Quota a δ) :
    Mono ((Γmap (QSlot.π (QSlot X [u.pin u.x]) [u.E.cut])).app a) := by
  have k : QSlot.Regular X u.joint :=
    hw.frame.regular_contact hw.pm.toIsSheaf (u.E.contact u.E.x_mem (u.p.pole u.a))
  rw [joint] at k
  apply k.head.mono_sections
  refine pin_void u.ne (u.p.pole u.a) hw _ (fun i => ?_)

  have m : u.E.cut.val.width u.y = mass (rev u.E.e.val) := by
    simp [show u.y = u.E.y from rfl,Track.cut,Twist.width_pair u.E.ne,u.E.ne.symm]
  rw [Twist.width_sub,Pi.sub_apply,m]
  change _ - mass (rev (u.pt i).E.val) + _ ≤ _
  rw [(u.pt i).mass_E]
  change _ - Real.exp (u.H i) * _ + _ ≤ _
  linarith [h i]

omit [M.Full] in
lemma read (a : OTb b I) (hw : M.Valid b B w) (h : u.Quota a hw.margin) :
    Mono ((Γmap ((u.slot hw).res u.restr)).app (a + u.fee.val)) := by
  erw [Station.Slot.res, QSlot.res_cons_pi _ _ u.E.cut]
  apply u.detect _ (M.paired hw)
  intro i
  have e : u.fee.val.width u.y = 0 := by simp [fee,arch,u.ne.symm]
  rw [Twist.width_add,Pi.add_apply,e,add_zero]
  exact h i

omit [M.Full] in
lemma mono_fee (hw : M.Valid b B w) (a d : OTb b I) (le : a ≤ d) (e : a = d - u.fee.val) :
    Mono ((Γ ((M.station b B).slot w [u.pin u.x])).map (homOfLE le)) := by
  subst a
  have ac : SlotAcyclic (RΓ (M.X b B w)) [u.pin u.x, u.fee] := by
    exact (M.frame hw).cr u.x (RefinesPole.apart_pinCutCtrl Pole
      (fun i => by simp [PinPrime.place,PinSite.arch]) u.p.place_bound
      (PinSite.arch b.u).size u.a u.span)
  have hz := (M.single hw _).reg.iso_of_mem (M.isPMat hw).toIsSheaf
    List.mem_cons_self ac d
  exact inferInstanceAs (Mono ((sections I _).map (QSlot.inc _ _ _)))

lemma redeem (a : OTb b I)
    (h : u.Quota a (show M.Valid b B (u.src u.x w) from (u.source u.x l).valid).margin)
    (hx : ((u.source u.x l).rig a).Represented) (hy : ((u.target u.x l).rig a).Represented) :
    (u.toll l.light).center.onObj.Invertible ((Γmap (u.inc u.x l)).app a) := by
  have le : a ≤ a + u.fee.val := le_add_of_nonneg_right u.fee.property
  refine (u.has u.x l).voucher _ (u.source u.x l) (u.target u.x l) hx hy u.restr (u.hasBack l)
    le le_rfl (u.mono_fee (u.source u.x l).valid _ _ le (by simp)) (u.read _ (u.source u.x l).valid h) u.p.hits_ne ?_
    (fun s ne => u.ratio_impl l s ne le le_rfl)
  intro s ne
  have hi : IsIso ((u.has u.x l).actSlot (u.source u.x l) (u.target u.x l) a s) :=
    u.p.iso_act _ _ _ _ (a := .plus .tate) u.le _ _ _ a ne
  infer_instance

end Loop

namespace Pass

open Real

private lemma tall {v : α → ℝ} (hv : ExpLin b.u v) {r : ℝ} (hr : 0 < r) :
    ∃ H, Lin b.u H ∧ ∀ i, v i ≤ exp (H i) * r := by
  obtain ⟨C,_,h⟩ := (hv.div_const r).bound
  exact ⟨_, ((Lin.const _ _).add (Lin.refl b.u).abs).const_mul C,
    fun i => (div_le_iff₀ hr).mp ((le_abs_self _).trans (h i))⟩

theorem two_axes (f : Pass b) {x y : I} (ne : x ≠ y) {w} (l : Load M b B w) :
    (f.toll l.light).sh.Invertible (f.inc x l) := by
  apply Toll.invertible_high _ (f.nz _) (f.source x l).scan.pm (f.target x l).scan.pm
  filter_upwards [(f.source x l).scan.represented_high,(f.target x l).scan.represented_high]
    with a hx hy
  have hw : M.Valid b B (f.src x w) := (f.source x l).valid
  obtain ⟨H,lh,h⟩ := tall (((a.width y).expLin.add
    (hw.margin y).expLin).add (.const _ 1)) Swoop.mass_phi
  exact Loop.redeem ⟨f,x,y,ne,H,lh⟩ l a h hx hy

end Pass
end BSD.P4.Haul

end OAI.NumberTheory.BirchSwinnertonDyer
