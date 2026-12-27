module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Office
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Repeat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Peel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Dress.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Draft.Ready.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Affordable

/-! # Concentration and forward prices in the sharper model -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory P2 P3 P4 BSD.Bound Log SharedCat

open QSlot Limits
open scoped Cut

variable {α : Type} {b : Budget α} {C : Context} {P : Primary}
variable {c c' : α → ℝ} {B : α → AxBlock ℝ Unit}
variable (u : Bill C P b B () c) (v : Bill C P b B () c')
variable {d : OTb b.loose Unit} {s : Cut (Ctrl b.loose.u ℝ)}

namespace Bill

include u

lemma space : ∀ i, Roomy C (B i) 1 := fun i => (u.room i).of_le (by decide)

lemma lamp : Lamp b.loose u.dress.Y u.rent :=
  ⟨u.pmat, by rw [← u.margin_rent]; exact u.frame⟩

lemma pse_tear (d) {s t} (h : s ≤ t) :
    (u.sheet d t).PSE (u.sheet d s) (u.tear d h) := by
  have k : Restr u.ink.Y [iarch () t] [iarch () s] := by
    intro p hp; obtain rfl := List.mem_singleton.mp hp
    exact (killed _ List.mem_cons_self).mono (iarch_mono () h)
  exact ((u.ink.matchHom_res _ _ (u.cutBlank h) k).app d).pse
    (u.lamp_ink.snip (iarch_mono () h) _ _)

lemma ticket_iso (d) (sl : Slate c s.val) :
    ((u.dress.slot [iarch () s]).ward d).PIso (u.sheet d s)
      ((Γiso (u.exitIso s (slate_poly sl))).app d) :=
  ⟨(u.short s sl).1.app d, (u.short s sl).2.app d⟩

lemma short_post (hc : Concentrated u.dress.Y d)
    (sl : Slate c s.val) (len : d.width () + u.rent ≤ s.val) :
    (u.ward d).PSM (u.sheet d s) (u.post d s) := by
  have m := u.lamp.wire_mono hc (p := iarch () s) (by
    rw [iarch_eq, archMark_eq]; simp [unaryCut]; rwa [add_comm])
  exact ((u.dress.match_pi _ d).psm m).comp (u.ticket_iso d sl).psm

lemma ratio_small (sl : Slate c (d.width ())) (hw : 0 ≤ d.width ()) :
    Subquad b.loose.u (u.ratio d) := by
  obtain ⟨r,h⟩ := sl
  exact (Subquad.const _ r).of_le fun i => by
    rw [Draft.ratio, abs_of_nonneg (div_nonneg (hw i) (Real.exp_pos _).le)]
    exact ((div_le_iff₀ (Real.exp_pos _)).mpr (h i)).trans (le_abs_self _)

private lemma prefix_pse (h : Uniform d) (w : d.width () = u.rent) :
    (u.ward d).PSE (u.sheet d u.ticket) (u.post d u.ticket) := by
  let t := u.ticket + u.ticket
  obtain ⟨g⟩ := (u.ready_ticket u.space h w).receipt
    (u.ratio_small (u.slate.of_le w.le) (u.rent_nonneg.trans w.ge))
  have k : u.ticket ≤ t := le_self_add
  have ps := u.short_post (s := t) (u.lamp.conc w.ge) (u.slate.add u.slate)
    (add_le_add w.le le_rfl)
  have get := ps.paid_of_comp (g.paid t le_rfl)
  have pg := ((g.fare.pse (u.sheet d t)).comp (u.pse_tear d k)).congr
    (g.pre u.ticket k w.ge).symm
  have paid := (ps.paid.comp (u.pse_tear d k).paid).congr (u.post_tear d k)
  exact pg.of_comp get paid

theorem sharp_focus (h : Uniform d) (hw : 0 ≤ d.width ()) :
    Concentrated u.dress.Y d := by
  refine Lamp.uniform (r := u.ticket) u.lamp h hw fun y hy wy => ?_
  let e := (Γiso (u.exitIso u.ticket (slate_poly u.slate))).app y
  have ps := (u.prefix_pse hy wy).comp (u.ticket_iso y (s := u.ticket) u.slate).symm.pse
  rw [show u.post y u.ticket = (Γmap (π _ _)).app y ≫ e.hom from rfl,
    Category.assoc,Iso.symm_hom,Iso.hom_inv_id,Category.comp_id] at ps
  have := ps.split (u.dress.match_pi _ y) (u.lamp.pin_repr _ y)
  infer_instance

theorem narrow_post (h : Uniform d) (hw : 0 ≤ d.width ()) (sl : Slate c (d.width ())) (s) :
    (u.ward d).Paid (u.sheet d s) (u.post d s) := by
  let t : Cut (Ctrl b.loose.u ℝ) := ⟨_, add_nonneg hw u.rent_nonneg⟩
  have r : u.Ready d t :=
    ⟨u.space,h,u.focus u.space h hw,hw,add_le_add le_rfl u.charge_le_rent⟩
  obtain ⟨g⟩ := r.receipt (u.ratio_small sl hw)
  have ps := u.short_post (s := t) (u.sharp_focus h hw) (sl.add u.slate) le_rfl
  have pay (w : Cut (Ctrl b.loose.u ℝ)) (k : t ≤ w) :
      (u.ward d).Paid (u.sheet d w) (u.post d w) :=
    (g.fare.pse _).paid_of_comp (by rw [← g.ret,Category.assoc]; exact ps.paid.comp (g.paid w k))
  exact ((pay (t+s) le_self_add).comp (u.pse_tear d le_add_self).paid).congr (u.post_tear ..)

end Bill

/-! ## Extending price over markers at skew twists -/

private lemma step_square {D : Type 1} [Category.{0} D] [Preadditive D]
    {X : Sh Unit (OTb b Unit) (Obj D)} {p q r : List (Cut (OTb b Unit))}
    {d e} (h : d ≤ e)
    (g : Step X d p d q) (f : Step X e p e r) (k : Step X d q e r) (w : Restr X p q) :
    (Γmap (res _ _ _ w)).app d ≫ k.arrow =
      (Γ (QSlot X p)).map (homOfLE h) ≫ f.arrow := by
  have j : Step X d p e p := (Stamp.inc h).step
  have G : (Γmap (res _ _ _ w)).app d = g.arrow := by
    rw [Step.arrow,g.hom_eq_res]; rfl
  have H : (Γ (QSlot X p)).map (homOfLE h) = j.arrow := by
    rw [Step.arrow,j.hom_eq_map]; rfl
  rw [G,H]
  exact (g.arrow_trans k).trans (j.arrow_trans f).symm

namespace Bill

abbrev paidAt (s d) :=
  ((u.dress.slot [iarch () s]).ward d).Paid (u.sheet d s) ((Γmap (u.exit s)).app d)

private lemma slide (s : Cut (Ctrl b.loose.u ℝ)) (q : Cut (Ctrl b.loose.u Pole))
    (a : apart (heftPole _ (.infinite ratInf) s.val) q.val) {e}
    (h : d + (unaryCut () q).val = e) :
    u.paidAt s d ↔ u.paidAt s e := by
  let g : d ⟶ e := homOfLE ((le_add_of_nonneg_right (unaryCut () q).prop).trans h.le)
  have m : IsIso ((Γ (QSlot u.ink.Y [iarch () s])).map g) := by
    rw [iarch_eq,archMark_eq]
    exact u.lamp_ink.rise_disjoint _ q a h
  have n : IsIso ((Γ (QSlot u.dress.Y [iarch () s])).map g) := by
    rw [iarch_eq,archMark_eq]
    exact u.lamp.rise_disjoint _ q a h
  have x := ((u.roll s).match_rise g).psm (by infer_instance)
  have y := ((u.dress.slot [iarch () s]).match_rise g).pse (by infer_instance)
  constructor
  · intro k
    exact y.paid_of_comp (((show Ward.Paid .. from k).comp x.paid).congr
      ((Γmap (u.exit s)).naturality g).symm)
  · intro k
    exact x.paid_of_comp ((y.paid.comp k).congr ((Γmap (u.exit s)).naturality g))

private lemma trim (j : Cut (OTb b.loose Unit)) {t} (st : s ≤ t)
    (a : iarch () s + j ≤ iarch () t) (p : u.paidAt t (d+j)) :
    u.paidAt s d := by
  let e := d + j
  let k : d ⟶ e := homOfLE (le_add_of_nonneg_right j.2)
  let r := iarch () s + j
  have T : Stamp d [iarch () s] e [r] := (Stripe.tail (s := []) rfl rfl).fst
  have G : Stamp d [iarch () t] d [iarch () s] :=
    (Stamp.refl ..).cons (by simpa using (iarch_mono () st))
  have F : Stamp e [iarch () t] e [r] := (Stamp.refl ..).cons (by simpa using a)
  have h : Restr u.dress.Y [iarch () t] [iarch () s] := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact (killed _ List.mem_cons_self).mono (iarch_mono () st)
  apply (((u.dress.matchHom_res _ _ (u.cutX st) h).app d).pse
    (u.lamp.snip (iarch_mono () st) _ _)).paid_of_comp
  apply ((u.ink.match_step T.step T.step).psm (u.lamp_ink.tail rfl rfl _)).paid_of_comp
  have m := ((u.dress.slot [iarch () t]).match_rise k).paid.comp p
  apply (m.comp (u.ink.match_step F.step F.step).paid).congr
  symm
  rw [← NatTrans.comp_app,← Γmap_comp,← u.exit_res st,Γmap_comp,NatTrans.comp_app,
    Category.assoc]
  rw [(Γmap (u.exit t)).naturality k,Category.assoc]
  exact congrArg ((Γmap (u.exit t)).app d ≫ ·)
    (step_square k.le G.step F.step T.step (u.cutBlank st))

lemma exit_test (s)
    (wide : ∀ d, Uniform d → u.rent ≤ d.width () →
      ∀ t, (u.ward d).Paid (u.sheet d t) (u.post d t)) :
    (u.dress.slot [iarch () s]).PaidHom (u.roll s) (u.exit s) := by
  apply Dress.paidHom_high (u.pmat.qslot (u.lamp.regular _))
    (u.ink_pmat.qslot (u.lamp_ink.regular _))
  apply Filter.Eventually.of_forall
  intro d
  obtain ⟨t,st,j,a,go⟩ := Porch.roof d s
  obtain ⟨y,hy,wy,g,h,e,b,c⟩ := go (u.rent + t.val)
  apply u.trim (unaryCut () j) st a
  apply (u.slide t g b e).mpr
  apply (u.slide t h c rfl).mp
  have mw : u.rent ≤ (y - iarch () t).width () := by
    rw [iarch_eq,archMark_eq]
    simpa [unaryCut] using le_sub_iff_add_le.mpr wy.ge
  exact ((u.dress.match_pi [iarch () t] y).pse
    (u.lamp.wire_epi (u.lamp.conc mw))).paid_of_comp
      (wide y hy (by rw [wy]; exact le_add_of_nonneg_right t.2) t)

end Bill

/-! ## Forward unary prices -/
variable {d : OTb b.loose Unit} {s : Cut (Ctrl b.loose.u ℝ)}

private lemma fan_test {f : Fringe b.loose} {A N} (w : f.Fan () A N d) (hw : u.Wide A)
    {Z} (z : Ward (booth C.R b B) Z) (g : u.Wire d ⟶ Z)
    (hp : ((u.pull f.drop).ward N).Paid (z.pull f.drop)
      (u.row w ≫ (Obj.change (VP.reindex f.drop)).map g)) :
    (u.ward d).Paid z g := by
  exact (u.fan w hw).test hp

section
variable (v : Draft C P b B () c)

private lemma coat_blank {β : Type} (q : β → α) :
    v.ink.Coat (haul C.R b B q) (v.pull q).ink (v.blankPullTxn q) := by
  exact v.ink_coat q

private lemma pull_sheet {β : Type} (q : β → α) (d s) :
    ((v.sheet d s).pull q).PIso
      ((v.pull q).sheet (d.reindex q (.refl _)) (copy q s)) ((v.rollTxn q s).app d) :=
  ((coat_blank v q).slot (Twist.reindexMap_rays q (.refl _))
    v.ink_pmat (v.pull q).ink_pmat (v.lamp_ink.regular _) ((v.pull q).lamp_ink.regular _)
    (fun _ => .rfl) ((v.blankPullTxn q).natRel_π _)).app d

private lemma post_nat (s) (e) (h : d ⟶ e) :
    (Γ v.X).map h ≫ v.post e s =
      v.post d s ≫ (Γ (v.Roll s)).map h := by
  simp [Draft.post]

end


namespace Bill

/-- Cover with widths from the threshold through one cutoff more. -/
private lemma narrow (wide : u.rent ≤ d.width ()) :
    ∃ f : Fringe b.loose, ∃ A N, f.Fan () A N d ∧ u.Wide A ∧
      (u.pull f.drop).rent ≤ N.width () ∧ Slate (c ∘ f.drop) (N.width ()) := by
  obtain ⟨f,A,N,w,e,h⟩ := Fringe.exists_fan wide u.hc
  refine ⟨f,A,N,w,(u.wide.mpr e.ge), ?_⟩
  rw [w.widthN, e]
  have k : Slate c f.depth := ⟨1,fun i => by simpa using h i⟩
  exact ⟨f.dup.monotone' (show u.rent ≤ _ from le_add_of_nonneg_right f.depth_nonneg),
    (u.slate.add k).reindex f.drop f.lin⟩

private lemma wide_post (hu : Uniform d) (hw : u.rent ≤ d.width ()) (s) :
    (u.ward d).Paid (u.sheet d s) (u.post d s) := by
  obtain ⟨f,A,N,w,a,n,sl⟩ := u.narrow hw
  let i := u.pull f.drop
  have narrow := i.narrow_post (hu.fan w) (i.rent_nonneg.trans n) sl (copy _ s)
  apply fan_test u w a
  apply (pull_sheet u.toDraft f.drop d s).psm.paid_of_comp
  unfold row
  rw [Category.assoc,Category.assoc]
  erw [u.pullPost f.drop s d]
  erw [Iso.inv_hom_id_assoc,post_nat i.toDraft _ _ (homOfLE w.ND)]
  exact narrow.comp ((i.roll _).match_rise _).paid

theorem paid_exit (s) :
    (u.dress.slot [iarch () s]).PaidHom (u.roll s) (u.exit s) :=
  u.exit_test s fun _ => u.wide_post

theorem paid_post (d s) : (u.ward d).Paid (u.sheet d s) (u.post d s) :=
  (u.dress.match_pi _ d).paid.comp ((u.paid_exit s).app d)

lemma rent_le (h : c ≤ c') : u.rent ≤ v.rent :=
  fun i => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h i)) (fee_pos ..).le

private lemma narrow_jump (h : c ≤ c') (hw : v.rent ≤ d.width ())
    (sl : Slate c' (d.width ())) :
    (u.ward d).Paid (v.ward d) ((Γmap (u.jump v)).app d) := by
  let s : Cut (Ctrl b.loose.u ℝ) :=
    ⟨_,add_nonneg (v.rent_nonneg.trans hw) v.rent_nonneg⟩
  apply (v.short_post (s := s) (v.lamp.conc hw) (sl.add v.slate) le_rfl).paid_of_comp
  rw [u.jump_post v h]
  exact u.paid_post _ _

theorem paid_jump (h : c ≤ c') : u.dress.PaidHom v.dress (u.jump v) := by
  apply Dress.paidHom_high u.pmat v.pmat
  filter_upwards [(atlas (Ctrl b.loose.u Pole)).wideWith_high v.margin] with d hw
  obtain ⟨f,A,N,w,a,n,sl⟩ := v.narrow (v.wide.mp hw)
  let i := u.pull f.drop
  let j := v.pull f.drop
  have narrow := i.narrow_jump j (fun _ => h _) n sl
  apply fan_test u w (u.wide.mpr ((u.rent_le v h).trans (v.wide.mp a)))
  apply ((v.coat f.drop).app d).psm.paid_of_comp
  unfold row
  rw [Category.assoc,Category.assoc]
  erw [u.pullJump v h f.drop d, Iso.inv_hom_id_assoc,
    (Γmap (i.jump j)).naturality (homOfLE w.ND)]
  exact narrow.comp (j.dress.match_rise _).paid

end Bill

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
