module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill.Spindle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Dress.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Movie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Restore the relaxed model

The comparison on wide twists is obtained via badges. Use marker reading
on narrow wires, extend via fans to high wires and then via split monos
to all wide wires.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Restore

open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

section
variable {α I : Type} {R : Realization} [R.World]
    {b : Budget α} {B : α → AxBlock ℝ I}
    {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    {A A' : Obj (Shed R b B)} {X : Screen R α}

lemma resums (h : b.Batch δ) (x : Tag A X) (y : Tag A' X) :
    Rig.Resums (SensorPi.adj δ) x.test y.test (x.pull Sigma.fst).test (y.pull Sigma.fst).test := by
  rw [Badge.pull, Badge.pull, Badge.test_pullCore, Badge.test_pullCore]
  exact Rig.resums ((dawn R).sys.senseAdj h) _ _

omit [∀ i, DecidableEq (δ i)] in
lemma release_cover
    {x : Tag A X}
    {C : Obj (Shed R (b.comp (Sigma.fst (β := δ))) (fun j => B j.1))} {Z}
    {z : Tag C Z} {f}
    (h : Rig.Cover (SensorPi.adj δ) z.test (x.pull Sigma.fst).test f) :
    Rig.Cover (SensorPi.adj δ) z.releaseTag.test (x.releaseTag.pull Sigma.fst).test f := by
  obtain ⟨g, hg, e⟩ := h.section_
  rw [(x.agrees_release (Sigma.fst (β := δ))).test, Badge.releaseTag, Badge.releaseTag,
    Badge.test_pullCore, Badge.test_pullCore]
  exact ⟨h.lift.push _, g, hg.push _, e⟩

end

section
variable {M N : Type*} [Category* M] [Category* N] {F : M ⥤ N} {X Y : N}
    {x y : Rig F X}

lemma via_mono {v w : Rig F Y} {f}
    (mx : x.LSM v f) (my : y.LSM w f)
    (h : v.LIso w (.refl _)) : x.LIso y (.refl _) :=
  ⟨my.lift_of_comp (((mx.replace (Rig.lIso_refl _) h).lift).congr (Category.id_comp _).symm),
    mx.lift_of_comp (((my.replace (Rig.lIso_refl _) h.symm).lift).congr (Category.id_comp _).symm)⟩

variable {M' N' : Type*} [Category* M'] [Category* N'] {G : M' ⥤ N'}
    {p : N ⥤ N'} {t : N' ⥤ N} {a : BatchAdj p t}
    {u v : Rig G (p.obj X)} {Z} {z w : Rig G Z}

lemma via_cover {f}
    (s : Rig.Resums a x y u v) (r : Rig.Resums a y x v u)
    (cu : Rig.Cover a z u f) (cv : Rig.Cover a w v f)
    (h : z.LIso w (.refl _)) : x.LIso y (.refl _) := by
  exact ⟨cu.test s (by simpa using cv.lift.replace h.symm (Rig.lIso_refl _)),
    cv.test r (by simpa using cu.lift.replace h (Rig.lIso_refl _))⟩

end

end BSD.P5.Windfall.Restore

namespace BSD.P5.Windfall.Bill
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Restore ShelfSpot

variable {α β I : Type} [Finite I] [LinearOrder I]
  {C : Context} {P : Primary} {b : Budget α}
  {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
  (u : Bill C P b B x c)

open Filter

variable {d : OTb b.loose I}

abbrev Fused (h : u.Wide d) :=
  (u.knot h).releaseTag.test.LIso (u.cotton h).test (.refl _)

omit [Finite I] [LinearOrder I] in
lemma slate_margin : Slate c (u.margin x) := u.margin_x ▸ Slate.mult ..

lemma narrow (h : u.Wide d) (hd : Slate c (d.width x)) : u.Fused h := by
  let s := u.hc.mult 1 + u.margin x + d.width x
  have hs : Slate c s := ((Slate.mult u.hc 1).add u.slate_margin).add hd
  have e : 0 ≤ u.hc.mult 1 := map_nonneg _ zero_le_one
  have m : 0 ≤ u.margin x := u.margin_nonneg x
  let t : Cut (Ctrl b.loose.u ℝ) := ⟨s, add_nonneg (add_nonneg e m) (m.trans (h.le_width x))⟩
  have w : d.width x + u.margin x ≤ t.val := by
    rw [add_comm]
    exact add_le_add (le_add_of_nonneg_left e) le_rfl
  exact via_mono
    (Badge.release_lsm ((u.hard_read h (s := t) hs).detect w))
    (u.cotton_read h (s := t) hs le_rfl) (Rig.lIso_refl _)

lemma knot_cover {y} {f : Fringe b.loose} {A N D} (w : f.Fan y A N D)
    (h : u.Wide A) :
    Rig.Cover (SensorPi.adj f.fiber)
      ((u.pull f.drop).knot (w.wideN h)).test
      ((u.knot (w.wideD h)).pull f.drop).test (u.note w) := by
  rw [Badge.pull, Badge.test_pullCore]
  exact u.spin_cover w h

private lemma along {f : Fringe b.loose} {A N D} (w : f.Fan x A N D)
    (h : u.Wide A) (n : Slate (c ∘ f.drop) (N.width x)) :
    u.Fused (w.wideD h) :=
  via_cover (resums f.fits _ _) (resums f.fits _ _)
    (release_cover (u.knot_cover w h))
    (u.cotton_cover w h)
    ((u.pull f.drop).narrow (w.wideN h) n)

lemma fuse_high :
    ∀ᶠ D in (blankRays b I).high, ∃ h : u.Wide D, u.Fused h :=
  (Broad.fan u.hc u.slate_margin).mono fun _ ⟨_, _, _, w, n, h⟩ =>
    ⟨_, u.along w h n⟩

lemma fused (h : u.Wide d) : u.Fused h := by
  let roof : Chart I := ⟨fun _ => ⟨Set.univ, Set.univ_nonempty⟩⟩
  let r := blankRays b I
  obtain ⟨v, ⟨k, hk⟩, hv⟩ :=
    ((r.eventually_high.mp u.fuse_high d roof).and (eventually_ge_atTop 0)).exists
  have g : d ≤ d + r.bump roof v := le_add_of_nonneg_right (map_nonneg _ hv)
  exact via_mono (Badge.release_lsm (u.spin_lsm h k g))
    (u.cotton_lsm h k g) hk

lemma wide_tail : ∀ᶠ d in (blankRays b I).high, u.Wide d :=
  u.fuse_high.mono fun _ ⟨h, _⟩ => h

abbrev makeDress (link) := (⟨u.warp, link⟩ : Dress (booth C.R b B) u.X)

lemma recover :
    ∃ link, ∀ {d} (h : u.Wide d),
      Joined ((u.makeDress link).ward d) (u.knot h) (u.cotton h) := by
  choose e he using fun d (h : u.Wide d) => exists_joint (u.fused h)
  obtain ⟨link, k⟩ := Dress.mkHigh (W := booth C.R b B)
    (C.model.isPMat u.valid).toIsSheaf u.warp_pmat.toIsSheaf u.wide_tail
    e (fun d f hd hf g =>
      square (he d hd) (he f hf) (u.knot_sees hd hf g.le) (u.cotton_sees hd hf g.le))
  refine ⟨link, fun {d} h => ?_⟩
  unfold Restore.Joined
  exact (k d h).symm ▸ he d h

abbrev skein := u.makeDress u.recover.choose

lemma skein_joined (h : u.Wide d) : Joined (u.skein.ward d) (u.knot h) (u.cotton h) :=
  u.recover.choose_spec h

lemma pull_joined (h : u.Wide d) (q : β → α) :
    Joined ((u.skein.ward d).pull q) ((u.knot h).pull q) (u.redone h q) :=
  Joined.pull (u := u.emblem h) (u.skein_joined h) q

lemma skein_coat (q : β → α) :
    u.skein.Coat (haul C.R b B q) (u.pull q).skein (u.pullTxn q) := by
  refine Dress.coat_high (Twist.reindexMap_rays q _)
    u.warp_pmat (u.pull q).warp_pmat (u.wide_tail.mono fun d h => ?_)
  have k := Draft.Wide.pull h q
  refine ⟨(u.pull q).warp_frame.toInertia.inZero k,
    (u.pull_joined h q).pIso ((u.pull q).skein_joined k) (g := .refl _) ?_ (u.cotton_pull h q)⟩
  rw [Badge.pull, Badge.test_pullCore]
  exact u.spin_pull h q

end BSD.P5.Windfall.Bill
end

/-!
# Paying sharper price through the join

For the fan, matching sensing arrows automatically yield matching
sums. For the short marker the high-reading-to-scalar is split
onto at sharp price, hence descends to a sharp isomorphism.
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Restore

open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} {R : Realization} [R.World]
  {b : Budget α} {B : α → AxBlock ℝ I}

namespace Badge

private lemma sum_one {M N P Q : Type*} [Category* M] [Category* N]
    [Category* P] [Category* Q]
    {p : M ⥤ N} {t : N ⥤ M} {q : P ⥤ Q} {s : Q ⥤ P}
    {a : BatchAdj p t} {c : BatchAdj q s}
    {F : P ⥤ M} {G : Q ⥤ N}
    (H : c.Hom a F G) {X} (x : Rig F X)
    (i : G.obj (q.obj x.rep) ≅ p.obj X)
    (e : i = (x.push H.pullIso).iso) (k) :
    x.ap x (c.sum k) =
      a.sum ((Rig.mk _ i).ap (Rig.mk _ i) k) := by
  subst i
  exact Rig.ap_sum H k

variable {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (h : b.Batch δ)
    {A : Obj (Shed R b B)} {X} {x : Tag A X}

private lemma sees_sum {f g}
    (k : (x.pull (Sigma.fst (β := δ))).Sees (x.pull Sigma.fst) f g) :
    x.Sees x ((VP.adj h).change.sum f) ((SensorPi.adj δ).sum g) := by
  obtain ⟨k, rfl, rfl⟩ := k
  exact ⟨_, sum_one ((dawn R).sys.senseAdj h) x.test _ (Iso.refl_trans _).symm k,
    sum_one (VP.adj h).repsHom x.back _ (Iso.refl_trans _).symm k⟩

lemma collects
    {Z : Obj (Shed R (b.comp (Sigma.fst (β := δ))) (fun j => B j.1))} {S}
    {z : Tag Z S}
    {f g} (seen : z.Sees (x.pull Sigma.fst) f g)
    (cover : Rig.Cover (SensorPi.adj δ) z.test (x.pull Sigma.fst).test g) :
    Collects (VP.adj h) A f := by
  obtain ⟨_, l, e⟩ := cover.section_
  obtain ⟨r, w⟩ := exists_sees l
  have : (listen R b B).Faithful := faithful
  rw [collects_iff]
  exact IsSplitEpi.mk' ⟨_, ((VP.adj h).change.lift_desc r f).trans
    ((sees_sum h (w.comp seen)).eq x.sees_id e)⟩

end Badge

end BSD.P5.Windfall.Restore

namespace BSD.P5.Windfall.Bill
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Restore ShelfSpot

variable {α β I : Type} [Finite I] [LinearOrder I]
  {C : Context} {P : Primary} {b : Budget α}
  {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
  (u : Bill C P b B x c)

lemma skein_fan {y} {f : Fringe b.loose} {A N D} (w : f.Fan y A N D)
    (h : u.Wide A) :
    ((u.pull f.drop).skein.ward N).Cover (u.skein.ward D) (fringe_batch f) (u.row w) := by
  have k := u.knot_cover w h
  obtain ⟨_, v⟩ := Badge.exists_sees k.lift
  exact ⟨_, ((u.pull f.drop).skein_joined (w.wideN h)).matches (u.pull_joined (w.wideD h) f.drop)
    v (u.cotton_row w h), Badge.collects (fringe_batch f) v k⟩

open Filter

variable {d : OTb b.loose I} {s : Cut (Ctrl b.loose.u ℝ)}

lemma post_pse (h : u.Wide d) (hs : Slate c s.val)
    (w : u.Wide (d - (iarch x s).val)) :
    (u.skein.ward d).PSE (u.sheet d s) (u.post d s) := by
  have g := (u.skein_joined h).pse (joined_premium (u.paperSign h s))
    ((u.hard_read h hs).onto w) (u.coupon h s)
  exact (g.comp (u.paper_pin_paid d s).pse).congr (by
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

abbrev sharpSlot (s) := u.skein.slot [iarch x s]

lemma sharpSlot_reg (s) : QSlot.Regular u.skein.Y [iarch x s] :=
  u.warp_frame.regular_single u.warp_pmat.toIsSheaf _

lemma exit_high (hs : Slate c s.val) :
    ∀ᶠ d in (blankRays b I).high,
      ((u.sharpSlot s).ward d).PIso (u.sheet d s)
        ((Γiso (u.exitIso s (ratio_bound hs))).app d) := by
  have high := (blankRays b I).high_shift (-(iarch x s).val)
  filter_upwards [u.wide_tail, high.eventually u.wide_tail,
    u.warp_pmat.splitEpi_high (u.sharpSlot_reg s)] with d h w p
  exact ((u.post_pse h hs (by rwa [sub_eq_add_neg])).of_comp'
    ((u.skein.match_pi _ d).pse p)).pIso

lemma skein_short (s) (hs : Slate c s.val) :
    (u.sharpSlot s).PaidHom (u.roll s) (u.exit s) ∧
    (u.roll s).PaidHom (u.sharpSlot s) (u.enter s) := by
  have p : IsPMat _ (u.sharpSlot s).Y := u.warp_pmat.qslot (u.sharpSlot_reg s)
  have q : IsPMat _ (u.roll s).Y :=
    u.ink_pmat.qslot (u.ink_frame.regular_single u.ink_pmat.toIsSheaf _)
  exact ⟨Dress.paidHom_high p q ((u.exit_high hs).mono fun _ h => h.1),
    Dress.paidHom_high q p ((u.exit_high hs).mono fun _ h => h.2)⟩

end BSD.P5.Windfall.Bill

namespace BSD.P5.Windfall.Restore

/-- The restoration gives a sharply priced model. -/
lemma delivered : ∃ r : Register, r.Accurate :=
  ⟨⟨Bill.skein⟩, fun u => ⟨u.warp_pmat, u.warp_frame, u.skein_coat,
    u.skein_short, u.skein_fan⟩⟩

end BSD.P5.Windfall.Restore
end

end OAI.NumberTheory.BirchSwinnertonDyer
