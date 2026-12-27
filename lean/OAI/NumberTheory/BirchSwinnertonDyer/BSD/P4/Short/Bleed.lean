module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Slick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Deal

/-!
# Lifted return down a pad

Increasing by the compact pad from a lower to an upper short-edge twist.
We know on the S-slot that the increase is an iso in the mist. Here we
show that after adding an endpoint marker, the increase is *strong*.
We may raise both endpoint widths simultaneously by disjoint (finite-place)
pins, and work on the dry word (so even the unmarked wires are modeled).
Now split descends to the marker cokernel by the isomorphism assertion,
using it also at the lower twist shifted down by the marker.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short
open SharedCat

private lemma down {C D : Type*} [Category* C] [Category* D] [Abelian C]
    {F : D ⥤ C} {X Y Z X' Y' Z' : C}
    {s : Rig F Y} {s' : Rig F Y'} {t : Rig F Z} {t' : Rig F Z'}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {a : X ⟶ X'} {d : Y ⟶ Y'} {c : Z ⟶ Z'}
    (row : IsSES f g) (row' : IsSES f' g')
    (left : IsIso a) (mid : s.LSM s' d)
    (top : s.Lift t g) (bottom : s'.LSE t' g')
    (hc : t.Lift t' c)
    (sq : a ≫ f' = f ≫ d)
    (sq' : d ≫ g' = g ≫ c) :
    t.LSM t' c := by
  obtain ⟨r,u,dr⟩ := mid.exists_ret
  obtain ⟨k,v,gk⟩ := bottom.exists_sec

  have := row.epi
  have null : f' ≫ r ≫ g = 0 := by
    rw [← cancel_epi a, ← Category.assoc, sq, Category.assoc, ← Category.assoc d,
      dr, Category.id_comp,row.zero,comp_zero]
  refine ⟨hc,_,v.comp (u.comp top),?_⟩
  rw [← row'.g_desc _ null, ← Category.assoc k,gk,Category.id_comp,
    ← cancel_epi g, ← Category.assoc, ← sq',Category.assoc,row'.g_desc,
    ← Category.assoc,dr,Category.id_comp,Category.comp_id]

end BSD.P4.Short

namespace BSD.P4.Short.Echo
open P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I]
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {b : Budget α} {o : Ends I}
    {A : Net.Walls α K} {B : Net.Walls α I} {n : α × ℕ → ℕ}
    {E : Edge b.bump.u} {p q : Cut (OTb b.bump I)} {P Q : Panel b.bump I}
    {x y : OTb b.bump I} {m : Cost b I}
    {M : ModelPlan} {N : ℕ∞} {C : Catalog R M N}
    {w : Yarn (α × ℕ) I}
    (e : Echo Φ b A B n) (c : Tuned C b.bump B w)

/-- Echo-rig on the dry word. -/
abbrev bare (hp : P.Safe) (x : OTb b.bump I) :=
  e.rig ((hp.slot C c.ok).seatRig P x)

lemma bare_lift (f : Step R B x P y Q) (hp : P.Safe) (hq : Q.Safe) :
    (e.bare c hp x).Lift (e.bare c hq y) (e.F.map (f.arrow w.dry)) :=
  e.lift (f.lift _ _)

variable (gust : Gust b n E) (pay : Paid b M w m)
include pay

lemma bare_lsm (hs : (P.cons p).Safe)
    (warm : Body m x P) (top : x+p.val=y) (f : Step R B x P y P) :
    (e.bare c warm.safe x).LSM (e.bare c warm.safe y) (e.F.map (f.arrow w.dry)) := by
  have s : Stripe x y P P (P.cons p) := QSlot.Stripe.cut top
  exact e.lsm (s.rig_split (warm.warm c pay) (warm.safe.slot C c.ok) (hs.slot C c.ok)).1

include gust

lemma wide_lsm
    (cut : P.cuts = [o.cut E]) (hp : P.Safe) (hq : Q.Safe)
    (more : Q.cuts.Perm (q :: P.cuts))
    (slick : Slick b.bump o E p) (hs : (P.cons p).Safe)
    (hx : Hot (rate₀ b) ∅ x m Q.cuts)
    (hy : Hot (rate₀ b) ∅ y m Q.cuts)
    (top : x+p.val=y) (f : Step R B x Q y Q) :
    (e.bare c hq x).LSM (e.bare c hq y) (e.F.map (f.arrow w.dry)) := by
  have s (z) : Stripe (z-q.val) z P P Q :=
    QSlot.Stripe.perm (.cut (sub_add_cancel ..)) (.refl _) (.refl _) more.symm
  have t (z) (hz : Hot (rate₀ b) ∅ z m Q.cuts) :=
    ((s z).ses (hq.regular R B) (pay.dry_meter.lit (.empty hp)
      ((hz.subperm more.symm.subperm).sub))).map e.F
  have xh := hx.subperm more.symm.subperm
  have cst : Coast (rate₀ b) o E (x-q.val) m :=
    ⟨by rw [← cut]; exact xh.sub.enlarge (Set.empty_subset _)⟩
  have inc := sub_le_sub_right f.le q.val
  have top' : x-q.val+p.val=y-q.val := by rw [sub_add_eq_add_sub,top]

  refine down (t x hx) (t y hy)
    (e.rise gust pay.dry_meter cut slick cst top' (.inc inc))
    (e.bare_lsm c pay hs ⟨_,.empty hp,xh.tail⟩ top (.inc f.le))
    (e.bare_lift c _ hp hq)
    (e.lse ((s y).rig_split
      (pay.warm c (.empty hp) ((hy.subperm more.symm.subperm).sub))
      (hp.slot C c.ok) (hq.slot C c.ok)).2)
    (e.bare_lift c f hq hq) ?_ ?_ <;> simp only [← Functor.map_comp,Step.arrow_trans]

lemma high_lsm
    (cut : P.cuts = [o.cut E])
    (hq : Chamber o.set Q) (more : Q.cuts.Perm (q :: P.cuts))
    (slick : Slick b.bump o E p) (hs : (P.cons p).Safe)
    (hx : Hot (rate₀ b) o.set x m Q.cuts)
    (hy : Hot (rate₀ b) o.set y m Q.cuts)
    (top : x+p.val=y) (f : Step R B x Q y Q) :
    (e.bare c hq.safe x).LSM (e.bare c hq.safe y) (e.F.map (f.arrow w.dry)) := by
  obtain ⟨d,dx,dy⟩ := ((hx.raise pay.temper).and (hy.raise pay.temper)).exists
  have l := e.wide_lsm c gust pay cut hs.tail hq.safe more slick hs
    dx dy (by rw [add_right_comm,top])
    (.inc (add_le_add f.le le_rfl))
  have vert z := e.liso ((hq.raise d).lIso C
    (.inc (le_add_of_nonneg_right (a:=z) (d.raise o.set).2)) rfl (hq.safe.slot C c.ok))
  exact l.of_conjugate (vert x) (vert y) (by simp only [Functor.mapIso_hom,Panel.Clears.iso_hom,
    ← Functor.map_comp,Step.arrow_trans])

lemma mark_lsm
    {j : I} (hj : j ∈ o.set)
    {d : Net.Duration b.bump} (small : Small (rate₀ b) d.val)
    (cuts : Q.cuts = [o.cut E,archMark j d])
    (ch : Chamber w.keys Q)
    (slick : Slick b.bump o E p) (hs : ((o.panel E).cons p).Safe)
    (cx : Coast (rate₀ b) o E x m)
    (cy : Coast (rate₀ b) o E y m)
    (top : x+p.val=y) (f : Step R B x Q y Q) :
    (e.rig (c.rig ch x)).LSM (e.rig (c.rig ch y)) (e.F.map (f.arrow w.word)) := by
  have perm : Q.cuts.Perm (archMark j d :: (o.panel E).cuts) := by
    rw [cuts]; exact .swap ..
  have ch' : Chamber o.set Q :=
    ⟨ch.safe,(o.armed hj E d).subset perm.symm.subset⟩
  have l := e.high_lsm c gust pay rfl ch' perm slick hs
    ((cx.hot.mark hj small).subperm perm.subperm)
    ((cy.hot.mark hj small).subperm perm.subperm)
    top f
  let a := ch.armed.openOn R B
  have wsh z := e.liso (a.lIso_washRig w.wash (c.slot ch) z)
  exact l.of_conjugate (wsh x) (wsh y)
    (by simp only [Functor.mapIso_hom,← Functor.map_comp,a.step_hom])

end BSD.P4.Short.Echo

namespace BSD.P4.Short.Net
open P2 Log SharedCat

variable {α I K : Type} {b : Budget α} {N : Net b}
    {o : Ends I} {E : Edge b.bump.u}

@[simp] lemma Pt.pinCut_edge (i : N.Pt) (o : Ends I) (E : Edge b.bump.u) :
    i.pinCut (o.cut E) = o.cut (i.ed E) :=
  Subtype.ext (Twist.reindex_pair ..)

abbrev Pt.pad (i : N.Pt) {δ} (Z : E.Pad δ) : (i.ed E).Pad (i.amt δ) :=
  Z.comp i.rr

@[simp] lemma Pt.pinCut_pad (i : N.Pt) (o : Ends I) {δ} (Z : E.Pad δ) :
    i.pinCut (o.pad Z) = o.pad (i.pad Z) :=
  Subtype.ext (Twist.reindex_pair ..)

lemma Pt.see_edge (i : N.Pt) (o : Ends I) (E : Edge b.bump.u) :
    (i.see [o.cut E]).cuts = [o.cut (i.ed E)] := by simp [cuts_see]


lemma upBy_down (x : N.Weft I) (p : Cut (OTb b.bump I)) :
    UpBy (x.down p.val) x p :=
  fun _ => sub_add_cancel ..

lemma upBy_up (x : N.Weft I) (p : Cut (OTb b.bump I)) :
    UpBy x (x.up p.val) p :=
  fun _ => rfl


variable [Finite I]

def Surf (o : Ends I) (E : Edge b.bump.u) (D : N.Weft I) (m : Cost b I) :=
  ∀ i, Coast i.v o (i.ed E) (D i) (i.profile m)

variable {D : N.Weft I} {m m' : Cost b I}

namespace Surf

lemma mono (h : Surf o E D m) (hd : ∀ j ∉ o.set, m' j ≤ m j) :
    Surf o E D m' :=
  fun i => (h i).mono fun j hj k => hd j hj (i.rr k)

lemma down_pad (h : Surf o E D m) (hn : ∀ i, (D i).seam o.x o.y = 0)
    {δ} (Z : E.Pad δ) (small : Small (rate₀ b) δ) :
    Surf o E (D.down (o.pad Z).val) m := by
  intro i
  change Coast _ _ _ (_ - (i.pinCut (o.pad Z)).val) _
  rw [Pt.pinCut_pad]
  exact (h i).sub_pad (hn i) _ (i.amt_small small)

lemma down (h : Surf o E D m) {j} (hj : j ∈ o.set) {d : Duration b.bump}
    (small : Small (rate₀ b) d.val) :
    Surf o E (D.down (iarch j d).val) m := by
  intro i
  change Coast _ _ _ (_ - (i.pinCut (iarch j d)).val) _
  rw [Pt.pinCut_iarch,iarch_eq]
  exact (h i).mark hj (i.amt_small small)

lemma up (h : Surf o E D m) {j} (hj : j ∈ o.set) {d : Duration b.bump}
    (small : Small (rate₀ b) d.val) :
    Surf o E (D.up (iarch j d).val) m := by
  intro i
  change Coast _ _ _ (_ + (i.pinCut (iarch j d)).val) _
  rw [Pt.pinCut_iarch,iarch_eq]
  exact (h i).heft hj (i.amt_small small)

end Surf

variable [LinearOrder I]
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}
    (t : Tier N Φ A B)
    {w : N.Fabric I} {x y : N.Weft I} (gust : Gust b t.n E)
include gust

lemma Tier.rise {p} (hw : Meter b w.word m) (cx : Surf o E x m)
    (shift : UpBy x y p)
    (slick : ∀ i : N.Pt, Slick i.full o (i.ed E) (i.pinCut p)) :
    IsIso (t.hop w (ps:=[o.cut E]) shift.ride) :=
  t.iso _ fun i => (t.echo i).rise (gust.comp i.r) (hw.point i)
    (i.see_edge ..) (slick i) (cx i) (shift i) (.inc (shift.le i))


namespace Ready

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} (h : Ready C B w)
    {s : Audience N} {X : Focus s}

omit gust in
lemma strong_of_lsm {L : Stencil s I} {ps qs : N.Ps I}
    (k : L.Fits w.keys ps) (m : L.Fits w.keys qs)
    (r : Ride R B x ps y qs)
    (hs : ∀ i a, ((t.echo i).rig ((h.here i).rig (k i a) (x i))).LSM
      ((t.echo i).rig ((h.here i).rig (m i a) (y i)))
      ((t.echo i).F.map (((r.atPt i).append (L.panel i a)).arrow (i.pre w.word)))) :
    (h.port t k x).Strong (h.port t m y) (t.hop w r) :=
  fun ⟨i,a⟩ => ⟨_,hs i a,h.dim_covers t i a k m r⟩

lemma pad
    (hw : PaidFor M w m) (cx : Surf o E x m) (cy : Surf o E y m)
    {δ} (Z : E.Pad δ) (shift : UpBy x y (o.pad Z))
    (k : (X.mark o.x).Fits w.keys [o.cut E])
    (tidy : X.Tidy) :
    IsIso (t.hop w (ps:=[o.cut E]) shift.ride) ∧
    (h.port t k x).Strong (h.port t k y) (t.hop w shift.ride) := by
  constructor
  · exact t.rise (w:=w) gust hw.meter cx shift fun i => by rw [Pt.pinCut_pad]; exact .pad _ (i.pad Z)
  apply h.strong_of_lsm
  intro i a
  exact (t.echo i).mark_lsm (h.here i) (gust.comp i.r) (hw.point i) o.x_mem
    (tidy i a)
    (by simp [Stencil.add, Pt.cuts_see, Focus.mark,iarch_eq])
    (k i a) (Slick.pad o (i.pad Z)) (o.safe_pad _) (cx i) (cy i)
    (by rw [← i.pinCut_pad]; exact shift i)
    (.inc (shift.le i))

end Ready
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
