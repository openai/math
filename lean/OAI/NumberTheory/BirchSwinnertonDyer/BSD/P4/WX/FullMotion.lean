module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay

/-!
# Full-cap formulas for Band motions

`OnR`: Given two full caps, formula presents a family of band maps,
as in OnB but with section arrow in the full-cap convention, i.e. using
actual poles at the other places too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C}

lemma Box.SendsG.hom_eq_π {g : Glass C.R} {x : W.Box} {p}
    (h : x.SendsG g (x.cut p)) :
    h.hom = (Γmap (QSlot.π (x.slotG g) [p])).app x.d := by
  let π := QSlot.π (W.XG g x.w) x.ps
  have e : h.chart = (QSlot.π (x.slotG g) [p]).app x.d := by
    change ((show x.SendsG g ⟨⟨x.w,p :: x.ps⟩,x.d⟩ from h)).chart = _
    rw [Box.SendsG.chart_eq_res_same, ← cancel_epi (π.app x.d), QSlot.π_res_app, QSlot.π_cons]
    have e : QSlot.π (x.slotG g) [p] = QSlot.singleπ _ p := Category.id_comp _
    rw [e]
    rfl
  exact congrArg (sections W.I _).map e

namespace WireBox

variable (x : W.WireBox) {a b : W.Cap} (v : W.Plc)

lemma refinesER_hom (a t) :
    (x.refinesER v t (le_refl a)).hom =
      (Γmap (QSlot.π x.base.slot [x.mark v t])).app (x.boxE a).d :=
  (Box.SendsG.hom_eq_π (x := x.boxE a) (p := x.mark v t) (x.refinesER v t le_rfl).sends)

lemma refinesE_hom (ab : a ≤ b) :
    (x.refinesE ab).hom = (Γ x.base.slot).map (homOfLE (x.refinesE ab).d) :=
  Box.Refines.hom_map (t := x.base.toTray) (x.refinesE ab)

lemma refinesR_hom (t) (ab : a ≤ b) :
    (x.refinesR v t ab).hom =
      (Γ (QSlot x.base.slot [x.mark v t])).map (homOfLE (x.refinesR v t ab).d) :=
  Box.Refines.hom_map (t := x.base.toTray.cut (x.mark v t)) (x.refinesR v t ab)

end WireBox
end BSD.P4.WX


namespace BSD.P4.WX.WireBox

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} (x : W.WireBox) {a b : W.Cap}

/- Endpoints for Sat formulas using literal slots/twists at the base.
Defeq secE, secR; using these for OnR cuts the kernel cost. -/
abbrev level (a) := x.base.d + x.pole a
abbrev bark (v t) := QSlot x.base.slot [x.mark v t]

lemma level_mono : Monotone x.level :=
  fun _ _ l => add_le_add_right (OrderHomClass.monotone _ l) _

abbrev coreE (a) := (Γ x.base.slot).obj (x.level a)
abbrev coreR (v a t) := (Γ (x.bark v t)).obj (x.level a)

abbrev coreB (v : W.Plc) (k l : W.Depth) := x.coreR v (v.single (-k)) (l-k)

abbrev coreInc (ab : a ≤ b) : x.coreE a ⟶ x.coreE b :=
  (Γ x.base.slot).map (homOfLE (x.level_mono ab))
abbrev coreUp (v t) (ab : a ≤ b) : x.coreR v a t ⟶ x.coreR v b t :=
  (Γ (x.bark v t)).map (homOfLE (x.level_mono ab))
abbrev coreMark (v a t) : x.coreE a ⟶ x.coreR v a t :=
  (Γmap (QSlot.π x.base.slot [x.mark v t])).app (x.level a)

variable {x}

abbrev Valid.coreBand (h : x.Valid) (v : W.Plc) (a k l) (ha : v.get a = -k) :
    x.coreR v a (l-k) ≅ x.secB v k l := h.toBand v a k l ha


attribute [local instance_reducible] QSlot
variable (h : x.Valid) (v : W.Plc) {k : W.Depth}

lemma Valid.coreUp_band (l) (ha : v.get a = -k) (hb : v.get b = -k) (ab : a ≤ b) :
    x.coreUp v (l-k) ab ≫ (h.coreBand v b k l hb).hom = (h.coreBand v a k l ha).hom := by
  have := h.increase_toBand v l ha hb ab
  rw [refinesR_hom x v _ ab] at this
  exact this

end BSD.P4.WX.WireBox

attribute [local instance_reducible] BSD.SharedCat.QSlot
namespace BSD.P4.WX.WireBox.Records

open _root_.CategoryTheory CategoryTheory Limits
open Wide.Band.Hom

attribute [local instance_reducible] Matrix.map Matrix.of Equiv.refl

variable {C : Context} {W : WX C}
variable {x y z : W.WireBox}
variable {X Y Z : W.α → TreeWire C}
variable (hx : x.Records X) (hy : y.Records Y)


abbrev ScribeE (a b) (m) (e : x.coreE a ⟶ y.coreE b) := hx.OnE hy a b m e
abbrev ScribeB (v k l k' l') (m) (f : x.coreB v k l ⟶ y.coreB v k' l') :=
  hx.OnB hy v k l k' l' m f

namespace OnB

lemma zero (v k l k' l') :
    hx.OnB hy v k l k' l' (fun _ => 0) 0 where
  start _ := .zero ..
  stop _ := .zero ..
  lifts i := ((hx.capturesB v k l).lifts_zero (hy.capturesB v k' l') i).trans
    (app_zero ((X i).wide.band (v i)) ((Y i).wide.band (v i)) (k i) (l i) (k' i) (l' i)).symm

variable {hx hy}
variable {v : W.Plc} {k l k' l' : W.Depth}
variable {m n : Actions X Y v} {f g : (x.boxB v k l).sec ⟶ (y.boxB v k' l').sec}
variable (h : hx.OnB hy v k l k' l' m f)
include h

lemma add (h' : hx.OnB hy v k l k' l' n g) :
    hx.OnB hy v k l k' l' (fun i => m i + n i) (f + g) where
  start i := (h.start i).add (h'.start i)
  stop i := (h.stop i).add (h'.stop i)
  lifts i := (h.lifts.add h'.lifts i).trans (app_add ..).symm

lemma neg :
    hx.OnB hy v k l k' l' (fun i => -m i) (-f) where
  start i := (h.start i).neg
  stop i := (h.stop i).neg
  lifts i := (h.lifts.neg i).trans (app_neg ..).symm

lemma app_eq_zero (hf : f = 0) (i) :
    (m i).app (h.start i) (h.stop i) = 0 := by
  subst f
  exact (h.lifts i).symm.trans ((hx.capturesB v k l).lifts_zero (hy.capturesB v k' l') i)

end OnB

variable (v : W.Plc) {a b : W.Cap} {k k' : W.Depth} (l l' : W.Depth)

/-- Full-cap convention for formulas on bands. -/
structure OnR (ha : v.get a = -k) (hb : v.get b = -k')
    (m : Actions X Y v)
    (f : x.coreR v a (l-k) ⟶ y.coreR v b (l'-k')) : Prop where
  onB : hx.OnB hy v k l k' l' m
    ((hx.valid.coreBand v a k l ha).inv ≫ f ≫ (hy.valid.coreBand v b k' l' hb).hom)

namespace OnR

lemma zero (ha : v.get a = -k) (hb : v.get b = -k') :
    hx.OnR hy v l l' ha hb (fun _ => 0) 0 :=
  ⟨(OnB.zero ..).congr (fun _ => rfl) (by simp)⟩

variable {hx hy v l l'}
variable {ha : v.get a = -k} {hb : v.get b = -k'}
variable {m : Actions X Y v} {f : x.coreR v a (l-k) ⟶ y.coreR v b (l'-k')}
variable (h : hx.OnR hy v l l' ha hb m f)
include h

lemma start (i) : (m i).Allows (k i) (k' i) := h.onB.start i
lemma stop (i) : (m i).Allows (l i) (l' i) := h.onB.stop i

lemma app_eq_zero (hf : f = 0) (i) :
    (m i).app (h.start i) (h.stop i) = 0 :=
  h.onB.app_eq_zero (by simp [hf]) i

lemma unique {g} (h' : hx.OnR hy v l l' ha hb m g) : f = g := by
  simpa using h.onB.unique h'.onB

lemma congr {n g} (e : ∀ i, m i = n i) (hf : f = g) :
    hx.OnR hy v l l' ha hb n g :=
  funext e ▸ hf ▸ h

lemma neg :
    hx.OnR hy v l l' ha hb (fun i => -m i) (-f) :=
  ⟨h.onB.neg.congr (fun _ => rfl) (by simp)⟩

lemma add {n g} (h' : hx.OnR hy v l l' ha hb n g) :
    hx.OnR hy v l l' ha hb (fun i => m i + n i) (f + g) :=
  ⟨(h.onB.add h'.onB).congr (fun _ => rfl) (by simp [Preadditive.add_comp,Preadditive.comp_add])⟩

lemma comp {hz : z.Records Z} {c : W.Cap} {k'' l'' : W.Depth} {hc : v.get c = -k''}
    {n g} (h' : hy.OnR hz v l' l'' hb hc n g) :
    hx.OnR hz v l l'' ha hc (fun i => m i ≫ n i) (f ≫ g) :=
  ⟨(h.onB.comp h'.onB).congr (fun _ => rfl) (by simp)⟩

end OnR

lemma onB_tr (kk : k' ≤ k) (ll : l' ≤ l) :
    hx.OnB hx v k l k' l' (fun _ => 𝟙 _) (x.refinesB v kk ll).hom where
  start i := .id _ (kk i)
  stop i := .id _ (ll i)
  lifts i := (hx.lifts_tr v kk ll i).trans (app_id _ (kk i) (ll i)).symm

lemma onR_tr (ha : v.get a = -k) (hb : v.get b = -k')
    (ab : a ≤ b) (ll : l' ≤ l) :
    hx.OnR hx v l l' ha hb (fun _ => 𝟙 _) (x.refines_mark v ab ha hb ll).hom := by
  have kk : k' ≤ k :=
    neg_le_neg_iff.mp (by rw [← ha,← hb]; exact v.get_mono ab)
  refine ⟨(hx.onB_tr v l l' kk ll).congr (fun _ => rfl) ?_⟩
  rw [Iso.eq_inv_comp]
  exact hx.valid.toBand_tr v ha hb ab kk ll

lemma onR_id (ha : v.get a = -k) :
    hx.OnR hx v l l ha ha (fun _ => 𝟙 _) (𝟙 _) :=
  ⟨(OnB.id ..).congr (fun _ => rfl) (by simp)⟩

variable {hx hy v l l'}
variable {m : Actions X Y v}
variable {ha : v.get a = -k} {hb : v.get b = -k'}

lemma onR_single {f : x.secB v k l ⟶ y.secB v k' l'} :
    hx.OnR hy v l l' (v.get_single (-k)) (v.get_single (-k')) m f ↔
      hx.OnB hy v k l k' l' m f := by
  have e :
      (hx.valid.toBand v _ k l (v.get_single _)).inv ≫ f ≫
      (hy.valid.toBand v _ k' l' (v.get_single _)).hom = f := by
    rw [Iso.inv_comp_eq,Valid.toBand_single,Valid.toBand_single,Category.id_comp,Category.comp_id]
  exact ⟨fun h => h.onB.congr (fun _ => rfl) e,
    fun h => ⟨h.congr (fun _ => rfl) e.symm⟩⟩

lemma onR_increase {a' b' : W.Cap} {ha' : v.get a' = -k} {hb' : v.get b' = -k'}
    {f : x.coreR v a (l-k) ⟶ y.coreR v b (l'-k')}
    {f' : x.coreR v a' (l-k) ⟶ y.coreR v b' (l'-k')}
    (ia : a ≤ a') (ib : b ≤ b')
    (sq : f ≫ y.coreUp v _ ib = x.coreUp v _ ia ≫ f') :
    hx.OnR hy v l l' ha hb m f ↔ hx.OnR hy v l l' ha' hb' m f' := by
  have e :
      (hx.valid.coreBand v a k l ha).inv ≫ f ≫ (hy.valid.coreBand v b k' l' hb).hom =
      (hx.valid.coreBand v a' k l ha').inv ≫ f' ≫ (hy.valid.coreBand v b' k' l' hb').hom := by
    rw [Iso.inv_comp_eq,← hy.valid.coreUp_band v l' hb hb' ib,
      ← hx.valid.coreUp_band v l ha ha' ia, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, sq,Category.assoc]
  exact ⟨fun h => ⟨h.onB.congr (fun _ => rfl) e⟩,fun h => ⟨h.onB.congr (fun _ => rfl) e.symm⟩⟩

namespace OnE

variable {n : Motions X Y} {e : x.secE a ⟶ y.secE b}
variable (h : hx.OnE hy a b n e)
include h
variable (ha hb)
include ha hb

lemma allows_start (i) :
    ((n i).localMap (v i)).Allows (k i) (k' i) := by
  have : k = -v.get a := by rw [ha,neg_neg]
  have : k' = -v.get b := by rw [hb,neg_neg]
  subst k k'
  exact h.allows i (v i)

variable (stop : ∀ i, ((n i).localMap (v i)).Allows (l i) (l' i))
variable (u : x.High a) (w : y.High b) (u' : x.High (v.set a (-l)))
include stop u w u'

lemma read {f : x.secB v k l ⟶ y.secB v k' l'}
    (sq : hx.valid.read v l (by rw [ha,neg_neg]) ≫ f = e ≫ hy.valid.read v l' (by rw [hb,neg_neg])) :
    hx.OnB hy v k l k' l' (fun i => (n i).localMap (v i)) f where
  start := h.allows_start ha hb
  stop := stop
  lifts i := by
    have ui := (hx.high _).mp u i
    have wi := (hy.high _).mp w i
    have hk : k = -v.get a := by rw [ha,neg_neg]
    have hb : k' ≤ -v.get b := by rw [hb,neg_neg]
    have eq : k i = -(a i (v i)) := hk ▸ rfl
    have := (X i).wide.epi_read (v i) ui eq ((hx.high _).mp u' i)
    rw [← cancel_epi ((X i).wide.read (v i) (l i) ui eq.le),
      (n i).read_app' ui wi (h.allows i) (v i) eq.le (hb i)]
    rw [← hx.send_read v l hk.le i ui, ← hy.send_read v l' hb i wi, ← h.sees i ui wi,
      ← Box.SeesG.send_comp, ← Box.SeesG.send_comp, sq]

lemma readR {f : x.secR v a (l-k) ⟶ y.secR v b (l'-k')}
    (sq : (x.refinesER v _ le_rfl).hom ≫ f = e ≫ (y.refinesER v _ le_rfl).hom) :
    hx.OnR hy v l l' ha hb (fun i => (n i).localMap (v i)) f := by
  refine ⟨h.read ha hb stop u w u' ?_⟩
  rw [hx.valid.read_eq v l _ le_rfl ha, hy.valid.read_eq v l' _ le_rfl hb,
    Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, sq, Category.assoc]

end OnE

variable {n : Motions X Y} {e : x.coreE a ⟶ y.coreE b}
variable (ha hb)

lemma ScribeE.read_core (h : hx.ScribeE hy a b n e)
    (stop : ∀ i, ((n i).localMap (v i)).Allows (l i) (l' i))
    (u : x.High a) (w : y.High b) (u' : x.High (v.set a (-l)))
    {f : x.coreR v a (l-k) ⟶ y.coreR v b (l'-k')}
    (sq : x.coreMark v a (l-k) ≫ f = e ≫ y.coreMark v b (l'-k')) :
    hx.OnR hy v l l' ha hb (fun i => (n i).localMap (v i)) f := by
  apply h.readR ha hb stop u w u'
  rw [refinesER_hom,refinesER_hom]
  exact sq

lemma onR_single_core {f : x.coreB v k l ⟶ y.coreB v k' l'} :
    hx.OnR hy v l l' (v.get_single (-k)) (v.get_single (-k')) m f ↔
      hx.ScribeB hy v k l k' l' m f := onR_single
end BSD.P4.WX.WireBox.Records

end OAI.NumberTheory.BirchSwinnertonDyer
