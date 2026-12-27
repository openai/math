module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scroll.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PaneShows

/-!
# Wire and pane operations in the scroll gauges

Pole increases, arch-pin restriction, cropping.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead.Scroll

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (S : Scroll C)

abbrev axis (i : S.α) := realAxis (S.x i)

abbrev wire (i : S.α) := C.R.sWire (S.axis i)

/-- Building an arrow in the small house. -/
def pack {A B : S.small} (a : A.IsConcrete) (b : B.IsConcrete)
    (f : ∀ i, A.overObj i ⟶ B.overObj i) (good : C.R.plot.GoodOver S.b f) :
    A ⟶ B where
  raw i := (f i).raw
  over i := (f i).raw_over
  good := (VP.good_iff_concrete a b _).mpr good

theorem smallWire_concrete (P) : (S.smallWire P).IsConcrete := rfl
theorem wireVP_concrete (P) : (S.wireVP P).IsConcrete := rfl

variable {P Q : Width}

def smallGo (le : P ≤ Q) : S.smallWire P ⟶ S.smallWire Q :=
  S.pack (S.smallWire_concrete _) (S.smallWire_concrete _)
    (fun i => (S.wire i).go (Pole.uniform_le.mpr le))
    ((C.R.tidy_sWire S.b S.axis).go ((S.pole Q).widthOK)
      (fun _ => Pole.uniform_le.mpr le))

def wireGo (le : P ≤ Q) : S.wireVP P ⟶ S.wireVP Q :=
  S.enlarge.map (S.smallGo le)

abbrev sampleWire (k : S.W.Probe) (v : Vec (S.smallWire P)) :
    Vec ((C.R.sWire k.sense.dir).obj (totalPole P)) :=
  k.sampleWire (P := S.pole P) v

theorem sample_go (le : P ≤ Q) (k : S.W.Probe) (v : Vec (S.smallWire P)) :
    S.sampleWire (P := Q) k (v.ap (S.smallGo le)) =
      (S.sampleWire (P := P) k v).ap ((C.R.sWire k.sense.dir).go (Pole.uniform_le.mpr le)) :=
  (Vec.push_ap (VP.evalOver k.i) v (S.smallGo le)).symm

def testWire (k : S.W.Probe) (a : Pt (S.room 1)) : Pt (k.sense.X 1) :=
  (S.scalarScan.test k).pt a

theorem le_testWire {a b : Pt (S.room 1)} (l : a.deg ≤ b.deg)
    (h : ∀ k, S.testWire k a ≤ S.testWire k b) : a ≤ b :=
  S.scalarScan.le_pt l h

theorem eq_testWire {a b : Pt (S.room 1)} (l : a.deg = b.deg)
    (h : ∀ k, S.testWire k a = S.testWire k b) : a = b :=
  S.scalarScan.ext_pt l h

theorem test_wire' (hp : nominal C ≤ P) (k : S.W.Probe) (v : Vec (S.smallWire P)) :
    S.testWire k (S.wirePt hp v) =
      k.sense.breeze.pt (totalPole P) (S.sampleWire (P := P) k v) :=
  S.test_wire hp k v

theorem wirePt_go (hp : nominal C ≤ P) (le : P ≤ Q) (v : Vec (S.smallWire P)) :
    S.wirePt hp v ≤ S.wirePt (hp.trans le) (v.ap (S.smallGo le)) := by
  refine S.le_testWire (S.twist_mono le) ?_
  intro k
  rewrite [S.test_wire', S.test_wire', sample_go]
  exact k.sense.breeze.pt_mono (Pole.uniform_le.mpr le) _

theorem wireRep_go (hp : nominal C ≤ P) (le : P ≤ Q) :
    (S.wireRep hp).Rel (S.wireRep (hp.trans le))
      ((Γ (S.room 1)).go (S.twist_mono le)) (S.wireGo le) :=
  S.rel_go (X := S.room 1) (S.wireRep hp) (S.wireRep _) _ (S.wirePt_go hp le) _

namespace Run

variable {S} (n : S.Run)

theorem smallPane_concrete (h) : (n.smallPane h).IsConcrete := rfl
theorem paneVP_concrete (h) : (n.paneVP h).IsConcrete := rfl

variable {h : ℝ}

theorem ok (h : ℝ) : WidthOK S.b (fun i => (pane h (n.j i)).τ) :=
  ((S.start h).τArch (n.stop h)).widthOK

theorem fits (he : P infinity = h) (i : S.α) :
    (pane h (n.j i)).Fits (totalPole P) := pane_fits _ _ he.le _

def smallRead (he : P infinity = h) : S.smallWire P ⟶ n.smallPane h :=
  S.pack (S.smallWire_concrete _) (n.smallPane_concrete _)
    (fun i => (pane h (n.j i)).read (S.wire i) (totalPole P))
    ((C.R.tidy_sWire S.b S.axis).pane_read (.const S.b (totalPole P)) (n.ok h) (n.fits he))

/-- Expansion on scalars. -/
def read (he : P infinity = h) : S.wireVP P ⟶ n.paneVP h := S.enlarge.map (n.smallRead he)

theorem read_raw (he : P infinity = h) (s : Spec) (i) :
    (n.read he).raw i = (S.bead s i).expandS P h (n.j i) := rfl

theorem sample_read (he : P infinity = h) (k : S.W.Probe) (v : Vec (S.smallWire P)) :
    n.sample (h := h) k (v.ap (n.smallRead he)) =
      (S.sampleWire (P := P) k v).ap ((pane h (n.j k.i)).read (C.R.sWire k.sense.dir) (totalPole P)) :=
  (Vec.push_ap (VP.evalOver k.i) v (n.smallRead he)).symm

def testPane (k : S.W.Probe) (a : Pt (n.paneTray 1).slot) :
    Pt (QSlot (k.sense.X 1) [n.cut k]) :=
  (n.scan.test k).pt a

theorem paneTest (he : P infinity = h) (k : S.W.Probe) (v : Vec (n.smallPane h)) :
    n.testPane k (n.pt he v) =
      k.sense.breeze.fp (pane h (n.j k.i)) (totalPole P) (n.cut k)
        (n.sample (h:=h) k v) :=
  n.test_pane he k v

theorem le_testPane {a b : Pt (n.paneTray 1).slot} (l : a.deg ≤ b.deg)
    (h : ∀ k, n.testPane k a ≤ n.testPane k b) : a ≤ b :=
  n.scan.le_pt (x := a) (y := b) l h

theorem eq_testPane {a b : Pt (n.paneTray 1).slot} (l : a.deg = b.deg)
    (h : ∀ k, n.testPane k a = n.testPane k b) : a = b :=
  n.scan.ext_pt l h

theorem test_π (k : S.W.Probe) (a : Pt (S.room 1)) :
    n.testPane k (a.ap (n.paneTray 1).π) =
      (S.testWire k a).ap (QSlot.π _ [n.cut k]) :=
  Station.Slot.test_π (n.paneSolid 1) k a

theorem pt_read (hp : nominal C ≤ P) (he : P infinity = h) (v : Vec (S.smallWire P)) :
    (S.wirePt hp v).ap (n.paneTray 1).π = n.pt he (v.ap (n.smallRead he)) := by
  refine n.eq_testPane ?_ ?_
  · rfl
  intro k
  rewrite [n.test_π, S.test_wire', n.paneTest, n.sample_read]
  exact (k.sense.breeze.fp_read (n.filed he k) _).symm

theorem paneRep_read (hp : nominal C ≤ P) (he : P infinity = h) :
    (S.wireRep hp).Rel (n.paneRep he) ((Γmap (n.paneTray 1).π).app (S.twist P)) (n.read he) :=
  S.rel_section (S.wireRep hp) (n.paneRep he) (n.smallRead he) (n.paneTray 1).π (n.pt_read hp he)

theorem pt_go (he : P infinity = h) (he' : Q infinity = h)
    (le : P ≤ Q) (v : Vec (n.smallPane h)) :
    n.pt he v ≤ n.pt he' v := by
  refine n.le_testPane (S.twist_mono le) ?_
  intro k
  rewrite [n.paneTest, n.paneTest]
  exact k.sense.breeze.fp_mono (n.filed he k) (n.filed he' k) (Pole.uniform_le.mpr le) (n.sample (h := h) k v)

theorem paneRep_go (he : P infinity = h) (he' : Q infinity = h) (le : P ≤ Q) :
    (n.paneRep he).Rel (n.paneRep he')
      ((Γ (n.paneTray 1).slot).go (S.twist_mono le)) (𝟙 _) := by
  have hpt : ∀ v, n.pt he v ≤ n.pt he' (v.ap (𝟙 _)) := fun v => by
    rw [Vec.ap_id]
    exact n.pt_go he he' le v
  have hid : S.enlarge.map (𝟙 (n.smallPane h)) = 𝟙 _ := S.enlarge.map_id _
  exact hid ▸ S.rel_go (X := (n.paneTray 1).slot) (n.paneRep he) (n.paneRep he') _ hpt _

def smallCrop (m : S.Run) (h : ℝ) : n.smallPane h ⟶ m.smallPane h :=
  S.pack (n.smallPane_concrete h) (m.smallPane_concrete h)
    (fun i => Pane.crop infinity (S.wire i) (-h) (-h + n.j i) (-h) (-h + m.j i))
    ((C.R.tidy_sWire S.b S.axis).crop (n.ok h) (m.ok h))

def crop (m : S.Run) (h : ℝ) : n.paneVP h ⟶ m.paneVP h :=
  S.enlarge.map (n.smallCrop m h)

theorem crop_raw (m : S.Run) (h : ℝ) (s : Spec) (i) :
    (n.crop m h).raw i = (S.bead s i).paneCrop h (n.j i) (m.j i) := rfl

end BSD.P4.Bead.Scroll.Run

namespace BSD.P3.Through

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {I : Type*} [Finite I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D]
variable [Preadditive C] [Abelian D] [HasVectors C] [HasVectors D]

variable {W : Pole ⥤ C} {X : Sh I T D} {F : C ⥤ D} {τ : TMap Pole T}
variable (H : Through F τ W X) [F.Additive] [Vec.Push F]

theorem fp_crop {v : Place ℚ} {a b d : ℝ} {p : Pole} {z w : Cut T}
    (h : (Pane.band v a b).Filed τ p z) (g : (Pane.band v a d).Filed τ p w)
    (le : w ≤ z) (x) :
    (H.fp (Pane.band v a b) p z x).ap (QSlot.shrink X le) =
      H.fp (Pane.band v a d) p w (x.ap (Pane.crop v W a b a d)) := by
  rw [Pane.crop_move v H.binary le_rfl]
  unfold Pt.ap fp
  apply Pt.mk_eq_mk.mpr
  rw [← Vec.push_ap, ← Vec.ap_comp, ← Vec.ap_comp,
    H.move_flash_shrink h g le (by simp)]

end BSD.P3.Through

namespace BSD.P4.Bead.Scroll.Run

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {S : Scroll C} (n m : S.Run)
variable {P : Width} {h : ℝ}

theorem sample_crop (h : ℝ) (k : S.W.Probe) (v : Vec (n.smallPane h)) :
    m.sample (h := h) k (v.ap (n.smallCrop m h)) =
      (n.sample (h := h) k v).ap
        (Pane.crop infinity (C.R.sWire k.sense.dir) (-h) (-h + n.j k.i) (-h) (-h + m.j k.i)) :=
  (Vec.push_ap (VP.evalOver k.i) v (n.smallCrop m h)).symm

theorem cut_mono (le : m.j ≤ n.j) (k : S.W.Probe) : m.cut k ≤ n.cut k :=
  (k.tw S.W.dial).lin.monotone' (z_mono le)

theorem test_shrink (le : m.j ≤ n.j) (k : S.W.Probe) (a : Pt (n.paneTray 1).slot) :
    m.testPane k (a.ap (QSlot.shrink _ (z_mono le))) =
      (n.testPane k a).ap (QSlot.shrink _ (n.cut_mono m le k)) :=
  Station.Slot.test_res (n.paneSolid 1) (m.paneSolid 1)
    (S.W.station.restr_of_le (by simpa using z_mono le)) k a

theorem pt_crop (he : P infinity = h) (le : m.j ≤ n.j) (v : Vec (n.smallPane h)) :
    (n.pt he v).ap (QSlot.shrink (S.room 1) (z_mono le)) =
      m.pt he (v.ap (n.smallCrop m h)) := by
  refine m.eq_testPane ?_ ?_
  · rfl
  intro k
  rewrite [n.test_shrink m le, n.paneTest, m.paneTest, n.sample_crop]
  exact k.sense.breeze.fp_crop (n.filed he k) (m.filed he k) (n.cut_mono m le k)
    (n.sample (h := h) k v)

theorem paneRep_crop (he : P infinity = h) (le : m.j ≤ n.j) :
    (n.paneRep he).Rel (m.paneRep he)
      ((Γmap (QSlot.shrink (S.room 1) (z_mono le))).app (S.twist P)) (n.crop m h) :=
  S.rel_section (n.paneRep he) (m.paneRep he) (n.smallCrop m h)
    (QSlot.shrink _ (z_mono le)) (n.pt_crop m he le)

end BSD.P4.Bead.Scroll.Run

end OAI.NumberTheory.BirchSwinnertonDyer
