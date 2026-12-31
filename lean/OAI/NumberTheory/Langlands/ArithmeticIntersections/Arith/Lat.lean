module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT

/-!
# Transport of bounded lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S T : Arith} {v : R.Place} {w : S.Place} {P Q : R.G} {A B : R.Bundle}

namespace Place.Lat

/-- Change frame via an integral isomorphism. -/
def via (x : v.Lat A) (B : R.Bundle) (i : IsoA A.obj B.obj) : v.Lat B :=
  x.changeBase (A.mapIso B i)
    (by rw [Bundle.reframe_mapIso]; exact Near.refl ..)

@[simp] theorem form_via (i : IsoA A.obj B.obj) (x : v.Lat A) :
    (x.via B i).form = x.form.reframe (A.mapIso B i) := rfl

@[simp] theorem via_refl (x : v.Lat A) : x.via A (.refl _) = x := by
  apply Lat.ext
  have : A.mapIso A (.refl _) = .refl _ := IsoA.ext A.map_aid
  rw [form_via, this, Form.reframe_refl]

theorem via_via {C : R.Bundle} (i : IsoA A.obj B.obj) (j : IsoA B.obj C.obj) (x : v.Lat A) :
    (x.via B i).via C j = x.via C (i.trans j) := by
  apply Lat.ext
  have : (A.mapIso B i).trans (B.mapIso C j) = A.mapIso C (i.trans j) :=
    IsoA.ext (Bundle.map_seq_map ..)
  rw [form_via, form_via, form_via, ← Form.reframe_trans, this]

end Place.Lat

namespace Map

variable (m : Map R S) (h : m.place v = w)

include h in
theorem form_shift (L : Form P) (a : ℝ) :
    m.form (L.shift v a) = (m.form L).shift w a := by
  induction L using Form.induction with
  | _ A =>
    rw [A.shift_form, AddMap.form_bundle, AddMap.form_bundle, Bundle.shift_form]
    exact (m.reshape h).form_bundle_shift rfl A

include h in
theorem near {L M : Form P} (hn : v.Near L M) : w.Near (m.form L) (m.form M) := by
  obtain ⟨a, b, ha, hb⟩ := hn
  exact ⟨a, b, by rw [← m.form_shift h]; exact m.form_mono ha,
    by rw [← m.form_shift h]; exact m.form_mono hb⟩

/-- Image of a bounded lattice. -/
def lat (h : m.place v = w) (x : v.Lat A) : w.Lat (m.bundle A) :=
  ⟨m.form x.form, by rw [← AddMap.form_bundle]; exact m.near h x.near⟩

theorem deg_form (L : Form P) : (m.form L).deg = L.deg := by
  rw [AddMap.form, Bundle.deg_form]
  exact m.deg_eq _

variable (x y : v.Lat A) (z : v.Lat B)

@[simp] theorem form_lat : (m.lat h x).form = m.form x.form := rfl

@[simp] theorem lat_zero : m.lat h (0 : v.Lat A) = 0 :=
  Place.Lat.ext (m.form_bundle A)

@[simp] theorem lat_shift (t : ℝ) :
    m.lat h (BT.shift x t) = BT.shift (m.lat h x) t :=
  Place.Lat.ext (m.form_shift h x.form t)

@[simp] theorem lat_sup :
    m.lat h (x ⊔ y) = m.lat h x ⊔ m.lat h y :=
  Place.Lat.ext <| (m.isLUB_form (x.isLUB_form y)).unique (Place.Lat.isLUB_form (m.lat h x) (m.lat h y))

@[simp] theorem rank_lat : rk (m.lat h x) = rk x := by
  subst w
  have : (m.bundle A).deg = A.deg := m.deg_eq _
  rw [Place.Lat.rank_eq, Place.Lat.rank_eq, form_lat, deg_form, this, weight_place]

@[simp] theorem gap_lat : gap (m.lat h x) (m.lat h y) = gap x y := by
  rw [gap_eq, gap_eq, ← lat_sup, rank_lat, rank_lat]

@[simp] theorem dist_lat : dist (m.lat h x) (m.lat h y) = dist x y := by
  simp only [BTMetric.dist_eq_d₂, d₂, ← lat_shift, gap_lat]

theorem isometry_lat : Isometry (m.lat h (A := A)) :=
  Isometry.of_dist_eq (m.dist_lat h)

theorem lat_tensor :
    m.lat h (x.tensor z) =
      ((m.lat h x).tensor (m.lat h z)).via _ (m.tc.mul ..) := by
  apply Place.Lat.ext
  have : ((m.bundle A).tensor (m.bundle B)).mapIso (m.bundle (A.tensor B))
      (m.tc.mul ..) = m.tg.mul A.gen B.gen :=
    IsoA.ext (m.mul_hom A B)
  rw [form_lat, Place.Lat.form_via, this]
  exact m.form_tensor x.form z.form

theorem lat_bip' :
    (m.lat h (x.bip z)).via _ (m.c.bipIso ..) = (m.lat h x).bip (m.lat h z) := by
  apply Place.Lat.ext
  have : (m.bundle (A.bip B)).mapIso ((m.bundle A).bip (m.bundle B))
      (m.c.bipIso ..) = m.g.bipIso A.gen B.gen :=
    IsoA.ext (m.bundle_bipIso_hom ..)
  rw [Place.Lat.form_via, this]
  exact m.form_bip x.form z.form

theorem lat_bip :
    m.lat h (x.bip z) =
      ((m.lat h x).bip (m.lat h z)).via _ (m.c.bipIso ..).symm := by
  rw [← m.lat_bip', Place.Lat.via_via]
  simp

theorem lat_via (i : IsoA A.obj B.obj) :
    m.lat h (x.via B i) = (m.lat h x).via _ (m.c.iso i) := by
  apply Place.Lat.ext
  have : (m.bundle A).mapIso (m.bundle B) (m.c.iso i) = m.g.iso (A.mapIso B i) :=
    IsoA.ext (m.bundle_map ..)
  rw [Place.Lat.form_via, this]
  exact m.form_reframe ..

theorem id_lat :
    ((id R).lat (id_place v) x).via A (.refl _) = x := by
  apply Place.Lat.ext
  change ((id R).form x.form).reframe ((id R).cmp A A (.refl _)) = _
  have : A.mapIso A (.refl _) = .refl _ := IsoA.ext A.map_aid
  erw [id_form, id_cmp, this, Form.reframe_refl]

theorem seq_lat {z : T.Place} (n : Map S T) (k : n.place w = z)
    (hk : (m.seq n).place v = z) :
    ((m.seq n).lat hk x).via (n.bundle (m.bundle A)) (.refl _) =
      n.lat k (m.lat h x) := by
  apply Place.Lat.ext
  let l := m.toAddMap.seq n.toAddMap
  have : l.cmp A (n.bundle (m.bundle A)) (.refl _) = .refl _ :=
    (m.seq_cmp' _ _ _ _).trans (n.cmp_refl _)
  change (l.form x.form).reframe (l.cmp A (n.bundle (m.bundle A)) (.refl _)) = _
  rw [this, Form.reframe_refl]
  exact AddMap.seq_form ..

end Map

namespace ReturnFilter
open Filter

variable {m : Map R S} {θ : Cardinal.{0}} (F : ReturnFilter m θ)

theorem back_form (L : Form P) :
    ∀ᶠ r in F.l, ∀ i : (r.backG P).IsIso,
      (r.form (m.form L)).reframe i.iso = L := by
  induction L using Form.induction with
  | _ A =>
    filter_upwards [F.isoC A.obj, F.bundle_square A] with r ic hi i
    have : (r.bundle (m.bundle A)).mapIso A ic.iso = i.iso := IsoA.ext hi
    rw [AddMap.form_bundle, AddMap.form_bundle, ← this]
    exact Bundle.reframe_mapIso ..

theorem back_lat (h : m.place v = w) (x : v.Lat A) :
    ∀ᶠ r in F.l, ∀ (k : r.place w = v) (i : (r.backC A.obj).IsIso),
      (r.lat k (m.lat h x)).via A i.iso = x := by
  filter_upwards [F.isoG A.gen, F.bundle_square A, F.back_form x.form] with r ig hi hx k i
  apply Place.Lat.ext
  have : (r.bundle (m.bundle A)).mapIso A i.iso = ig.iso := IsoA.ext hi
  rw [Place.Lat.form_via, this]
  exact hx ig

end ReturnFilter

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
