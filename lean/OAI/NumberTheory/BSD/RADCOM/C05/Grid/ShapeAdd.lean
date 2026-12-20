module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.FaceLA

/-! # Shapes and direct sums -/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
namespace Shape

variable {k : Kinds} {s t u v : Shape k}

theorem fits_add_left (s t : Shape k) : s.Fits (s + t) :=
  HMat.rowLE_add_left s.nonneg t.nonneg

theorem fits_add_right (s t : Shape k) : t.Fits (s + t) :=
  HMat.rowLE_add_right s.nonneg t.nonneg

theorem rowSpace_add (s t : Shape k) :
    (s + t).I.mat.rowSpace = s.I.mat.rowSpace ⊔ t.I.mat.rowSpace :=
  HMat.rowSpace_add s.nonneg t.nonneg

theorem add_fits_iff : (s + t).Fits u ↔ s.Fits u ∧ t.Fits u :=
  HMat.add_rowLE_iff s.nonneg t.nonneg

theorem Fits.add (h : s.Fits u) (g : t.Fits v) : (s + t).Fits (u + v) :=
  add_fits_iff.mpr ⟨h.trans (fits_add_left ..), g.trans (fits_add_right ..)⟩

theorem dim_add_le (s t : Shape k) : (s + t).dim ≤ s.dim + t.dim :=
  QMat.rank_add_le ..

theorem apart_iff : s.Apart t ↔ (s + t).dim = s.dim + t.dim := HMat.rank_add_eq.symm

theorem apart_assoc : s.Apart t ∧ (s + t).Apart u ↔ s.Apart (t + u) ∧ t.Apart u := by
  have := dim_add_le s t
  have := dim_add_le (s + t) u
  have := dim_add_le s (t + u)
  have := dim_add_le t u
  simp only [apart_iff, add_assoc] at *
  omega

@[simp] theorem zero_apart (s : Shape k) : (0 : Shape k).Apart s := apart_iff.mpr (by simp)

@[simp] theorem apart_zero (s : Shape k) : s.Apart 0 := (zero_apart _).symm

namespace Apart

theorem dim_add (h : s.Apart t) : (s + t).dim = s.dim + t.dim := apart_iff.mp h

theorem symm (h : s.Apart t) : t.Apart s := Disjoint.symm h

theorem mono_fits (h : s.Apart t) (hs : u.Fits s) (ht : v.Fits t) : u.Apart v :=
  h.mono hs.space_le ht.space_le

theorem smaller_left (h : s.Apart t) (hs : u.Fits s) : u.Apart t :=
  h.mono_fits hs (.refl _)

theorem smaller_right (h : s.Apart t) (ht : v.Fits t) : s.Apart v :=
  h.mono_fits (.refl _) ht

theorem of_add_left (h : (s + t).Apart u) : s.Apart u :=
  h.smaller_left (fits_add_left ..)

theorem of_add_right (h : (s + t).Apart u) : t.Apart u :=
  h.smaller_left (fits_add_right ..)

theorem left (h : s.Apart (t + u)) : s.Apart t := h.smaller_right (fits_add_left ..)

theorem right (h : s.Apart (t + u)) : s.Apart u := h.smaller_right (fits_add_right ..)

theorem assoc (h : s.Apart t) (g : (s + t).Apart u) : s.Apart (t + u) :=
  (apart_assoc.mp ⟨h, g⟩).1

theorem assoc' (h : s.Apart (t + u)) (g : t.Apart u) : (s + t).Apart u :=
  (apart_assoc.mpr ⟨h, g⟩).2

theorem eq_zero (h : s.Apart t) {ι : Type} {X : QMat ι ℕ}
    (hs : X.RowLE s.I.mat) (ht : X.RowLE t.I.mat) : X = 0 :=
  QMat.rowSpace_eq_bot.mp (bot_unique (h hs.space_le ht.space_le))

theorem padding {p : Finset ℕ} (h : s.Apart (k.coord p)) {a b : Finset ℕ}
    (ha : a ⊆ p) (hb : b ⊆ p) (hd : Disjoint a b) :
    (s + k.coord a).Apart (k.coord b) := by
  apply Apart.assoc'
  · rw [← k.coord_union hd]
    exact h.smaller_right (k.fits_coord (Finset.union_subset ha hb))
  · rw [apart_iff, ← k.coord_union hd]
    simp only [Kinds.dim_coord, Finset.card_union_of_disjoint hd]

end Apart

variable {rw : Bool} {A B : HMat ℕ}

theorem Valid.add_add (h : s.Valid rw A) (g : t.Valid rw B) :
    (s + t).Valid rw (A + B) :=
  (h.mono (fits_add_left ..)).add (g.mono (fits_add_right ..))

theorem Allows.add_add (h : s.Allows A) (g : t.Allows B) :
    (s + t).Allows (A + B) :=
  (h.mono (fits_add_left ..)).add (g.mono (fits_add_right ..))

variable {F G : Face} {w : Wall ℤ}

/-! ## Faces -/

theorem IsFace.subset (h : s.IsFace G) (hs : F ⊆ G) : s.IsFace F :=
  WallDom.IsFace.subset h hs

theorem Point.of_refines (h : s.Point F) (g : s.IsFace G) (r : G.Refines F) :
    s.Point G :=
  ⟨g, g.card_le.antisymm (h.card.ge.trans (h.face.refines_card g r))⟩

theorem Node.of_refines (h : s.Node F) (g : s.IsFace G) (r : G.Refines F) :
    s.Node G :=
  ⟨g, h.le.trans (Nat.add_le_add_right (h.face.refines_card g r) _)⟩

theorem Apart.disjoint_space (h : s.Apart t) (hf : s.IsFace F) (hg : t.IsFace G) :
    Disjoint F.cost.mat.rowSpace G.cost.mat.rowSpace :=
  h.mono hf.valid_cost.rowLE.space_le hg.valid_cost.rowLE.space_le

theorem Apart.disjoint (h : s.Apart t) (hf : s.IsFace F) (hg : t.IsFace G) :
    Disjoint F G :=
  hf.disjoint hg (h.disjoint_space hf hg)

theorem Apart.notMem (h : s.Apart t) (hf : s.IsFace F) (hw : t.Step rw w) : w ∉ F :=
  fun hx => hw.ray.ne (h.eq_zero (hf.step hx).ray.rowLE hw.ray.rowLE)

variable [DecidableEq (Wall ℤ)]

theorem IsFace.erase (h : s.IsFace F) (w : Wall ℤ) : s.IsFace (F.erase w) :=
  WallDom.IsFace.erase h w

theorem IsFace.of_insert (h : s.IsFace (insert w F)) : s.IsFace F :=
  WallDom.IsFace.of_insert h

theorem Point.erase (h : s.Point F) (hw : w ∈ F) : s.Curve (F.erase w) :=
  ⟨h.face.erase w, (Finset.card_erase_add_one hw).trans h.card⟩

theorem Point.of_insert (h : s.Point (insert w F)) (hw : w ∉ F) : s.Curve F :=
  ⟨h.face.of_insert, (Finset.card_insert_of_notMem hw).symm.trans h.card⟩

theorem IsFace.insert (h : s.IsFace F) (hw : s.Step false w) (ht : 0 < w.t)
    (hx : ¬ w.v.RowLE F.cost.mat) : s.IsFace (insert w F) :=
  h.addWall hw ht hx

theorem Curve.insert (h : s.Curve F) (hw : s.Step false w) (ht : 0 < w.t)
    (hx : ¬ w.v.RowLE F.cost.mat) : s.Point (insert w F) :=
  ⟨h.face.insert hw ht hx,
    (Finset.card_insert_of_notMem (h.face.notMem hx)).trans h.card⟩

theorem Node.point_insert (h : s.Node F) (g : s.IsFace (insert w F)) (hw : w ∉ F) :
    s.Point (insert w F) :=
  ⟨g, g.card_le.antisymm (h.le.trans (Finset.card_insert_of_notMem hw).ge)⟩

namespace Apart

theorem face (h : s.Apart t) (hf : s.IsFace F) (hg : t.IsFace G) :
    (s + t).IsFace (F ∪ G) :=
  (hf.mono_fits (fits_add_left ..)).union (hg.mono_fits (fits_add_right ..))
    (h.disjoint_space hf hg)

theorem cost_union (h : s.Apart t) (hf : s.IsFace F) (hg : t.IsFace G) :
    (F ∪ G).cost = F.cost + G.cost :=
  Face.cost_union (h.disjoint hf hg)

theorem point (h : s.Apart t) (hf : s.Point F) (hg : t.Point G) :
    (s + t).Point (F ∪ G) := by
  refine ⟨h.face hf.face hg.face, ?_⟩
  rw [h.dim_add, Finset.card_union_of_disjoint (h.disjoint hf.face hg.face),
    hf.card, hg.card]

theorem curve_left (h : s.Apart t) (hf : s.Curve F) (hg : t.Point G) :
    (s + t).Curve (F ∪ G) := by
  refine ⟨h.face hf.face hg.face, ?_⟩
  rw [h.dim_add, Finset.card_union_of_disjoint (h.disjoint hf.face hg.face),
    hg.card, add_right_comm, hf.card]

theorem curve_right (h : s.Apart t) (hf : s.Point F) (hg : t.Curve G) :
    (s + t).Curve (F ∪ G) := by
  rw [add_comm, Finset.union_comm]
  exact h.symm.curve_left hg hf

theorem node_left (h : s.Apart t) (hf : s.Node F) (hg : t.Point G) :
    (s + t).Node (F ∪ G) := by
  rcases hf.cases with hf|hf
  · exact (h.point hf hg).node
  · exact (h.curve_left hf hg).node

theorem node_right (h : s.Apart t) (hf : s.Point F) (hg : t.Node G) :
    (s + t).Node (F ∪ G) := by
  rw [add_comm, Finset.union_comm]
  exact h.symm.node_left hg hf

end Apart
end Shape

theorem Kinds.apart_coord (k : Kinds) {p q : Finset ℕ} (h : Disjoint p q) :
    (k.coord p).Apart (k.coord q) :=
  (QMat.cols_diagId p).disjoint_rowSpace (QMat.cols_diagId q) h

end OAI.NumberTheory.BSD.RADCOM.C05
