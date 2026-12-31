module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shutter
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Low
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SameFace

/-!
# Scores on edges and detection
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

namespace Sys
open Venue
variable {R : Type} [Ring R] {h : ℝ} (G : Germ R h) {J : Set ℕ}

lemma live_point {i} (hi : i ∈ J) : Live J {i} :=
  ⟨singleton_nonempty i, by simpa⟩

lemma live_pair {i j} (hi : i ∈ J) (hj : j ∈ J) : Live J {i,j} :=
  ⟨insert_nonempty .., by simp [Set.insert_subset_iff, hi,hj]⟩

abbrev atVertex (J : Set ℕ) (i : ℕ) :=
  G.read J (point h i) {i}

abbrev vertices (J : Set ℕ) :=
  LinearMap.pi fun i : ↥J => G.atVertex J i

lemma vertex_bij (i : ℕ) :
    Bijective (G.evalShort (A := Area.full {i}) (point h i)
      (Fan.area_le_full.mpr le_rfl)) := by
  have e : (point h i).val.area = Area.full {i} := Fan.vertex_area i
  let F (A : Area) (d : (point h i).val.area ≤ A) := Bijective (G.evalShort (point h i) d)
  have k (A) (d : (point h i).val.area = A) : F A d.le := by
    subst A; exact G.counit_bijective _
  exact k _ e

lemma vertices_ext {x y : G.extend.block J}
    (hx : (G.extend.block J).p 1 x = x) (hy : (G.extend.block J).p 1 y = y)
    (e : ∀ i ∈ J, G.atVertex J i x = G.atVertex J i y) :
    x = y := by
  apply ext_one _ (Plan.full J).scene _ _ hx hy

  intro i hi
  apply (G.vertex_bij i).1
  have q : i ∈ J := hi.down.2 (mem_singleton_self _)
  have z := e i q
  rw [atVertex, read_good _ _ (live_point q) le_rfl, read_good _ _ (live_point q) le_rfl] at z
  exact z

lemma exists_vertices (y : ∀ i : ↥J, G.val (point h i)) :
    ∃ x, (G.extend.block J).p 1 x = x ∧ G.vertices J x = y := by
  choose z ok using fun i (hi : Live J {i}) =>
    (G.vertex_bij i).2 (y ⟨i,hi.2 (mem_singleton_self _)⟩)
  obtain ⟨x,hx,eq⟩ := G.extend.exists_one (Plan.full J).scene z
  refine ⟨x,hx,?_⟩
  funext i
  change G.atVertex J i x = y i
  rw [atVertex, read_good _ _ (live_point i.property) le_rfl, eq]
  exact ok _ _

lemma read_d_pair {i j} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j)
    (D : ShortFan h) (ki : D ≤ point h i) (kj : D ≤ point h j)
    (x : G.extend.block J) :
    G.read J D {i,j} ((G.extend.block J).d x) =
      G.res kj (G.atVertex J j x) - G.res ki (G.atVertex J i x) := by
  have sub : {i,j} ⊆ D.val.face :=
    insert_subset (ki.1 (mem_singleton_self _)) kj.1
  rw [atVertex, atVertex, res_read _ kj (live_point hj) le_rfl,
    res_read _ ki (live_point hi) le_rfl, read_good _ D (live_pair hi hj) sub]
  rw [G.extend.d_pair (Plan.full J).scene x lt (live_point hi) (live_point hj), map_sub,
    evalShort_res, evalShort_res, read_good _ D (live_point hj) kj.1,
    read_good _ D (live_point hi) ki.1]

lemma zero_pairs [SysAPI] (g : G.Local) (x : G.extend.block J)
    (hx : (G.extend.block J).p 2 x = x)
    (e : ∀ i ∈ J, ∀ j ∈ J, i < j → ∀ D : ShortFan h, D.val.face = {i,j} →
      G.read J D {i,j} x = 0) :
    x = 0 := by
  apply ext_two _ (Plan.full J).scene _ _ hx (map_zero _)
  intro i j lt hs
  apply g.face_ext g.horizon le_rfl hs.down.1
  intro D face _
  have hi : i ∈ J := hs.down.2 (mem_insert_self _ _)
  have hj : j ∈ J := hs.down.2 (mem_insert_of_mem (mem_singleton_self _))
  have z := e i hi j hj lt D face
  rw [read_good _ D (live_pair hi hj) face.ge] at z
  exact z

end Sys

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {S : Finset VPlace} {h : ℝ}
variable (V : Venue B) (c : Scene S h)
variable (A : Coat S) (v : ↥S) {T : Coef} (l : Lens T A.M) (hl : l.Good A.dye v)
variable (J : Finset ℕ)

abbrev block := (V.core c A).extend.block J

abbrev project : V.geo c A ⟶d V.block c A J :=
  (V.core c A).extend.project (.full ↑J)

abbrev shot (t : W.val T) : V.geo c A :=
  V.shoot c A 1 (Packets.single A v (packet.lens V.exact l hl t))

lemma shot_p (t) : (V.geo c A).p 2 (V.shot c A v l hl t) = V.shot c A v l hl t :=
  V.shoot_p c A _

lemma shot_d (t) : (V.geo c A).d (V.shot c A v l hl t) = 0 := by
  rw [shot, shoot_d, Packets.d_single, packet.d_lens, map_zero, map_zero]

include hl in
lemma lens_diag (g) : l g g = 0 :=
  AddMonoidHom.ext fun x => by simpa using hl.cocycle g g g x

include hl V in
lemma flash_at (D : Test) (i j) (hi : i ∈ D.face) (hj : j ∈ D.face) (t g) :
    B.At g (B.flash A.dye v l D i j t)
      (B.nomL A.M D v (W.map (A.dye (g D.root)) (W.map (l (g i) (g j)) t))) := by
  rw [← V.exact.comp]
  exact V.lib.flash_ok A.good.toAction hl D i j hi hj g t

include hl V in
lemma flash_diag (D : Test) (i) (hi : i ∈ D.face) (t) :
    B.flash A.dye v l D i i t = 0 := by
  apply V.lib.at_ext
  intro g
  have z := V.flash_at A v l hl D i i hi hi t g
  rw [lens_diag A v l hl, V.exact.zero, map_zero, map_zero] at z
  exact z

include hl V in
lemma flash_swap (D : Test) (i j) (hi : i ∈ D.face) (hj : j ∈ D.face) (t) :
    B.flash A.dye v l D i j t = - B.flash A.dye v l D j i t := by
  rw [eq_neg_iff_add_eq_zero]
  apply V.lib.at_ext
  intro g
  have z := (V.flash_at A v l hl D i j hi hj t g).add (V.flash_at A v l hl D j i hj hi t g)
  have e : l (g i) (g j) + l (g j) (g i) = l (g i) (g i) :=
    AddMonoidHom.ext (fun _ => (hl.cocycle _ _ _ _).symm)
  rw [← map_add, ← map_add, ← V.exact.add, e, lens_diag A v l hl,
      V.exact.zero, map_zero, map_zero] at z
  exact z

lemma read_shot (t) (i j) (lt : i < j) (D : ShortFan h) (sub : {i,j} ⊆ D.val.face) :
    (V.core c A).read Set.univ D {i,j} (V.shot c A v l hl t) =
      (B.fil A.M D.val.test).light S v (B.flash A.dye v l D.val.test i j t) := by
  have size : ({i,j} : Finset ℕ).card = 1+1 := by simp [lt.ne]
  rw [shot, shoot_single, read_pay, V.read_render A _ sub size]
  congr 1
  apply Shows.unique (V.shows_rawValue A _ sub size) V.lib.toBasic
  intro g
  simp only [wireValue, faceRow_pair lt]
  exact V.flash_at A v l hl _ i j (sub (by simp)) (sub (by simp)) t g

include V hl in
lemma exam_of_ordered (x : B.Paper S A.M T J)
    (ok : ∀ (D : ShortFan h) (i j : ↥J), i < j → D.val.face = {i.val,j.val} →
      ∀ ki kj, B.score S A.dye v l J D i j ki kj x = 0) :
    x ∈ B.exam S h A.dye v l J := by
  rw [B.mem_exam]
  intro D hd i j face ki kj
  have hi : i.val ∈ D.test.face := (D.le_vertex _).mp ki
  have hj : j.val ∈ D.test.face := (D.le_vertex _).mp kj
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact ok ⟨D,hd⟩ i j lt face ki kj
  · rw [score_apply, V.flash_diag A v l hl _ _ hi, map_zero, sub_self, sub_self]
  · have z := ok ⟨D,hd⟩ j i lt (face.trans (pair_comm ..)) kj ki
    change B.score _ _ _ _ _ D _ _ _ _ _ = 0 at z
    rw [score_apply, sub_eq_zero] at z
    rw [score_apply, V.flash_swap A v l hl _ _ _ hi hj, map_neg, ← z, neg_sub, sub_self]

abbrev tuple : V.block c A J →ₗ[E.R] (∀ i : ↥J, B.p S A.M (Fan.vertex i)) :=
  (V.core c A).vertices J

def fault (t : W.val T) (x : V.block c A J) :=
  (V.block c A J).d x - (V.project c A J).f (V.shot c A v l hl t)

lemma read_fault (t x) (D : ShortFan h) (i j : ↥J) (lt : i < j)
    (ki : D.val ≤ Fan.vertex i) (kj : D.val ≤ Fan.vertex j) :
    (V.core c A).read J D {i.val,j.val} (V.fault c A v l hl J t x) =
      B.score S A.dye v l J D i j ki kj (t, V.tuple c A J x) := by
  have sub : {i.val,j.val} ⊆ D.val.face :=
    insert_subset (ki.1 (mem_singleton_self _)) kj.1
  have hi : i.val ∈ (J : Set ℕ) := i.property
  have hj : j.val ∈ (J : Set ℕ) := j.property
  rw [fault, map_sub, Sys.read_d_pair _ hi hj lt D ki kj, project,
    Sys.read_project _ _ (Sys.live_pair hi hj) sub, V.read_shot c A v l hl _ _ _ lt D sub]
  rfl

lemma p_fault (t x) (hx : (V.block c A J).p 1 x = x) :
    (V.block c A J).p 2 (V.fault c A v l hl J t x) = V.fault c A v l hl J t x := by
  rw [fault, map_sub, pd, show (2:ℤ)-1 = 1 by decide, hx, Hom.p_f, shot_p]

lemma d_fault (t x) :
    (V.block c A J).d (V.fault c A v l hl J t x) = 0 := by
  rw [fault, map_sub, dd, Hom.d_f, shot_d, map_zero, sub_self]

lemma mem_exam_iff [SysAPI] (t x) (hx : (V.block c A J).p 1 x = x) :
    (t, V.tuple c A J x) ∈ B.exam S h A.dye v l J ↔
      (V.block c A J).d x = (V.project c A J).f (V.shot c A v l hl t) := by
  rw [← sub_eq_zero]
  change _ ↔ V.fault c A v l hl J t x = 0
  constructor
  · rw [B.mem_exam]
    intro eq
    apply (V.core c A).zero_pairs (V.book.chapter c A.good).compact _
      (V.p_fault c A v l hl J _ _ hx)
    intro i hi j hj lt D face
    have ki : D.val ≤ Fan.vertex i := (D.val.le_vertex i).mpr (by simp [face])
    have kj : D.val ≤ Fan.vertex j := (D.val.le_vertex j).mpr (by simp [face])
    exact (V.read_fault c A v l hl J t x D ⟨i,hi⟩ ⟨j,hj⟩ lt ki kj).trans
      (eq D D.property _ _ face ki kj)
  · intro z
    apply V.exam_of_ordered A v l hl
    intro D i j lt face ki kj
    rw [← V.read_fault c A v l hl J t x D i j lt ki kj, z, map_zero]

include hl c in
lemma tiled [SysAPI] [JoinAPI] (many : 4 ≤ J.card) (y : B.Paper S A.M T J)
    (tile : TiledEdges V.b J h (fun X i j ki kj => B.score S A.dye v l J X i j ki kj y = 0)) :
    y ∈ B.exam S h A.dye v l J := by
  rcases y with ⟨t,ys⟩
  obtain ⟨x,hx,rfl⟩ : ∃ x, (V.block c A J).p 1 x = x ∧ V.tuple c A J x = ys :=
    (V.core c A).exists_vertices ys
  obtain ⟨lo,hi,H,spec,edges⟩ := tile
  have pads (i : ℕ) :
      ∃ w : Win, i ∈ J → V.b i < w.mass ∧ w.Short h ∧ ∀ t, 0 < w t →
        lo i < t ∧ t < hi i ∧ w t ≤ H i := by
    by_cases m : i ∈ J
    · obtain ⟨lt,sz,p,cost⟩ := spec i m
      obtain ⟨w,ok⟩ := JoinAPI.pad _ _ _ _ h lt p cost (sz.trans (half_lt_self c.pos))
      exact ⟨w,fun _ => ok⟩
    · exact ⟨0,fun q => (m q).elim⟩
  choose pad good using pads
  rw [V.mem_exam_iff c A v l hl J t x hx, ← sub_eq_zero]
  change V.fault c A v l hl J t x = 0
  apply JoinAPI.edge _ (V.palm c A) J (by omega) _
    (V.d_fault c A v l hl J t x) (V.p_fault c A v l hl J t x hx)
    pad (fun i m => (good i m).2.1) (fun i m => (good i m).1)

  intro i mi j mj lt hs
  obtain ⟨D,ki,kj,face,short,z,mask⟩ := edges ⟨i,mi⟩ ⟨j,mj⟩ lt
  change D.face = {i,j} at face
  refine ⟨D,face,?_,?_⟩
  · intro u di dj
    apply mask
    intro k mk
    rw [face] at mk
    have m : k ∈ J := hs.2 mk
    have d : u.a k < pad k (u.t k) := by
      rcases show k = i ∨ k = j by simpa using mk with rfl|rfl
      · exact di
      · exact dj
    obtain ⟨l,r,s⟩ := (good k m).2.2 _ ((u.pos k).trans d)
    exact ⟨l.le,r.le,d.le.trans s⟩
  · let F : ShortFan h := ⟨D,short⟩
    have read : (V.core c A).read J F {i,j} (V.fault c A v l hl J t x) = 0 :=
      (V.read_fault c A v l hl J t x F ⟨i,mi⟩ ⟨j,mj⟩ lt ki kj).trans z
    rw [Sys.read_good _ F hs face.ge] at read
    apply ((V.core c A).counit_bijective F).1
    rw [map_zero]
    exact read

lemma detects [SysAPI] [JoinAPI] : B.Detects V.b :=
  fun {_ _ a l _ _ v J} c g hl => V.tiled c ⟨_,a,g⟩ v l hl J

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
