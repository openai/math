module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PBase.DCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Exact matrix reconstruction

An exact map at every sufficiently deep finite prefix
of a point, compatible with downward projection,
specifies a static infinite matrix.  For a family,
if the maps are controlled in Arch at a depth variable
(of logarithmic cost), this matrix gives a PCat arrow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat

open CategoryTheory SharedCat P3.Vol Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {W : C}

section Calc
variable {I : Type*} {b : PBase W I}
variable {X Y : PCat b}
variable {d e k : PLevel b.u}

lemma cutπ_after_mat (f : X.cut d ⟶ Y.cut e) (h : k ≤ e) (i r c) :
    (f ≫ Y.cutπ e k).mat i r c =
      f.mat i ⟨r.val, le_trans r.property (h i)⟩ c := by
  rw [Proj.Hom.mat_comp,mat_cutπ,MF.mul_apply,Matrix.mul_apply]

  have q := congrArg (fun f : X.cut d ⟶ Y.cut e => f.mat i ⟨r.val,r.property.trans (h i)⟩ c)
    (Category.comp_id f)
  rw [Proj.Hom.mat_comp,MF.mul_apply,Matrix.mul_apply] at q
  exact q

lemma cutπ_before_mat (f : X.cut d ⟶ Y.cut e) (i r c)
    (h : (X.l i).d c.val ≤ d i) :
    (X.cutπ k d ≫ f).mat i r c = f.mat i r ⟨c.val,h⟩ := by
  rw [Proj.Hom.mat_comp,MF.mul_apply,Matrix.mul_apply]
  have q := congrArg (fun f : X.cut d ⟶ Y.cut e => f.mat i r ⟨c.val,h⟩)
    (Category.id_comp f)
  rw [Proj.Hom.mat_comp,MF.mul_apply,Matrix.mul_apply] at q
  exact q

lemma cutπ_before_zero (f : X.cut d ⟶ Y.cut e) (i r c)
    (h : d i < (X.l i).d c.val) :
    (X.cutπ k d ≫ f).mat i r c = 0 := by
  rw [Proj.Hom.mat_comp,mat_cutπ,MF.mul_apply,Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [PMatrix.cut_apply,X.depth _ _ _ (lt_of_le_of_lt j.property h).ne,mul_zero]

end Calc

section Point
variable {b : PBase W Unit}

abbrev page (X : PCat b) (n : ℕ) := X.cut (.const _ n)
abbrev pageπ (X : PCat b) (m n : ℕ) : X.page m ⟶ X.page n := X.cutπ _ _

/-- Exact compatible maps at all sufficiently deep prefixes. -/
structure Thread (X Y : PCat b) (h : ℕ) where
  atLevel {m} : h ≤ m → (X.page m ⟶ Y.page m)
  proj {m n} (hm : h ≤ m) (hn : m ≤ n) :
    atLevel (hm.trans hn) ≫ Y.pageπ n m = X.pageπ n m ≫ atLevel hm

namespace Thread

variable {X Y : PCat b} {h : ℕ} (t : Thread X Y h)

def mat : PMatrix (End W) Y.l X.l :=
  .of fun i r c =>
    let m := max h (max ((X.l i).d c) ((Y.l i).d r))
    (t.atLevel (show h ≤ m from le_max_left ..)).mat i
      ⟨r,(le_max_right ..).trans (le_max_right ..)⟩
      ⟨c,(le_max_left ..).trans (le_max_right ..)⟩

lemma mat_at {m} (hm : h ≤ m) (i r c) (hr : (Y.l i).d r ≤ m) (hc : (X.l i).d c ≤ m) :
    t.mat i r c = (t.atLevel hm).mat i ⟨r,hr⟩ ⟨c,hc⟩ := by
  let n := max h (max ((X.l i).d c) ((Y.l i).d r))
  have hn : n ≤ m := max_le hm (max_le hc hr)

  have rn : (Y.l i).d r ≤ n := (le_max_right ..).trans (le_max_right ..)
  have cn : (X.l i).d c ≤ n := (le_max_left ..).trans (le_max_right ..)
  have q := congrArg (fun f => f.mat i ⟨r,rn⟩ ⟨c,hc⟩)
    (t.proj (le_max_left ..) hn)
  rw [cutπ_after_mat _ (fun _ => hn),cutπ_before_mat _ _ _ _ cn] at q
  exact q.symm

lemma mat_zero {m} (hm : h ≤ m) (i r c) (hr : (Y.l i).d r ≤ m) (hc : m < (X.l i).d c) :
    t.mat i r c = 0 := by
  rw [t.mat_at (hm.trans hc.le) _ _ _ (hr.trans hc.le) le_rfl]
  have q := congrArg (fun f => f.mat i ⟨r,hr⟩ ⟨c,le_rfl⟩)
    (t.proj hm hc.le)
  rw [cutπ_after_mat _ (fun _ => hc.le),cutπ_before_zero _ _ _ _ hc] at q
  exact q

lemma cut_mat {m} (hm : h ≤ m) :
    t.mat.cut (.const b.u m) (.const b.u m) = (t.atLevel hm).mat := by
  ext i r c
  exact t.mat_at hm i _ _ r.2 c.2

lemma cut_ext {M : PMatrix (End W) Y.l X.l}
    (eq : ∀ {m} (hm : h ≤ m), M.cut (.const b.u m) (.const b.u m) = (t.atLevel hm).mat) :
    M = t.mat := by
  refine PMatrix.ext fun i r c => ?_
  let m := max h (max ((X.l i).d c) ((Y.l i).d r))
  exact congrArg (fun f => f i
      ⟨r,(le_max_right ..).trans (le_max_right ..)⟩
      ⟨c,(le_max_left ..).trans (le_max_right ..)⟩)
    (eq (show h ≤ m from le_max_left ..))

lemma mat_e : t.mat * X.e = t.mat := by
  refine t.cut_ext fun {m} hm => ?_
  rw [← PMatrix.cut_mul_right_of_depth _ _ X.depth le_rfl,t.cut_mat hm]
  have h := congrArg Proj.Hom.mat (Category.id_comp (t.atLevel hm))
  rw [Proj.Hom.mat_comp] at h
  exact h

lemma e_mat : Y.e * t.mat = t.mat := by
  refine t.cut_ext fun {m} hm => ?_
  rw [← (Y.e.respects_of_depth Y.depth le_rfl).cut_mul,t.cut_mat hm]
  have h := congrArg Proj.Hom.mat (Category.comp_id (t.atLevel hm))
  rw [Proj.Hom.mat_comp] at h
  exact h

end Thread
end Point

variable {I : Type*} {b : PBase W I}

abbrev slice (X : PCat b) (i : I) := (point _ i).obj X

/-- A family of compatible pointwise maps. -/
structure Spool (X Y : PCat b) where
  h : I → ℕ
  thread : ∀ i, Thread (X.slice i) (Y.slice i) (h i)

namespace Spool

variable {X Y : PCat b} (s : Spool X Y)

def mat : PMatrix (End W) Y.l X.l :=
  .of fun i => (s.thread i).mat ()

lemma mat_e : s.mat * X.e = s.mat :=
  funext fun i => congrFun (s.thread i).mat_e ()

lemma e_mat : Y.e * s.mat = s.mat :=
  funext fun i => congrFun (s.thread i).e_mat ()

lemma respects {d : PLevel b.u} (hd : ∀ i, s.h i ≤ d i) : s.mat.Respects d d :=
  fun i r c => (s.thread i).mat_zero (hd i) () r c


lemma supported (i r c) : s.mat i r c ∈ b.S i :=
  ((s.thread i).atLevel (show s.h i ≤ max _ (max ((X.l i).d c) ((Y.l i).d r)) from
    le_max_left ..)).good.mem ()
    ⟨r,(le_max_right ..).trans (le_max_right ..)⟩ ⟨c,(le_max_left ..).trans (le_max_right ..)⟩

structure Light : Prop where
  bill : Poly b.u (fun i => (s.h i : ℝ) / b.rate i)
  weight : Weight (PCoord.param b.u) (fun _ => 0) s.mat.entry

/-- Lightness from control at one variable depth (covering all),
given as one Arch map. -/
lemma packed
    (bill : Poly b.u (fun i => (s.h i : ℝ) / b.rate i)) {d : PLevel b.D.u}
    (hd : ∀ p, s.h p.1 ≤ d p) (cover : ∀ p, p.2 ≤ d p)
    (f : (b.toD.obj X).cut d ⟶ (b.toD.obj Y).cut d)
    (hf : ∀ p, (b.D.can_point p).arch.functor.map f =
      (s.thread p.1).atLevel (hd p)) :
    s.Light := by
  refine ⟨bill,?_⟩
  let p (e : PCoord Y.l X.l) := (e.i,max e.dx e.dy)
  let q (e : PCoord Y.l X.l) :
      PCoord.Cut d d (b.toD.obj Y).l (b.toD.obj X).l :=
    ⟨p e,⟨e.row,le_trans (le_max_right ..) (cover (p e))⟩,
      ⟨e.col,le_trans (le_max_left ..) (cover (p e))⟩⟩
  have hw := f.good.wt.reindex q

  have hu : Poly (PCoord.param b.u) (fun e => b.D.u (p e)) := by
    simp only [p,PBase.D_u,Nat.cast_max]
    unfold PCoord.param
    growth_bound
  refine (hw.mono hu).congr fun e => ?_
  exact (congrArg (fun f => f.mat () (q e).2.1 (q e).2.2) (hf (p e))).trans
    ((s.thread e.i).mat_at (hd (p e)) _ _ _ (q e).2.1.2 (q e).2.2.2).symm

namespace Light
variable {s} (h : s.Light)
include h

lemma decay : s.mat.const.Decay b 0 PMatrix.dropF := by
  refine PMatrix.decay_const_of_band h.weight h.bill fun e he => ?_
  unfold PMatrix.dropF
  split
  · rename_i hlt
    suffices e.dx ≤ s.h e.i by exact_mod_cast this
    by_contra! hd
    exact he ((s.thread e.i).mat_zero (le_max_left ..) () _ _ (le_max_right ..)
      (max_lt hd hlt))
  · exact Nat.cast_nonneg _

/-- The reconstructed PCat arrow (definitionally pointwise). -/
def wind : X ⟶ Y :=
  ofStatic s.mat s.mat_e s.e_mat s.supported h.decay.delay_of_dropF

lemma floor : h.wind.floor = s.mat := rfl

lemma static : h.wind.Static := rfl

lemma forward : Forward h.wind := h.decay

lemma respects {d : PLevel b.u} (hd : ∀ i, s.h i ≤ d i) :
    h.wind.floor.Respects d d := s.respects hd

lemma point_cut (i : I) {m} (hm : s.h i ≤ m) :
    ((point _ i).map h.wind).cut (.const _ m) (.const _ m) =
      (s.thread i).atLevel hm :=
  Proj.Hom.ext ((s.thread i).cut_mat hm)

lemma cut {d : PLevel b.u} (hd : ∀ i, s.h i ≤ d i) (f : X.cut d ⟶ Y.cut d)
    (hf : ∀ i, (b.can_point i).arch.functor.map f = (s.thread i).atLevel (hd i)) :
    h.wind.cut d d = f :=
  Proj.Hom.ext <| funext fun i =>
    congrArg (fun g => g.mat ()) ((h.point_cut i (hd i)).trans (hf i).symm)

end Light
end Spool


lemma Hom.Static.ext_cut {X Y : PCat b} {f g : X ⟶ Y} (hf : f.Static) (hg : g.Static)
    (h : ∀ n : ℕ, ∃ m k, n ≤ m ∧ n ≤ k ∧
      f.cut (.const _ m) (.const _ k) = g.cut (.const _ m) (.const _ k)) :
    f = g := by
  refine hf.ext hg (PMatrix.ext fun i r c => ?_)
  obtain ⟨m,k,hm,hk,e⟩ := h (max ((X.l i).d c) ((Y.l i).d r))
  exact congrArg (fun f => f.mat i ⟨r,(le_max_right ..).trans hk⟩
    ⟨c,(le_max_left ..).trans hm⟩) e

section Two
variable {b' : PBase W Unit}

/-- Two-way exact compatible maps. -/
structure CableThread (X Y : PCat b') (h : ℕ) where
  atLevel {m} : h ≤ m → (X.page m ≅ Y.page m)
  proj {m n} (hm : h ≤ m) (hn : m ≤ n) :
    (atLevel (hm.trans hn)).hom ≫ Y.pageπ n m = X.pageπ n m ≫ (atLevel hm).hom

namespace CableThread

variable {X Y : PCat b'} {h : ℕ} (t : CableThread X Y h)

abbrev thread : Thread X Y h :=
  ⟨fun hm => (t.atLevel hm).hom,t.proj⟩

@[instance_reducible] def symm : CableThread Y X h where
  atLevel hm := (t.atLevel hm).symm
  proj hm hn := by
    simp only [Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← Category.assoc, t.proj hm hn,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]

end CableThread
end Two

structure CableSpool (X Y : PCat b) where
  h : I → ℕ
  wire : ∀ i, CableThread (X.slice i) (Y.slice i) (h i)

namespace CableSpool
variable {X Y : PCat b} (s : CableSpool X Y)

abbrev thread : Spool X Y := ⟨s.h,fun i => (s.wire i).thread⟩

abbrev symm : CableSpool Y X := ⟨s.h,fun i => (s.wire i).symm⟩

structure Light : Prop where
  hom : s.thread.Light
  inv : s.symm.thread.Light

lemma packed
    (bill : Poly b.u (fun i => (s.h i : ℝ) / b.rate i)) {d : PLevel b.D.u}
    (hd : ∀ p, s.h p.1 ≤ d p) (cover : ∀ p, p.2 ≤ d p)
    (f : (b.toD.obj X).cut d ≅ (b.toD.obj Y).cut d)
    (hf : ∀ p, (b.D.can_point p).arch.functor.mapIso f =
      (s.wire p.1).atLevel (hd p)) :
    s.Light :=
  ⟨s.thread.packed bill hd cover f.hom (fun p => congrArg Iso.hom (hf p)),
    s.symm.thread.packed bill hd cover f.inv (fun p => congrArg Iso.inv (hf p))⟩


namespace Light
variable {s} (h : s.Light)
include h

lemma symm : s.symm.Light := ⟨h.inv,h.hom⟩

lemma hom_inv_id : h.hom.wind ≫ h.inv.wind = 𝟙 X := by
  apply point_ext
  intro i
  rw [Functor.map_comp,CategoryTheory.Functor.map_id]
  apply Hom.Static.ext_cut ((h.hom.static.reindex _).comp (h.inv.static.reindex _)) static_id
  intro n
  let m := max n (s.h i)
  refine ⟨m,m,le_max_left ..,le_max_left ..,?_⟩
  have hm : s.h i ≤ m := le_max_right ..
  have r : ((point _ i).map h.inv.wind).floor.Respects (.const (b.point i).u m) (.const _ m) :=
    fun _ => (s.symm.thread.thread i).mat_zero hm ()
  rw [cut_comp _ _ r,h.hom.point_cut _ hm,h.inv.point_cut _ hm]
  exact ((s.wire i).atLevel hm).hom_inv_id

@[instance_reducible]
def wind : X ≅ Y := ⟨h.hom.wind,h.inv.wind,h.hom_inv_id,h.symm.hom_inv_id⟩

lemma cut {d : PLevel b.u} (hd : ∀ i, s.h i ≤ d i) (f : X.cut d ≅ Y.cut d)
    (hf : ∀ i, (b.can_point i).arch.functor.mapIso f = (s.wire i).atLevel (hd i)) :
    h.wind.hom.cut d d = f.hom :=
  h.hom.cut hd _ (fun i => congrArg Iso.hom (hf i))

end Light
end CableSpool
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat
