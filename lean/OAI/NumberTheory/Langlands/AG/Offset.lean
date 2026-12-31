module

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import OAI.NumberTheory.Langlands.AG.PairDesc
public import OAI.NumberTheory.Langlands.AG.EQC
public import OAI.NumberTheory.Langlands.QCProd
public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.FpqcTools
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-! # Torsors under vector bundles: homogenization of translation cocycles -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space QC

variable {k : Type} [CommRing k] {X U : Space k}

/-- Change of origins; `δ u v` means origin at u minus origin at v. -/
structure Offset (p : ℕ) (c : U ⟶ X) (N : QC X) where
  δ {A : CommAlgCat.{0} k} [PerfectRing A p] (u v : U A)
    (e : c.app u = c.app v) : N.obj (c.app v)
  add {A : CommAlgCat.{0} k} [PerfectRing A p] (u v w : U A) (e e') :
    N.move e' (δ u v e) + δ v w e' = δ u w (e.trans e')
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (u v : U A) (e) :
    N.map φ (c.naturality ..).symm (δ u v e) = δ (U.map φ u) (U.map φ v) (by simp [e])

namespace Offset

variable {p : ℕ} {c : U ⟶ X} {N : QC X} (d : Offset p c N)
  {A B : CommAlgCat.{0} k}

variable (c N) in
abbrev module' := ((pull c).obj N).prod (unit U)

section
variable [PerfectRing A p]

@[expose] def tr (u v : U A) (e : c.app u = c.app v) :
    (N.obj (c.app u) × A) →ₗ[A] (N.obj (c.app v) × A) where
  toFun z := (N.move e z.1 + z.2 • d.δ u v e, z.2)
  map_add' := fun z w => Prod.ext (by
    change N.move _ (z.1+w.1) + (z.2+w.2) • _ =
      (N.move _ z.1 + z.2 • _) + (N.move _ w.1 + w.2 • _)
    rw [move_add,add_smul]; abel) rfl
  map_smul' := fun a z => Prod.ext (by
    change N.move _ (a • z.1) + (a*z.2) • _ =
      a • (N.move _ z.1 + z.2 • _)
    rw [move_smul,mul_smul,smul_add]) rfl

lemma tr_tr (u v w : U A) (e e') (z) :
    d.tr v w e' (d.tr u v e z) = d.tr u w (e.trans e') z := by
  refine Prod.ext ?_ rfl
  change N.move _ (N.move _ z.1 + z.2 • _)+z.2 • _ = N.move _ z.1 + z.2 • _
  rw [move_add,move_smul,move_move,add_assoc,← smul_add,d.add]


lemma self (u : U A) : d.δ u u rfl = 0 := by simpa using d.add u u u rfl rfl

lemma tr_self (u : U A) (z) : d.tr u u rfl z = z := by
  refine Prod.ext ?_ rfl
  change z.1 + z.2 • d.δ u u rfl = z.1
  rw [self,smul_zero,add_zero]

lemma tr_bij (u v : U A) (e) : Function.Bijective (d.tr u v e) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨d.tr v u e.symm, ?_, ?_⟩
  all_goals intro z; rw [tr_tr,tr_self]

lemma tr_map [PerfectRing B p] (φ : A ⟶ B) (u v : U A) (e e')
    (z : N.obj (c.app u) × A) :
    (module' c N).map φ rfl (d.tr u v e z) =
      d.tr (U.map φ u) (U.map φ v) e' ((module' c N).map φ rfl z) := by
  have h :
      N.map φ (c.naturality φ v).symm (N.move e z.1 + z.2 • d.δ u v e) =
      N.move e' (N.map φ (c.naturality ..).symm z.1) + φ z.2 • d.δ _ _ e' := by
    rw [N.map_add',N.map_smul',d.map,move_map,map_move]
  exact Prod.ext h rfl

end

lemma pr {u v : U A} {a} (h : (GD.pair c).Edge a u v) :
    c.app u = c.app v := by rw [← h.src,← h.tgt]; exact a.property

@[expose] def data : EQC.OnPerfect p (GD.pair c) (module' c N) where
  act h := d.tr _ _ (pr h)
  bij h := d.tr_bij ..
  comp h h' z := d.tr_tr ..
  map_act := by
    intro A B _ _ x y x' y' a a' φ h h' hx hy _ m
    subst x'; subst y'
    exact d.tr_map ..

variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable [PerfectLocal p X] [PerfectLocal p U]

instance : PerfectLocal p (GD.pair c).arr :=
  inferInstanceAs (PerfectLocal p (pb c c))

abbrev eq := d.data.extend


private lemma snd (u v : U A) (e) (m) :
    (d.eq.act (GD.pair_edge u v e) m).2 = m.2 := by
  let f : d.eq.val ⟶ unit U := QC.snd _ _
  have h : d.eq.transportHom ≫ (pull (GD.pair c).tgt).map f =
      (pull (GD.pair c).src).map f := by
    refine QC.perfect_ext p fun B _ a z => ?_
    have t := d.data.extend_act (a := a) ⟨rfl,rfl⟩
    exact congrArg Prod.snd (DFunLike.congr_fun t z)
  exact congrArg (fun g => g.app ⟨(u,v),e⟩ m) h

/-- Homogenization of a torsor. -/
structure Hull (d : Offset p c N) where
  D : EQC.PairDesc d.eq
  q : D.N ⟶ unit X
  proj {A : CommAlgCat.{0} k} (u : U A) (m : d.eq.val.obj u) :
    q.app (c.app u) (D.iso.hom.app u m) = m.2


lemma Hull.exists (hc : ZarSurj c) : Nonempty d.Hull := by
  obtain ⟨D⟩ := EQC.PairDesc.exists hc d.eq
  let f : (pull c).obj D.N ⟶ (pull c).obj (unit X) := D.iso.inv ≫ QC.snd _ _
  have hf {A} (u : U A) (m : d.eq.val.obj u) :
      f.app u (D.iso.hom.app u m) = m.2 :=
    congrArg Prod.snd ((QC.appEquiv D.iso u).symm_apply_apply m)
  have agree {A} (u v : U A) (e : c.app u = c.app v) (m) :
      (unit X).move e (f.app u m) = f.app v (D.N.move e m) := by
    obtain ⟨m,rfl⟩ := (QC.appEquiv D.iso u).surjective m
    have mu {x y : X A} (i : x = y) (m) : (unit X).move i m = m := by cases i; rfl
    rw [QC.appEquiv_apply,hf,← D.act,hf,d.snd,mu]
  obtain ⟨q,hq⟩ := hc.fpqc.joint.exists_qc_hom (M := D.N) (N := unit X)
    (fun _ => f) (fun _ _ => @agree)
  refine ⟨⟨D,q,fun u m => ?_⟩⟩
  change ((pull c).map q).app u _ = _
  rw [hq (),hf]


namespace Hull
variable {d} (h : d.Hull)

abbrev chart (u : U A) :
    (N.obj (c.app u) × A) ≃ₗ[A] h.D.N.obj (c.app u) :=
  QC.appEquiv h.D.iso u

lemma q_chart (u : U A) (z) :
    h.q.app (c.app u) (h.chart u z) = z.2 := h.proj u z

lemma map_chart (φ : A ⟶ B) (u : U A) (z) :
    h.D.N.map φ (c.naturality ..).symm (h.chart u z) =
      h.chart (U.map φ u) (N.map φ (c.naturality ..).symm z.1, φ z.2) :=
  (h.D.iso.hom.naturality φ rfl z).symm

lemma move_chart [PerfectRing A p] (u v : U A) (e) (z) :
    h.D.N.move e (h.chart u z) = h.chart v (d.tr u v e z) := by
  refine (h.D.act u v e z).symm.trans ?_
  exact congrArg (h.chart v) (DFunLike.congr_fun (d.data.extend_act _) z)

lemma surjective (hc : ZarSurj c) : Surjective h.q := by
  intro A x
  apply h.q.app_surjective_of_fLocal
  apply (hc x).fpqc.mono
  rintro B φ ⟨u,hu⟩
  rw [← hu]
  exact fun t => ⟨h.chart u (0,t), h.q_chart ..⟩

lemma rank (hc : ZarSurj c) {n} (hr : N.HasRank n) : h.D.N.HasRank (n+1) :=
  h.D.rank hc (fun _ u => (hr (c.app u)).prod (HasRank.self _))

end Hull

structure Correction (d : Offset p c N) where
  atU {A : CommAlgCat.{0} k} (u : U A) : N.obj (c.app u)
  natural {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (u : U A) :
    N.map φ (c.naturality ..).symm (atU u) = atU (U.map φ u)
  changeOrigin {A : CommAlgCat.{0} k} [PerfectRing A p] (u v : U A) (e) :
    N.move e (atU u) + d.δ u v e = atU v


private lemma Hull.correction (h : d.Hull) (s : h.D.N.Sec)
    (hs : ∀ {A} (x : X A), h.q.app x (s.eval x) = (1 : A)) :
    Nonempty d.Correction := by
  let f {A} (u : U A) := (h.chart u).symm (s.eval (c.app u))
  have hf {A} (u : U A) : h.chart u (f u) = s.eval (c.app u) :=
    (h.chart u).apply_symm_apply _
  refine ⟨⟨fun u => (f u).1, ?_, ?_⟩⟩
  · intro A B φ u
    have H := h.map_chart φ u (f u)
    rw [hf,s.naturality,← hf] at H
    exact congrArg Prod.fst ((h.chart _).injective H.symm)
  · intro A _ u v e
    have H := h.move_chart u v e (f u)
    rw [hf,s.move_eval,← hf] at H
    have t : (f u).2 = 1 := by rw [← h.q_chart, hf]; exact hs _
    have g : N.move e (f u).1 + (f u).2 • d.δ u v e = (f v).1 :=
      congrArg Prod.fst ((h.chart _).injective H.symm)
    rwa [t,one_smul] at g

lemma correct {c : U ⟶ Spec A} [PerfectLocal p (Spec A)] {N : QC (Spec A)}
    (d : Offset p c N) (hc : ZarSurj c) : Nonempty d.Correction := by
  obtain ⟨h⟩ := Hull.exists d hc
  obtain ⟨m,hm⟩ := h.surjective hc (𝟙 A) (1 : A)
  refine Hull.correction d h (specSec m) ?_
  intro B x
  erw [specSec_eval,Hom.app_specMap,hm]
  exact map_one (CommAlgCat.Hom.hom x)

end OAI.NumberTheory.Langlands.AG.Offset
