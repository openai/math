module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Box
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr

variable {T : Tower} {C : Sheet}
variable {F F' G G' H K : Pen T C} {X Y : HMat ℕ → C.Cut} {a b : HMat ℕ → C.Arr}

structure SameFrame (F G : Pen T C) : Prop where
  supp : F.supp = G.supp
  dom : F.dom = G.dom

lemma SameFrame.symm (h : F.SameFrame G) : G.SameFrame F :=
  ⟨h.supp.symm, h.dom.symm⟩

lemma SameFrame.domain (h : F.SameFrame G) (df : Domain F.supp F.dom) :
    Domain G.supp G.dom := by rwa [← h.supp, ← h.dom]

lemma SameFrame.prod [C.Tensor] (s : F.SameFrame F') (t : G.SameFrame G')
    (p : H.Product F G) (q : K.Product F' G') : H.SameFrame K where
  supp := by rw [p.supp,q.supp,s.supp,t.supp]
  dom := by rw [p.dom,q.dom,s.supp,t.supp,s.dom,t.dom]

/-- The map G → F exhibits G as the submodule for X. -/
structure Submodel (F : Pen T C) (X : HMat ℕ → C.Cut) (G : Pen T C)
    (a : HMat ℕ → C.Arr) : Prop extends F.SameFrame G, G.HomOn F a F.dom where
  monic {u} : u ∈ F.dom → (a u).Mono
  im {u} : u ∈ F.dom → (a u).im = X u

lemma Stable.submodel [C.Reg] (h : F.Stable X) :
    F.Submodel X (F.sub X) (F.incl X) :=
  ⟨⟨rfl, rfl⟩, h.incl, fun _ => F.mono_incl .., fun hu => h.im_incl hu⟩

lemma submodel_full (F : Pen T C) : F.Submodel F.full F F.id :=
  ⟨⟨rfl,rfl⟩, .refl .., fun _ => Ob.mono_id _, fun _ => Ob.im_id _⟩

namespace Submodel

variable (h : F.Submodel X G a)
include h

lemma congr (he : F.dom.EqOn X Y) : F.Submodel Y G a :=
  { h with im := fun hu => (h.im hu).trans (he hu) }

lemma stable : F.Stable X :=
  h.stable_im.congr (fun _ hu => h.im hu)

lemma lexCut (hf : F.Lex) (hg : G.Lex) : F.LexCut X :=
  (h.lexCut_im_of_mono (fun _ => h.monic) hg hf h.dom.subset).congr
    (fun _ hu => h.im hu)

lemma flatCut (hf : F.Lex) (hg : G.Ex) : F.FlatCut X :=
  (h.flatCut_im_of_mono (fun _ => h.monic) hg hf h.dom.subset).congr
    (fun _ hu => h.im hu)

lemma compare (k : F.Submodel X H b) :
    ∃ f, G.IsoOn H f F.dom ∧ ∀ u ∈ F.dom, b u ⊚ f u = a u := by
  refine ⟨_, h.iso_into k.toHomOn (fun _ => h.monic) (fun _ => k.monic)
    (fun _ hu => (h.im hu).trans (k.im hu).symm), fun _ hu => ?_⟩
  exact comp_into (k.monic hu) (by rw [h.tgt hu, k.tgt hu]) (by rw [h.im hu, k.im hu])

lemma iso_sub [C.Reg] :
    ∃ f, G.IsoOn (F.sub X) f F.dom ∧ ∀ u ∈ F.dom, F.incl X u ⊚ f u = a u :=
  h.compare h.stable.submodel

end Submodel

section
variable [T.Laws] [Laws] [C.Tensor]

/-- Product of natural transformations (in the case of unchanged factor domains). -/
lemma Product.jointMap_on (p : H.Product F G) (q : K.Product F' G')
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (s : F.SameFrame F') (t : G.SameFrame G')
    (hh : H.Act) (hk : K.Lex) (ha : F.HomOn F' a F.dom) (hb : G.HomOn G' b G.dom) :
    H.HomOn K (H.jointMap K F G F' G' a b) H.dom ∧
    ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom →
      H.jointMap K F G F' G' a b (u+v) = a u * b v := by
  obtain ⟨hc,he⟩ := p.prodHom q df dg (s.domain df) (t.domain dg) s.supp t.supp hh hk
    (ha.mono Set.inter_subset_left) (hb.mono Set.inter_subset_left)
  exact ⟨hc.mono (Set.subset_inter (Set.Subset.refl _) (s.prod t p q).dom.subset),
    fun _ _ hu hv => he ⟨hu,s.dom.subset hu⟩ ⟨hv,t.dom.subset hv⟩⟩

end

/-- Conclusion for product cuts: lex extension and description of the
submodule. If K is ex then this also gives flat extension. -/
structure BoxSubmodel (H : Pen T C) (D E : Set (HMat ℕ)) (Z : HMat ℕ → C.Cut)
    (R : HMat ℕ → HMat ℕ → C.Cut) (K : Pen T C) (c : HMat ℕ → C.Arr) :
    Prop extends H.LexBoxCut D E Z R, H.Submodel Z K c

lemma BoxSubmodel.flat {D E Z R c} (h : H.BoxSubmodel D E Z R K c)
    (hh : H.Lex) (hk : K.Ex) : H.FlatBoxCut D E Z R :=
  ⟨h.flatCut hh hk, h.split⟩

/-- Products of submodule models. -/
lemma Product.boxSubmodel [T.Laws] [Laws] [C.Tensor] [C.Rectangle]
    (p : H.Product F G) (q : K.Product F' G')
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Lex) (hk : K.Lex) (ha : F.Submodel X F' a) (hb : G.Submodel Y G' b)
    (hm : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → (a u * b v).Mono) :
    H.BoxSubmodel F.dom G.dom (H.productCut F G X Y) (fun u v => X u * Y v)
      K (K.jointMap H F' G' F G a b) := by
  let c := K.jointMap H F' G' F G a b
  have sf := ha.prod hb.toSameFrame p q
  obtain ⟨hc,he⟩ := q.jointMap_on p (ha.domain df) (hb.domain dg) ha.symm hb.symm hk.toAct hh
    (ha.mono ha.dom.symm.subset) (hb.mono hb.dom.symm.subset)
  have m : H.Submodel (fun w => (c w).im) K c := by
    refine ⟨sf, hc.mono sf.dom.subset, ?_, fun _ => rfl⟩
    intro w hw
    refine q.mono_of_split (ha.domain df) (hb.domain dg) hk.toSeparated hc ?_ _ (sf.dom.subset hw)
    intro _ _ hu hv
    rw [he hu hv]
    exact hm (ha.dom.symm.subset hu) (hb.dom.symm.subset hv)
  have l : H.LexBoxCut F.dom G.dom (fun w => (c w).im) (fun u v => X u * Y v) := by
    refine ⟨m.lexCut hh hk, ?_⟩
    intro _ _ hu hv
    dsimp only [c]
    rw [he (ha.dom.subset hu) (hb.dom.subset hv), im_mul, ha.im hu, hb.im hv]
  exact ⟨p.lex_boxCut df dg hh.toAct l, m.congr (p.boxCut_eq df dg hh.toAct l).symm⟩

/-! ## Rectangles -/

variable [T.Laws] [Laws] [C.Reg] [C.Tensor] [C.Rectangle]

section
variable [C.Biexact]

lemma Product.productCut_sub
    (p : H.Product F G) (q : K.Product (F.sub X) (G.sub Y))
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Lex) (hk : K.Lex) (hx : F.Stable X) (hy : G.Stable Y) :
    H.BoxSubmodel F.dom G.dom (H.productCut F G X Y) (fun u v => X u * Y v)
      K (K.jointMap H (F.sub X) (G.sub Y) F G (F.incl X) (G.incl Y)) :=
  p.boxSubmodel q df dg hh hk hx.submodel hy.submodel
    (fun _ _ _ _ => (F.mono_incl ..).mul (G.mono_incl ..))

variable [C.Linear KB] [C.Compatible KB]

lemma Joint.productCut (j : H.Joint F G)
    (hh : H.Lex) (hf : F.Lex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear)
    (hx : F.LexCut X) (hy : G.LexCut Y) :
    H.LexBoxCut F.dom G.dom (H.productCut F G X Y) (fun u v => X u * Y v) := by
  have r : (F.sub X).Ready (G.sub Y) :=
    .of_biexact j.disjoint (hx.sub hf) (hy.sub hg) (lf.sub hx.toStable) (lg.sub hy.toStable)
  have p := j.overHull hf.toDomain hg.toDomain
  exact j.lexBoxCut hf.toDomain hg.toDomain hh
    (p.productCut_sub r.product hf.toDomain hg.toDomain
      (j.overHull_lex hf.toDomain hg.toDomain hh) r.lex hx.toStable hy.toStable).toLexBoxCut

lemma Product.productCut_flat (p : H.Product F G)
    (hh : H.Lex) (hf : F.Lex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear)
    (hx : F.FlatCut X) (hy : G.FlatCut Y) :
    H.FlatBoxCut F.dom G.dom (H.productCut F G X Y) (fun u v => X u * Y v) := by
  have r : (F.sub X).Ready (G.sub Y) :=
    .of_biexact p.disjoint (hx.sub hf).toLex (hy.sub hg).toLex
      (lf.sub hx.toStable) (lg.sub hy.toStable)
  exact (p.productCut_sub r.product hf.toDomain hg.toDomain hh r.lex hx.toStable hy.toStable).flat
    hh (r.ex (hx.sub hf) (hy.sub hg))

end

/-! ## Cylinders

For `cylR`, assume the spectator on the right is ex with flat values.
For a lex spectator in a biexact category, `Joint.productCut` with
`G.lexCut_full` also gives the lex result.
-/

lemma Product.cylR_sub
    (p : H.Product F G) (q : K.Product (F.sub X) G)
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Lex) (hk : K.Lex) (fl : G.All Ob.Flat) (hx : F.Stable X) :
    H.BoxSubmodel F.dom G.dom (H.cylR F G X) (fun u v => X u * (G.obj v).full)
      K (K.jointMap H (F.sub X) G F G (F.incl X) G.id) :=
  p.boxSubmodel q df dg hh hk hx.submodel G.submodel_full
    (fun _ _ _ hv => (fl hv).mono_mul_id (F.mono_incl ..))

lemma Product.cylL_sub
    (p : H.Product F G) (q : K.Product F (G.sub Y))
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Lex) (hk : K.Lex) (fl : F.All Ob.Flat) (hy : G.Stable Y) :
    H.BoxSubmodel F.dom G.dom (H.cylL F G Y) (fun u v => (F.obj u).full * Y v)
      K (K.jointMap H F (G.sub Y) F G F.id (G.incl Y)) :=
  p.boxSubmodel q df dg hh hk F.submodel_full hy.submodel
    (fun _ _ hu _ => (fl hu).mono_id_mul (G.mono_incl ..))

variable [C.RightExact] [C.EnoughFlat] [C.Linear KB] [C.Compatible KB]

lemma Joint.cylR (j : H.Joint F G)
    (hh : H.Lex) (hf : F.Lex) (hg : G.Ex) (lf : F.Linear) (lg : G.Linear)
    (fl : G.All Ob.Flat) (hx : F.LexCut X) :
    H.LexBoxCut F.dom G.dom (H.cylR F G X) (fun u v => X u * (G.obj v).full) := by
  have r : (F.sub X).Ready G :=
    .of_flat_right j.disjoint (hx.sub hf) hg (lf.sub hx.toStable) lg fl
  have p := j.overHull hf.toDomain hg.toDomain
  exact j.lexBoxCut hf.toDomain hg.toDomain hh
    (p.cylR_sub r.product hf.toDomain hg.toDomain
      (j.overHull_lex hf.toDomain hg.toDomain hh) r.lex fl hx.toStable).toLexBoxCut

lemma Joint.cylL (j : H.Joint F G)
    (hh : H.Lex) (hf : F.Ex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear)
    (fl : F.All Ob.Flat) (hy : G.LexCut Y) :
    H.LexBoxCut F.dom G.dom (H.cylL F G Y) (fun u v => (F.obj u).full * Y v) := by
  have r : F.Ready (G.sub Y) :=
    .of_flat_left j.disjoint hf (hy.sub hg) lf (lg.sub hy.toStable) fl
  have p := j.overHull hf.toDomain hg.toDomain
  exact j.lexBoxCut hf.toDomain hg.toDomain hh
    (p.cylL_sub r.product hf.toDomain hg.toDomain
      (j.overHull_lex hf.toDomain hg.toDomain hh) r.lex fl hy.toStable).toLexBoxCut

lemma Product.cylR_flat (p : H.Product F G)
    (hh : H.Lex) (hf : F.Lex) (hg : G.Ex) (lf : F.Linear) (lg : G.Linear)
    (fl : G.All Ob.Flat) (hx : F.FlatCut X) :
    H.FlatBoxCut F.dom G.dom (H.cylR F G X) (fun u v => X u * (G.obj v).full) := by
  have r : (F.sub X).Ready G :=
    .of_flat_right p.disjoint (hx.sub hf).toLex hg (lf.sub hx.toStable) lg fl
  exact (p.cylR_sub r.product hf.toDomain hg.toDomain hh r.lex fl hx.toStable).flat
    hh (r.ex (hx.sub hf) hg)

lemma Product.cylL_flat (p : H.Product F G)
    (hh : H.Lex) (hf : F.Ex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear)
    (fl : F.All Ob.Flat) (hy : G.FlatCut Y) :
    H.FlatBoxCut F.dom G.dom (H.cylL F G Y) (fun u v => (F.obj u).full * Y v) := by
  have r : F.Ready (G.sub Y) :=
    .of_flat_left p.disjoint hf (hy.sub hg).toLex lf (lg.sub hy.toStable) fl
  exact (p.cylL_sub r.product hf.toDomain hg.toDomain hh r.lex fl hy.toStable).flat
    hh (r.ex hf (hy.sub hg))

end OAI.NumberTheory.BSD.RADCOM.Pen
