module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxSubmodel
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Image
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Product cuts through quotient models

For quotients that admit exact product, the product of projection maps
is epic everywhere. Its kernel is thus a flat cut.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr

variable {T : Tower} {C : Sheet}
variable {F F' G G' H K : Pen T C} {X Y : HMat ℕ → C.Cut} {a b : HMat ℕ → C.Arr}

/-- A presentation on the same support and domain. -/
structure Quotmodel (F : Pen T C) (X : HMat ℕ → C.Cut) (G : Pen T C)
    (a : HMat ℕ → C.Arr) : Prop extends F.SameFrame G, F.Presents X G a

lemma Stable.quotmodel [C.Coker] (h : F.Stable X) :
    F.Quotmodel X (F.quot X) (F.proj X) :=
  ⟨⟨rfl,rfl⟩, h.presents⟩

lemma quotmodel_bot (F : Pen T C) : F.Quotmodel ⊥ F F.id :=
  ⟨⟨rfl,rfl⟩, .refl .., fun _ => Ob.epi_id _, fun _ => Ob.ker_id _⟩

lemma Quotmodel.congr (h : F.Quotmodel X G a) (he : F.dom.EqOn X Y) :
    F.Quotmodel Y G a :=
  ⟨h.toSameFrame, h.congr_cut he⟩

lemma Quotmodel.toFlatCut (h : F.Quotmodel X G a) (hf : F.Ex) (hg : G.Lex) :
    F.FlatCut X :=
  (h.flatCut_ker_of_epi (fun _ => h.epi) hf hg h.dom.subset).congr
    (fun _ hu => h.ker hu)

lemma Quotmodel.iso [C.Coker] (h : F.Quotmodel X G a) :
    ∃ f, (F.quot X).IsoOn G f F.dom ∧ ∀ u ∈ F.dom, f u ⊚ F.proj X u = a u :=
  h.stable.presents.compare h.toPresents

/-- Conclusion for crossed cuts: flat extension and description of
the quotient. -/
structure BoxQuotmodel (H : Pen T C) (D E : Set (HMat ℕ)) (Z : HMat ℕ → C.Cut)
    (R : HMat ℕ → HMat ℕ → C.Cut) (K : Pen T C) (c : HMat ℕ → C.Arr) :
    Prop extends H.FlatBoxCut D E Z R, H.Quotmodel Z K c

variable [C.Tensor] [C.Rectangle]

lemma crossCut_bot_right (H F G : Pen T C) (X) :
    H.crossCut F G X ⊥ = H.cylR F G X := by
  simp only [crossCut, cylR, productCut, Pi.bot_apply, Ob.cross_bot_right, full]

lemma crossCut_bot_left (H F G : Pen T C) (Y) :
    H.crossCut F G ⊥ Y = H.cylL F G Y := by
  simp only [crossCut, cylL, productCut, Pi.bot_apply, Ob.cross_bot_left, full]

variable [T.Laws] [Laws] [C.Reg] [C.RightExact]

lemma Product.boxQuotmodel
    (p : H.Product F G) (q : K.Product F' G')
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (ha : F.Quotmodel X F' a) (hb : G.Quotmodel Y G' b) :
    H.BoxQuotmodel F.dom G.dom (H.crossCut F G X Y)
      (fun u v => (F.obj u).cross (G.obj v) (X u) (Y v))
      K (H.jointMap K F G F' G' a b) := by
  let c := H.jointMap K F G F' G' a b
  have sf := ha.prod hb.toSameFrame p q
  obtain ⟨hc,he⟩ := p.jointMap_on q df dg ha.toSameFrame hb.toSameFrame hh.toAct hk.toLex
    ha.toHomOn hb.toHomOn
  have m : H.Quotmodel (fun w => (c w).ker) K c := by
    refine ⟨sf, hc, ?_, fun _ => rfl⟩
    intro w hw
    refine q.epi_of_split (ha.domain df) (hb.domain dg) hk
      (hc.mono sf.dom.symm.subset) ?_ _ (sf.dom.subset hw)
    intro _ _ hu hv
    rw [he (ha.dom.symm.subset hu) (hb.dom.symm.subset hv)]
    exact (ha.epi (ha.dom.symm.subset hu)).mul (hb.epi (hb.dom.symm.subset hv))
  have l : H.FlatBoxCut F.dom G.dom (fun w => (c w).ker)
      (fun u v => (F.obj u).cross (G.obj v) (X u) (Y v)) := by
    refine ⟨m.toFlatCut hh hk.toLex, ?_⟩
    intro _ _ hu hv
    dsimp only [c]
    rw [he hu hv, (ha.epi hu).ker_mul (hb.epi hv), ha.src hu, hb.src hv,
      ha.ker hu, hb.ker hv]
  exact ⟨p.flat_boxCut df dg hh.toAct l, m.congr (p.boxCut_eq df dg hh.toAct l.lex).symm⟩

variable [C.Coker]

lemma Product.crossCut_quot
    (p : H.Product F G) (q : K.Product (F.quot X) (G.quot Y))
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (hx : F.Stable X) (hy : G.Stable Y) :
    H.BoxQuotmodel F.dom G.dom (H.crossCut F G X Y)
      (fun u v => (F.obj u).cross (G.obj v) (X u) (Y v))
      K (H.jointMap K F G (F.quot X) (G.quot Y) (F.proj X) (G.proj Y)) :=
  p.boxQuotmodel q df dg hh hk hx.quotmodel hy.quotmodel

lemma Product.cylR_quot
    (p : H.Product F G) (q : K.Product (F.quot X) G)
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (hx : F.Stable X) :
    H.BoxQuotmodel F.dom G.dom (H.cylR F G X) (fun u v => X u * (G.obj v).full)
      K (H.jointMap K F G (F.quot X) G (F.proj X) G.id) := by
  simpa only [crossCut_bot_right, Pi.bot_apply, Ob.cross_bot_right] using
    p.boxQuotmodel q df dg hh hk hx.quotmodel G.quotmodel_bot

lemma Product.cylL_quot
    (p : H.Product F G) (q : K.Product F (G.quot Y))
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (hy : G.Stable Y) :
    H.BoxQuotmodel F.dom G.dom (H.cylL F G Y) (fun u v => (F.obj u).full * Y v)
      K (H.jointMap K F G F (G.quot Y) F.id (G.proj Y)) := by
  simpa only [crossCut_bot_left, Pi.bot_apply, Ob.cross_bot_left] using
    p.boxQuotmodel q df dg hh hk F.quotmodel_bot hy.quotmodel

section

omit [C.RightExact]
variable [C.Linear KB] [C.Compatible KB] [C.Biexact]

lemma Product.crossCut_flat (p : H.Product F G)
    (hh : H.Lex) (hf : F.Ex) (hg : G.Ex) (lf : F.Linear) (lg : G.Linear)
    (hx : F.FlatCut X) (hy : G.FlatCut Y) :
    H.FlatBoxCut F.dom G.dom (H.crossCut F G X Y)
      (fun u v => (F.obj u).cross (G.obj v) (X u) (Y v)) := by
  have r : (F.quot X).Ready (G.quot Y) :=
    .of_biexact p.disjoint (hx.quot hf).toLex (hy.quot hg).toLex
      (lf.quot hx.toStable) (lg.quot hy.toStable)
  exact (p.crossCut_quot r.product hf.toDomain hg.toDomain (p.ex hh hf hg)
    (r.ex (hx.quot hf) (hy.quot hg)) hx.toStable hy.toStable).toFlatBoxCut

lemma Product.productCut_eq_inf (p : H.Product F G)
    (hh : H.Lex) (hf : F.Lex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear)
    (hx : F.LexCut X) (hy : G.LexCut Y) :
    Set.EqOn (H.productCut F G X Y) (H.cylR F G X ⊓ H.cylL F G Y) H.dom := by
  have h := p.productCut hh hf hg lf lg hx hy
  have hR := p.productCut hh hf hg lf lg hx G.lexCut_full
  have hL := p.productCut hh hf hg lf lg F.lexCut_full hy
  refine p.cut_eq_of_split hf.toDomain hg.toDomain h.toLexCut (hR.inf hL.toLexCut) ?_
  intro _ _ hu hv
  rw [h.split hu hv, Pi.inf_apply, cylR, cylL, hR.split hu hv, hL.split hu hv]
  exact (Cut.exchange (hx.le hu) (hy.le hv)).symm

lemma Product.crossCut_eq_sup (p : H.Product F G)
    (hh : H.Lex) (hf : F.Ex) (hg : G.Ex) (lf : F.Linear) (lg : G.Linear)
    (hx : F.FlatCut X) (hy : G.FlatCut Y) :
    Set.EqOn (H.crossCut F G X Y) (H.cylR F G X ⊔ H.cylL F G Y) H.dom := by
  have h := p.crossCut_flat hh hf hg lf lg hx hy
  have hR := p.productCut hh hf.toLex hg.toLex lf lg hx.toLexCut G.lexCut_full
  have hL := p.productCut hh hf.toLex hg.toLex lf lg F.lexCut_full hy.toLexCut
  refine (p.cut_eq_of_split' hf.toDomain hg.toDomain (hR.sup hL.toStable) h.toFlatCut ?_).symm
  intro _ _ hu hv
  rw [h.split hu hv, Pi.sup_apply, hR.split hu hv, hL.split hu hv]
  rfl

end

lemma Product.cylR_quot_iso
    (p : H.Product F G) (q : K.Product (F.quot X) G)
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (hx : F.Stable X) :
    ∃ f, (H.quot (H.cylR F G X)).IsoOn K f H.dom ∧
      ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom →
        f (u+v) ⊚ H.proj (H.cylR F G X) (u+v) = F.proj X u * (G.obj v).id := by
  obtain ⟨f,hf,he⟩ := (p.cylR_quot q df dg hh hk hx).iso
  refine ⟨f, hf, fun _ _ hu hv => (he _ (p.mem hu hv)).trans ?_⟩
  exact (p.jointMap_on q df dg ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hh.toAct hk.toLex hx.proj (.refl ..)).2 hu hv

lemma Product.cylL_quot_iso
    (p : H.Product F G) (q : K.Product F (G.quot Y))
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (hy : G.Stable Y) :
    ∃ f, (H.quot (H.cylL F G Y)).IsoOn K f H.dom ∧
      ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom →
        f (u+v) ⊚ H.proj (H.cylL F G Y) (u+v) = (F.obj u).id * G.proj Y v := by
  obtain ⟨f,hf,he⟩ := (p.cylL_quot q df dg hh hk hy).iso
  refine ⟨f, hf, fun _ _ hu hv => (he _ (p.mem hu hv)).trans ?_⟩
  exact (p.jointMap_on q df dg ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hh.toAct hk.toLex (.refl ..) hy.proj).2 hu hv

end OAI.NumberTheory.BSD.RADCOM.Pen
