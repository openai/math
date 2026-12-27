module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder

/-!
Helpers on points, fibers and steps for the graph trace.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Plate Common CategoryTheory Function
open scoped Analytic

@[expose] public noncomputable section


abbrev P (X : QP K) := X.space.pt (.id K)
abbrev PC (X : QP K) := X.space.pt cx

variable {X Y B E F : QP K} {σ : K →+* K}

/-- On points and on complex points. -/
abbrev kmap (f : X ⟶ Y) : P X → P Y := f.hom.app (.id K)
abbrev cmap (f : X ⟶ Y) : PC X → PC Y := f.hom.app cx

abbrev ofK : P X → PC X := X.space.map cx rfl

lemma ofK_map (f : X ⟶ Y) (x) : ofK (kmap f x) = cmap f (ofK x) :=
  (f.hom.naturality _ _ _).symm

lemma ofK_inj : Injective (ofK (X := X)) :=
  X.space.map_injective_ff (ff_field cx) _

lemma finite_K [Finite (PC X)] : Finite (P X) := Finite.of_injective _ ofK_inj

lemma ofK_bij [Finite (PC X)] : Bijective (ofK (X := X)) :=
  X.space.map_bijective_finite_ac finite_K cx

lemma kmap_comp (f : X ⟶ Y) (g : Y ⟶ B) (x) :
    kmap (f ≫ g) x = kmap g (kmap f x) := rfl

lemma kmap_const (b : P B) (x : P X) : kmap (X.const b) x = b := B.space.map_id b

lemma const_comp (x : P X) (f : X ⟶ Y) :
    B.const x ≫ f = B.const (kmap f x) :=
  QP.hom_ext (Sch.hom_ext fun _ _ ↦ f.hom.naturality _ _ _)


/-- Scheme fiber at a K-point. -/
abbrev Fib (u : Y ⟶ B) (b : P B) (j : F ⟶ Y) :=
  QP.PB j F.toTrivial u ((QP.trivial K).const b)

/-- Points in this fiber. -/
abbrev Sheet (u : Y ⟶ B) (b : P B) := { y : P Y // kmap u y = b }

namespace Fib

variable {u : Y ⟶ B} {b : P B} {j : F ⟶ Y} (h : Fib u b j)
include h

lemma topFiber : IsFiber (cmap u) (ofK b) (cmap j) :=
  have : Unique ((QP.trivial K).space.pt cx) := inferInstanceAs (Unique Unit)
  (h.topPB cx).isFiber (fun _ ↦ rfl)

lemma over : j ≫ u = F.const b :=
  h.comm

lemma overK (x) : kmap u (kmap j x) = b := by rw [← kmap_comp, h.over, kmap_const]


lemma inj : Injective (kmap j) := fun _ _ e ↦ h.ext e rfl

def sheetEquiv : P F ≃ Sheet u b :=
  Equiv.ofBijective (fun x ↦ ⟨kmap j x,h.overK x⟩) ⟨fun _ _ e ↦ h.inj (congrArg Subtype.val e), by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,_⟩ := h.lift y () (hy.trans (B.space.map_id b).symm)
    exact ⟨x,Subtype.ext hx⟩⟩

lemma sheetEquiv_val (x) : (h.sheetEquiv x).val = kmap j x := rfl

lemma finite_pc (hu : u.hom.IsEtCover) : Finite (PC F) :=
  have : Finite (cmap u ⁻¹' {ofK b}) := (hu.top cx).finite (ofK b)
  Finite.of_equiv _ h.topFiber.homeo.symm.toEquiv

end Fib


lemma σ_bij : Bijective σ :=
  letI : Algebra ℚ K := Fr.kalg
  have : Algebra.IsAlgebraic ℚ K := IsAlgClosure.isAlgebraic
  (Algebra.IsAlgebraic.algHom_bijective₂ σ.toRatAlgHom σ.toRatAlgHom).1

open AlgebraicGeometry in
lemma exists_pb {p : E ⟶ B} (u : Y ⟶ B) (hp : p.hom.IsEtCover) :
    ∃ (X : QP K) (a : X ⟶ Y) (g : X ⟶ E), QP.PB a g u p := by
  obtain ⟨_,_⟩ := hp
  exact ⟨_,_,_,QP.fiberSquare (QP.fiberSmooth' _ _ inferInstance)⟩


lemma exists_fiber {p : E ⟶ B} (hp : p.hom.IsEtCover) (b : P B) :
    ∃ (F : QP K) (j : F ⟶ E), Fib p b j := by
  obtain ⟨_,_,_,h⟩ := exists_pb ((QP.trivial K).const b) hp
  exact ⟨_,_,h.flip⟩


def sheetCx {p : E ⟶ B} {b : P B} (e : Sheet p b) :
    cmap p ⁻¹' {ofK b} :=
  ⟨ofK e.val, (ofK_map ..).symm.trans (congrArg ofK e.property)⟩

lemma sheet_bijective {p : E ⟶ B} (hp : p.hom.IsEtCover) (b : P B) :
    Bijective (sheetCx (p := p) (b := b)) := by
  refine ⟨fun _ _ h ↦ Subtype.ext (ofK_inj (congrArg Subtype.val h)), fun z ↦ ?_⟩
  obtain ⟨F,j,h⟩ := exists_fiber hp b
  have := h.finite_pc hp
  obtain ⟨x,rfl⟩ := h.topFiber.homeo.surjective z
  obtain ⟨x,rfl⟩ := ofK_bij.surjective x
  exact ⟨h.sheetEquiv x,Subtype.ext (ofK_map ..)⟩


lemma sheet_finite {p : E ⟶ B} (hp : p.hom.IsEtCover) (b : P B) :
    Finite (Sheet p b) := by
  have : Finite (cmap p ⁻¹' {ofK b}) := (hp.top cx).finite (ofK b)
  exact Finite.of_injective _ (sheet_bijective hp b).injective

lemma sheet_equiv {p : E ⟶ B} (hp : p.hom.IsEtCover) [PathConnectedSpace (PC B)]
    (b b' : P B) : Nonempty (Sheet p b ≃ Sheet p b') := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (ofK b) (ofK b')
  refine ⟨(Equiv.ofBijective _ (sheet_bijective hp b)).trans (Equiv.trans ?_
    (Equiv.ofBijective _ (sheet_bijective hp b')).symm)⟩
  exact Equiv.ofBijective _ ((hp.top cx).isCoveringMap.monodromy_bijective (.mk γ))


lemma sheet_nonempty {p : E ⟶ B} (hp : p.hom.IsEtCover) [PathConnectedSpace (PC B)]
    [Nonempty (PC E)] (b : P B) : Nonempty (Sheet p b) := by
  obtain ⟨z,hz⟩ := (hp.top cx).isCoveringMap.surjective_of_pathConnected (ofK b)
  obtain ⟨e,_⟩ := (sheet_bijective hp b).surjective ⟨z,hz⟩
  exact ⟨e⟩


section

variable {sX : Step X.space σ} {sY : Step Y.space σ} {sB : Step B.space σ}

lemma square {f g : X ⟶ Y} (h : ∀ x, kmap g (sX.run x) = sY.run (kmap f x)) :
    sX.Square sY f.hom g.hom :=
  Step.square_of_run σ_bij h

lemma run_k {f g : X ⟶ Y} (h : sX.Square sY f.hom g.hom) (x) :
    kmap g (sX.run x) = sY.run (kmap f x) :=
  h.run x

variable {u : Y ⟶ B} {b : P B} {j : F ⟶ Y}

lemma Fib.exists_step (h : Fib u b j) (hu : sY.Over sB u.hom)
    (hb : sB.run b = b) : ∃ s : Step F.space σ, s.Over sY j.hom := by
  let s : Step (QP.trivial K).space σ := Step.ofIso (Iso.refl _)
  obtain ⟨t,ht,_⟩ := Step.exists_pb h hu (t := s) (square fun _ ↦ by rw [kmap_const,kmap_const,hb])
  exact ⟨t,ht⟩



abbrev shift (σ : K →+* K) : P X → P (X.bc σ) := X.space.map σ rfl

lemma shift_bij : Bijective (shift σ (X := X)) :=
  Step.map_bijective X.space rfl σ_bij

lemma Fib.shifted (h : Fib u b j) (σ : K →+* K) :
    Fib (u.bc σ) (shift σ b) (j.bc σ) := by
  have he : (QP.trivial K).const (shift σ b) = ((QP.trivial K).const b).bc σ :=
    QP.hom_ext (Sch.hom_ext fun a _ ↦ B.space.map_map σ _ a _ b)
  rw [Fib,he]
  exact h.bc σ


abbrev twistIso (s : Step X.space σ) : X.bc σ ≅ X := QP.isoMk s.iso

abbrev twistBase (s : Step Y.space σ) (f : X ⟶ Y) : X.bc σ ⟶ Y :=
  f.bc σ ≫ (twistIso s).hom

lemma twist_comm {f g : X ⟶ Y} (h : sX.Square sY f.hom g.hom) :
    (twistIso sX).hom ≫ g = twistBase sY f :=
  QP.hom_ext h.comm

lemma kmap_twist (f : X ⟶ Y) (x) : kmap (twistBase sY f) (shift σ x) = sY.run (kmap f x) :=
  (congrArg (kmap (twistIso sY).hom) (f.hom.naturality σ _ x)).trans (sY.via_run _)


lemma pb_twist {p : E ⟶ B} {a : X ⟶ Y} {g : X ⟶ E} (sq : QP.PB a g u p)
    (w : sY.Over sB u.hom) :
    QP.PB (twistBase sY a) (g.bc σ) u (twistBase sB p) :=
  Sch.PtPullback.of ((sq.bc σ).pb.of_iso (Iso.refl _) sY.iso (Iso.refl _) sB.iso
    rfl rfl w.comm.symm rfl)


lemma iso_sheets {v : X ⟶ B} (hv : v.hom.IsEtCover) (hu : u.hom.IsEtCover)
    [PreconnectedSpace (PC X)] [PreconnectedSpace (PC Y)]
    (x : Sheet v b) (y : Sheet u b)
    (h : v.sheetGroup (sheetCx x).property = u.sheetGroup (sheetCx y).property) :
    ∃ d : X ≅ Y, d.hom ≫ u = v ∧ kmap d.hom x.val = y.val := by
  obtain ⟨d,hd,eq⟩ := QP.iso_of_sheetGroup_eq hv hu _ _ h
  exact ⟨d,hd,ofK_inj ((ofK_map ..).trans eq)⟩

lemma kmap_iso_bij (d : X ≅ Y) : Bijective (kmap d.hom) :=
  (Sch.isoPt ((QP.toSch K).mapIso d) _).bijective

end


lemma exists_lift {a : X ⟶ Y} {g : X ⟶ E} {u : Y ⟶ B} {p : E ⟶ B}
    (sq : QP.PB a g u p) (j : F ⟶ Y) (k : F ⟶ E) (h : j ≫ u = k ≫ p) :
    ∃ i : F ⟶ X, i ≫ a = j ∧ i ≫ g = k :=
  ⟨sq.isPullback.lift j k h,sq.isPullback.lift_fst ..,sq.isPullback.lift_snd ..⟩

variable {a : X ⟶ Y} {g : X ⟶ E} {u : Y ⟶ B} {p : E ⟶ B} {j : F ⟶ Y} {b : P B}


lemma exists_lift_sheet (sq : QP.PB a g u p) (hj : Fib u b j) (e : Sheet p b) :
    ∃ i : F ⟶ X, i ≫ a = j ∧ Fib g e.val i := by
  obtain ⟨i,e₁,e₂⟩ := exists_lift sq j (F.const e.val) (by rw [const_comp,e.property,hj.over])
  refine ⟨i,e₁,Sch.PtPullback.of (.of_right ?_ (congrArg QP.Hom.hom e₂) sq.pb)⟩

  rw [← QP.comp_hom,← QP.comp_hom,e₁,const_comp,e.property]
  exact hj.pb


lemma exists_lift_prod (sq : QP.PB a g u p) (hj : Fib u b j)
    {L : QP K} {k : L ⟶ E} (hk : Fib p b k) :
    ∃ i : F.prod L ⟶ X, i ≫ a = QP.prodFst F L ≫ j ∧ i ≫ g = QP.prodSnd F L ≫ k ∧
      Fib (g ≫ p) b i := by
  obtain ⟨i,e₁,e₂⟩ := exists_lift sq (QP.prodFst F L ≫ j) (QP.prodSnd F L ≫ k)
    (by rw [Category.assoc,Category.assoc,hj.over,hk.over]; rfl)
  have prod : QP.PB (QP.prodFst F L) (QP.prodSnd F L) F.toTrivial L.toTrivial :=
    ⟨rfl,fun h k ↦ Prod.ext h k,fun x y _ ↦ ⟨(x,y),rfl,rfl⟩⟩
  have pb : QP.PB i (QP.prodSnd F L) g k := by
    refine Sch.PtPullback.of (.of_right ?_ (congrArg QP.Hom.hom e₂) sq.pb)
    rw [← QP.comp_hom,← QP.comp_hom,e₁,hk.over]
    exact prod.pb.paste_horiz hj.pb
  exact ⟨i,e₁,e₂,Sch.PtPullback.of (pb.pb.paste_vert hk.pb)⟩


lemma twist_eval {s : Step X.space σ} (x : P X) :
    kmap (twistIso s).hom (shift σ x) = s.run x :=
  s.via_run x

lemma deck_square [ConnectedSpace (PC E)] (hp : p.hom.IsEtCover)
    {s : Step B.space σ} {t t' : Step E.space σ}
    (wt : t.Over s p.hom) (wt' : t'.Over s p.hom)
    {d d' : E ⟶ E} (wd : d ≫ p = p) (wd' : d' ≫ p = p)
    (x : P E) (h : kmap d' (t.run x) = t'.run (kmap d x)) :
    t.Square t' d.hom d'.hom := by
  have : ConnectedSpace (PC (E.bc σ)) :=
    (Sch.isoPt t.iso.symm cx).surjective.connectedSpace (t.iso.inv.continuous_app cx)
  suffices (twistIso t).hom ≫ d' = twistBase t' d from
    Step.square_iff.mpr (congrArg QP.Hom.hom this)
  apply QP.lift_ext_cover hp (ofK (shift σ x))
  · rw [twistBase,Category.assoc,wd',twist_comm wt,Category.assoc,twist_comm wt']
    change twistBase s p = twistBase s (d ≫ p)
    rw [wd]
  · refine (ofK_map ..).symm.trans (Eq.trans ?_ (ofK_map ..))
    rw [kmap_twist,kmap_comp,twist_eval,h]



def sheetMap {p' : X ⟶ B} (f : P E → P X) (g : P B → P B)
    (hf : Bijective f) (hg : Injective g)
    (sq : ∀ x, kmap p' (f x) = g (kmap p x)) (hb : g b = b) :
    Sheet p b ≃ Sheet p' b :=
  (Equiv.ofBijective f hf).subtypeEquiv fun x ↦ by
    change _ ↔ kmap p' (f x) = b
    rw [sq]
    conv_rhs => rhs; rw [← hb]
    exact hg.eq_iff.symm

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
