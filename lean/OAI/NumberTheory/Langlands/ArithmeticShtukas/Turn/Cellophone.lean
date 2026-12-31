module

public import OAI.NumberTheory.Langlands.DG.Presented
public import OAI.NumberTheory.Langlands.Fractions.DGFractions
public import OAI.NumberTheory.Langlands.Price.Scripts
import OAI.NumberTheory.Langlands.DG.SeqUP
import OAI.NumberTheory.Langlands.DG.SeqRestrict
import OAI.NumberTheory.Langlands.DG.TwHull

/-!
# Binding on a full subroom

Suppose a directly complete priced room is presented by sequences in cpx of a
small linear category. A displayed full subroom need *not* be complete. If it
contains the cells, bounded maps from it to another directly complete room
still bind on those cells.

Used in Paper 5 to read off the positive chassis of an enhanced Voucher.
There the room is a fixed-width Era slot; the displayed subroom imposes a
finiteness condition on the fee under acting by passive periods.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Cellophone

open DG _root_.CategoryTheory

variable {R D T : DGCat.{0}} [Stable D] [Stable T]
variable {S : D.Obj → Prop} [Stable (D.full S)]
variable {P : Price D.triCat} {P' : Price (D.full S).triCat} {Q : Price T.triCat}

private lemma reads {B : Diag seq R → Prop} {J : Enh R (D.full S)}
    (r : seq.Realizes B J (D.ι S).enh)
    (script : B ≤ P.Pres ((D.ι S).enh.comp J))
    (d : P.DirectComplete)
    (s : P'.Display P (D.ι S).h) (q : Q.DirectComplete)
    {F : Enh (D.full S) T}
    (f : P'.MapBounded Q F.h) :
    seq.Realizes B J F := by
  intro X b Y u h
  have k : P.StrongSeq ((D.ι S).enh.comp (J.comp X)) := by
    rw [← DGCat.Obj.comp_assoc]
    exact script _ b
  have s' : P'.Display P (D.ι S).enh.h := by rw [Strict.enh_h]; exact s
  have hu := s'.src_comp.mp ((k.src_iff d).mpr (r X b _ u h))
  exact (hu.comp f).isColim q

variable [RoofLaw]

lemma lift [Stable R] {B : Diag seq R → Prop} {j : Enh R D} {J : Enh R (D.full S)}
    (eq : (D.ι S).enh.comp J = j)
    (up : seq.Presents B j) (script : B ≤ P.Pres j)
    (stable : D.triCat.Stable S)
    (d : P.DirectComplete) (s : P'.Display P (D.ι S).h) (q : Q.DirectComplete)
    {F G : Enh (D.full S) T}
    (f : P'.MapBounded Q F.h) (g : P'.MapBounded Q G.h)
    (e : F.comp J ≅ G.comp J) :
    ∃ i : F ≅ G, (J.pre T).h.map i.hom = e.hom := by
  obtain ⟨up',r⟩ := up.on_sub stable J eq
  have script' : seq.restrict B j S ≤ P.Pres ((D.ι S).enh.comp J) := by
    rw [eq]; exact fun _ b => script _ b.1
  exact (up'.up _).lift_iso (reads r script' d s q f) (reads r script' d s q g) e

/-! Prescribing the lift on cells, allowing aliases. -/

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    {F G : Enh (D.full S) T}
    {B : Diag seq (cpx A) → Prop} {j : Enh (cpx A) D}

/-- Prescribe an iso on cells of the presentation to obtain an enhanced iso.
Cell aliases `X` may differ from literal cells via `η`. The last hypothesis means
the prescription is natural on arrows of cells, read through the aliases. -/
lemma lift_cells
    (up : seq.Presents B j) (script : B ≤ P.Pres j)
    (stable : D.triCat.Stable S)
    (d : P.DirectComplete) (s : P'.Display P (D.ι S).h) (q : Q.DirectComplete)
    (f : P'.MapBounded Q F.h) (g : P'.MapBounded Q G.h)
    (X : A → (D.full S).Obj)
    (η : ∀ a, j.h.obj ((cpx.ι A).obj a) ≅ (D.ι S).h.obj (X a))
    (n : ∀ a b, T.NoNeg (G.h.obj (X a)) (G.h.obj (X b)))
    (e : ∀ a, F.h.obj (X a) ≅ G.h.obj (X a))
    (law : ∀ {a b} (u : a ⟶ b) (w : X a ⟶ X b),
      j.h.map ((cpx.ι A).map u) ≫ (η b).hom = (η a).hom ≫ (D.ι S).h.map w →
      F.h.map w ≫ (e b).hom = (e a).hom ≫ G.h.map w) :
    ∃ i : F ≅ G, ∀ a, atV i.hom (X a) = (e a).hom := by
  obtain ⟨J, eq⟩ := seq.factor S j (fun x =>
    tw.stable_of_terms (stable.comap j.exact) x (fun _ =>
      stable.via_iso (η _).symm (X _).2))
  have := (D.ι_qff S).full
  have := (D.ι_qff S).faithful
  subst j
  revert η
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  intro η law
  let t a : J.h.obj ((cpx.ι A).obj a) ≅ X a := (D.ι S).h.preimageIso (η a)
  have natural {a b} (u : a ⟶ b) (w : X a ⟶ X b)
      (r : J.h.map ((cpx.ι A).map u) ≫ (t b).hom = (t a).hom ≫ w) :
      F.h.map w ≫ (e b).hom = (e a).hom ≫ G.h.map w := by
    apply law u
    have v := congrArg (D.ι S).h.map r
    change (D.ι S).h.map (_ ≫ (D.ι S).h.preimage _) =
      (D.ι S).h.map ((D.ι S).h.preimage _ ≫ _) at v
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage] at v
    exact v
  let l : cpx.ι A ⋙ (F.comp J).h ≅ cpx.ι A ⋙ (G.comp J).h :=
    NatIso.ofComponents (fun a =>
      F.h.mapIso (t a) ≪≫ e a ≪≫ G.h.mapIso (t a).symm) (fun {a b} u => by
      simp only [Functor.comp_map, DGCat.Obj.comp_h_map, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom]
      let v := J.h.map ((cpx.ι A).map u)
      let w := (t a).inv ≫ v ≫ (t b).hom
      have r : v ≫ (t b).hom = (t a).hom ≫ w := by simp [w]
      have r' : w ≫ (t b).inv = (t a).inv ≫ v := by simp [w]
      change F.h.map v ≫ F.h.map (t b).hom ≫ (e b).hom ≫ G.h.map (t b).inv =
        (F.h.map (t a).hom ≫ (e a).hom ≫ G.h.map (t a).inv) ≫ G.h.map v
      rw [← Category.assoc, ← Functor.map_comp, r, Functor.map_comp, Category.assoc,
        ← Category.assoc (F.h.map w), natural u w r]
      simp only [Category.assoc]
      rw [← Functor.map_comp, r', Functor.map_comp])
  obtain ⟨k,m⟩ := (cpx.control T).lift_iso
    (fun a b => (n a b).of_iso ((e a).symm ≪≫ F.h.mapIso (t a).symm)
      (G.h.mapIso (t b).symm)) l
  obtain ⟨i,p⟩ := lift rfl up script stable d s q f g k
  refine ⟨i,fun a => ?_⟩
  have m' := m a
  rw [← p, atV_pre] at m'
  rw [← cancel_epi (F.h.map (t a).hom), atV_nat]
  erw [m']
  change (F.h.map (t a).hom ≫ (e a).hom ≫ G.h.map (t a).inv) ≫ G.h.map (t a).hom =
    F.h.map (t a).hom ≫ (e a).hom
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    G.h.map_id, Category.comp_id]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Cellophone
