module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Retract
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Retrieving spectator solutions

A cut or form descent solution in an extension that admits
a germ return is enough. We only need finitely many equations.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open CategoryTheory.Langlands
open Filter
open scoped Ac

variable {R S : Arith} {m : Map R S}

section

variable {I : Type} {l : Filter I} (s : ERet l m)

private theorem mono {X Y Z : S.G} (f : Mor X Z) (g : Mor Y Z) (hg : g.Monic)
    (h : f.range ≤ g.range) :
    ∀ᶠ i in l, (s.g.map f i).range ≤ (s.g.map g i).range :=
  (s.g.map_seq (hg.lift f h) g).mono fun _ hi => by
    rw [hg.lift_seq] at hi; rw [hi]; exact Mor.range_seq_le ..

private theorem ranged {X Y Z : S.G} (f : Mor X Z) (g : Mor Y Z) (hf : f.Monic)
    (hg : g.Monic) (h : f.range = g.range) :
    ∀ᶠ i in l, (s.g.map f i).range = (s.g.map g i).range :=
  (mono s f g hg h.le).mp ((mono s g f hf h.ge).mono fun _ h h' => h'.antisymm h)

private theorem back_cut (X Y : R.G) (p : Sb (X ⊗ₒ Y)) (q : Sb (m.g Y))
    (h : (m.tg.mul X Y).hom.push ((tLeft (m.g X)).sub q) = m.g.sub p) :
    ∀ᶠ i in l, (tLeft X).sub ((s.g.map q.incl i ≫ₐ s.backG Y i).range) = p := by
  let f := m.g X ◁ₐ q.incl
  let c := (m.tg.mul X Y).hom
  have e := ranged s (f ≫ₐ c) (m.g.map p.incl)
    (((tLeft_exact _).map_monic q.incl_monic).seq (m.tg.mul X Y).hom_monic)
    (m.exactG.map_monic p.incl_monic) ((Mor.range_seq _ _).trans h)
  filter_upwards [e, s.g.map_seq f c, s.mulG X Y, s.g.mul_nat (aid (m.g X)) q.incl,
    s.g.map_aid (m.g X), s.g.iso_mul (m.g X) q.obj, s.isoG X,
    s.naturalG p.incl, s.isoG p.obj] with i hr hm hu hn ha hi hx hp ho
  rw [(tLeft_exact _).sub_range]
  have epi : (s.backG X i ▷ₐ s.g q.obj i).Epic := (tRight_exact _).map_epic hx.epic
  rw [← epi.range_seq]
  change ((s.backG X i ▷ₐ _) ≫ₐ (X ◁ₐ _)).range = _
  rw [← tMap_seq, Mor.seq_aid, Mor.aid_seq,
    ← Mor.aid_seq (s.backG X i), tMap_seq]
  rw [ha] at hn
  rw [← hu, ← Mor.seq_assoc, hn, Mor.seq_assoc, hi.epic.range_seq]
  rw [← Mor.seq_assoc, ← hm, Mor.range_seq, hr, ← Mor.range_seq, hp, ho.epic.range_seq,
    Sb.range_incl]

end

theorem retrieve_cut (r : m.HasRet) (X Y : R.G) (p : Sb (X ⊗ₒ Y)) (q : Sb (m.g Y))
    (h : (m.tg.mul X Y).hom.push ((tLeft (m.g X)).sub q) = m.g.sub p) :
    ∃ v, (tLeft X).sub v = p := by
  obtain ⟨_,_,_,_,⟨s⟩⟩ := r
  obtain ⟨_,hx⟩ := (back_cut s X Y p q h).exists
  exact ⟨_,hx⟩

private def tensorFrame (A B D : S.Bundle) (f : Mor (A.gen ⊗ₒ B.gen) D.gen)
    (e : Mor (A.obj ⊗ₒ B.obj) D.obj) : Prop :=
  (S.ηT.mul A.obj B.obj).hom ≫ₐ S.η.map e ≫ₐ D.iso.hom =
    A.iso.hom ⊗ₐ B.iso.hom ≫ₐ f

private theorem tensorFrame_iff (A B D : S.Bundle) (f : Mor (A.gen ⊗ₒ B.gen) D.gen)
    (e : Mor (A.obj ⊗ₒ B.obj) D.obj) :
    tensorFrame A B D f e ↔ (A.tensor B).map D e = f := by
  rw [← (A.tensor B).iso.hom_isIso.cancel_left, Bundle.map,
    IsoA.hom_inv_seq, ← (S.ηT.mul A.obj B.obj).hom_isIso.cancel_left]
  change _ ↔ _ = (S.ηT.mul A.obj B.obj).hom ≫ₐ ((S.ηT.mul ..).inv ≫ₐ _) ≫ₐ f
  rw [Mor.seq_assoc (S.ηT.mul ..).inv, IsoA.hom_inv_seq]
  exact Iff.rfl

private theorem realizes (A B D : S.Bundle) (f : IsoA (A.gen ⊗ₒ B.gen) D.gen) :
    (A.form.tensor B.form).reframe f = D.form ↔ ∃ e, Mor.IsIso e ∧ tensorFrame A B D f.hom e := by
  rw [Bundle.tensor_form]
  change (S.genForm (A.tensor B)).reframe f = S.genForm D ↔ _
  erw [reframe_genForm_eq_iff]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨_,(S.obj.iso e).hom_isIso,(tensorFrame_iff ..).mpr (congrArg IsoA.hom he)⟩
  · rintro ⟨e,ie,he⟩
    exact ⟨isoObj ie.iso, IsoA.ext ((tensorFrame_iff ..).mp he)⟩

variable {I : Type} {l : Filter I} (s : ERet l m)

private theorem isIso {C D : Ac} (F : EAF l C D) {X Y : C} (e : Mor X Y) (h : e.IsIso) :
    ∀ᶠ i in l, (F.map e i).IsIso := by
  obtain ⟨b,hb,hb'⟩ := h
  filter_upwards [F.map_seq e b, F.map_seq b e, F.map_aid X, F.map_aid Y]
    with i h h' a a'
  exact ⟨_,by rw [← h, hb, a], by rw [← h', hb', a']⟩

private def frame (A : S.Bundle) (i) :
    Mor (R.η (s.c A.obj i)) (s.g A.gen i) :=
  s.fiber _ i ≫ₐ s.g.map A.iso.hom i

private theorem old_frame (A : R.Bundle) :
    ∀ᶠ i in l, frame s (m.bundle A) i ≫ₐ s.backG _ i = R.η.map (s.backC A.obj i) ≫ₐ A.iso.hom := by
  filter_upwards [s.g.map_seq (m.fiber.app A.obj).hom (m.g.map A.iso.hom),
    s.naturalG A.iso.hom, s.back_fiber A.obj] with i hm hn hb
  change (s.fiber _ i ≫ₐ s.g.map ((m.fiber.app A.obj).hom ≫ₐ m.g.map _) i) ≫ₐ _ = _
  rw [hm, Mor.seq_assoc, Mor.seq_assoc, hn, ← hb]
  rw [Mor.seq_assoc, Mor.seq_assoc]

private theorem lift_frame (A B D : S.Bundle) {f : Mor (A.gen ⊗ₒ B.gen) D.gen}
    {e : Mor (A.obj ⊗ₒ B.obj) D.obj} (h : tensorFrame A B D f e) :
    ∀ᶠ i in l, (R.ηT.mul _ _).hom ≫ₐ R.η.map (s.c.mul _ _ i ≫ₐ s.c.map e i) ≫ₐ
        frame s D i =
      frame s A i ⊗ₐ frame s B i ≫ₐ s.g.mul _ _ i ≫ₐ s.g.map f i := by
  filter_upwards [s.fiber_mul A.obj B.obj, s.fiber_nat e,
    s.g.map_seq (S.ηT.mul A.obj B.obj).hom (S.η.map e ≫ₐ D.iso.hom),
    s.g.map_seq (S.η.map e) D.iso.hom, s.g.map_seq (A.iso.hom ⊗ₐ B.iso.hom) f,
    s.g.mul_nat A.iso.hom B.iso.hom] with i hm hn h₁ h₂ h₃ h₄
  rw [h, h₂, h₃] at h₁
  unfold frame
  rw [AF.map_seq, tMap_seq]
  simp only [← Mor.seq_assoc]
  rw [Mor.seq_assoc _ (R.η.map (s.c.map e i)) (s.fiber ..), hn]
  rw [Mor.seq_assoc _ (_ ⊗ₐ _) _, h₄, ← Mor.seq_assoc _ (s.fiber ..)]
  rw [Mor.seq_assoc (IsoA.hom ..) _ (s.fiber ..), hm]
  simp only [Mor.seq_assoc, h₁]

private theorem old_form (A : R.Bundle) :
    ∀ᶠ i in l, ∃ (φ : IsoA (R.η (s.c (m.c A.obj) i)) A.gen) (h : IsBundle (s.c (m.c A.obj) i)),
      frame s (m.bundle A) i ≫ₐ s.backG _ i = φ.hom ∧
      (Bundle.form ⟨_,A.gen,φ,h⟩) = A.form := by
  filter_upwards [old_frame s A, s.isoC A.obj, s.bundle (m.bundle A).obj]
    with i hf hi hb
  let φ := (R.η.iso hi.iso).trans A.iso
  refine ⟨φ, hb, hf, ?_⟩
  let B : R.B := (⟨_, A.gen, φ, hb⟩ : R.Bundle)
  have he : R.gen.iso (isoObj (X:=B) (Y:=A) hi.iso) = IsoA.refl _ :=
    IsoA.ext φ.inv_hom
  have h := R.reframe_gen_iso (isoObj (X:=B) (Y:=A) hi.iso)
  erw [he, Form.reframe_refl] at h
  exact h

theorem retrieve_form (r : m.HasRet) (X : R.G) (B : R.Bundle) (L : Form (X ⊗ₒ B.gen))
    (M : Form (m.g X))
    (h : (M.tensor (m.bundle B).form).reframe (m.tg.mul _ _) = (m.bundle L.rep).form) :
    ∃ N : Form X, N.tensor B.form = L := by
  obtain ⟨I,l,_,_,⟨s⟩⟩ := r
  rw [← M.form_rep, realizes M.rep (m.bundle B) (m.bundle L.rep)] at h
  obtain ⟨e,ie,he⟩ := h
  have ev : ∀ᶠ _ in l, ∃ N : Form X, N.tensor B.form = L := by
    filter_upwards [lift_frame s _ _ _ he, s.c.iso_mul M.rep.obj (m.bundle B).obj,
      isIso s.c.toEAF _ ie, s.mulG X B.gen, old_form s B, old_form s L.rep,
      s.bundle M.rep.obj, s.iso_fiber M.rep.obj, isIso s.g.toEAF _ M.rep.iso.hom_isIso,
      s.isoG X] with i he im ie hg hB hL hb ii ij ik
    obtain ⟨φ, iφ, hφ, hB⟩ := hB
    obtain ⟨ψ, iψ, hψ, hL⟩ := hL
    let A : R.Bundle := ⟨s.c M.rep.obj i, X, ((ii.seq ij).seq ik).iso, hb⟩
    let D : R.Bundle := ⟨_, X ⊗ₒ B.gen, ψ, iψ⟩
    rw [← hB, ← L.form_rep, ← hL]
    refine ⟨A.form, ?_⟩
    apply (Form.reframe_refl _).symm.trans
    apply (realizes A ⟨_, B.gen, φ, iφ⟩ D (IsoA.refl _)).mpr
    refine ⟨_, im.seq ie, ?_⟩
    change _ ≫ₐ _ ≫ₐ ψ.hom = ((frame s M.rep i ≫ₐ s.backG X i) ⊗ₐ φ.hom) ≫ₐ aid _
    erw [Mor.seq_aid, ← hφ, ← hψ, tMap_seq, ← hg]
    have z := congrArg (fun u => u ≫ₐ s.backG (X ⊗ₒ B.gen) i) he
    simp only [Mor.seq_assoc] at z
    exact z
  exact ev.exists.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
