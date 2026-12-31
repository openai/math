module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.ScanWrite
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Recovering recipe arrows with padding on both sides
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith Law

@[expose] def fit {C : Ac.{0}} [Tensor C] (T : C) {X Y A B : C}
    (f : Mor (X ⊗ₒ A) (Y ⊗ₒ B)) :
    Mor ((T ⊗ₒ X) ⊗ₒ A) ((T ⊗ₒ Y) ⊗ₒ B) :=
  (tAssoc ..).hom ≫ₐ T ◁ₐ f ≫ₐ (tAssoc ..).inv

variable {R : Arith} [R.NeutralTensor]
    {N M : Ac.{0}} {p : Pocket N M} {U V : N} {c : p.Card U V}
    {w : AF p.wires.ac R.N} {ψ : AF p.J R.N}

variable {D : Ac.{0}} [Abel D] [Measured D]
    {F : AF R.C D}

omit [R.NeutralTensor] in
theorem lift_decodes {H : BiAF p.wires.ac p.J R.N} {f}
    (h : c.Decodes H f) (T : R.C)
    (scales : ∃ r, ((R.nObj.seq (tLeft T)).seq F).Scales r)
    {K : BiAF p.wires.ac p.J R.C} (e : BiAI (H.post (R.nObj.seq (tLeft T))) K)
    {g : Mor (K c.src p.h) (K c.tgt p.h)}
    (comm : T ◁ₐ R.nObj.map f ≫ₐ (e.app c.tgt p.h).hom =
      (e.app c.src p.h).hom ≫ₐ g) :
    c.Decodes (K.post F) (F.map g) := by
  obtain ⟨_,sc⟩ := scales
  have a := congrArg F.map comm
  rw [AF.map_seq,AF.map_seq] at a
  exact h.forward sc (e.post F) a

private theorem fit_string {C : Ac.{0}} [Tensor C] (T : C) {X Y A B : C}
    (f : Mor (X ⊗ₒ A) (Y ⊗ₒ B)) :
    T ◁ₐ f ≫ₐ (tAssoc ..).inv = (tAssoc ..).inv ≫ₐ fit T f := by rw [fit,IsoA.inv_hom_seq]

theorem fit_decodes {f : Mor (w c.src ⊗ₒ ψ p.h) (w c.tgt ⊗ₒ ψ p.h)}
    (h : c.Decodes ((tensorBi R.N).pre w ψ) f)
    (T : R.C) (scales : ∃ r, ((R.nObj.seq (tLeft T)).seq F).Scales r) :
    c.Decodes (((tensorBi R.C).pre ((w.seq R.nObj).seq (tLeft T)) (ψ.seq R.nObj)).post F)
      (F.map (fit T (X := R.nObj (w c.src)) (Y := R.nObj (w c.tgt))
        (A := R.nObj (ψ p.h)) (B := R.nObj (ψ p.h)) (R.nObj.map f))) := by
  refine lift_decodes h T scales ⟨fun _ _ => (tAssoc ..).symm,?_⟩ (fit_string T _)
  intro X Y j k f g
  change T ◁ₐ (R.nObj.map (w.map f) ⊗ₐ R.nObj.map (ψ.map g)) ≫ₐ (tAssoc ..).inv =
    (tAssoc T _ _).inv ≫ₐ (T ◁ₐ R.nObj.map (w.map f)) ⊗ₐ R.nObj.map (ψ.map g)
  strings


theorem fit_flip {f : Mor (ψ p.h ⊗ₒ w c.src) (ψ p.h ⊗ₒ w c.tgt)}
    (h : c.Decodes ((tensorBi R.N).flip.pre w ψ) f)
    (T : R.C) (scales : ∃ r, ((R.nObj.seq (tLeft T)).seq F).Scales r) :
    c.Decodes (((tensorBi R.C).flip.pre (w.seq R.nObj) ((ψ.seq R.nObj).seq (tLeft T))).post F)
      (F.map (fit T (X := R.nObj (ψ p.h)) (Y := R.nObj (ψ p.h))
        (A := R.nObj (w c.src)) (B := R.nObj (w c.tgt)) (R.nObj.map f))) := by
  refine lift_decodes h T scales ⟨fun _ _ => (tAssoc ..).symm,?_⟩ (fit_string T _)
  intro X Y j k f g
  change T ◁ₐ (R.nObj.map (ψ.map g) ⊗ₐ R.nObj.map (w.map f)) ≫ₐ (tAssoc ..).inv =
    (tAssoc T _ _).inv ≫ₐ (T ◁ₐ R.nObj.map (ψ.map g)) ⊗ₐ R.nObj.map (w.map f)
  strings

theorem Scanner.scales_both [ModelAPI] (s : Scanner R) (n : ℕ) (T V : R.C) :
    ∃ r, ((R.nObj.seq (tLeft T)).seq ((tRight V).seq (s.q n))).Scales r := by
  obtain ⟨r,h⟩ := s.scales n (T ⊗ₒ V)

  let e : AI (tLeft (T ⊗ₒ V)) ((tLeft T).seq (tRight V)) :=
    ⟨fun X => bend T X V, fun f => by
      change (T ⊗ₒ V) ◁ₐ f ≫ₐ _ = _ ≫ₐ (T ◁ₐ f) ▷ₐ V
      unfold bend; strings⟩
  exact ⟨r,h.of_iso ((e.pre R.nObj).post (s.q n))⟩

theorem Pocket.Card.Decodes.post {E : Ac.{0}} [Abel E] [Measured E]
    {H : BiAF p.wires.ac p.J D} {f} (h : c.Decodes H f)
    {F : AF D E} {r} (sc : F.Scales r) :
    c.Decodes (H.post F) (F.map f) :=
  h.forward sc (.refl _) ((Mor.seq_aid _).trans (Mor.aid_seq _).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

end
end

/-! # The comb below a varying first slot -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {C : Ac.{0}}

theorem Present.change₂ [Abel C] {A B X A' B' X' T : C}
    {f : Mor A X} {g : Mor B X} {q : Mor X T} {f' : Mor A' X'} {g' : Mor B' X'}
    (h : Present (bip.desc f g) q)
    (a : IsoA A A') (b : IsoA B B') (x : IsoA X X')
    (e : f ≫ₐ x.hom = a.hom ≫ₐ f') (d : g ≫ₐ x.hom = b.hom ≫ₐ g') :
    Present (bip.desc f' g') (x.inv ≫ₐ q) := by
  refine cokernelA_iff.mpr ⟨h.exact.of_iso (bip.iso a b) x (.refl _) ?_ (by simp),
    x.inv_epic.seq h.epic⟩
  apply bip.ext_out <;> simp [bip.iso,e,d]

variable [Tensor C]

namespace Comb
variable (d : Comb C) {X Y : C}

abbrev sheet : AF C C := (tRight d.n).seq (tRight d.H)

def base (X : C) : Mor ((X ⊗ₒ d.aux) ⊗ₒ d.H) (d.sheet X) :=
  (X ◁ₐ d.a) ▷ₐ d.H

def flap (X : C) : Mor ((X ⊗ₒ d.z) ⊗ₒ d.H) (d.sheet X) :=
  fit X d.eps

theorem flap_nat (f : Mor X Y) :
    d.flap X ≫ₐ d.sheet.map f = (f ▷ₐ d.z) ▷ₐ d.H ≫ₐ d.flap Y := by
  change fit X d.eps ≫ₐ (f ▷ₐ d.n) ▷ₐ d.H = _ ≫ₐ fit Y d.eps
  unfold fit; strings

def strut (X : C) : Mor (d.sheet X ⊗ₒ d.U) (d.sheet X ⊗ₒ d.V) :=
  mount (X ⊗ₒ d.n) d.gamma

variable [Abel C]

def drop (X : C) : Mor (d.sheet X) (X ⊗ₒ d.Z) :=
  (tAssoc ..).hom ≫ₐ X ◁ₐ d.q

theorem drop_nat (f : Mor X Y) :
    d.sheet.map f ≫ₐ d.drop Y = d.drop X ≫ₐ f ▷ₐ d.Z := by
  change (f ▷ₐ d.n) ▷ₐ d.H ≫ₐ _ = _
  unfold drop; strings

theorem sheet_present [TensorRightExact C] (X : C) :
    Present (bip.desc (d.base X) (d.flap X)) (d.drop X) := by
  have p : Present (bip.desc (X ◁ₐ (d.a ▷ₐ d.H)) (X ◁ₐ d.eps)) (X ◁ₐ d.q) :=
    d.presentation.map₂ (tLeft_rightExact X)
  refine p.change₂ (tAssoc ..).symm (tAssoc ..).symm (tAssoc ..).symm ?_ ?_
  · unfold base; strings
  · unfold flap fit; strings


theorem sheet_at [TensorRightExact C] (X v : C) :
    Present (bip.desc (d.base X ▷ₐ v) (d.flap X ▷ₐ v)) (d.drop X ▷ₐ v) :=
  (d.sheet_present X).map₂ (tRight_rightExact v)

private def pose (X Y : C) : IsoA (d.sheet X ⊗ₒ Y) (X ⊗ₒ (d.target ⊗ₒ Y)) :=
  ((tRight Y).iso (tAssoc ..)).trans (tAssoc ..)

variable {d}

theorem Pass.strut_drop {g} (h : d.Pass g) (X : C) :
    d.strut X ≫ₐ d.drop X ▷ₐ d.V = d.drop X ▷ₐ d.U ≫ₐ mount X g := by
  have a : d.strut X ≫ₐ d.drop X ▷ₐ d.V =
      (d.pose X d.U).hom ≫ₐ X ◁ₐ (mount d.n d.gamma ≫ₐ d.q ▷ₐ d.V) ≫ₐ (tAssoc ..).inv := by
    simp [strut,drop,mount,pose,sheet,target,tRight]
    strings
  rw [a,← h.law]
  simp [drop,mount,pose,sheet,target,tRight]
  strings

end Comb
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
