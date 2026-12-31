module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Beam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bulb
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Triangle

/-!
# Passive entry paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Press DG.Brand
section
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S)
  (e : Stock.Tandem S) {V X Y Z : K}
set_option backward.isDefEq.lazyProjDelta false

lemma Beam.entry {M : Type} {A B : (Db W.C).Obj} {u}
    {f : M → W.arr Y Z} {g : M → (A ⟶ B)} (b : Beam u (fun i => printWire W (f i)) g)
    (k : IsoA X Y) :
    Beam (neutral W k * u) (fun i => printWire W (W.F.map k.hom ≫ₐ f i)) g := by
  have h : Beam (neutral W k)
      (fun i => printWire W (W.F.map k.hom ≫ₐ f i)) (fun i => printWire W (f i)) :=
    ⟨neutral_fits ..,_,neutral_fits W (.refl _),fun i => neutral_across W (by
      change _ ≫ₐ W.F.map (aid _) = _
      rw [AF.map_aid, Mor.seq_aid])⟩
  exact h.trans b

end

open DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S T : Store.{0}} {V : Stock K S} {W : Stock K T}
  {X Y Z : K} {C : Type} [SmallCategory C] {A B D : C}


set_option backward.isDefEq.lazyProjDelta false

/-- Implication between reading protocols. -/
def Strung (p : V.Fuse W) (F : C ⥤ (Db V.C).Obj) (G : C ⥤ (Db W.C).Obj)
    (X : K) (A : C) (u : Brand (Db V.C).Obj) (v : Brand (Db W.C).Obj) : Prop :=
  ∀ ⦃M : Type⦄ ⦃Z : K⦄ ⦃D : C⦄ (f : M → V.arr X Z) (g : M → (A ⟶ D)),
    Beam u (fun i => printWire V (f i)) (fun i => F.map (g i)) →
    Beam v (fun i => printWire W (p.map (f i))) (fun i => G.map (g i))

variable {p : V.Fuse W} {F : C ⥤ (Db V.C).Obj} {G : C ⥤ (Db W.C).Obj}
  {u : Brand (Db V.C).Obj} {v : Brand (Db W.C).Obj}

lemma Strung.left (h : Strung p F G X A u v) (k : IsoA X Y) :
    Strung p F G Y A ((neutral V k)⁻¹ * u) ((neutral W k)⁻¹ * v) := by
  intro M Z D f g b
  have c := b.entry V k
  rw [mul_inv_cancel_left] at c
  have d := (h _ g c).entry W k.symm
  rw [neutral_symm] at d
  have eq (i) :
      W.F.map k.symm.hom ≫ₐ p.map (V.F.map k.hom ≫ₐ f i) = p.map (f i) := by
    rw [Stock.Fuse.map_seq,Stock.Fuse.passive,← Mor.seq_assoc,← AF.map_seq,
      show k.symm.hom = k.inv from rfl,IsoA.inv_hom,AF.map_aid,Mor.aid_seq]
  simp_rw [eq] at d
  exact d


private lemma hitchBeam {M : Type} (i : A ≅ B) (g : M → (B ⟶ D)) :
    Beam (sig i) (fun m => i.hom ≫ g m) g :=
  ⟨fits i,_,fits (Iso.refl D),fun _ => (across ..).mpr (Category.comp_id _)⟩

lemma Strung.right (h : Strung p F G X A u v) {w} (e : Fits w B A) :
    Strung p F G X B (u * (map F w)⁻¹) (v * (map G w)⁻¹) := by
  obtain ⟨i,rfl⟩ := e
  intro M Z D f g b
  have c := hitchBeam i.symm g
  rw [sig_symm] at c
  have d := b.trans (c.map F).symm
  rw [map_inv, inv_inv, inv_mul_cancel_right] at d
  have e := (h f _ d).trans (c.map G)
  rw [map_inv] at e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
