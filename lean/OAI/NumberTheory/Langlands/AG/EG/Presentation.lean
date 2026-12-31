module

public import OAI.NumberTheory.Langlands.AG.EG.Bridge
import OAI.NumberTheory.Langlands.AG.QCFlat

/-! # Presentation change for Groth
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}

namespace EG
variable {L : Mesh k} {M N O : MD L} {V : Type*} [AddCommGroup V] [Module ℚ V]

private def nil (L : Mesh k) : MD L where
  obj _ := ModuleCat.of _ Unit
  map _ := 0
  comp _ _ _ := rfl

private def zeroMap (M N : MD L) : M ⟶ N where
  app _ := 0
  nat a _ := map_zero (N.map a)

private lemma ses_bij {f : M ⟶ N} (b : MD.Bij f) (z : O.Vanish) : MD.SES M N O :=
  ⟨f,zeroMap N O, fun _ x =>
    ⟨(b x).1, fun y => ⟨fun _ => (b x).2 y, fun _ => rfl⟩, fun v => ⟨0,(z x v).symm⟩⟩⟩

structure Presents (ok : MD L → Prop) {I : Type*} (A : I → MD L) : Prop where
  rep : Replete ok
  good i : ok (A i)
  cover M : ok M → ∃ i, ∃ f : A i ⟶ M, MD.Bij f

variable {I : Type*} {A : I → MD L} {ok : MD L → Prop}

lemma Presents.zero (p : Presents ok A) : ∃ i, (A i).Vanish := by
  have z : (nil L).Vanish := fun _ _ _ => rfl
  obtain ⟨i,_,b⟩ := p.cover _ (p.rep.vanish z)
  exact ⟨i,vanishOfBij b z⟩

lemma Presents.lift (p : Presents ok A) (w : I → V)
    (t : ∀ i j l, MD.SES (A i) (A j) (A l) → w j = w i + w l) :
    ∃ f : Groth ok →ₗ[ℚ] V, ∀ i, f (Groth.cl _ (A i)) = w i := by
  have z i (v : (A i).Vanish) : w i = 0 :=
    (left_eq_add.mp (t i i i (ses_bij (f := 𝟙 _) (fun _ _ => Function.bijective_id) v)))
  refine EG.lift p.rep A p.good p.cover w z ?_ t
  obtain ⟨l,v⟩ := p.zero
  intro i j _ b
  rw [t i j l (ses_bij b v),z l v,add_zero]

lemma Presents.ext (p : Presents ok A) {f g : Groth ok →ₗ[ℚ] V}
    (e : ∀ i, f (Groth.cl _ (A i)) = g (Groth.cl _ (A i))) : f = g := by
  refine Groth.ext fun M m => ?_
  obtain ⟨i,_,b⟩ := p.cover M m
  rw [← Groth.eq (p.good i) m b,e]

lemma Presents.equiv (p : Presents ok A) {L' : Mesh k} {ok' : MD L' → Prop}
    {B : I → MD L'} (q : Presents ok' B)
    (t : ∀ i j l, MD.SES (A i) (A j) (A l) ↔ MD.SES (B i) (B j) (B l)) :
    ∃ e : Groth ok ≃ₗ[ℚ] Groth ok', ∀ i, e (Groth.cl _ (A i)) = Groth.cl _ (B i) := by
  obtain ⟨f,u⟩ := p.lift (fun i => Groth.cl ok' (B i)) (fun i j l s =>
    Groth.ses (q.good i) (q.good j) (q.good l) ((t i j l).mp s))
  obtain ⟨g,v⟩ := q.lift (fun i => Groth.cl ok (A i)) (fun i j l s =>
    Groth.ses (p.good i) (p.good j) (p.good l) ((t i j l).mpr s))
  exact ⟨LinearEquiv.ofLinearMap f g (q.ext (by simp [u,v]))
    (p.ext (by simp [u,v])),u⟩

variable {P Q R : MD G.mesh}

/-- SES on the net via a single atlas. -/
def SESAt (f : M ⟶ N) (g : N ⟶ O) {A} (x : L.pt A) :=
  Function.Injective (f.app x) ∧ Function.Exact (f.app x) (g.app x) ∧ Function.Surjective (g.app x)

lemma exists_ses [MeshAPI k] (n : G.CanNet) (p : P.Cart) (q : Q.Cart) (r : R.Cart)
    (s : MD.SES P.net Q.net R.net) :
    ∃ (f : P ⟶ Q) (g : Q ⟶ R), ∀ {A} (x : G.net.pt A), SESAt f g x.val := by
  obtain ⟨f,g,e⟩ := s
  obtain ⟨a,rfl⟩ := (MeshAPI.md_hom n p (fun _ _ _ _ _ b _ => q b)).2 f
  obtain ⟨b,rfl⟩ := (MeshAPI.md_hom n q (fun _ _ _ _ _ b _ => r b)).2 g
  exact ⟨a,b,fun x => e x⟩

private def plain (p : P.Cart) (q : Q.Cart) (f : P ⟶ Q) :
    p.eqc.val ⟶ q.eqc.val where
  app x := f.app x
  app_add _ := map_add _
  app_smul _ := map_smul _
  naturality _ e v := (f.nat (G.step e) v).symm

lemma ses_of_test (p : P.Cart) (q : Q.Cart) (r : R.Cart) (f : P ⟶ Q) (g : Q ⟶ R)
    {A} (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) (e : SESAt f g x.val) :
    MD.SES P.net Q.net R.net := by
  have c (t : X.Pt) : t ∈ Set.range (point x.val) := by
    obtain ⟨a,rfl⟩ := hx.pt t
    rw [ptMap_ofPoint]
    exact ⟨_,rfl⟩
  refine ⟨f.net,g.net,fun _ y =>
    ⟨QC.injective_of_flat_cover (f := plain p q f)
      (fun t => ⟨_,_,x.property,c t,e.1⟩) y.property,
     QC.exact_of_flat_cover (f := plain p q f) (g := plain q r g)
      (fun t => ⟨_,_,x.property,c t,e.2.1⟩) y.property, ?_⟩⟩
  have z := QC.exact_of_flat_cover (f := plain q r g) (g := (0 : r.eqc.val ⟶ r.eqc.val))
    (fun t => ⟨_,_,x.property,c t,fun v => ⟨fun _ => e.2.2 v, fun _ => rfl⟩⟩) y.property
  exact fun v => (z v).mp rfl

end EG

end OAI.NumberTheory.Langlands.AG
