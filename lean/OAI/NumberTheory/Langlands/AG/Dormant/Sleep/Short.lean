module

public import OAI.NumberTheory.Langlands.AG.NetIso
public import OAI.NumberTheory.Langlands.AG.Dormant.Sequence
public import OAI.NumberTheory.Langlands.AG.QCFlat
public import OAI.NumberTheory.Langlands.AG.FpqcTools
public import OAI.NumberTheory.Langlands.IsBC.Ker

/-!
# Short exact sequences detected on the net
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

open Mesh Function

variable {G : GD X} {L M N P : EQC G}

lemma onto_test {x : X A} (xs : FpqcSurj (ofPoint x)) {g : M ⟶ N}
    (sg : Surjective (g.hom.app x)) : Onto g := by
  intro B y
  apply g.hom.app_surjective_of_fLocal y
  apply (xs y).mono
  rintro _ _ ⟨φ,e⟩
  exact (N.val.isBC φ e).surjective_of_square (p := g.hom.appL x)
    (p' := g.hom.appL _) (f := M.val.mapL φ e) (g.hom.naturality φ e) sg

lemma van_test {x : X A} (xs : FpqcSurj (ofPoint x))
    (z : Subsingleton (M.val.obj x)) : Van M := by
  have h : Onto (0 : M ⟶ M) := onto_test xs (fun v => ⟨0,z.allEq ..⟩)
  intro B y
  have g (a : M.val.obj y) : a = 0 := by
    obtain ⟨_,rfl⟩ := h y a
    rfl
  exact ⟨fun a b => (g a).trans (g b).symm⟩

lemma van_net (t : G.CanNet) (z : M.net.Vanish) : Van M :=
  let ⟨_,x,a,b⟩ := t.atlas
  van_test b ⟨fun _ _ => (z ⟨x,a⟩ _).trans (z ⟨x,a⟩ _).symm⟩

lemma last_of_flat (t : G.CanNet) (f : L ⟶ M) (g : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) →
      Exact (f.hom.app x) (g.hom.app x) ∧ Surjective (g.hom.app x)) :
    Last f g := by
  obtain ⟨A,x,xf,xs⟩ := t.atlas
  obtain ⟨ex,sg⟩ := h x xf
  constructor
  · intro B y
    apply QC.exact_of_flat_local
    intro p
    obtain ⟨d,hd⟩ := (xs y).exists_cover
    obtain ⟨i,q,rfl⟩ := d.cover p
    obtain ⟨φ,e⟩ := hd i
    exact ⟨_,d.f i,q,rfl,d.flat i,
      IsBC.preserves_exact (f := f.hom.appL x) (g := g.hom.appL x)
        (f' := f.hom.appL _) (g' := g.hom.appL _)
        (L.val.isBC φ e) (M.val.isBC φ e) (N.val.isBC φ e)
        (fun _ => (f.hom.naturality ..).symm) (fun _ => (g.hom.naturality ..).symm) ex (.inr sg)⟩
  · exact onto_test xs sg

lemma short_of_net (t : G.CanNet) (f : L ⟶ M) (g : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : G.net.pt A), Injective (f.md.net.app x) ∧
      Exact (f.md.net.app x) (g.md.net.app x) ∧ Surjective (g.md.net.app x)) :
    Short f g :=
  ⟨last_of_flat t f g (fun _ x a => (h ⟨x,a⟩).2),fun _ x a => (h ⟨x,a⟩).1⟩

lemma ses {f : L ⟶ M} {g : M ⟶ N} (h : Short f g) : MD.SES L.net M.net N.net :=
  ⟨f.md.net,g.md.net,fun _ x => ⟨h.inj _ x.2,h.exact _,h.onto _⟩⟩

variable [MeshAPI k]

lemma eq_of_flat (t : G.CanNet) (f g : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) →
      ∀ v, f.hom.app x v = g.hom.app x v) : f = g :=
  (EQC.net_map_bijective t).1 (MD.hom_ext fun _ x => h _ x.2)

lemma short_of_ses (t : G.CanNet) (h : MD.SES L.net M.net N.net) :
    ∃ (f : L ⟶ M) (g : M ⟶ N), Short f g := by
  obtain ⟨f,g,e⟩ := h
  obtain ⟨_,rfl⟩ := (EQC.net_map_bijective t).2 f
  obtain ⟨_,rfl⟩ := (EQC.net_map_bijective t).2 g
  exact ⟨_,_,short_of_net t _ _ e⟩

lemma mkKer (t : G.CanNet) {g : M ⟶ N} (h : Onto g) :
    ∃ L, ∃ f : L ⟶ M, Short f g := by
  obtain ⟨L,⟨e⟩⟩ := (MD.wet_ker g.md.net M.cart_net.wet N.cart_net.wet).exists_net t
  obtain ⟨f,hf⟩ := (EQC.net_map_bijective t).2 (e.hom ≫ MD.kerIncl _)
  refine ⟨_,f,short_of_net t _ _ fun _ x => ?_⟩
  dsimp only at hf
  rw [hf]
  obtain ⟨i,p⟩ := MD.ker_seq g.md.net x
  refine ⟨i.comp (MD.bij_iso e x).1,fun v => (p v).trans ⟨?_,?_⟩,h _⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨_,rfl⟩ := (MD.bij_iso e x).2 w
    exact ⟨_,rfl⟩
  · rintro ⟨_,rfl⟩
    exact ⟨_,rfl⟩

lemma liftKer (t : G.CanNet) {f : L ⟶ M} {g : M ⟶ N}
    (e : Short f g) {u : P ⟶ M} (h : u ≫ g = 0) :
    ∃ r, r ≫ f = u := by
  obtain ⟨r,p⟩ := MD.lift_of_kernel (f := f.md.net) (g := g.md.net)
    (fun _ x => ⟨e.inj _ x.2,e.exact _⟩) u.md.net
    (fun _ x v => congrArg (fun j => j.md.net.app x v) h)
  obtain ⟨_,rfl⟩ := (EQC.net_map_bijective t).2 r
  exact ⟨_,(EQC.net_map_bijective t).1 p⟩

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
