module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region

/-!
# Porters: static transport across spectator extensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Context.Grows

open _root_.CategoryTheory CategoryTheory P6 P6.Epoch

variable {C : Context} {I : Type} {s t z : Finset ℝ}
variable {k l m : I → Docking} {q r r' : ℝ → ℝ} {p p' p'' : I → End C.R.W.arch}
variable (g : C.Grows s k q t l r p) (u : I → ℝ)

/-- Insert an admissible star into the larger zone. -/
abbrev lift (A : Short s) : Short t := ⟨A.val, g.short_le _ A.property⟩

lemma extend_obj (h : C.Grows t l r z m r' p') (j : C.Grows s k q z m r' p'')
    (X : PCat ((C.region s).base u)) :
    (h.extend u).obj ((g.extend u).obj X) = (j.extend u).obj X :=
  congrArg (fun F => F.obj X) (g.extend_trans u h j)

end BSD.P4.Context.Grows

namespace BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory P3.Stars

variable (e : Epoch)

abbrev Widen (s) (k) (q) (t) (l) (r) (p) :=
  e.Grows s (fun _ : Unit => k) q t (fun _ => l) r (fun _ => p)

/-- Static spectator operation. -/
structure Porter where
  port {s t k l q r p} (g : e.Widen s k q t l r p) (A : Short s) :
    (g.extend (fun _ => 0)).obj ((e.spark g.source k q).obj A) ≅
    (e.spark g.zone l r).obj (g.lift A)
  trans {s t z k l m q r r' p p' p''}
    (g : e.Widen s k q t l r p)
    (h : e.Widen t l r z m r' p')
    (j : e.Widen s k q z m r' p'') (A : Short s) :
    (h.extend (fun _ => 0)).map (port g A).hom ≫
      (port h (g.lift A)).hom =
    eqToHom (g.extend_obj (fun _ => 0) h j _) ≫ (port j A).hom
  bound {s t} {I : Type} {u : I → ℝ} {k l q r p}
    (hk : (Bgt.basic u).Orb k)
    (hl : (Bgt.basic u).Orb l)
    (g : e.Grows s k q t l r p)
    (A : Short s) :
    PCat.HasIso
      ((g.extend u).obj ((e.scheme g.source hk q).obj A))
      ((e.scheme g.zone hl r).obj (g.lift A))
      (fun i => port (g.atIndex i) A)

variable {e}

/-- Intertwines the stellar switch. -/
def Porter.Links (P : Porter e) : Prop :=
  ∀ {s t k l q r p}
    (g : e.Widen s k q t l r p) {A B : Short s} (f : A ⟶ B),
    (g.extend (fun _ => 0)).map ((e.spark g.source k q).map f) ≫ (P.port g B).hom =
      (P.port g A).hom ≫ (e.spark g.zone l r).map (homOfLE (leOfHom f :
        g.lift A ≤ g.lift B))

end BSD.P6.Epoch

end OAI.NumberTheory.BirchSwinnertonDyer
