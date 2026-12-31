module

public import OAI.NumberTheory.Langlands.DG.Sum

/-!
# Quiver-shaped colimits of complexes

For use in colimits of shapes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

theorem Chain.commWt {A B : Ch} (f : Chain A B) (x : A) :
    B.wt (f x) = f (A.wt x) := by
  induction x using Gr.induction with
  | pure i x hx => rw [f.deg hx,hx,map_smul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

/-- A quiver-shaped diagram of complexes; arrows are indexed per source. -/
structure ChainDiagram where
  I : Type
  c : I → Ch
  E : I → Type
  t {i} : E i → I
  f {i} (e : E i) : Chain (c i) (c (t e))

namespace ChainDiagram

variable (D : ChainDiagram)

abbrev g : D.I → Gr := fun i => D.c i

def rel : Submodule ℚ (Gr.coproduct D.g) :=
  Submodule.span ℚ {x | ∃ i, ∃ e : D.E i, ∃ y,
    x = Gr.inj D.g i y - Gr.inj D.g _ (D.f e y)}

abbrev V : Type := Gr.coproduct D.g ⧸ D.rel

def j (i) : D.c i →ₗ[ℚ] D.V := D.rel.mkQ ∘ₗ Gr.inj D.g i

theorem glue {i} (e : D.E i) (x : D.c i) : D.j _ (D.f e x) = D.j i x := by
  symm
  exact (Submodule.Quotient.eq D.rel).mpr (Submodule.subset_span ⟨i,e,x,rfl⟩)

@[elab_as_elim] theorem induction {motive : D.V → Prop} (x : D.V)
    (zero : motive 0) (gen : ∀ i y, motive (D.j i y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  refine Submodule.Quotient.induction_on D.rel x ?_
  intro y
  change motive (D.rel.mkQ y)
  induction y using Gr.coproduct_induction with
  | zero => rwa [map_zero]
  | inj i z => exact gen i z
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

section
variable {B : Type} [AddCommGroup B] [Module ℚ B] (u : ∀ i, D.c i →ₗ[ℚ] B)

def desc (h : ∀ {i} (e : D.E i) x, u _ (D.f e x) = u i x) :
    D.V →ₗ[ℚ] B :=
  D.rel.liftQ (Gr.desc (G := D.g) u) (by
    rw [rel,Submodule.span_le]
    rintro _ ⟨i,e,y,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,Gr.desc_inj,Gr.desc_inj,h,sub_self])

theorem desc_j (h i x) : D.desc u h (D.j i x) = u i x := Gr.desc_inj (G := D.g) u i x

end

def op (w : ∀ i, D.c i →ₗ[ℚ] D.c i)
    (h : ∀ i (e : D.E i) x, w _ (D.f e x) = D.f e (w i x)) : D.V →ₗ[ℚ] D.V :=
  D.desc (fun i => D.j i ∘ₗ w i)
    (by intros; rw [LinearMap.comp_apply,h,glue]; rfl)

def wt := D.op (fun i => (D.c i).wt) fun _ e => (D.f e).commWt
def d := D.op (fun i => (D.c i).d) fun _ e => (D.f e).d

theorem wt_j (i x) : D.wt (D.j i x) = D.j i ((D.c i).wt x) := by
  rw [wt, op, desc_j]; rfl

theorem d_j (i x) : D.d (D.j i x) = D.j i ((D.c i).d x) := by
  rw [d, op, desc_j]; rfl

abbrev space : Gr where
  carrier := D.V
  wt := D.wt
  ind P hp hadd x := by
    induction x using D.induction with
    | zero => exact hp 0 0 (by rw [map_zero,smul_zero])
    | add _ _ h k => exact hadd _ _ h k
    | gen i y =>
      induction y using Gr.induction with
      | pure n y hy => exact hp n _ (by rw [wt_j,hy,map_smul])
      | add _ _ h k => rw [map_add]; exact hadd _ _ h k

def colim : Ch where
  toGr := D.space
  d := D.d
  d_deg := by
    suffices @OfDeg D.space D.space 1 D.d by
      intro n x hx
      rw [add_comm]
      exact this hx
    rw [ofDeg_iff]
    change ∀ x, D.wt (D.d x) = _ + D.d (D.wt x)
    intro x
    induction x using D.induction with
    | zero => simp
    | add _ _ h k =>
      rw [map_add,map_add,map_add,map_add,h,k,smul_add]
      abel
    | gen i y =>
      have : OfDeg 1 (D.c i).d := by
        intro n z hz; rw [add_comm]; exact hz.d
      rw [d_j,wt_j,wt_j,d_j,ofDeg_iff.mp this,map_add,map_smul]
  dd x := by
    induction x using D.induction with
    | zero => simp
    | gen => rw [d_j,d_j,Ch.dd,map_zero]
    | add _ _ h k => rw [map_add,map_add,h,k,add_zero]

def inj (i) : Chain (D.c i) D.colim where
  val := D.j i
  deg h := (D.wt_j ..).trans (by rw [h,map_smul]; rfl)
  d := D.d_j _

end ChainDiagram
end OAI.NumberTheory.Langlands.DG
