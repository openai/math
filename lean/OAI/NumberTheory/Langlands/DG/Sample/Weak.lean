module

public import OAI.NumberTheory.Langlands.DG.Sample.Descend
public import OAI.NumberTheory.Langlands.DG.Sample.Interval
public import OAI.NumberTheory.Langlands.DG.Sample.Path
public import OAI.NumberTheory.Langlands.DG.Arity.Freyd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Sample

open CategoryTheory Vec

variable {T : Type*}


open Shape Patch

inductive Op (K : Shape) : K.Obj → K.Obj → Type
| cell {i j n} (x : K.edge i j) (h : Deg n x) : Op K i j
| g {i j} (x : K.edge i j) (h : K.marked x) : Op K j i
| a {i j} (x : K.edge i j) (h : K.marked x) : Op K i i
| b {i j} (x : K.edge i j) (h : K.marked x) : Op K j j

variable {K : Shape} (A : T → Diag K vec)

def inv {i j} (x : K.edge i j) (h : K.marked x) (t) : Inverse ((A t).on x) :=
  ((inverse_iff _).mpr ((A t).mark x h)).some

def eval : ∀ {i j}, Op K i j → ∀ t, vec.hom ((A t).ob i) ((A t).ob j)
| _,_,.cell x _,t => (A t).on x
| _,_,.g x h,t => (inv A x h t).g
| _,_,.a x h,t => (inv A x h t).a
| _,_,.b x h,t => (inv A x h t).b

theorem eval_deg {i j} (o : Op K i j) : ∃ n, ∀ t, Deg n (eval A o t) := by
  cases o with
  | cell _ h => exact ⟨_,fun t => (A t).deg_on h⟩
  | g x h => exact ⟨_,fun t => (inv A x h t).g₀⟩
  | a x h => exact ⟨_,fun t => (inv A x h t).a₁⟩
  | b x h => exact ⟨_,fun t => (inv A x h t).b₁⟩

section

variable {A}
variable (P : ∀ i, Patch (fun t => (A t).ob i))
    (s : ∀ {i j} (o : Op K i j), ∃ f, (P i).Works (P j) f (eval A o))

include s

private theorem cochain :
    ∃ p : K.Co vec (fun i => (P i).X) (fun i => (P i).X), Deg 1 p ∧
      ∀ {i j} (x : K.edge i j), (P i).Works (P j) (val p x) (fun t => (A t).on x) := by
  have h i j (x : K.edge i j) : ∃ f, (P i).Works (P j) f (fun t => (A t).on x) := by
    induction x using Gr.induction with
    | pure _ x d => exact s (.cell x d)
    | add _ _ p q =>
      obtain ⟨_,p⟩ := p; obtain ⟨_,q⟩ := q
      simp only [map_add]
      exact ⟨_,p.add q⟩
  choose f hf using h
  let g i j : K.edge i j →ₗ[ℚ] vec.hom (P i).X (P j).X :=
    { toFun := f i j
      map_add' x y := (hf i j _).eq ((hf i j x).add (hf i j y)) (fun _ => map_add ..)
      map_smul' q x := (hf i j _).eq ((hf i j x).smul q) (fun _ => map_smul ..) }
  have d i j : OfDeg 1 (g i j) :=
    fun {_ _} hx => (hf i j _).deg (fun t => (A t).deg_on hx)
  exact ⟨mkCo (g _ _) 1 d,deg_co.mpr (fun {i j} => d i j),fun {i j} => hf i j⟩

private theorem candidate {k} {X : vec.Obj} (z : ∀ t, Chain X ((A t).ob k))
    (g : Chain X (P k).X) (e : ∀ t x, (P k).p t (g x) = z t x) :
    ∃ (U : Diag K vec) (x : X ⟶ U.ob k),
      ∀ t, ∃ f : U ⟶ A t, x ≫ atV f k = vec.π (cycle (z t)) := by
  obtain ⟨p,d,w⟩ := cochain P s
  let U : Diag K vec :=
    { obj i := (P i).X
      tau := p
      deg := d
      eqn := equation p w
      point i := (w _).eq (Works.zero _ _) (fun t => (A t).point i)
      mark x h := (inverse_iff _).mp <|
        descent (inv A x h) (w x) (s (.g x h)) (s (.a x h)) (s (.b x h)) }
  refine ⟨U,vec.π (cycle g),fun t => ?_⟩
  refine ⟨(K ⤇ vec).π (Diag.strict U (A t) (fun i => (P i).leg t) (fun a => w a t)),?_⟩
  erw [atV_π,Diag.vert_strict]
  exact congrArg vec.π (show vec.zcomp ((P k).leg t) (cycle g) = cycle (z t) from
    Subtype.ext (Vec.ext (e t)))

end

private theorem solution {k} {X : vec.Obj} (z : ∀ t, Chain X ((A t).ob k)) :
    ∃ (U : Diag K vec) (x : X ⟶ U.ob k),
      ∀ t, ∃ f : U ⟶ A t, x ≫ atV f k = vec.π (cycle (z t)) := by
  obtain ⟨P,g,e,s⟩ := Path.patches (A := fun i t => (A t).ob i) z (eval A) (eval_deg A)
  exact candidate P s z g e

theorem weak (k : K.Obj) (X : vec.Obj) :
    ∃ (U : Diag K vec) (x : X ⟶ U.ob k), Arity.Weak (vert vec k) (U := U) x := by
  let I := Σ Y : Diag K vec, Chain X (Y.ob k)
  obtain ⟨U,x,h⟩ := solution (k := k) (fun t : I => t.1) (fun t => t.2)
  refine ⟨U,x,?_⟩
  intro Y y
  obtain ⟨z,rfl⟩ := vec.π_surjective y
  exact h ⟨Y,chain z⟩

end Sample
end OAI.NumberTheory.Langlands.DG
