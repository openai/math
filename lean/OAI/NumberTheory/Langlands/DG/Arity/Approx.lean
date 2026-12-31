module

public import OAI.NumberTheory.Langlands.DG.Arity.Telescope
public import OAI.NumberTheory.Langlands.DG.Arity.Closed.Closure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


variable {C : DGCat} [Stable C] [HasCoproducts.{0} C.Obj]
  {D : DGCat} [Stable D]

/-- Approximate corepresentability on a set of probes. -/
def Approx (G : I → C.Obj) (F : C.Obj ⥤ D.Obj) {Y X} (u : F.obj Y ⟶ X) : Prop :=
  ∀ i, Function.Bijective (fun f : G i ⟶ Y => F.map f ≫ u)

namespace Approx

variable {F : C.Obj ⥤ D.Obj} (s : SumPres F) (e : Exact F)
    {P : C.Obj → Prop} (c : Closed P) {G : I → C.Obj} (p : ∀ i, P (G i))
    {X : D.Obj}

include s e c p

private theorem step {Y} (u : F.obj Y ⟶ X) (hy : P Y) :
    ∃ Z, ∃ (v : F.obj Z ⟶ X) (r : Y ⟶ Z), P Z ∧ F.map r ≫ v = u ∧
      ∀ i (a : G i ⟶ Y), F.map a ≫ u = 0 → a ≫ r = 0 := by
  let J := Σ i, { a : G i ⟶ Y // F.map a ≫ u = 0 }
  let d : J → C.Obj := fun j => G j.1
  obtain ⟨f,h⟩ := (sigma_sums d).desc (fun j => j.2.1)
  obtain ⟨Z,r,t⟩ := C.triCat.cone f

  have z : F.map f ≫ u = 0 := (s (sigma_sums d)).ext (fun j => by
    rw [← Category.assoc,← F.map_comp,h,comp_zero]; exact j.2.2)
  obtain ⟨v,q⟩ := (e t).desc z
  refine ⟨Z,v,r,c.cone t.ext (c.sigma d (fun _ => p _)) hy,q,?_⟩
  intro i a ha
  let j : J := ⟨i,a,ha⟩
  rw [← show Sigma.ι d j ≫ f = a from h j,Category.assoc,t.comp,comp_zero]

private theorem sequence {Y} (u : F.obj Y ⟶ X) (hy : P Y) :
    ∃ (A : ℕ → C.Obj) (v : ∀ n, F.obj (A n) ⟶ X) (f : ∀ n, A n ⟶ A (n+1))
        (a : Y ⟶ A 0),
      (∀ n, P (A n)) ∧ F.map a ≫ v 0 = u ∧ (∀ n, F.map (f n) ≫ v (n+1) = v n) ∧
      ∀ n i (b : G i ⟶ A n), F.map b ≫ v n = 0 → b ≫ f n = 0 := by
  let H := Σ Z : {Z // P Z}, F.obj Z.1 ⟶ X
  choose Z v r q h k using fun y : H => step s e c p y.2 y.1.2
  let t : ℕ → H := Nat.rec ⟨⟨Y,hy⟩,u⟩ (fun _ y => ⟨⟨Z y,q y⟩,v y⟩)
  exact ⟨_,fun n => (t n).2,fun n => r (t n),𝟙 _,fun n => (t n).1.2,
    by rw [F.map_id,Category.id_comp]; rfl,fun n => h _,fun n => k _⟩

variable [F.Additive] (compact : ∀ i, FinSupp (G i))
include compact

private theorem relative {Y} (u : F.obj Y ⟶ X) (hy : P Y)
    (surj : ∀ i, Function.Surjective (fun f : G i ⟶ Y => F.map f ≫ u)) :
    ∃ Z, ∃ (w : F.obj Z ⟶ X) (m : Y ⟶ Z), P Z ∧ F.map m ≫ w = u ∧ Approx G F w := by
  obtain ⟨A,v,f,a,ha,h₀,h,k⟩ := sequence s e c p u hy
  have sj := sigma_sums A
  let j := Sigma.ι A
  change Sums j at sj
  obtain ⟨d,hd⟩ := sj.desc (fun n => j n - f n ≫ j (n+1))
  obtain ⟨Z,q,t⟩ := C.triCat.cone d
  obtain ⟨l,b⟩ := (s sj).desc v
  have z : F.map d ≫ l = 0 := (s sj).ext (fun n => by
    rw [← Category.assoc,← F.map_comp,hd,F.map_sub,F.map_comp,Preadditive.sub_comp,
        Category.assoc,b,b,h,sub_self,comp_zero])
  obtain ⟨w,rfl⟩ := (e t).desc z
  let m := a ≫ j 0 ≫ q
  have r : F.map m ≫ w = u := by
    rw [show m = a ≫ j 0 ≫ q from rfl,F.map_comp,F.map_comp,Category.assoc,Category.assoc,b,h₀]
  refine ⟨Z,w,m,c.cone t.ext (c.sigma A ha) (c.sigma A ha),r,?_⟩
  intro i
  constructor

  · intro x y g
    obtain ⟨n,p,hp⟩ := Telescope.factor sj hd t (compact i) (x-y)
    have l : F.map p ≫ v n = 0 := by
      rw [← b,← Category.assoc (F.map (j n)),← F.map_comp,← Category.assoc,
          ← F.map_comp,hp,F.map_sub,Preadditive.sub_comp,sub_eq_zero]
      exact g
    apply sub_eq_zero.mp
    rw [← hp,← Telescope.cocone hd t n,← Category.assoc,k n i p l,zero_comp]
  intro y
  obtain ⟨x,rfl⟩ := surj i y
  exact ⟨x ≫ m,by beta_reduce; rw [F.map_comp,Category.assoc,r]⟩

theorem over {L : Type} (W : L → C.Obj) (pw : ∀ l, P (W l)) (u : ∀ l, F.obj (W l) ⟶ X) :
    ∃ Z, ∃ w : F.obj Z ⟶ X, P Z ∧ Approx G F w ∧ ∀ l, ∃ m, F.map m ≫ w = u l := by
  let J := L ⊕ Σ i, F.obj (G i) ⟶ X
  let d : J → C.Obj := Sum.elim W (fun a => G a.1)
  let v : ∀ j, F.obj (d j) ⟶ X := fun
    | .inl l => u l
    | .inr a => a.2
  obtain ⟨g,h⟩ := (s (sigma_sums d)).desc v
  have pd := c.sigma d (fun | .inl l => pw l | .inr a => p _)
  obtain ⟨Z,w,m,pz,r,t⟩ := relative s e c p compact g pd
    (fun i x => ⟨_,h (.inr ⟨i,x⟩)⟩)
  refine ⟨Z,w,pz,t,fun l => ⟨Sigma.ι d (.inl l) ≫ m,?_⟩⟩
  erw [F.map_comp,Category.assoc,r]
  exact h (.inl l)

theorem absolute (X : D.Obj) : ∃ Z, ∃ w : F.obj Z ⟶ X, P Z ∧ Approx G F w := by
  obtain ⟨_,_,a,b,_⟩ := over (X := X) s e c p compact (L := Empty)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  exact ⟨_,_,a,b⟩

end Approx

end Arity
end OAI.NumberTheory.Langlands.DG
