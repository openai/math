module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Hear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Blade

/-!
# Amplifying echo to a test span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {Y : RatSlot} {f : ℝ} {P : Partner Y f}

variable {G : Sweep.Grid} {X : RatSlot} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}

open Preadditive

private lemma by_closure {G H Z : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup Z] {S : Set G}
    (φ : G → Z) (ψ : H → Z) (f : ∀ x y, φ (x+y) = φ x + φ y)
    (g : ∀ x y, ψ (x+y) = ψ x + ψ y)
    (w : ∀ x ∈ S, ∃ y, φ x = ψ y)
    {x} (hx : x ∈ AddSubgroup.closure S) : ∃ y, φ x = ψ y := by
  let a := AddMonoidHom.mk' φ f
  let b := AddMonoidHom.mk' ψ g
  have : AddSubgroup.closure S ≤ b.range.comap a :=
    (AddSubgroup.closure_le _).mpr fun z hz =>
      let ⟨y,h⟩ := w z hz
      show a z ∈ b.range from ⟨y,h.symm⟩
  obtain ⟨y,h⟩ := show a x ∈ b.range from this hx
  exact ⟨y,h.symm⟩

lemma hears_basis {V : X.Act} {pos : Cooled G X V} {σ : h.Index}
    {tests : (E.S ⟶ E.S) → Prop} {η c : ℝ}
    {T : TriCat.{0}} {Q : Price T} {p : ℝ}
    {U : Type} {eval : U → Y.Act ⥤ T} {s : Finset U} {k : ℝ}
    (hi : Hifi (Y.P I) f Q p eval s k)
    {ε : ℝ} (epos : 0 ≤ ε) (tiny : k * ε ≤ η)
    {K : Type} [Fintype K] {C : K → P.Left} {W : Rack F.B}
    (bound : (∑ i, P.rank (C i)) ≤ c)
    {M : Type} {basis : Set M} {tap : M → (E.S ⟶ E.S)}
    (span : ∀ m, tests m → m.app V ∈ AddSubgroup.closure ((fun n => (tap n).app V) '' basis))
    (add : (h.act σ).Additive)
    (l : M → ∀ i : K, W.J → Mor (F.A σ ⟨_,pos⟩) (C i))
    (e : ∀ u ∈ s, Echo Q (· ∈ basis) (fun m => (eval u).map (clause F pos σ (tap m)))
      (fun m (i : K × W.J) => (eval u).map
        ((P.op.map (l m i.1 i.2) (W.via i.2)).unheart)) p ε) :
    Hears F W pos σ tests η c := by

  classical
  choose v w t r d using fun u : s => e u u.property
  have := hi.1
  have mk (i : K) (j : W.J) (m : E.S ⟶ E.S) (hm : tests m) :
      ∃ x : Mor (F.A σ ⟨_,pos⟩) (C i), ∀ u : s,
        (eval u).map (clause F pos σ m) ≫ t u (i,j) =
        (eval u).map ((P.op.map x (W.via j)).unheart) := by
    let φ (z : E.S.obj V ⟶ _) (u : s) :=
      (eval u).map ((F.iso σ ⟨_,pos⟩).hom ≫ (h.act σ).map (E.β.app V ≫ z)) ≫ t u (i,j)
    let ψ (x : Mor (F.A σ ⟨_,pos⟩) (C i)) (u : s) :=
      (eval u).map ((P.op.map x (W.via j)).unheart)
    have : ∃ x, φ (m.app V) = ψ x := by
      refine by_closure _ _ ?_ ?_ ?_ (span _ hm)
      · intro _ _; funext u; simp [φ, comp_add, add_comp]
      · intro _ _; funext u; simp [ψ, P.op.add_map]
      · rintro _ ⟨n,hn,rfl⟩
        exact ⟨l n i j, funext fun u => r u n hn (i,j)⟩
    obtain ⟨x,b⟩ := this
    exact ⟨x,fun u => congrFun b u⟩
  choose! l' h using mk
  refine hears_of_echo hi epos tiny bound (fun m i j => l' i j m) fun u hu => ?_
  let z : s := ⟨u,hu⟩
  exact ⟨v z,w z,t z, fun m hm ij => h ij.1 ij.2 m hm z,d z⟩

lemma tests_closure {T : Tags E.S} {V : X.Act} (S : AddSubgroup (E.S.obj V ⟶ E.S.obj V))
    (id : 𝟙 _ ∈ S) (tap : ∀ j, (T.tap j).app V ∈ S)
    (m) (h : Tests T m) : m.app V ∈ S := by
  rcases h with rfl | ⟨b,h⟩
  · exact id
  · rw [h]
    exact S.sum_mem fun j _ => by split; exact tap j; exact S.neg_mem (tap j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
