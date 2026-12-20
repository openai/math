module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.Rel
public import OAI.NumberTheory.BSD.C04.Wall.Lexact
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Categorical limits and diagram exactness

Here limits in a stage must use the categorical universal property;
we mustn't assume they detect literal elements like limits in sets.
Our `IsLim` is for diagrams indexed by an arbitrary relation
(e.g. a preorder); we don't require composition laws. We prove

* injectivity, bijectivity and left exactness pass to limits;
* limits commute with binary products;
* `GOp.Lex` and diagram regularity pass to pointwise limits.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

variable {J : Type*} [LE J] {C : Stage}

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

/-- Universal cone. -/
structure IsLim {Y : J → C.Obj} (r : ∀ {j k}, j ≤ k → Y j ⟶ₒ Y k)
    {X} (π : ∀ j, X ⟶ₒ Y j) : Prop where
  comm {j k} (h : j ≤ k) : r h ∘ₒ π j = π k
  ext {Z} {f g : Z ⟶ₒ X} : (∀ j, π j ∘ₒ f = π j ∘ₒ g) → f = g
  exists_lift {Z} (f : ∀ j, Z ⟶ₒ Y j) (h : ∀ {j k} (e : j ≤ k), r e ∘ₒ f j = f k) :
    ∃ g : Z ⟶ₒ X, ∀ j, π j ∘ₒ g = f j

namespace IsLim

variable {X Y Z : J → C.Obj} {rx : ∀ {j k}, j ≤ k → X j ⟶ₒ X k}
  {ry : ∀ {j k}, j ≤ k → Y j ⟶ₒ Y k} {rz : ∀ {j k}, j ≤ k → Z j ⟶ₒ Z k}
  {x y z W : C.Obj} {px : ∀ j, x ⟶ₒ X j} {py : ∀ j, y ⟶ₒ Y j} {pz : ∀ j, z ⟶ₒ Z j}

theorem comm_apply (hx : IsLim rx px) {j k} (h : j ≤ k) (u : x) :
    rx h (px j u) = px k u :=
  DFunLike.congr_fun (hx.comm h) u

variable {φ : x ⟶ₒ y}

theorem injective (hx : IsLim rx px)
    (f : ∀ j, X j ⟶ₒ Y j)
    (hφ : ∀ j, py j ∘ₒ φ = f j ∘ₒ px j)
    (h : ∀ j, Function.Injective (f j)) :
    Function.Injective φ := by
  have : φ.ker.incl = 0 := by
    apply hx.ext
    intro j
    ext u
    apply h j
    change f j (px j u.val) = f j (px j 0)
    have natural v : f j (px j v) = py j (φ v) :=
      DFunLike.congr_fun (hφ j).symm v
    rw [natural, natural, map_zero, Hom.mem_ker.mp u.property]
  refine (injective_iff_map_eq_zero φ).mpr fun u e => ?_
  exact DFunLike.congr_fun this ⟨u, Hom.mem_ker.mpr e⟩

private theorem factor (hx : IsLim rx px) (hy : IsLim ry py)
    (f : ∀ j, X j ⟶ₒ Y j)
    (hf : ∀ {j k} (e : j ≤ k), ry e ∘ₒ f j = f k ∘ₒ rx e)
    (hφ : ∀ j, py j ∘ₒ φ = f j ∘ₒ px j)
    (h : ∀ j, Function.Injective (f j))
    (u : W ⟶ₒ y) (hu : ∀ j (w : W), ∃ a, f j a = py j (u w)) :
    ∃ v : W ⟶ₒ x, φ ∘ₒ v = u := by
  have at_j (j) : ∃ a : W ⟶ₒ X j, f j ∘ₒ a = py j ∘ₒ u := by
    choose a ha using hu j
    refine ⟨⟨a, IsHom.of_comp_injective (f j) (h j) ?_⟩, Hom.ext ha⟩
    rw [show (fun x => f j (a x)) = (py j ∘ₒ u : W ⟶ₒ Y j) from funext ha]
    exact (py j ∘ₒ u).isHom
  choose a ha using at_j
  obtain ⟨v, hv⟩ := hx.exists_lift a (by
    intro j k e
    have : f k ∘ₒ (rx e ∘ₒ a j) = f k ∘ₒ a k := by
      rw [← Hom.assoc, ← hf, Hom.assoc, ha, ha, ← Hom.assoc, hy.comm]
    ext w
    exact h k (DFunLike.congr_fun this w))
  refine ⟨v, hy.ext fun j => ?_⟩
  rw [← Hom.assoc, hφ, Hom.assoc, hv, ha]

theorem bijective (hx : IsLim rx px) (hy : IsLim ry py)
    (f : ∀ j, X j ⟶ₒ Y j)
    (hf : ∀ {j k} (e : j ≤ k), ry e ∘ₒ f j = f k ∘ₒ rx e)
    (hφ : ∀ j, py j ∘ₒ φ = f j ∘ₒ px j)
    (h : ∀ j, Function.Bijective (f j)) :
    Function.Bijective φ := by
  refine ⟨hx.injective f hφ (fun j => (h j).1), fun b => ?_⟩
  obtain ⟨v, hv⟩ := hx.factor hy f hf hφ (fun j => (h j).1) y.id
    (fun j _ => (h j).2 _)
  exact ⟨v b, DFunLike.congr_fun hv b⟩

theorem lexact (hx : IsLim rx px) (hy : IsLim ry py) (hz : IsLim rz pz)
    {ψ : y ⟶ₒ z}
    (f : ∀ j, X j ⟶ₒ Y j) (g : ∀ j, Y j ⟶ₒ Z j)
    (hf : ∀ {j k} (e : j ≤ k), ry e ∘ₒ f j = f k ∘ₒ rx e)
    (hφ : ∀ j, py j ∘ₒ φ = f j ∘ₒ px j)
    (hψ : ∀ j, pz j ∘ₒ ψ = g j ∘ₒ py j)
    (h : ∀ j, (f j).LExact (g j)) :
    φ.LExact ψ := by
  refine ⟨hx.injective f hφ (fun j => (h j).1), le_antisymm ?_ ?_⟩
  · apply Hom.range_le_ker.mpr
    apply hz.ext
    intro j
    rw [← Hom.assoc, hψ, Hom.assoc, hφ, ← Hom.assoc, (h j).exact.comp_zero,
      Hom.zero_comp, Hom.comp_zero]
  · obtain ⟨v, hv⟩ := hx.factor hy f hf hφ (fun j => (h j).1) ψ.ker.incl (by
      intro j w
      apply (h j).exact.exists_eq
      change g j (py j w.val) = 0
      exact (DFunLike.congr_fun (hψ j).symm w.val).trans (by
        rw [Hom.comp_apply, Hom.mem_ker.mp w.property, map_zero]))
    intro b hb
    exact Hom.mem_range.mpr ⟨v ⟨b, hb⟩, DFunLike.congr_fun hv ⟨b, hb⟩⟩

theorem prod (hx : IsLim rx px) (hy : IsLim ry py) :
    IsLim (fun e => (rx e).prodMap (ry e)) (fun j => (px j).prodMap (py j)) where
  comm e := Hom.ext fun _ => Prod.ext (hx.comm_apply e _) (hy.comm_apply e _)
  ext {W f g} h := by
    have ex : fst x y ∘ₒ f = fst x y ∘ₒ g :=
      hx.ext fun j => Hom.ext fun w => congrArg Prod.fst (DFunLike.congr_fun (h j) w)
    have ey : snd x y ∘ₒ f = snd x y ∘ₒ g :=
      hy.ext fun j => Hom.ext fun w => congrArg Prod.snd (DFunLike.congr_fun (h j) w)
    exact Hom.ext fun w => Prod.ext (DFunLike.congr_fun ex w) (DFunLike.congr_fun ey w)
  exists_lift f h := by
    obtain ⟨a, ha⟩ := hx.exists_lift (fun j => fst _ _ ∘ₒ f j)
      (fun e => Hom.ext fun w => congrArg Prod.fst (DFunLike.congr_fun (h e) w))
    obtain ⟨b, hb⟩ := hy.exists_lift (fun j => snd _ _ ∘ₒ f j)
      (fun e => Hom.ext fun w => congrArg Prod.snd (DFunLike.congr_fun (h e) w))
    exact ⟨a.prod b, fun j => Hom.ext fun w => Prod.ext
      (DFunLike.congr_fun (ha j) w) (DFunLike.congr_fun (hb j) w)⟩

end IsLim
end OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.GOp
variable {I : Type*} [AddCommGroup I] {Y : J → I → C.Obj} {X : I → C.Obj}

theorem Lex.of_limit {a b : GOp X X}
    (r : ∀ {j k}, j ≤ k → ∀ i, Y j i ⟶ₒ Y k i)
    (π : ∀ j i, X i ⟶ₒ Y j i)
    (lim : ∀ i, IsLim (fun e => r e i) (fun j => π j i))
    (A B : ∀ j, GOp (Y j) (Y j))
    (dA : ∀ j, (A j).deg = a.deg)
    (dB : ∀ j, (B j).deg = b.deg)
    (rA : ∀ {j k} (e : j ≤ k) i l,
      r e l ∘ₒ (A j).run i l = (A k).run i l ∘ₒ r e i)
    (rB : ∀ {j k} (e : j ≤ k) i l,
      r e l ∘ₒ (B j).run i l = (B k).run i l ∘ₒ r e i)
    (pA : ∀ j i l, π j l ∘ₒ a.run i l = (A j).run i l ∘ₒ π j i)
    (pB : ∀ j i l, π j l ∘ₒ b.run i l = (B j).run i l ∘ₒ π j i)
    (h : ∀ j, (A j).Lex (B j)) :
    a.Lex b := by
  apply lex_iff.mpr
  intro u v w t huv huw hvt
  refine (lim u).lexact ((lim v).prod (lim w)) (lim t)
    (fun j => (A j).pair (B j) u v w)
    (fun j => (A j).boundary (B j) v w t) ?_ ?_ ?_ ?_
  · exact fun e => Obj.Hom.ext fun x => Prod.ext
      (DFunLike.congr_fun (rA e u v) x) (DFunLike.congr_fun (rB e u w) x)
  · exact fun j => Obj.Hom.ext fun x => Prod.ext
      (DFunLike.congr_fun (pA j u v) x) (DFunLike.congr_fun (pB j u w) x)
  · intro j
    ext x
    rw [Obj.Hom.comp_apply, boundary_apply, map_sub]
    exact congrArg₂ (· - ·) (DFunLike.congr_fun (pB j v t) x.1)
      (DFunLike.congr_fun (pA j w t) x.2)
  · intro j
    exact (h j).lexact (by rw [dA, huv]) (by rw [dB, huw]) (by rw [dB, hvt])

end OAI.NumberTheory.BSD.GOp

namespace OAI.NumberTheory.BSD.C05.Rep

/-- Pointwise categorical limit. -/
def IsLim {Q : Shape} {Y : J → Rep Q C} (r : ∀ {j k}, j ≤ k → Y j ⟶ᵣ Y k)
    {X} (π : ∀ j, X ⟶ᵣ Y j) : Prop :=
  ∀ i, Stage.IsLim (fun e => (r e).app i) (fun j => (π j).app i)

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
  {ok : DFace ι → Prop} {k : C.Scalars Kalg}
  {Y : J → Diagram M ι ok C} {X : Diagram M ι ok C}
  {r : ∀ {j k}, j ≤ k → Y j ⟶ᵣ Y k} {π : ∀ j, X ⟶ᵣ Y j}

theorem Rels.of_limit (lim : IsLim r π) (h : ∀ j, (Y j).Rels k) :
    X.Rels k :=
  of_jointly_mono π (fun i => (lim i).ext) h

theorem Pencils.of_limit (lim : IsLim r π) (h : ∀ j, (Y j).Pencils) :
    X.Pencils := by
  intro f a b p
  exact GOp.Lex.of_limit (Y := fun j => (Y j).cell f)
    (fun e i => (r e).app ⟨f, i⟩)
    (fun j i => (π j).app ⟨f, i⟩)
    (fun i => lim ⟨f, i⟩)
    (fun j => (Y j).op f a) (fun j => (Y j).op f b)
    (fun _ => rfl) (fun _ => rfl)
    (fun e => (r e).naturality_op f a)
    (fun e => (r e).naturality_op f b)
    (fun j => (π j).naturality_op f a)
    (fun j => (π j).naturality_op f b)
    (fun j => h j f p)

theorem Cutting.of_limit (lim : IsLim r π) (h : ∀ j, (Y j).Cutting) :
    X.Cutting := by
  intro f g w t hc U V d
  exact (lim ⟨f, U⟩).lexact (lim ⟨f, V⟩) (lim ⟨g, V⟩)
    (fun j => ((Y j).op f (.wall w t)).run U V)
    (fun j => (Y j).res hc.le V)
    (fun e => (r e).naturality_op f _ U V)
    (fun j => (π j).naturality_op f _ U V)
    (fun j => (π j).naturality_res hc.le V)
    (fun j => h j f g hc d)

theorem Reg.of_limit (lim : IsLim r π) (h : ∀ j, (Y j).Reg k) :
    X.Reg k where
  rels := Rels.of_limit lim (fun j => (h j).rels)
  pencil := Pencils.of_limit lim (fun j => (h j).pencil)
  cut := Cutting.of_limit lim (fun j => (h j).cut)

theorem IsLim.bijective_res (lim : IsLim r π)
    {f g : {f // ok f}} (e : f ≤ g) (W)
    (h : ∀ j, Function.Bijective ((Y j).res e W)) :
    Function.Bijective (X.res e W) :=
  (lim ⟨f, W⟩).bijective (lim ⟨g, W⟩) (fun j => (Y j).res e W)
    (fun d => (r d).naturality_res e W)
    (fun j => (π j).naturality_res e W)
    h

end OAI.NumberTheory.BSD.C05.Rep
