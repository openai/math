module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Trail
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Flat transport of relative acyclicity -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open Function TensorProduct

/-- Presents A' by tensoring A with M. -/
structure Pad (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (A A' : Type*) [AddCommGroup A] [AddCommGroup A'] where
  act : R → A →+ A
  add : M → A →+ A'
  ok : ∃ _ : Module R A, (∀ r x, act r x = r • x) ∧
    ∃ e : M ⊗[R] A ≃+ A', ∀ m x, e (m ⊗ₜ x) = add m x

namespace Pad

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

variable {A A' B B' C C' : Type*}
    [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B']
    [AddCommGroup C] [AddCommGroup C']
    {p : Pad R M A A'} {q : Pad R M B B'} {f : A →+ B} {f' : A' →+ B'}

structure With (p : Pad R M A A') (q : Pad R M B B') (f : A →+ B) (f' : A' →+ B') :
    Prop where
  act (r x) : f (p.act r x) = q.act r (f x)
  add (m x) : f' (p.add m x) = q.add m (f x)

lemma With.surj (w : With p q f f') (h : Surjective f) : Surjective f' := by
  obtain ⟨_,_,e,he⟩ := q.ok
  intro y
  obtain ⟨t,rfl⟩ := e.surjective y
  change e t ∈ f'.range
  induction t with
  | add _ _ i j => rw [map_add]; exact f'.range.add_mem i j
  | tmul m x =>
    obtain ⟨a,rfl⟩ := h x
    rw [he, ← w.add]
    exact ⟨_,rfl⟩

lemma With.solve [Module.Flat R M] (w : With p q f f')
    (P : A' → Prop) (z : P 0) (a : ∀ x y, P x → P y → P (x+y))
    (h : ∀ m x, f x = 0 → P (p.add m x))
    (x : A') (hx : f' x = 0) : P x := by
  rw [← zero_add x]
  apply a 0 x z
  obtain ⟨_,hp,d,hd⟩ := p.ok
  obtain ⟨_,hq,e,he⟩ := q.ok
  let F : A →ₗ[R] B := { f with
    map_smul' := by
      intro r x
      change f (r • x) = r • f x
      rw [← hp, w.act, hq] }
  have eq (t) : e (F.lTensor M t) = f' (d t) := by
    induction t with
    | add _ _ i j => simp [i,j]
    | tmul _ _ => rw [LinearMap.lTensor_tmul, he, hd, w.add]; rfl
  obtain ⟨t,rfl⟩ := d.surjective x
  obtain ⟨s,rfl⟩ := (Module.Flat.lTensor_exact M F.exact_subtype_ker_map t).mp
    (e.injective (by rw [eq, hx, map_zero]))
  clear hx
  induction s with
  | add _ _ i j => rw [map_add,map_add]; exact a _ _ i j
  | tmul m x => rw [LinearMap.lTensor_tmul, hd]; exact h _ _ x.2

def prod (p : Pad R M A A') (q : Pad R M B B') : Pad R M (A × B) (A' × B') where
  act m := (p.act m).prodMap (q.act m)
  add m := (p.add m).prodMap (q.add m)
  ok := by
    obtain ⟨_,hp,d,hd⟩ := p.ok
    obtain ⟨_,hq,e,he⟩ := q.ok
    refine ⟨inferInstance,fun r x => Prod.ext (hp r _) (hq r _),
      (prodRight R R M A B).toAddEquiv.trans (d.prodCongr e),fun m x => ?_⟩
    change (d.prodCongr e) (prodRight R R M A B _) = _
    rw [prodRight_tmul]
    exact Prod.ext (hd ..) (he ..)

lemma With.prod {r : Pad R M C C'} {g : A →+ C} {g' : A' →+ C'}
    (h : With p q f f') (i : With p r g g') :
    With p (q.prod r) (f.prod g) (f'.prod g') :=
  ⟨fun _ _ => Prod.ext (h.act ..) (i.act ..),fun _ _ => Prod.ext (h.add ..) (i.add ..)⟩

def pi {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    (p : ∀ i, Pad R M (X i) (Y i)) : Pad R M (∀ i, X i) (∀ i, Y i) where
  act m := .piMap (fun i => (p i).act m)
  add m := .piMap (fun i => (p i).add m)
  ok := by
    classical
    let := Fintype.ofFinite ι
    choose u hu v using fun i => (p i).ok
    choose e he using v
    refine ⟨inferInstance,fun r x => funext fun i => hu i _ _,
      (piRight R R M X).toAddEquiv.trans (.piCongrRight e),fun m x => ?_⟩
    funext i
    change e i (piRight R R M X (m ⊗ₜ x) i) = _
    rw [piRight_apply, piRightHom_tmul]
    exact he i _ _

variable {X X' : CoAb} (s : ∀ n, Pad R M (X.X n) (X'.X n))

lemma alt (h : ∀ {m n} (α : Δ m n), With (s m) (s n) (X.map α) (X'.map α))
    (n) : With (s n) (s (n+1)) (X.alt n) (X'.alt n) :=
  ⟨fun r => X.alt_naturality X (fun i => (s i).act r) (fun α => (h α).act r) n,
   fun m => X.alt_naturality X' (fun i => (s i).add m) (fun α => (h α).add m) n⟩

lemma clear [Module.Flat R M]
    {U U' V V' : Cx} {g : U.Hom V} {g' : U'.Hom V'}
    (p : ∀ n, Pad R M (U.X n) (U'.X n)) (q : ∀ n, Pad R M (V.X n) (V'.X n))
    (h : ∀ n, With (p n) (q n) (g.f n) (g'.f n))
    (d : ∀ n, With (p n) (p (n+1)) (U.d n) (U'.d n)) (c : g.ClearRow) :
    g'.ClearRow := by
  constructor
  · exact fun n => (h n).surj (c.surj n)
  · intro x hx dx
    refine ((h 0).prod (d 0)).solve (· = 0) rfl (by simp+contextual) ?_ x (Prod.ext hx dx)
    intro m x e
    rw [c.zero _ (congrArg Prod.fst e) (congrArg Prod.snd e), map_zero]
  · intro n x hx dx
    refine ((h (n+1)).prod (d _)).solve (fun x => ∃ y, g'.f n y = 0 ∧ U'.d n y = x)
      ⟨0,map_zero _,map_zero _⟩ ?_ ?_ x (Prod.ext hx dx)
    · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,by rw [map_add,ha,hb,add_zero],map_add ..⟩
    · intro m x e
      obtain ⟨y,hy,rfl⟩ := c.succ n _ (congrArg Prod.fst e) (congrArg Prod.snd e)
      exact ⟨(p n).add m y,by rw [(h n).add,hy,map_zero],(d n).add ..⟩

end Pad
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
