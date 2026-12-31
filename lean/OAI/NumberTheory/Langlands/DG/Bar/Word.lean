module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.NumberTheory.Langlands.DG.Pair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Construction of the bar: words, via direct sum on length and tensor on letter.
The interface used below has a primitive linear recursor.
-/

namespace Bar

structure Words (C : DGCat.{0}) where
  edge : C.Obj → C.Obj → Gr
  nil (x) : edge x x
  cons {x y z} : C.hom y z →ₗ[ℚ] edge x y →ₗ[ℚ] edge x z
  nil_deg (x) : Deg 0 (nil x)
  cons_deg {x y z i j} {f : C.hom y z} {a : edge x y} :
    Deg i f → Deg j a → Deg (i-1+j) (cons f a)
  ind {x} (P : ∀ y, edge x y → Prop) :
    (∀ y, P y 0) → (∀ q : ℚ, P x (q • nil x)) →
    (∀ y a b, P y a → P y b → P y (a+b)) →
    (∀ y z i (f : C.hom y z) (a : edge x y), Deg i f → P y a → P z (cons f a)) →
    ∀ y a, P y a
  fold (V : C.Obj → Type) [∀ y, AddCommGroup (V y)] [∀ y, Module ℚ (V y)]
    (x) (n : V x)
    (c : ∀ y z, C.hom y z →ₗ[ℚ] edge x y →ₗ[ℚ] V z)
    (d : ∀ y z, C.hom y z →ₗ[ℚ] V y →ₗ[ℚ] V z) :
    ∃ r : ∀ y, edge x y →ₗ[ℚ] V y, r x (nil x) = n ∧
      ∀ y z f a, r z (cons f a) = c y z f a + d y z f (r y a)

end Bar
end OAI.NumberTheory.Langlands.DG
end
end

namespace OAI.NumberTheory.Langlands.DG.Bar.Length

noncomputable section

abbrev susp (G : Gr) : Gr where
  carrier := G
  wt := G.wt - LinearMap.id
  ind P h a := G.ind P (fun i x hx => h (i-1) x (by simp [hx,sub_smul])) a

variable (C : DGCat.{0})

abbrev s (y z) := susp (C.hom y z)
abbrev unit (x y : C.Obj) (_ : PLift (x = y)) := (show Gr from {
  carrier := ℚ
  wt := 0
  ind := fun _ p _ q => p 0 q (by simp) })

@[instance_reducible] def part (x : C.Obj) : ℕ → C.Obj → Gr
  | 0, y => Gr.coproduct (unit C x y)
  | n+1, y => Gr.duo (fun z => s C z y) (part x n)

abbrev edge (x y) := Gr.coproduct fun n => part C x n y

def incl (x y) (n) : part C x n y →ₗ[ℚ] edge C x y := Gr.inj (fun i => part C x i y) n

def nil (x) : edge C x x :=
  incl C x x 0 (Gr.inj (unit C x x) ⟨rfl⟩ (1:ℚ))

def letter (x y z n) : C.hom y z →ₗ[ℚ] part C x n y →ₗ[ℚ] part C x (n+1) z :=
  Gr.joinDuo (fun k => s C k z) (part C x n) y

def cons {x y z} : C.hom y z →ₗ[ℚ] edge C x y →ₗ[ℚ] edge C x z :=
  LinearMap.flip <| Gr.desc fun n =>
    ((letter C x y z n).compr₂ (incl C x z (n+1))).flip

theorem cons_incl {x y z} (n) (f : C.hom y z) (p : part C x n y) :
    cons C f (incl C x y n p) = incl C x z (n+1) (letter C x y z n f p) := by
  rw [cons,LinearMap.flip_apply,incl,Gr.desc_inj]; rfl

theorem cons_deg {x y z i j} {f : C.hom y z} {a : edge C x y}
    (hf : Deg i f) (ha : Deg j a) : Deg (i-1+j) (cons C f a) := by
  have e : cons C (x := x) f =
      Gr.desc (fun n => incl C x z (n+1) ∘ₗ letter C x y z n f) := by
    ext b
    induction b using Gr.coproduct_induction with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k]
    | inj => rw [Gr.desc_inj]; exact cons_incl ..
  rw [e]
  refine Gr.desc_ofDeg ?_ ha
  intro n k p hp
  refine Gr.inj_deg (fun m => part C x m z) (n+1) ?_
  have h : @Deg (s C y z) (i-1) f := by
    change (C.hom _ _).wt f - f = _
    rw [hf]; simp [sub_smul]
  exact Gr.deg_joinDuo (A := fun k => s C k z) (B := part C x n) y h hp

theorem ind {x} (P : ∀ y, edge C x y → Prop)
    (zero : ∀ y, P y 0) (nilCase : ∀ q : ℚ, P x (q • nil C x))
    (add : ∀ y a b, P y a → P y b → P y (a+b))
    (step : ∀ y z i (f : C.hom y z) (a : edge C x y), Deg i f → P y a → P z (cons C f a))
    (y a) : P y a := by
  refine Gr.coproduct_induction a (zero y) ?_ (add y)
  clear a
  intro n p
  change P y (incl C x y n p)
  induction n generalizing y with
  | zero =>
    induction p using Gr.coproduct_induction with
    | zero => rw [map_zero]; exact zero y
    | add _ _ h k => rw [map_add]; exact add _ _ _ h k
    | inj i q =>
      obtain ⟨rfl⟩ := i
      have h := nilCase q
      rw [nil,← map_smul,← map_smul] at h
      have m : (show ℚ from q) • (1:ℚ) = q := mul_one _
      rwa [m] at h
  | succ n ih =>
    induction p using Gr.duo_induction with
    | zero => rw [map_zero]; exact zero y
    | add _ _ h k => rw [map_add]; exact add _ _ _ h k
    | _ k i f hf j p hp =>
      change P y (incl C x y _ (letter C x k y n f p))
      rw [← cons_incl]
      refine step k y (i+1) _ _ ?_ (ih k p)
      change (C.hom k y).wt f - f = _ at hf
      rw [Deg,sub_eq_iff_eq_add.mp hf]; simp [add_smul]

section
variable (V : C.Obj → Type) [∀ y, AddCommGroup (V y)] [∀ y, Module ℚ (V y)]
    (x) (u : V x)
    (c : ∀ y z, C.hom y z →ₗ[ℚ] edge C x y →ₗ[ℚ] V z)
    (d : ∀ y z, C.hom y z →ₗ[ℚ] V y →ₗ[ℚ] V z)

def init (y) (h : PLift (x=y)) : unit C x y h →ₗ[ℚ] V y :=
  LinearMap.toSpanSingleton ℚ _ (h.down ▸ u)

def read : ∀ n y, part C x n y →ₗ[ℚ] V y
  | 0, y => Gr.desc (init C V x u y)
  | n+1,y => Gr.foldDuo (A := fun z => s C z y) (B := part C x n) fun z =>
      (c z y).compl₂ (incl C x z n) + (d z y).compl₂ (read n z)

def fold (y) : edge C x y →ₗ[ℚ] V y :=
  Gr.desc (fun n => read C V x u c d n y)

theorem fold_nil : fold C V x u c d x (nil C x) = u := by
  rw [fold,nil,incl,Gr.desc_inj,read,Gr.desc_inj]
  exact one_smul ℚ u

theorem fold_incl (y n p) :
    fold C V x u c d y (incl C x y n p) = read C V x u c d n y p := by
  rw [fold,incl,Gr.desc_inj]

theorem fold_cons (y z f a) :
    fold C V x u c d z (cons C f a) = c y z f a + d y z f (fold C V x u c d y a) := by
  induction a using Gr.coproduct_induction with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,map_add,h,k,add_add_add_comm]
  | inj n p =>
    rw [← incl,fold_incl,cons_incl,fold_incl,read,letter,Gr.fold_joinDuo]
    rfl

end

public theorem exists_words : Nonempty (Words C) := ⟨{
  edge := edge C
  nil := nil C
  cons := cons C
  nil_deg x := Gr.inj_deg (fun n => part C x n x) 0
    (Gr.inj_deg (unit C x x) ⟨rfl⟩ (by simp [Deg,unit]))
  cons_deg := cons_deg C
  ind := ind C
  fold V _ _ x u c d :=
    ⟨fold C V x u c d, fold_nil .., fold_cons C V x u c d⟩ }⟩

end
end OAI.NumberTheory.Langlands.DG.Bar.Length
