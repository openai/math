module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil

/-! Transitions of splitting bases; finiteness of all transition entries. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

namespace Pencil
variable {P : Pencil} {d : ℕ}
variable {S T : Type} [CommRing S] [CommRing T]

@[ext] lemma Monomial.ext {G : Type} {m n : Monomial G}
    (h : m.gen = n.gen) (hx : m.x = n.x) (hy : m.y = n.y) : m = n := by
  cases m; cases n; congr

instance (G : P.Generators) (d : ℕ) : Fintype (G.Mon d) :=
  let f : G.Mon d → G.Gen × Fin (d+1) × Fin (d+1) := fun ⟨m,h⟩ =>
    (m.gen, ⟨m.x,by omega⟩,⟨m.y,by omega⟩)
  letI : Finite (G.Mon d) := Finite.of_injective f fun _ _ e =>
    Subtype.ext (Monomial.ext (congrArg Prod.fst e)
      (congrArg (fun q => q.2.1.val) e) (congrArg (fun q => q.2.2.val) e))
  Fintype.ofFinite _

namespace Generators
variable (G : P.Generators)

def row (f : Qbar →+* S) (u : P.Frame (f.comp P.j)) (m : G.Mon d) : S :=
  (G.sectionOf m.val.gen).val f u * u.coord 0 ^ m.val.x * u.coord 1 ^ m.val.y

lemma eval (f : Qbar →+* S) (u : P.Frame (f.comp P.j)) (a : G.Mon d → S) :
    evaluate G f u a = ∑ m, a m * G.row f u m := by
  simp [evaluate, row, finsum_eq_sum_of_fintype,mul_assoc]


def shift {d'} (x y) (h : d+x+y=d') : G.Mon d ↪ G.Mon d' where
  toFun
    | ⟨⟨g,a,b⟩,hm⟩ => ⟨⟨g,a+x,b+y⟩,by dsimp at *; omega⟩
  inj' := by
    rintro ⟨⟨g,a,b⟩,hm⟩ ⟨⟨g',a',b'⟩,hm'⟩ e
    simp at e; obtain ⟨rfl,rfl,rfl⟩ := e; rfl

lemma natural {E : Set Qbar} (h : ∀ g, P.Homogeneous (G.start g) E (G.sectionOf g).val)
    (f : Qbar →+* S) (g : Qbar →+* T) (i : S →+* T) (hi : ∀ x ∈ E, i (f x) = g x)
    (he : i.comp (f.comp P.j) = g.comp P.j)
    (u : P.Frame (f.comp P.j)) (v : P.Frame (g.comp P.j)) (hx : P.map i he u.x = v.x)
    (a : Tˣ) (ha : ∀ k, v.coord k = a * i (u.coord k)) (b : G.Mon d → S) :
    evaluate G g v (i ∘ b) = (a : T)^d * i (evaluate G f u b) := by
  rw [eval,eval,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m,rfl⟩ _
  simp only [row,Function.comp_apply,h _ f g i hi he u v hx a ha,ha,map_mul,map_pow]
  ring

end Generators

namespace Splitting
variable (G H : P.Splitting)

lemma independent (a b : G.Mon d → Qbar)
    (h : ∀ {S : Type} [CommRing S] (f : Qbar →+* S) (u : P.Frame (f.comp P.j)),
        evaluate G.toGenerators f u (f ∘ a) = evaluate G.toGenerators f u (f ∘ b)) :
    a = b := by
  let s : P.Section d :=
    { val := fun f u => evaluate G.toGenerators f u (f ∘ a)
      homogeneous := by
        intro S T _ _ f g i hi he u v hx c hc
        have : i ∘ f ∘ a = g ∘ a := funext (fun _ => hi _ trivial)
        dsimp only
        rw [← this]
        exact G.toGenerators.natural (fun g => (G.sectionOf g).homogeneous) f g i hi he u v hx c hc _ }
  exact (G.basis d s).unique (fun _ _ => rfl) h


def expansion (g : G.Gen) : H.Mon (G.start g) → Qbar :=
  (H.basis _ (G.sectionOf g)).exists.choose

lemma expansion_eval (g : G.Gen) (f : Qbar →+* S) (u : P.Frame (f.comp P.j)) :
    (G.sectionOf g).val f u = evaluate H.toGenerators f u (f ∘ G.expansion H g) :=
  (H.basis _ (G.sectionOf g)).exists.choose_spec f u

def entries : Set Qbar :=
  insert 0 (⋃ g, Set.range (G.expansion H g))

lemma entries_finite : (G.entries H).Finite :=
  (Set.finite_iUnion (fun _ => Set.finite_range _)).insert _

lemma over {E : Set Qbar} (h : H.Over E) (he : G.entries H ⊆ E) : G.Over E := by
  intro j S T _ _ f g i hi hi' u v hx a ha
  have : i ∘ f ∘ G.expansion H j = g ∘ G.expansion H j :=
    funext fun m => hi _ (he (Set.mem_insert_of_mem _ (Set.mem_iUnion_of_mem j
      (Set.mem_range_self m))))
  dsimp only
  rw [G.expansion_eval H,G.expansion_eval H,← this]
  exact H.toGenerators.natural h f g i hi hi' u v hx a ha _

lemma Over.mono {G : P.Splitting} {E F : Set Qbar} (h : G.Over E) (he : E ⊆ F) : G.Over F :=
  fun j _ _ _ _ f g i hi => h j f g i (fun _ hx => hi _ (he hx))

def matrix (d : ℕ) : Matrix (H.Mon d) (G.Mon d) Qbar :=
  .of fun n m =>
    Function.extend (H.toGenerators.shift _ _ m.prop) (G.expansion H m.val.gen) 0 n

lemma matrix_mem (n : H.Mon d) (m : G.Mon d) : G.matrix H d n m ∈ G.entries H := by
  simp only [matrix,Matrix.of_apply]
  by_cases h : n ∈ Set.range (H.toGenerators.shift _ _ m.prop)
  · obtain ⟨n,rfl⟩ := h
    rw [Function.Embedding.injective _ |>.extend_apply]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion_of_mem m.val.gen (Set.mem_range_self n))
  · rw [Function.extend_apply' _ _ _ h]
    exact Set.mem_insert _ _

lemma row (f : Qbar →+* S) (u : P.Frame (f.comp P.j)) (m : G.Mon d) :
    G.toGenerators.row f u m =
      ∑ n, f (G.matrix H d n m) * H.toGenerators.row f u n := by
  rw [Generators.row,G.expansion_eval H,Generators.eval,Finset.sum_mul,Finset.sum_mul]
  refine Fintype.sum_of_injective _ (H.toGenerators.shift _ _ m.prop).injective _ _ ?_ ?_
  · intro n hn
    simp [matrix, Function.extend_apply' _ _ _ hn]
  · rintro ⟨⟨j,a,b⟩,hn⟩
    simp only [matrix,Matrix.of_apply]
    rw [Function.Embedding.injective _ |>.extend_apply]
    simp [Generators.row, Generators.shift]
    ring


lemma matrix_eval (f : Qbar →+* S) (u : P.Frame (f.comp P.j)) (a : G.Mon d → Qbar) :
    evaluate H.toGenerators f u (f ∘ (G.matrix H d).mulVec a) =
      evaluate G.toGenerators f u (f ∘ a) := by
  rw [Generators.eval,Generators.eval]
  simp_rw [G.row H,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun m n =>
    (f ∘ a) m * (f (G.matrix H d n m) * H.toGenerators.row f u n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,map_sum,map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma mulVec_inv (a : G.Mon d → Qbar) :
    (H.matrix G d).mulVec ((G.matrix H d).mulVec a) = a :=
  G.independent _ _ fun f u => by rw [matrix_eval,matrix_eval]

lemma matrix_inv (d) [DecidableEq (G.Mon d)] :
    H.matrix G d * G.matrix H d = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, mulVec_inv, Matrix.one_mulVec]

lemma card_mon (d) : Nat.card (G.Mon d) = Nat.card (H.Mon d) := by
  let e : (G.Mon d → Qbar) ≃ₗ[Qbar] (H.Mon d → Qbar) :=
    { (G.matrix H d).mulVecLin with
      invFun := (H.matrix G d).mulVec
      left_inv := G.mulVec_inv H
      right_inv := H.mulVec_inv G }
  simpa using e.finrank_eq

lemma matrix_vanish (x r) (a : G.Mon d → Qbar) :
    P.Vanishes H x r ((G.matrix H d).mulVec a) ↔ P.Vanishes G x r a := by
  simp only [Vanishes,matrix_eval]

end Splitting


def vanishing (G : P.Splitting) (x : P.Point) (r d : ℕ) :
    Submodule Qbar (G.Mon d → Qbar) where
  carrier := {a | P.Vanishes G x r a}
  add_mem' {a b} ha hb u hu := by
    have e : evaluate G.toGenerators PowerSeries.C u (PowerSeries.C ∘ (a+b)) =
        evaluate G.toGenerators PowerSeries.C u (PowerSeries.C ∘ a) +
        evaluate G.toGenerators PowerSeries.C u (PowerSeries.C ∘ b) := by
      simp [Generators.eval, add_mul, Finset.sum_add_distrib]
    rw [e]
    exact (le_min (ha u hu) (hb u hu)).trans (PowerSeries.min_order_le_order_add ..)
  zero_mem' u _ := by simp [Generators.eval]
  smul_mem' c a ha u hu := by
    have e : evaluate G.toGenerators PowerSeries.C u (PowerSeries.C ∘ (c • a)) =
        PowerSeries.C c * evaluate G.toGenerators PowerSeries.C u (PowerSeries.C ∘ a) := by
      simp [Generators.eval, Finset.mul_sum,mul_assoc]
    rw [e, PowerSeries.order_mul]
    exact le_add_left (ha u hu)

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
