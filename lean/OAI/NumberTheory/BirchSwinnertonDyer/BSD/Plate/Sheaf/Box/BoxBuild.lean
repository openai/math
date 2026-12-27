module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Box.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sparse

/-!
# Construction of postboxes

Take the normalized Godement columns, form the degreewise finite product
(vertical differential), twist by the horizontal differential, and contract
on stalks by the horizontal homotopy. The two postbox tags (projection and
homotopy) exactly carry the packet tags of all columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}

namespace Box

private theorem ofTwist {T : Sheaf X} (δ : T.Hom T 1) (sq : SquareZero δ)
    (e : A.Hom T) (p : ∀ x, (T.stalk x).Hom (A.stalk x))
    (h : ∀ x, (T.stalk x).Hom (T.stalk x) (-1))
    (δe : ∀ x a, δ x (e x a) = 0) (pδ : ∀ x b, p x (δ x b) = 0)
    (pe : ∀ x a, p x (e x a) = a)
    (ph : ∀ x b, p x (h x b) = 0) (he : ∀ x a, h x (e x a) = 0)
    (hh : ∀ x b, h x (h x b) = 0)
    (hδ : ∀ x b, h x (δ x b) = b - e x (p x b) - δ x (h x b))
    (detect : ∀ {x w}, T.Good x w → (∀ᶠ z in 𝓝 x, p z (w z) = 0 ∧ h z (w z) = 0) →
      w x = 0)
    (post : ∀ i (a : ∀ x, A.stalk x) (b : ∀ x, T.stalk x),
      (∀ x, (A.stalk x).Deg i (a x)) →
      (∀ x, (T.stalk x).Deg (i-1) (b x)) →
      (∀ x, p x (b x) = 0) → (∀ x, h x (b x) = 0) →
      ∃ w, (∀ x, T.Good x w) ∧ (∀ x, (T.stalk x).Deg i (w x)) ∧
        (∀ x, p x (w x) = a x) ∧ (∀ x, h x (w x) = b x)) :
    ∃ D, ∃ d : DR A D, Box d := by
  let e' : A.Hom (T.twist δ sq) := {
    at_ x := { e x with
      d_map := by
        intro a
        change (T.stalk x).d (e x a) + δ x (e x a) = tw 0 (e x _)
        rw [δe,add_zero,(e x).d_apply] }
    good' := e.good
  }
  let p' (x) : ((T.twist δ sq).stalk x).Hom (A.stalk x) := { p x with
    d_map := by
      intro b
      change (A.stalk x).d (p x b) = tw 0 (p x ((T.stalk x).d b + δ x b))
      rw [map_add,pδ,add_zero,(p x).d_apply] }

  let d : DR A (T.twist δ sq) := {
    η := e'
    p := p'
    h x := (h x).toAddMonoidHom
    ofDeg x := (h x).ofDeg
    pη := pe
    ph := ph
    hη := he
    hh := hh
    hd x b := by
      change T.stalk x at b
      change h x ((T.stalk x).d b + δ x b) = b - e x (p x b) -
        ((T.stalk x).d (h x b) + δ x (h x b))
      rw [map_add,hδ,(h x).d_apply]
      simp
      rw [←sub_sub,sub_neg_eq_add,←add_sub_assoc,add_comm (h x _)]
  }
  exact ⟨_,d,detect,fun {i a b} => post i a b⟩

namespace Columns

variable (C : Columns X)

theorem sparse : Sparse C.D := Sparse.of_slope C.bdd

/-- Vertical complex. -/
abbrev vertical := C.sparse.product

def δ : C.vertical.Hom C.vertical 1 :=
  C.sparse.lift (Nat.casesOn · 0 fun n =>
    (C.horizontal n).composeRight (C.sparse.eval n))

theorem δ_zero (x b) : C.δ x b 0 = 0 := rfl

theorem δ_succ (x b n) : C.δ x b (n+1) = C.horizontal n x (b n) := rfl

def e : (C.input 0).Hom C.vertical :=
  C.sparse.lift (Nat.casesOn · (C.η 0) fun _ => 0)

theorem e_zero (x a) : C.e x a 0 = C.η 0 x a := rfl

theorem e_succ (x a n) : C.e x a (n+1) = 0 := rfl

def project (x) : (C.vertical.stalk x).Hom ((C.input 0).stalk x) :=
  (C.p 0 x).comp (C.sparse.eval 0 x)

theorem project_apply (x b) : C.project x b = C.p 0 x (b 0) := rfl

def h (x) : (C.vertical.stalk x).Hom (C.vertical.stalk x) (-1) :=
  DG.prodAll.lift fun n => (C.back n x).composeRight (C.sparse.eval _ x)

theorem h_apply (x b n) : C.h x b n = C.back n x (b (n+1)) := rfl

theorem square : SquareZero C.δ := by
  intro x b
  apply C.sparse.ext
  rintro (_|_|n)
  · rfl
  · rw [δ_succ,δ_zero,map_zero]
    rfl
  · exact C.horizontal_horizontal n x (b n)

theorem δe (x a) : C.δ x (C.e x a) = 0 := by
  apply C.sparse.ext
  rintro (_|_|n)
  · rfl
  · exact C.horizontal_η 0 x a
  · exact map_zero (C.horizontal (n+1) x)

theorem project_δ (x b) : C.project x (C.δ x b) = 0 := map_zero (C.p 0 x)

theorem pe (x a) : C.project x (C.e x a) = a := (C.pack 0).pη x a

theorem ph (x b) : C.project x (C.h x b) = 0 := C.p_back 0 x (b 1)

theorem he (x a) : C.h x (C.e x a) = 0 :=
  C.sparse.ext fun n => map_zero (C.back n x)

theorem hh (x b) : C.h x (C.h x b) = 0 :=
  C.sparse.ext fun n => C.back_back n x (b (n+2))

theorem hδ (x b) :
    C.h x (C.δ x b) = b - C.e x (C.project x b) - C.δ x (C.h x b) := by
  apply C.sparse.ext
  intro n
  rw [h_apply,δ_succ,back_horizontal,Sparse.sub_apply,Sparse.sub_apply]
  cases n with
  | zero => rw [δ_zero,sub_zero,e_zero,project_apply]
  | succ n => rw [δ_succ,h_apply,horizontal_back,e_succ,sub_zero]

theorem tag {b} (p : C.project x b = 0) (h : C.h x b = 0) (n) :
    C.p n x (b n) = 0 := by
  cases n with
  | zero => exact p
  | succ n => rw [←C.q_back n,←h_apply,h,Sparse.zero_apply,map_zero]

theorem detect {w} (g : C.vertical.Good x w)
    (z : ∀ᶠ z in 𝓝 x, C.project z (w z) = 0 ∧ C.h z (w z) = 0) :
    w x = 0 :=
  C.sparse.ext fun n => (C.pack n).detect (Sparse.Ok.good g n)
    (z.mono fun _ t => C.tag t.1 t.2 n)

theorem post (i) (a : ∀ x, (C.input 0).stalk x) (b : ∀ x, C.vertical.stalk x)
    (da : ∀ x, ((C.input 0).stalk x).Deg i (a x))
    (db : ∀ x, (C.vertical.stalk x).Deg (i-1) (b x))
    (p : ∀ x, C.project x (b x) = 0)
    (h : ∀ x, C.h x (b x) = 0) :
    ∃ w, (∀ x, C.vertical.Good x w) ∧
      (∀ x, (C.vertical.stalk x).Deg i (w x)) ∧
      (∀ x, C.project x (w x) = a x) ∧ (∀ x, C.h x (w x) = b x) := by
  obtain ⟨s,g₀,d₀,e₀⟩ := (C.pack 0).post da
  choose t g d e using fun n =>
    C.post_back n (fun x => (C.sparse.deg_iff _).mp (db x) n)
      (fun x => C.tag (p x) (h x) n)
  let r (n) : ∀ x, (C.D n).stalk x := Nat.casesOn n s t
  obtain ⟨w,gw,dw,ew⟩ := C.sparse.glue (j:=i) r
    (Nat.casesOn · g₀ g) (Nat.casesOn · d₀ d)
  refine ⟨w,gw,dw,fun x => ?_,fun x => C.sparse.ext fun n => ?_⟩
  · rw [project_apply,ew]
    exact e₀ x
  · rw [h_apply,ew]
    exact e n x

/-- Normalized columns yield a postbox on their initial input. -/
theorem build : ∃ D, ∃ d : DR (C.input 0) D, Box d :=
  ofTwist C.δ C.square C.e C.project C.h C.δe C.project_δ C.pe C.ph C.he C.hh C.hδ
    C.detect C.post

end Columns

theorem build (A : Sheaf X) : ∃ D, ∃ d : DR A D, Box d := by
  obtain ⟨C,rfl⟩ := Columns.exists_columns A
  exact C.build

end Box

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
