module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

/-! # A product-coefficient condition -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

open EtaleTheory Filter Topology
open Function hiding const
open Germ (const)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B D : ℕ → Ab} {i j k : ℕ}

abbrev pi (A : ℕ → Ab) := Ab.of (∀ n, A n)

def proj (A : ℕ → Ab) (n) : pi A →+ A n :=
  ⟨⟨fun x => x n,rfl⟩,fun _ _ => rfl⟩

def unpack (X : Type) [TopologicalSpace X] (A : ℕ → Ab) (i) :
    (T X (pi A)).H i →+ (∀ n, (T X (A n)).H i) :=
  AddMonoidHom.pi fun n => (coeff X (proj A n)).H i

def Products (X : Type) [TopologicalSpace X] : Prop := ∀ A i, Bijective (unpack X A i)

namespace Products

variable (h : Products X)

include h in
lemma ext {x y : (T X (pi A)).H i}
    (e : ∀ n, (coeff X (proj A n)).H i x = (coeff X (proj A n)).H i y) : x = y :=
  (h A i).1 (funext e)

def pack (h : Products X) :
    (∀ n, (T X (A n)).H i) →+ (T X (pi A)).H i :=
  (AddEquiv.ofBijective _ (h A i)).symm.toAddMonoidHom

lemma proj_pack (x) (n) : (coeff X (proj A n)).H i (h.pack x) = x n :=
  congrFun ((AddEquiv.ofBijective _ (h A i)).apply_symm_apply x) n

lemma pack_unit (a) :
    h.pack (fun n => unit X (A n) (a n)) = unit X (pi A) a :=
  h.ext fun n => by rw [proj_pack,coeff_unit]; rfl

lemma pack_pull (k : Products Y) {f : Y → X} (cf : Continuous f) (x) :
    k.pack (fun n => (pull (A n) cf).H i (x n)) =
      (pull (pi A) cf).H i (h.pack x) :=
  k.ext fun n => by rw [proj_pack,← pull_coeff_H,proj_pack]

lemma pack_coeff (a : ∀ n, A n →+ B n) (b : pi A →+ pi B)
    (e : ∀ n x, b x n = a n (x n)) (x) :
    h.pack (fun n => (coeff X (a n)).H i (x n)) =
      (coeff X b).H i (h.pack x) :=
  h.ext fun n => by
    have g : (proj B n).comp b = (a n).comp (proj A n) := AddMonoidHom.ext (e n)
    rw [proj_pack,coeff_coeff,g,← coeff_coeff,proj_pack]

lemma pack_pair (p : ∀ n, A n →+ B n →+ D n) (q : pi A →+ pi B →+ pi D)
    (g : ∀ n x y, q x y n = p n (x n) (y n))
    (e : i+j=k) (x y) :
    h.pack (fun n => (pair X (p n)).H e (x n) (y n)) =
      (pair X q).H e (h.pack x) (h.pack y) :=
  h.ext fun n => by
    rw [proj_pack,(coeff_pair X q (p n) (proj A n) (proj B n) (proj D n) (g n)).H,proj_pack,proj_pack]

end Products
end OAI.AlgebraicGeometry.Langlands.Betti.Nest.T
