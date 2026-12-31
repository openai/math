module

public import OAI.NumberTheory.Langlands.AG.Mesh.Weight
public import OAI.NumberTheory.Langlands.AG.Tensor
import OAI.NumberTheory.Langlands.AG.BComplex.TensorExact

/-!
# Tensoring additive weights
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Mesh.CD
variable {k : Type} [CommRing k] {X : Mesh k} {P Q R S : CD X}

open BComplex

def tensor (P Q : CD X) : CD X where
  obj x := (P.obj x).tensor (Q.obj x)
  map a := (P.map a).tensor (Q.map a)
  comp a b := (Rel.of (tensor_comp ..)).trans ((P.comp a b).tensor (Q.comp a b))

def Hom.tensor (f : P ⟶ Q) (g : R ⟶ S) : P.tensor R ⟶ Q.tensor S :=
  ⟨fun x => (f.app x).tensor (g.app x), fun a => (f.nat a).tensor_sq (g.nat a)⟩

lemma QI.tensor {f : P ⟶ Q} (e : QI f) (r : Perf R) : QI (f.tensor (𝟙 R)) :=
  fun _ x => (e x).tensor (r x)

lemma Acyclic.tensor (p : Acyclic P) (q : Perf Q) : Acyclic (P.tensor Q) :=
  fun n _ x => BComplex.Acyclic.tensor (fun m => p m x) (q x) n

lemma Triangle.tensor (t : Triangle P Q R) (S : CD X) :
    Triangle (P.tensor S) (Q.tensor S) (R.tensor S) := by
  obtain ⟨f,g,h,t⟩ := t
  exact ⟨f.tensor (𝟙 S), g.tensor (𝟙 S),
    h.tensor (𝟙 S) ≫ ⟨fun _ => sh _ _, fun a => sh_nat (P.map a) (S.map a)⟩,
    fun _ x => (t x).tensor _⟩


def unit (X : Mesh k) : CD X where
  obj _ := BComplex.unit _
  map _ := unitMap _
  comp _ _ := Rel.refl _

lemma tensor_comm (P Q : CD X) : ∃ f : P.tensor Q ⟶ Q.tensor P, QI f :=
  ⟨⟨fun _ => comm _ _, fun a => (comm_nat (P.map a) (Q.map a)).symm⟩,
    fun _ _ => (isEqv_comm ..).qi⟩

lemma tensor_assoc (P Q R : CD X) :
    ∃ f : (P.tensor Q).tensor R ⟶ P.tensor (Q.tensor R), QI f :=
  ⟨⟨fun _ => assoc _ _ _, fun a => (assoc_nat (P.map a) (Q.map a) (R.map a)).symm⟩,
    fun _ _ => (isEqv_assoc ..).qi⟩

lemma tensor_lun (P : CD X) : ∃ f : P ⟶ (unit X).tensor P, QI f :=
  ⟨⟨fun x => lun (P.obj x), fun {_ _ φ _ _} a =>
    lun_nat (unitMap _) (map_one φ.hom.toRingHom) (P.map a)⟩,
    fun _ _ => isEqv_lun.qi⟩

variable {G : Type*} [AddCommGroup G] {ok ok' : MD X → Prop}

def Acts (ok ok' : MD X → Prop) (P : CD X) :=
  ∀ ⦃Q : CD X⦄, Good ok Q → Good ok' (Q.tensor P)


lemma acts (w : Wide ok') (p : Perf P)
    (h : ∀ M : MD X, ok M → ∀ n, Good ok' ((M.single n).tensor P)) : Acts ok ok' P :=
  fun Q q => decompose (fun Q => Good ok' (Q.tensor P))
    (fun _ e => (e.tensor p).good w)
    (fun t => (t.tensor P).good w)
    (fun z => (z.tensor p).good w)
    Q q.1 (fun n => h _ (q.2 n) n)

lemma Additive.tensor {a : CD X → G} (ha : Additive ok' a) (p : Perf P) (t : Acts ok ok' P) :
    Additive ok (fun Q => a (Q.tensor P)) where
  acyclic z := ha.acyclic (z.tensor p)
  eq q e := ha.eq (t q) (e.tensor p)
  triangle q r s e := ha.triangle (t q) (t r) (t s) (e.tensor P)

/-- Additivity in right argument via swapping tensor factors -/
lemma Additive.tensor_right {a : CD X → G} (w : Wide ok) (ha : Additive ok a)
    (q : Good ok (P.tensor Q)) (r : Good ok (P.tensor R)) (s : Good ok (P.tensor S))
    (t : Triangle Q R S) :
    a (P.tensor R) = a (P.tensor Q) + a (P.tensor S) := by
  obtain ⟨_,i⟩ := tensor_comm P Q
  obtain ⟨_,j⟩ := tensor_comm P R
  obtain ⟨_,l⟩ := tensor_comm P S
  rw [ha.eq q i,ha.eq r j,ha.eq s l]
  exact ha.triangle ((i.good w).mp q) ((j.good w).mp r) ((l.good w).mp s) (t.tensor P)


lemma Additive.post {G' : Type*} [AddCommGroup G'] {a : CD X → G} (ha : Additive ok a)
    (f : G →+ G') : Additive ok (fun P => f (a P)) where
  acyclic z := by rw [ha.acyclic z, map_zero]
  eq p e := by rw [ha.eq p e]
  triangle p q r t := by rw [ha.triangle p q r t, map_add]

end OAI.NumberTheory.Langlands.AG.Mesh.CD
