module

public import OAI.NumberTheory.Langlands.AG.Gr.Linear
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import OAI.NumberTheory.Langlands.AG.Gr.Rep
import OAI.NumberTheory.Langlands.AG.Gr.Linearize

/-!
# Linear approximation along vector kernels

Linearize the additive coordinates on the extension. Find the gauge
downstairs, then fix its vector-part ambiguity by setting the linear
readings to zero.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {G H : Space k} [Gr G] [Gr H]
  {q : G ⟶ H} {κ : Type} {A B : CommAlgCat.{0} k}

namespace VectorKernel
variable (V : VectorKernel q κ)

lemma exists_coord (g : G A) :
    ∃ v, V.vec v = g * (V.sectionMap.app (q.app g))⁻¹ :=
  V.surj _ (by rw [V.isHom.mul,V.isHom.inv,V.split,mul_inv_cancel])

def coord (g : G A) : κ → A := (V.exists_coord g).choose

lemma vec_coord (g : G A) :
    V.vec (V.coord g) = g * (V.sectionMap.app (q.app g))⁻¹ :=
  (V.exists_coord g).choose_spec

lemma map_coord (φ : A ⟶ B) (g : G A) :
    V.coord (G.map φ g) = φ ∘ V.coord g := by
  apply V.inj
  rw [← V.map_vec, V.vec_coord, V.vec_coord,
    q.naturality, V.sectionMap.naturality, base_mul, base_inv]

lemma add_coord (g : G A) (v) :
    V.coord (V.vec v * g) = v + V.coord g := by
  apply V.inj
  rw [V.vec_add, V.vec_coord, V.vec_coord, V.isHom.mul, V.q_vec, one_mul, mul_assoc]

def z (g : G A) : Option κ → A
  | none => 1
  | some i => V.coord g i

lemma map_z (φ : A ⟶ B) (g : G A) (i) :
    V.z (G.map φ g) i = φ (V.z g i) := by
  cases i with
  | none => exact (map_one φ.hom).symm
  | some i => exact congrFun (V.map_coord φ g) i

variable {V} (L : Linearize V.z)

def c (x : L.ι → A) := L.read A x none
def r (x : L.ι → A) : κ → A := fun i => L.read A x (some i)

lemma map_c (φ : A ⟶ B) (x : L.ι → A) :
    c L (φ ∘ x) = φ (c L x) :=
  congrFun (L.map_read φ x) _

lemma smul_c (a : A) (x : L.ι → A) : c L (a • x) = a * c L x :=
  congrFun (map_smul (L.read A) a x) _

lemma invariant (x : L.ι → A) (g : G A) :
    c L (L.rep.act g x) = c L x := by
  obtain ⟨_,φ,_,_,_,h⟩ := L.spans x
  have i := congrFun (h 1) none
  rw [L.rep.one] at i
  exact (congrFun (h g) none).trans i.symm

lemma translation (x : L.ι → A) (v : κ → A) (i) :
    r L (L.rep.act (V.vec v) x) i = v i * c L x + r L x i := by
  obtain ⟨_,φ,g,t,ht,h⟩ := L.spans x
  have e := h 1
  rw [L.rep.one, base_one, one_mul] at e
  rw [r, r, c, h, V.map_vec, e]
  simp only [Function.comp_apply,z,add_coord,Pi.add_apply,map_add]
  rw [← ht,mul_one]

def Balanced (x : L.ι → A) (a : H A) (g : G A) : Prop :=
  q.app g = a ∧ ∀ i, r L (L.rep.act g⁻¹ x) i = 0

lemma existsBalanced (x : L.ι → A) (hx : IsUnit (c L x)) (a : H A) :
    ∃ g, Balanced L x a g := by
  let g := V.sectionMap.app a
  let y := L.rep.act g⁻¹ x
  let v : κ → A := fun i => (-r L y i) * ↑(hx.unit⁻¹)
  refine ⟨g * (V.vec v)⁻¹, ?_, fun i => ?_⟩
  · rw [V.isHom.mul,V.isHom.inv,V.q_vec,inv_one,mul_one]
    exact V.split a
  · rw [mul_inv_rev, inv_inv, L.rep.mul, translation, invariant]
    change -r L y i * ↑(hx.unit⁻¹) * c L x + r L y i = 0
    rw [mul_assoc, show ↑(hx.unit⁻¹) * c L x = 1 from hx.unit.inv_val, mul_one, neg_add_cancel]

lemma unique (x : L.ι → A) (hx : IsUnit (c L x)) (a : H A)
    {g h : G A} (hg : Balanced L x a g) (hh : Balanced L x a h) : g = h := by
  obtain ⟨v,hv⟩ := V.surj (g⁻¹ * h)
    (by rw [V.isHom.mul,V.isHom.inv,hg.1,hh.1,inv_mul_cancel])
  have e : v = 0 := by
    funext i
    have p := translation L (L.rep.act h⁻¹ x) v i
    rw [← L.rep.mul,hv,mul_inv_cancel_right,hg.2,hh.2,invariant,add_zero] at p
    change v i = (0 : A)
    exact hx.mul_right_cancel (p.symm.trans (zero_mul _).symm)
  have e₀ := V.vec_add v v
  rw [show v + v = v from by simp [e], hv] at e₀
  exact inv_mul_eq_one.mp (by simpa using e₀.symm)

lemma stable_map (x : L.ι → A) (a : H A) (φ : A ⟶ B) {g : G A}
    (hg : Balanced L x a g) :
    Balanced L (φ ∘ x) (H.map φ a) (G.map φ g) := by
  refine ⟨by rw [q.naturality,hg.1], fun i => ?_⟩
  rw [← base_inv, L.rep.map, r, L.map_read]
  change φ (r L (L.rep.act g⁻¹ x) i) = 0
  rw [hg.2,map_zero]

lemma stable_mul (x : L.ι → A) (a : H A) (h : G A) {g : G A}
    (hg : Balanced L x a g) :
    Balanced L (L.rep.act h x) (q.app h * a) (h*g) := by
  refine ⟨by rw [V.isHom.mul,hg.1], fun i => ?_⟩
  rw [← L.rep.mul,mul_inv_rev,inv_mul_cancel_right,hg.2]

variable (D : Pilot H)
def P (x : D.ι ⊕ L.ι → A) : A := D.P (x ∘ Sum.inl) * c L (x ∘ Sum.inr)
def scale (x : D.ι ⊕ L.ι → A) (hx : IsUnit (P L D x)) :=
  D.gauge (x ∘ Sum.inl) (isUnit_of_mul_isUnit_left hx)

def lift (x : D.ι ⊕ L.ι → A) (hx : IsUnit (P L D x)) :=
  (existsBalanced L (x ∘ Sum.inr) (isUnit_of_mul_isUnit_right hx)
    (scale L D x hx)).choose

lemma lift_prop (x : D.ι ⊕ L.ι → A) (hx : IsUnit (P L D x)) :
    Balanced L (x ∘ Sum.inr) (scale L D x hx) (lift L D x hx) :=
  (existsBalanced L _ (isUnit_of_mul_isUnit_right hx) _).choose_spec

include L D in
lemma present : LinearGroup G := by
  let R := CommAlgCat.of k k
  obtain ⟨u,hu⟩ := L.hit (A := R) 1
  let rep := Rep.sum (D.rep.restrict V.isHom) L.rep
  exact ⟨{
    ι := D.ι ⊕ L.ι
    rep := rep
    P := P L D
    deg := D.deg + 1
    χ g := D.χ (q.app g)
    χ_unit _ := D.χ_unit _
    map_P φ x := by
      change D.P (φ ∘ x ∘ Sum.inl) * c L (φ ∘ x ∘ Sum.inr) = _
      rw [P, D.map_P, map_c, map_mul]
    smul_P a x := by
      change D.P (a • (x ∘ Sum.inl)) * c L (a • (x ∘ Sum.inr)) = _
      rw [P, D.smul_P, smul_c, pow_succ, mul_mul_mul_comm]
    semi g x := by
      change D.P (D.rep.act (q.app g) (x ∘ Sum.inl)) *
        c L (L.rep.act g (x ∘ Sum.inr)) = _
      rw [P,D.semi,invariant,mul_assoc]
    base := Sum.elim D.base u
    good := D.good.mul (by
      have h : c L (A := R) u = 1 := congrFun hu none
      exact h.symm ▸ isUnit_one)
    gauge := lift L D
    map_gauge φ x hx hx' := by
      apply unique L _ (isUnit_of_mul_isUnit_right hx') _ _ (lift_prop L D _ hx')
      have e : H.map φ (scale L D x hx) = scale L D _ hx' := D.map_gauge ..
      rw [← e]
      exact stable_map L _ _ φ (lift_prop L D _ _)
    equiv g x hx hx' := by
      apply unique L _ (isUnit_of_mul_isUnit_right hx') _ (lift_prop L D _ hx')
      have e : scale L D _ hx' = q.app g * scale L D x hx :=
        D.equiv _ _ _ _
      rw [e]
      exact stable_mul L _ _ g (lift_prop L D _ _)
  }⟩

end VectorKernel

public lemma LinearGroup.of_kernel [Finite κ] (h : LinearGroup H) (ha : IsAffine G)
    (V : VectorKernel q κ) : LinearGroup G := by
  obtain ⟨L⟩ := exists_linearize ha V.z (fun φ => V.map_z φ)
  obtain ⟨D⟩ := h
  exact VectorKernel.present L D

end OAI.NumberTheory.Langlands.AG.Gr
