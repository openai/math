module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Motion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Claim

/-!
# Polynomial substitutions and budgets

Calculations for the formal polynomial semiring of certificates (integer coefficients).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open AddMonoidAlgebra

variable {ι : Type} [Fintype ι]

section

variable {I R S : Type*} [CommRing R] [CommRing S]
    (u : Option ι → R) (G : I → R)

theorem sub_mono (w : Exp ι) : sub u G (Poly.mono w) = hop u w := by
  erw [Poly.mono, sub, Poly.eval_single]
  simp
  rfl

def Poly.atom (i : I) : Poly (Exp ι) I :=
  single (0, .ofMul (FreeMonoid.of i)) 1

set_option backward.isDefEq.respectTransparency.types false in
theorem sub_atom (i : I) : sub u G (Poly.atom i) = G i := by
  simp [Poly.atom, sub]

omit [Fintype ι] in
theorem Poly.expand_atom {A : Type*} [Ring A] (g : I → AddMonoidAlgebra A (Exp ι)) (i : I) :
    Poly.expand g (Poly.atom i) = g i := by
  simp [Poly.atom]
  exact one_mul _

theorem sub_sum (p : Poly (Exp ι) I) :
    sub u G p = ∑ x ∈ p.coeff.support,
      p.coeff x • (hop u x.1 * (x.2.toMul.toList.map G).prod) := by
  conv_lhs => rw [← sum_coeff_single p, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  erw [sub, Poly.eval_single, FreeMonoid.lift_apply, mul_assoc, zsmul_eq_mul]
  rfl

variable {u G}

theorem map_substitution (f : R →+* S) {v : Option ι → S} {H : I → S}
    (hu : ∀ i, f (u i) = v i) (hG : ∀ i, f (G i) = H i)
    (p : Poly (Exp ι) I) :
    f (sub u G p) = sub v H p := by
  have h : f ∘ G = H := funext hG
  simp only [sub_sum, map_sum, map_zsmul, map_mul, map_hop f hu, map_list_prod,
    List.map_map, h]

namespace Gauge.Cap

variable {D : Type*} [AddCommMonoid D] [Preorder D] {g : Gauge R D} {a b : D}

theorem poly {p : Poly (Exp ι) I}
    (h : ∀ x ∈ p.coeff.support,
      g.Cap a (hop u x.1 * (x.2.toMul.toList.map G).prod)) :
    g.Cap a (SE.sub u G p) := by
  rw [sub_sum]
  exact sum fun x hx => (g.cell a).zsmul_mem (h x hx) _

theorem list (l : List I) (h : ∀ i ∈ l, g.Cap a (G i)) :
    g.Cap (l.length • a) (l.map G).prod := by
  induction l with
  | nil => simpa using one (g := g)
  | cons i l ih =>
    rw [List.length_cons, succ_nsmul, add_comm, List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

variable [IsOrderedAddMonoid D]

theorem list_le (ha : 0 ≤ a) {l : List I} {n : ℕ} (hl : l.length ≤ n)
    (h : ∀ i ∈ l, g.Cap a (G i)) :
    g.Cap (n • a) (l.map G).prod :=
  (list l h).mono (nsmul_le_nsmul_left ha hl)

end Gauge.Cap
end

namespace Cert

variable {T : Type} {B : T → Band ι} {wide : Set T}
    {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    (c : Cert B wide K C L N δ A Atom)

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Letter numerators. -/
def out (u : Option ι → R) (G : Extras Atom wide → R) (t : T) :=
  sub u G (c.letter t)

/-- True relations of raw atoms hold. -/
def Exact (u : Option ι → R) (G : Extras Atom wide → R) : Prop :=
  ∀ p, Poly.expand c.g p = 0 → sub u G p = 0

variable {u : Option ι → R} {G : Extras Atom wide → R}

theorem out_special (t : wide) : c.out u G t = G (.inr t) := by
  rw [out, c.special]
  exact sub_atom ..

theorem map_out (f : R →+* S) {v : Option ι → S} {H : Extras Atom wide → S}
    (hu : ∀ i, f (u i) = v i) (hG : ∀ i, f (G i) = H i) (t : T) :
    f (c.out u G t) = c.out v H t :=
  map_substitution f hu hG _

theorem sub_numerator (q : Word T) :
    sub u G (c.numerator q) = Word.numer (common u K N) (c.out u G) q :=
  map_word (sub u G) (sub_mono ..) (fun _ => rfl) q

variable {c}

theorem Exact.map (h : c.Exact u G) (f : R →+* S) :
    c.Exact (f ∘ u) (f ∘ G) := by
  intro p hp
  unfold Function.comp
  rw [← map_substitution f (u := u) (G := G) (fun _ => rfl) (fun _ => rfl), h p hp, map_zero]

theorem Exact.power (h : c.Exact u G) (t : wide) :
    G (.inr t) ^ c.k t = sub u G (c.power t) := by
  have hp := h ((Poly.atom (.inr t)) ^ c.k t - c.power t) (by
    rw [map_sub, map_pow, Poly.expand_atom, c.power_eq, sub_self])
  rwa [map_sub, map_pow, sub_atom, sub_eq_zero] at hp

section

variable {g : Gauge R ℝ} {a : ℝ}

/-- Short relation budget. -/
theorem Relation.cap {p : Poly (Exp ι) (Extras Atom wide)} (hp : c.Relation p)
    (hu : ∀ w, g.Cap 0 (hop u w)) (ha : 0 ≤ a)
    (hG : ∀ i, g.Cap a (G (.inl i))) :
    g.Cap (L*a) (sub u G p) := by
  apply Gauge.Cap.poly
  intro x hx
  obtain ⟨_,hlen,_,h⟩ := hp.bound x hx
  refine ((hu _).mul (Gauge.Cap.list_le ha hlen ?_)).mono (by simp)
  rintro (i|t) hm
  · exact hG i
  · cases h _ hm

/-- Safe direct letter budget. -/
theorem cap_safe {t : T} (ht : t ∉ wide) (hs : c.safe t)
    (hu : ∀ w, g.Cap 0 (hop u w)) (ha : 0 ≤ a)
    (hG : ∀ i, c.passenger i = false → g.Cap a (G (.inl i))) :
    g.Cap (L*a) (c.out u G t) := by
  apply Gauge.Cap.poly
  intro x hx
  obtain ⟨_,hlen,h⟩ := c.direct_bound t ht x hx
  refine ((hu _).mul (Gauge.Cap.list_le ha hlen ?_)).mono (by simp)
  rintro (i|t) hm
  · exact hG i (hs x hx _ hm)
  · cases h _ hm

/-- Propagate a budget from relations to all certified expressions. -/
theorem cap_certified {p} (hp : p ∈ c.certified)
    (hu : ∀ w, g.Cap 0 (hop u w)) (hr : ∀ q, c.Relation q → g.Cap a (sub u G q)) :
    g.Cap a (sub u G p) := by
  suffices c.certified ≤ (g.cell a).comap (sub u G) from this hp
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨w,q,hq,rfl⟩
  change g.Cap a (sub u G _)
  rw [map_mul, sub_mono]
  exact ((hu w).mul (hr q hq)).mono (by simp)

end
end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
