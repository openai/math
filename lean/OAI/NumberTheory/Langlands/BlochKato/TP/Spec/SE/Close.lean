module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Poly

/-!
# Approximate comparisons in numerator evaluations

Closeness (measured relative to a budget) is itself a budget on pairs.
Use this for short relations and for the second certificate mechanism:
equations true upon genuine expansion survive clipping when all their letters are safe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


namespace Gauge

variable {R : Type*} [CommRing R]

def pair (g : Gauge R ℝ) (d : ℝ) : Gauge (R × R) ℝ where
  cell a := {
    carrier := {x | g.Cap a x.1 ∧ g.Cap a x.2 ∧ g.Cap (a-d) (x.1-x.2)}
    zero_mem' := ⟨.zero,.zero,by rw [Prod.fst_zero,Prod.snd_zero,sub_self]; exact .zero⟩
    add_mem' := fun {x y} hx hy => ⟨hx.1.add hy.1,hx.2.1.add hy.2.1,by
      rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]
      exact hx.2.2.add hy.2.2⟩
    neg_mem' := fun hx => ⟨hx.1.neg,hx.2.1.neg,by
      rw [Prod.fst_neg, Prod.snd_neg, ← neg_sub']
      exact hx.2.2.neg⟩
  }
  growing := fun _ _ h _ hx => ⟨hx.1.mono h,hx.2.1.mono h,hx.2.2.mono (by gcongr)⟩
  unit := ⟨.one,.one,by rw [Prod.fst_one, Prod.snd_one, sub_self]; exact .zero⟩
  prod := by
    intro a b x y hx hy
    refine ⟨hx.1.mul hy.1,hx.2.1.mul hy.2.1,?_⟩
    rw [Prod.fst_mul, Prod.snd_mul,
      show x.1*y.1 - x.2*y.2 = x.1*(y.1-y.2)+(x.1-x.2)*y.2 by ring]
    exact ((hx.1.mul hy.2.2).mono (by linarith)).add
      ((hx.2.2.mul hy.2.1).mono (by linarith))

theorem pair_diag {g : Gauge R ℝ} {x : R} {a d : ℝ} (h : g.Cap a x) :
    (g.pair d).Cap a (x,x) :=
  ⟨h,h,by simp only [sub_self]; exact .zero⟩

end Gauge

namespace Cert

variable {ι T : Type} [Fintype ι] {B : T → Band ι} {wide : Set T}
    {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    {c : Cert B wide K C L N δ A Atom}

variable {R : Type*} [CommRing R] {u : Option ι → R} {G H : Extras Atom wide → R}
    {g : Gauge R ℝ} {d a : ℝ}

private theorem pair_hop (hu : ∀ w, g.Cap 0 (hop u w)) (w : Exp ι) :
    (g.pair d).Cap 0 (hop (fun i => (u i,u i)) w) := by
  have he := map_hop ((RingHom.id R).prod (RingHom.id R))
    (u := u) (v := fun i => (u i,u i)) (fun _ => rfl) w
  rw [← he]
  exact Gauge.pair_diag (hu w)

private theorem pair_zero {b : ℝ} {p : Poly (Exp ι) (Extras Atom wide)}
    (h : (g.pair d).Cap b
      (sub (fun i => (u i,u i)) (fun i => (G i,H i)) p))
    (hp : sub u G p = 0) :
    g.Cap (b-d) (sub u H p) := by
  let z := sub (fun i => (u i,u i)) (fun i => (G i,H i)) p
  have he : z.1 = sub u G p :=
    map_substitution (RingHom.fst R R) (fun _ => rfl) (fun _ => rfl) p
  have he' : z.2 = sub u H p :=
    map_substitution (RingHom.snd R R) (fun _ => rfl) (fun _ => rfl) p
  have h₁ : g.Cap (b-d) (z.1-z.2) := h.2.2
  rw [he, he', hp] at h₁
  simpa using h₁.neg

theorem Relation.compare {p} (hp : c.Relation p) (hex : c.Exact u G)
    (hu : ∀ w, g.Cap 0 (hop u w)) (ha : 0 ≤ a)
    (hG : ∀ i, (g.pair d).Cap a (G (.inl i), H (.inl i))) :
    g.Cap (L*a - d) (sub u H p) :=
  pair_zero (hp.cap (pair_hop hu) ha hG) (hex p hp.vanish)

theorem compare_safe {q : Word T} (hex : c.Exact u G)
    (hq : Poly.expand c.g (c.numerator q) = 0) (hs : ∀ t ∈ q.vars, c.safe t)
    (hu : ∀ w, g.Cap 0 (hop u w)) (ha : 0 ≤ a)
    (hd : ∀ i, c.passenger i = false → (g.pair d).Cap a (G (.inl i), H (.inl i)))
    (hw : ∀ t, (g.pair d).Cap (L*a) (G (.inr t), H (.inr t))) :
    g.Cap (q.weight * (L*a) - d) (sub u H (c.numerator q)) := by
  refine pair_zero ?_ (hex _ hq)
  rw [sub_numerator]
  apply Gauge.word _ ((pair_hop hu _).mono (by positivity))
  intro t ht
  by_cases hw' : t ∈ wide
  · change (g.pair d).Cap _ <| c.out _ _ (⟨t,hw'⟩ : wide)
    rw [out_special]
    exact hw _
  · exact cap_safe hw' (hs t ht) (pair_hop hu) ha hd

end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
