module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ParameterChoiceRule
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialCost
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.HullImage
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Generic

/-!
# Locus theory

Genericity, uniqueness, inclusion, projection.
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard AG MvPolynomial

theorem Captures.generic :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {r}, Captures l r x →
        ∀ {p : MP i}, MPay l p → p.eval x = 0 →
          ☆(∀ y ∈ r.hull x, eval y p = 0) := by
  eventually M =>
  rintro i hi l gl x r ⟨hx,pay,free⟩ p hp zero
  have b := gl.wide.add (gl.mul (gl.wide.ofNat 2) (gl.wide.standard hi) (by norm_num))
    (gl.wide.ofNat 2)
  obtain ⟨d,h,hd,hh,h1,dh,⟨size,mass⟩,hb⟩ :=
    (((‡RootPay.request pay).and (‡MPay.request hp)).and (Request.degree gl.toSound b)).get gl
  have ht := gl.raise hd (by positivity) (‡standard_pow (standard_ofNat 12) hi)
  have ht0 : 0 ≤ d ^ (12 ^ i.card : ★ ℕ) := by transfer [h1]; positivity
  have ha := (‡free_iff).mp free _ _ (gl.pow ht ht0 6)
    (gl.mix (gl.pow ht ht0 6) (gl.mix ht hh ht0) (by positivity))
  transfer [hx,hb,h1,dh,size,ha,mass,zero]
  simp only [Nat.cast_ofNat] at hb
  exact r.generic hx hb (h1.trans dh) size ha mass zero

theorem Captures.maps_zeros :
    ∀ᵂ M, ∀ {i k : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {r}, Captures l r x →
        ∀ (π : ★(k.α → i.α)), ☆(Function.Injective π) →
          ∀ {p : Chart k}, RootPay l p → ☆(x ∘ π ∈ p.zeros) →
            ☆(Set.MapsTo (fun y => y ∘ π) (r.hull x) p.zeros) := by
  eventually M =>
  intro i k hi l gl x r cap π inj p pay hx
  have each (j : k.E) : ☆(∀ y ∈ r.hull x, aeval (y ∘ π) (p.raw j) = 0) := by
    have bill := ‡MPay.rename (‡ZPay.up gl (‡RootPay.raw pay j)) π inj
    have h := ‡Captures.generic hi gl cap bill (by
      transfer [hx]
      rw [eval_rename,eval_map]
      exact hx j)
    transfer [h]
    simp_rw [eval_rename,eval_map] at h
    exact h
  transfer [each]
  exact fun _ hy j => each j _ hy

theorem Captures.zeros :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {r}, Captures l r x →
        ∀ {p : Chart i}, RootPay l p → ☆(x ∈ p.zeros) → ☆(r.hull x ⊆ p.zeros) := by
  eventually M =>
  intro i hi l gl x r cap p pay hx
  have h := fun π hinj => ‡Captures.maps_zeros hi gl cap π hinj pay
  transfer [h,hx]; exact h id Function.injective_id hx

theorem Captures.minimal :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {r}, Captures l r x →
        ∀ {p : Chart i}, RootPay l p → ☆(x ∈ p.base) → ☆(r.hull x ⊆ p.hull x) := by
  eventually M =>
  intro i hi l gl x r cap p pay hx
  have hr := cap.mem
  have z := ‡Captures.zeros hi gl cap pay (by transfer [hx]; exact p.base_zeros hx)
  transfer [hr,hx,z]
  exact r.subset_hull hr p hx z

theorem Captures.equal :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {r p}, Captures l r x → Captures l p x → ☆(r.hull x = p.hull x) := by
  eventually M =>
  intro i hi l gl x r p hr hp
  have a := ‡Captures.minimal hi gl hr hp.pay hp.mem
  have b := ‡Captures.minimal hi gl hp hr.pay hr.mem
  transfer [a,b]; exact a.antisymm b

theorem inclusion :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {x : Space i} {r p}, Captures (.low u) r x → Captures (.tiny u) p x →
        ☆(r.hull x ⊆ p.hull x) := by
  eventually M =>
  intro i hi u hu x r p hr hp
  exact ‡Captures.minimal hi (strongLow hu) hr
    (‡RootPay.step (soundTiny hu) (tiny_low hu) hp.pay) hp.mem

theorem projection :
    ∀ᵂ M, ∀ {i k : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ (π : ★ (k.α → i.α)), ☆(Function.Injective π) →
      ∀ {x : Space i} {r}, Captures l r x →
      ∀ {y : Space k} {p}, Captures l p y → ☆(y = x ∘ π) →
        ☆(AG.zcl ((fun t => t ∘ π) '' r.hull x) = p.hull y) := by
  eventually M =>
  intro i k hi l gl π inj x r hr y p hp he
  obtain ⟨s,hs,restrict⟩ :
      ∃ s : ChosenParameters i, ☆(Set.range (π ∘ p.idx) = Set.range s.idx) ∧
        ∀ d h : ★ ℝ, ☆(Avoids d h (y ∘ p.idx) → Avoids d h (x ∘ s.idx)) := by
    transfer [he,inj]
    subst y
    exact ⟨⟨_,_,inj.comp p.inj⟩, rfl, fun _ _ a => a⟩
  have loose : Loose l x s := by
    intro d h hd hh
    have a := (‡free_iff).mp hp.free d h hd hh
    transfer [a,restrict]
    exact restrict d h a
  obtain ⟨t,ht,h⟩ := ‡slot_extend hi gl loose
  have eq := ‡Captures.equal hi gl hr ht
  have hx := ht.mem
  have hy := hp.mem
  have z := ‡Captures.maps_zeros hi gl ht π inj hp.pay (by
    transfer [he,hy]; rw [← he]; exact p.base_zeros hy)
  transfer [eq,hx,hy,he,inj,hs,h,z]
  subst y
  rw [eq]
  exact t.projection hx π inj p (hs.trans_subset h) hy z

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
