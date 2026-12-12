module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Locus
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Reflection
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Replace

/-!
# Mooring a sample

Take a seat of maximum size among a group of samples.
Grow the corresponding root. Then all the sufficiently close
samples satisfy the raw equations too! Here using low loci
on poly points.
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Set MvPolynomial

private lemma switch {ι : Type} [Fintype ι] {x : ι → ℂ}
    (r p : Root ι) (e : r.slots = p.slots)
    (hx : x ∈ r.base) (h : r.hull x ⊆ p.zeros) :
    p.zeros ⊆ r.zeros := by
  cases r
  cases p
  cases e
  exact Root.zeros_of_replace _ hx _ _ h

theorem Reflects.zeros :
    ∀ᵂ M, ∀ {i : Ix} {l : Tier}, Strong l →
      ∀ {x y : Space i}, Reflects l x y →
        ∀ {p : Chart i}, RootPay l p → ☆(y ∈ p.zeros → x ∈ p.zeros) := by
  eventually M =>
  intro i l gl x y ref p pay
  have h := fun j => ref _ (‡ZPay.up gl (‡RootPay.raw pay j))
  transfer [h]
  simp_rw [eval_map] at h
  exact fun hy j => h j (hy j)

theorem Reflects.loose :
    ∀ᵂ M, ∀ {i : Ix} {l : Tier}, Strong l →
      ∀ {x y : Space i}, Reflects l x y →
        ∀ {s : ChosenParameters i}, Loose l x s → Loose l y s := by
  eventually M =>
  intro i l gl x y ref s hx d h hd hh
  have a := hx d h hd hh
  have H := fun (p : ZPoly ☆(s.σ)) hp f hf =>
    ref _ (‡MPay.rename (‡ZPay.up gl (p := p) ⟨_,_,hd,hh,hp⟩) f hf)
  transfer [a,H]
  simp_rw [eval_rename,eval_map] at H
  exact fun p hp z => a p hp (H p hp _ s.inj z)

theorem moor :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ S : Set (Space i), S.Nonempty → (∀ x ∈ S, Pays (.poly u) x) →
        ∃ x ∈ S, ∃ (r : Chart i) (D : ★ ℝ),
          Captures (.low u) r x ∧ Poly u D ∧ 0 ≤ D ∧
            ∀ y ∈ S, ☆(dist y x) ≤ sExp (-D) → ☆(y ∈ r.zeros) := by
  eventually M =>
  rintro i hi u hu S ⟨x₀,hx₀⟩ pay
  obtain ⟨s₀,h₀⟩ := ‡any_loose (.low u) x₀
  obtain ⟨s,⟨x,hx,seat⟩,maximal⟩ :=
    ‡seat_max hi (fun s => ∃ x ∈ S, Loose (.low u) x s) ⟨s₀,x₀,hx₀,h₀⟩
  have gl := strongLow hu
  have full : ∀ y ∈ S, Full (.low u) y s :=
    fun y hy t ht _ => maximal t ⟨y,hy,ht⟩
  obtain ⟨r,cap,e⟩ := ‡slot_captures hi gl seat (full x hx)
  obtain ⟨D,hD,hD0,ref,-⟩ := ‡reflection hi hu (pay x hx)
  refine ⟨x,hx,r,D,cap,hD,hD0,fun y hy near => ?_⟩
  specialize ref y near
  obtain ⟨p,c,e'⟩ := ‡slot_captures hi gl (‡Reflects.loose gl ref seat) (full y hy)
  have z := ‡Reflects.zeros gl ref c.pay
  have g := ‡Captures.zeros hi gl cap c.pay
  have mx := cap.mem
  have my := c.mem
  transfer [e,e',mx,my,z,g]
  have zero := p.base_zeros my
  exact switch r p (e.trans e'.symm) mx (g (z zero)) zero

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
