module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Locus
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Records
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorBound
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ConnectedChart
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.AreaSample
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RootHeight

/-!
# Arrivals

Records and cost at root solutions.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period

theorem MPay.of_size :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {n : ★ ℕ}, Standard n → ∀ {p : MP i}, ☆(PSize n p) → MPay l p := by
  eventually M =>
  have := ‡book
  intro i hi l gl n hn p hp
  refine ‡MPay.of_coeffs gl hi (hn.of_le ?_) (fun m => ?_)
  · transfer [hp]; exact hp.1
  · refine Paid.of_fits ?_ (gl.wide.standard hn) (gl.high.standard hn) gl.toSound
    transfer [hp]; exact hp.2 m

theorem records :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {r}, Captures l r x →
        ∀ {n : ★ ℕ}, Standard n → ☆(Records n x (r.hull x)) := by
  eventually M =>
  intro i hi l gl x r cap n hn
  have h := fun (p : MP i) hp =>
    ‡Captures.generic hi gl cap (‡MPay.of_size hi gl hn (p := p) hp)
  transfer [h]
  exact h

theorem pays_solution :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {r : Chart i} {x : Space i}, RootPay l r → ☆(x ∈ r.base) →
        Pays l (r.params x) → Pays l x := by
  eventually M =>
  have := ‡book
  intro i hi l gl r x hr hx hp j
  have std := ‡StdArity.params hi r
  obtain ⟨d,h,hd,hh,h1,dh,size,load⟩ :=
    ((‡RootPay.request hr).and (‡Pays.load gl std hp)).get gl
  have h0 := zero_le_one.trans h1
  have hc := gl.mix (gl.wide.standard std) (gl.lift hd h0) (by transfer; positivity)
  refine Paid.of_fits ?_ (gl.mul hd hd h0)
    (gl.high.add gl.high.one (gl.high.add hc (gl.high.add hh (gl.mix hd hh h0)))) gl.toSound
  transfer [load,size,h0,dh,hx]
  simpa only [Nat.card_eq_fintype_card] using
    load.root_cost (h0.trans dh) (size j) (r.holds hx j)

theorem small_point :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i →
      ∀ {r : Chart i} {x : Space i}, RootPay .small r → ☆(x ∈ r.base) →
        ☆((r.hull x).Finite) → Pays .small x := by
  eventually M =>
  intro i hi r x hr hx finite
  refine ‡pays_solution hi strongSmall hr hx (fun j => False.elim ?_)
  have h : ☆(j ≠ j) := by transfer [hx,finite]; exact (r.params_empty hx finite).false j |>.elim
  transfer [h]; exact h rfl

private theorem std_patch :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → Standard ☆(patchExponent (Nat.card i.α)) := by
  eventually M =>
  intro i hi
  have std := ((‡standard_pow (standard_ofNat 12) hi).add standard_one).mul
    ((‡standard_pow (standard_ofNat 7056) (hi.add hi)).mul (standard_ofNat 3))
  apply std.of_le
  transfer
  simp [patchExponent,Nat.card_eq_fintype_card]

/-- Same cut for degree and height. -/
theorem pays_area :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {s}, Strong ⟨s,s⟩ →
      ∀ {A : InternalSystem}, LimitedSafe A →
        ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
          ☆(InArea A.X π j r x) → RootPay ⟨s,s⟩ r →
            ∃ y : Space i, ☆(y ∈ area A.X π j r x) ∧ Pays ⟨s,s⟩ y := by
  eventually M =>
  have := ‡book
  rintro i hi s gl A ⟨c,hc,safe⟩ π j r x setup pay
  have b := gl.wide.max (gl.wide.standard hc)
    (gl.wide.add (gl.mul (gl.wide.ofNat 3) (gl.wide.standard hi) (by norm_num))
      (gl.wide.ofNat 10))
  obtain ⟨d,hd,size,big⟩ := ((‡RootPay.request pay).and
      (Request.degree gl.toSound b)).uniform gl.wide
  have hd0 : 0 ≤ d := by transfer [big]; exact le_trans (by positivity) big
  let t := (d^8)^☆(patchExponent (Nat.card i.α))
  have ht : s t := gl.raise (gl.pow hd hd0 8) (by positivity) (‡std_patch hi)
  obtain ⟨y,hy,h⟩ : ∃ y : Space i, ☆(y ∈ area A.X π j r x) ∧
      ∀ k, FitsCost t t (atIdx y k) := by
    transfer +zeta [big,setup,safe,size]
    rw [max_le_iff, ← Nat.card_eq_fintype_card] at big
    simp only [Nat.cast_ofNat] at big
    exact setup.land (safe j) big.1 big.2 size
  exact ⟨y,hy,fun k => Paid.of_fits (h k) ht ht gl.toSound⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
