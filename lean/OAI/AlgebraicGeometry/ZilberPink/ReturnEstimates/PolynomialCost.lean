module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Request
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Mass
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.EquationSize

/-!
# Paying for polynomial cargo
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard MvPolynomial

/-- Joint costs paid. -/
def MPay [M : World] (l : Tier) {i : Ix} (p : MP i) : Prop :=
  ∃ d h, l.wide d ∧ l.high h ∧ ☆(Mass d h p)

abbrev ZPoly.up [M : World] {i : Ix} (p : ZPoly i) : MP i :=
  ☆(map (algebraMap ℤ ℂ) p)

abbrev MP.rename [M : World] {i k : Ix} (f : ★(i.α → k.α)) (p : MP i) : MP k :=
  ☆(MvPolynomial.rename f p)

theorem ZPay.up :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix} {p : ZPoly i}, ZPay l p → MPay l p.up := by
  eventually M =>
  intro l gl i p hp
  obtain ⟨d,h,hd,hh,h1,hle,size⟩ := (‡ZPay.request hp).get gl
  refine ⟨_,_, hd,hh,?_⟩
  transfer [h1, hle, size]
  exact Mass.of_int h1 (by linarith) size

abbrev Chart.raw [M : World] {i : Ix} (r : Chart i) (j : i.E) : ZPoly i :=
  ☆(r.raw j)

theorem RootPay.raw :
    ∀ᵂ M, ∀ {l : Tier} {i : Ix} {r : Chart i}, RootPay l r →
      ∀ j, ZPay l (r.raw j) := by
  eventually M =>
  rintro l i r ⟨d,h,hd,hh,size⟩ j
  refine ⟨_,_,hd,hh,?_⟩
  transfer [size]; exact size.raw _

namespace MPay

theorem request :
    ∀ᵂ M, ∀ {l : Tier} {i : Ix} {p : MP i}, MPay l p →
      Request l fun d h => ☆(Mass d h p) := by
  eventually M =>
  rintro l i p ⟨_,_,hd,hh,h⟩
  refine ⟨_,_,hd,hh,?_⟩
  transfer [h]; exact fun _ _ => h.mono

theorem coeffs :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix} {p : MP i},
      MPay l p → Coeffs (Paid l) p := by
  eventually M =>
  have := ‡book
  rintro l gl i p ⟨d,h,hd,hh,size⟩ m
  refine Paid.of_fits ?_ hd hh gl.toSound
  transfer [size]; exact size.load.entry _

theorem var :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix} (j : i.E),
      MPay l (MP.X j) := by
  eventually M =>
  intro l gl i j
  refine ⟨_,_,gl.wide.one,gl.high.zero,?_⟩
  transfer; exact Mass.var _

theorem const :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix} {z},
      Paid l z → MPay l (MP.C i z) := by
  eventually M =>
  have := ‡book
  intro l gl i z hz
  refine ⟨_,_,hz.deg,hz.height,?_⟩
  transfer [hz.fits]; exact Mass.const ‹_›

theorem zero :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix},
      MPay l (MP.zero i) := by
  eventually M =>
  have := ‡book
  intro l gl i
  have e : MP.zero i = MP.C i 0 := by transfer; simp
  rw [e]
  exact ‡MPay.const gl (Paid.zero gl.toSound)

theorem rename :
    ∀ᵂ M, ∀ {l : Tier} {i k : Ix} {p : MP i}, MPay l p →
      ∀ (f : ★(i.α → k.α)), ☆(Function.Injective f) → MPay l (p.rename f) := by
  eventually M =>
  rintro l i k p ⟨_,_,hd,hh,size⟩ f hf
  refine ⟨_,_,hd,hh,?_⟩
  transfer [size,hf]; exact size.rename hf

theorem neg :
    ∀ᵂ M, ∀ {l : Tier} {i : Ix} {p : MP i}, MPay l p → MPay l p.neg := by
  eventually M =>
  rintro l i p ⟨_,_,hd,hh,size⟩
  refine ⟨_,_,hd,hh,?_⟩
  transfer [size]; exact size.neg

theorem add :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix} {p q : MP i},
      MPay l p → MPay l q → MPay l (p.add q) := by
  eventually M =>
  intro l gl i p q hp hq
  obtain ⟨d,h,hd,hh,h1,-,sp,sq⟩ := ((‡MPay.request hp).and (‡MPay.request hq)).get gl
  refine ⟨_,_,gl.mul hd hd (by positivity),gl.high.add gl.high.one (gl.high.add hh hh),?_⟩
  transfer [sp,sq]; exact sp.add sq

theorem mul :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix},
      StdArity i → ∀ {p q : MP i}, MPay l p → MPay l q → MPay l (p.mul q) := by
  eventually M =>
  intro l gl i hi p q hp hq
  obtain ⟨d,h,hd,hh,h1,-,sp,sq⟩ := ((‡MPay.request hp).and (‡MPay.request hq)).get gl
  have h0 := zero_le_one.trans h1
  have hcost := gl.mix (gl.wide.standard hi) (gl.lift hd h0) (by transfer; positivity)
  refine ⟨_,_,gl.wide.max (gl.wide.add hd hd) (gl.mul hd hd h0),
    gl.mix (gl.wide.ofNat 2) (gl.high.add hcost hh) (by norm_num), ?_⟩
  transfer [sp,sq]
  simpa only [Nat.cast_ofNat, max_self, Nat.card_eq_fintype_card] using sp.mul sq

theorem of_coeffs :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix},
      StdArity i → ∀ {p : MP i}, LimitedDegree p → Coeffs (Paid l) p → MPay l p := by
  eventually M =>
  intro l gl i hi p hp hc
  exact ‡mv_induction hi _ _ (‡MPay.zero gl) (fun _ => ‡MPay.const gl)
    (fun _ _ h => ‡MPay.mul gl hi h (‡MPay.var gl _)) (fun _ _ => ‡MPay.add gl) _ hp hc

end MPay

theorem Pays.load :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix},
      StdArity i → ∀ {x : Space i}, Pays l x →
      Request l fun d h => ☆(Load x d h) := by
  eventually M =>
  intro l gl i hi x hx
  obtain ⟨d,h,hd,hh,h1,-,sx⟩ := (‡Pays.request gl.toSound hi hx).get gl
  refine ⟨_,_, gl.raise hd (by positivity) hi,
    gl.mix (gl.wide.standard hi) hh (by transfer; positivity), ?_⟩
  transfer [sx]
  exact fun _ _ => (Load.of_entries sx).mono

theorem MPay.eval :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {i : Ix},
      StdArity i →
      ∀ {p : MP i}, MPay l p → ∀ {x : Space i}, Pays l x → Paid l (p.eval x) := by
  eventually M =>
  have := ‡book
  intro l gl i hi p hp x hx
  obtain ⟨d,h,hd,hh,h1,-,sp,sx⟩ := ((‡MPay.request hp).and (‡Pays.load gl hi hx)).get gl
  have h0 := zero_le_one.trans h1
  have hc := gl.mix (gl.wide.standard hi) (gl.lift hd h0) (by transfer; positivity)
  refine Paid.of_fits ?_ (gl.mul hd hd h0)
    (gl.high.add hc (gl.high.add hh (gl.mix hd hh h0))) gl.toSound
  transfer [sp,sx]
  simpa only [Nat.card_eq_fintype_card] using sp.eval_cost sx

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
