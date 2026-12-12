module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SecondScale
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialFamilies
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Disk
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocusContainment
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Detect

/-!
# Testing with a flow disk

One scale at which the vector fields are low.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard MvPolynomial

abbrev Flow [M : World] (i k : Ix) := ★(Disk i.α k.α)

section
variable [M : World]
variable {i k : Ix}

abbrev Flow.factor (o : Flow i k) : MP i := ☆(o.factor)
abbrev Flow.vector (o : Flow i k) (j : k.E) (a : i.E) : MP i := ☆(o.vector j a)
abbrev Flow.g (o : Flow i k) (t : Space k) : Space i := ☆(o.g t)
abbrev Flow.push (o : Flow i k) (j : k.E) (p : MP i) : MP i := ☆(o.push j p)

structure Tests [Arith M] (u : ★ ℝ) (S : Region i) (x : Space i) (o : Flow i k) : Prop where
  good : ☆(o.Good S x)
  bound : ∃ D, Poly u D ∧ ☆(o.Bound D)
  factor : MPay (.low u) o.factor
  vector : ∀ j a, MPay (.low u) (o.vector j a)
  pays (t : Space k) : ☆(t ∈ o.patch) → Pays (.poly u) t → Pays (.poly u) (o.g t)

end

open Real in
private lemma probe_aux (e : ℝ) (he : 0 ≤ e) :
    ∃ z, ReturnEstimates.Cost 1 (e+1) z ∧ z ≠ 0 ∧ ‖z‖ ≤ exp (-e) := by
  let n := ⌈exp e⌉
  have hn := Int.le_ceil (exp e)
  have h1 : 1 ≤ (n:ℝ) := (one_le_exp he).trans hn
  have val := abs_of_nonneg (zero_le_one.trans h1)
  have norm : ‖(n:ℂ)‖ = n := by simpa using val
  refine ⟨(n:ℂ)⁻¹, (Cost.intCast n).inv.mono le_rfl ?_,
    inv_ne_zero (norm_pos_iff.mp (by rw [norm]; positivity)), ?_⟩
  · rw [val,max_eq_right h1, Real.log_le_iff_le_exp (by positivity), exp_add]
    nlinarith [one_le_exp he, add_one_le_exp (1:ℝ),
      show (n:ℝ) < exp e + 1 from Int.ceil_lt_add_one _]
  · rw [norm_inv,norm,exp_neg]
    exact inv_anti₀ (exp_pos _) hn

private abbrev probe [M : World] {k : Ix} (j : k.E) (z : ★ ℂ) : Space k :=
  ☆(z • unitAt j)

private theorem probe_small :
    ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u → ∀ {e : ★ ℝ}, Poly u e → 0 ≤ e →
      ∀ {k : Ix} (j : k.E), ∃ z : ★ ℂ, z ≠ 0 ∧ cnorm z ≤ sExp (-e) ∧
        Pays (.poly u) (probe j z) := by
  eventually M =>
  have := ‡book
  intro u hu e he he0 k j
  obtain ⟨z,hz,ne,h⟩ : ∃ z : ★ ℂ, FitsCost 1 (e+1) z ∧ z ≠ 0 ∧ cnorm z ≤ sExp (-e) := by
    transfer [he0]; exact probe_aux e he0
  have g := soundPoly hu
  refine ⟨z,ne,h,fun a => ?_⟩
  have eq : atIdx (probe j z) a = 0 ∨ atIdx (probe j z) a = z := by
    transfer
    classical
    by_cases ha : a = j <;> simp [unitAt,ha]
  rcases eq with eq|eq <;> rw [eq]
  · exact Paid.zero g
  · exact Paid.of_fits hz g.wide.one (he.add g.high.one hu) g

theorem Flow.push_pay :
    ∀ᵂ M, ∀ {l}, Strong l → ∀ {i k : Ix}, StdArity i →
      ∀ (o : Flow i k) (j : k.E), (∀ a, MPay l (o.vector j a)) →
        ∀ {p : ZPoly i}, ZPay l p → MPay l (o.push j p.up) := by
  eventually M =>
  intro l gl i k hi o j v p pay
  let f : Cargo.Family i i := ☆(fun a =>
    pderiv a (map (algebraMap ℤ ℂ) p) * o.vector j a)
  have each (a) : MPay l (Cargo.get f a) := by
    have h := ‡MPay.mul gl hi (‡ZPay.partial_up gl pay a) (v a)
    convert h using 1
    transfer +zeta
    rfl
  have eq : o.push j p.up = Cargo.sum f ☆Finset.univ := by transfer +zeta; rfl
  rw [eq]
  exact (‡Cargo.both gl hi hi f each _).1

private theorem Tests.zero :
    ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u → ∀ {i k : Ix}, StdArity i →
      ∀ {S : Region i} {x r}, Moored u S x r →
        ∀ {o : Flow i k}, Tests u S x o →
          ∀ a j, (o.push j (r.raw a).up).eval x = 0 := by
  eventually M =>
  intro u hu i k hi S x r moor o test a j
  have g := strongLow hu
  have pay := ‡RootPay.raw moor.cap.pay a
  have hp := ‡MPay.maximum hu (‡ZPay.up g pay)
  have hq := ‡MPay.maximum hu (‡Flow.push_pay g hi o j (test.vector j) pay)
  have hf := ‡MPay.maximum hu test.factor
  obtain ⟨D,hD,bound⟩ := test.bound
  obtain ⟨c,hc,-,stay⟩ := moor.stays
  obtain ⟨d,hd,hx,le⟩ := ((‡Pays.load (strongPoly hu) hi moor.pay).and
    (Request.degree (soundPoly hu) ((hD.max hc).max Poly.self))).uniform (soundPoly hu).wide
  obtain ⟨dc,ud⟩ := max_le_iff.mp le
  obtain ⟨Db,cb⟩ := max_le_iff.mp dc
  have b : ☆(o.Bound d) := by transfer [bound,Db]; exact bound.mono Db
  have card := (Subpower.lt (g.wide.standard hi) hu).le.trans ud
  have four := ((Subpower.ofNat hu 4).lt hu).le.trans ud
  have hn := hu.nonneg.trans ud
  obtain ⟨z,ne,hz,cost⟩ :=
    ‡probe_small hu (Poly.pow hd hn 12 hu) (by positivity) j
  have good := test.good
  obtain ⟨mem,lands,near⟩ :
      ☆(⬡(probe j z) ∈ o.patch) ∧ ☆(⬡(o.g (probe j z)) ∈ S) ∧
        ☆(dist ⬡(o.g (probe j z)) x) ≤ sExp (-c) := by
    transfer [good,b,four,hz,cb]
    obtain ⟨m,n⟩ := good.probe b (by simpa using four) hz j
    exact ⟨m, good.into m, n.trans (Real.exp_le_exp.mpr (neg_le_neg cb))⟩
  have zero := stay _ lands (test.pays _ mem cost) near
  have mx := moor.cap.mem
  transfer [good,b,four,card,hp,hq,hf,hx,ud,mx,ne,hz,zero]
  refine good.detect b (by simpa using four) (by rwa [Nat.card_eq_fintype_card])
    (hp.mono ud ud) (hf.mono ud ud) hx ?_ _ (hq.mono ud ud) ne hz ?_
  · rw [eval_map]; exact r.base_zeros mx a
  · rw [eval_map]; exact zero a

theorem Tests.hull :
    ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u → ∀ {i k : Ix}, StdArity i →
      ∀ {S : Region i} {x r}, Moored u S x r →
        ∀ {o : Flow i k}, Tests u S x o → ☆(S ⊆ r.hull x) := by
  eventually M =>
  intro u hu i k hi S x r moor o test
  have g := strongLow hu
  have step := fun a j =>
    ‡Captures.generic hi g moor.cap
      (‡Flow.push_pay g hi o j (test.vector j) (‡RootPay.raw moor.cap.pay a))
      (‡Tests.zero hu hi moor test a j)
  have good := test.good
  have mx := moor.cap.mem
  transfer [good,mx,step]
  exact good.stays_hull r mx step

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
