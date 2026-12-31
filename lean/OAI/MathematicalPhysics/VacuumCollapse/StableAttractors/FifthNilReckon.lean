module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reckon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedgerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilUpgrade

/-!
# Reckoning rules

Base rules for `reckon`. Use a private import when the tactic is only
needed in proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section
namespace Reckon

open ER DualNumber

variable {ι κ R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable {W : Worth R} {d : ℝ} {D : Diff ι R} {E : Diff ι S} {P : RateLink d D E}
variable {a b : ℝ} {x : R} {y : S}

/-! ## Algebra -/

@[reckon_relax]
theorem rel_relax (h : P.rel a x y) (e : a = b) : P.rel b x y := e ▸ h

attribute [reckon_relax] Worth.pay.mono Worth.Slope.mono Sheet.Funded.mono
attribute [reckon_rule lift]
  RateLink.rel.zero RateLink.rel.one RateLink.rel.rat
  RateLink.rel.add RateLink.rel.sub RateLink.rel.neg RateLink.rel.mul
  RateLink.rel.sum

attribute [reckon_rule] RateLink.rel.diff

@[reckon_rule]
theorem paidDiff (s : W.Slope d D) (h : W.pay a x) (i : ι) : W.pay (a+d) (D i x) := s h i

@[reckon_rule lift]
theorem smul {u : R} {v : S} (h : P.rel a x y) (g : P.rel b u v) :
    P.rel (a+b) (x • u) (y • v) := h.mul g

@[reckon_rule lift]
theorem pow (h : P.rel a x y) (n : ℕ) : P.rel (n*a) (x^n) (y^n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero, pow_zero]; exact .one
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, pow_succ]
    exact ih.mul h

@[reckon_rule lift]
theorem ofNat (n : ℕ) [n.AtLeastTwo] :
    P.rel 0 ofNat(n) ofNat(n) := by
  simpa using! RateLink.rel.rat (P := P) (n : ℚ)

@[reckon_rule lift]
theorem sum1 {I : Type} (s : Finset κ)
    {f : κ → I → R} {g : κ → I → S}
    (h : ∀ z ∈ s, ∀ i, P.rel a (f z i) (g z i))
    (i) : P.rel a ((s.sum f) i) ((s.sum g) i) := by
  simp only [Finset.sum_apply]
  exact RateLink.rel.sum _ fun z hz => h z hz i

@[reckon_rule lift]
theorem sum2 {I J : Type} (s : Finset κ)
    {f : κ → I → J → R} {g : κ → I → J → S}
    (h : ∀ z ∈ s, ∀ i j, P.rel a (f z i j) (g z i j))
    (i j) : P.rel a ((s.sum f) i j) ((s.sum g) i j) := by
  simp only [Finset.sum_apply]
  exact RateLink.rel.sum _ fun z hz => h z hz i j

@[reckon_rule lift]
theorem sum3 {I J K : Type} (s : Finset κ)
    {f : κ → I → J → K → R} {g : κ → I → J → K → S}
    (h : ∀ z ∈ s, ∀ i j k, P.rel a (f z i j k) (g z i j k))
    (i j k) : P.rel a ((s.sum f) i j k) ((s.sum g) i j k) := by
  simp only [Finset.sum_apply]
  exact RateLink.rel.sum _ fun z hz => h z hz i j k

@[reckon_rule lift]
theorem natCast (n : ℕ) : P.rel 0 (n : R) (n : S) := by
  simpa using RateLink.rel.rat (P := P) (n : ℚ)

@[reckon_rule lift]
theorem intCast (z : ℤ) : P.rel 0 (z : R) (z : S) := by
  simpa using RateLink.rel.rat (P := P) (z : ℚ)

@[reckon_rule lift]
theorem dotProductRule [Fintype κ] {u v : κ → R} {u' v' : κ → S}
    (hu : ∀ i, P.rel a (u i) (u' i)) (hv : ∀ i, P.rel b (v i) (v' i)) :
    P.rel (a+b) (u ⬝ᵥ v) (u' ⬝ᵥ v') :=
  RateLink.rel.sum _ fun i _ => (hu i).mul (hv i)

@[reckon_rule lift]
theorem iteRule (p : Prop) [Decidable p] {u : R} {v : S}
    (h : P.rel a x y) (g : P.rel a u v) :
    P.rel a (if p then x else u) (if p then y else v) := by
  split <;> assumption

/-! ## Slot and variation -/

variable {z : ℝ} {k : κ → ℝ}

section

variable {u : Nil κ R} {v : Nil κ S}

@[reckon_rule]
theorem slot (s : Finset κ) (h : (P.nil k).rel a u v) :
    P.rel (a + ∑ i ∈ s, k i) (u.coeff s) (v.coeff s) := h s

@[reckon_rule]
theorem slotPay (s : Finset κ) (h : (W.nil k).pay a u) :
    W.pay (a + ∑ i ∈ s, k i) (u.coeff s) := h s

@[reckon_rule]
theorem nil (f : Finset κ → R) (g : Finset κ → S)
    (h : ∀ s, P.rel (a + ∑ i ∈ s, k i) (f s) (g s)) :
    (P.nil k).rel a ⟨f⟩ ⟨g⟩ := h

@[reckon_rule]
theorem nilPay (f : Finset κ → R) (h : ∀ s, W.pay (a + ∑ i ∈ s, k i) (f s)) :
    (W.nil k).pay a ⟨f⟩ := h

@[reckon_rule]
theorem single (s : Finset κ) (h : P.rel (a + ∑ i ∈ s, k i) x y) :
    (P.nil k).rel a (Nil.single s x) (Nil.single s y) := by
  classical
  intro t
  rw [Nil.coeff_single, Nil.coeff_single]
  split
  · subst t; exact h
  · exact .zero

@[reckon_rule]
theorem singlePay (s : Finset κ) (h : W.pay (a + ∑ i ∈ s, k i) x) :
    (W.nil k).pay a (Nil.single s x) :=
  single (P := (idleSlope W).link) (y := x) s h

@[reckon_rule]
theorem constant (h : P.rel a x y) :
    (P.nil k).rel a (Nil.C x) (Nil.C y) :=
  single ∅ (by rw [Finset.sum_empty, add_zero]; exact h)

@[reckon_rule]
theorem constantPay (h : W.pay a x) : (W.nil k).pay a (Nil.C x) :=
  singlePay ∅ (by rw [Finset.sum_empty, add_zero]; exact h)

@[reckon_rule]
theorem base (h : (P.nil k).rel a u v) : P.rel a (Nil.base u) (Nil.base v) := by
  simpa only [Finset.sum_empty, add_zero] using! h ∅

@[reckon_rule]
theorem basePay (h : (W.nil k).pay a u) : W.pay a (Nil.base u) := by
  simpa only [Finset.sum_empty, add_zero] using! h ∅

@[reckon_rule]
theorem cut (s : Finset κ) (h : (P.nil k).rel a u v) :
    (P.nil k).rel a (Nil.cut s u) (Nil.cut s v) := by
  classical
  intro t
  rw [Nil.coeff_cut, Nil.coeff_cut]
  split
  · exact h t
  · exact .zero

@[reckon_rule]
theorem cutPay (s : Finset κ) (h : (W.nil k).pay a u) :
    (W.nil k).pay a (Nil.cut s u) :=
  cut (P := (idleSlope W).link) (v := u) s h
end

section

variable {u : DualNumber R} {v : DualNumber S}

@[reckon_rule]
theorem fst (h : (P.dual z).rel a u v) : P.rel a u.fst v.fst := h.1

@[reckon_rule]
theorem snd (h : (P.dual z).rel a u v) : P.rel (a+z) u.snd v.snd := h.2

@[reckon_rule]
theorem fstPay (h : (W.dual z).pay a u) : W.pay a u.fst := h.1

@[reckon_rule]
theorem sndPay (h : (W.dual z).pay a u) : W.pay (a+z) u.snd := h.2

@[reckon_rule]
theorem dual {p : R} {q : S} (h : P.rel a x y) (g : P.rel (a+z) p q) :
    (P.dual z).rel a ⟨x, p⟩ ⟨y, q⟩ := ⟨h, g⟩

@[reckon_rule]
theorem dualPay {p : R} (h : W.pay a x) (g : W.pay (a+z) p) :
    (W.dual z).pay a ⟨x, p⟩ := ⟨h, g⟩

attribute [reckon_unfold]
  fstV sndV coeffV pairVar
  TrivSqZeroExt.inl TrivSqZeroExt.inr
  evalPi
end

attribute [reckon_rule]
  Worth.Slope.dual Worth.Slope.nil Worth.Slope.pi

/-! ## Raw polynomial expressions -/

open scoped RateLink.Upgrade.Gen

-- Some already used in LedgerAPI:

attribute [reckon_rule lift]
  Raw.div.fee Raw.z.fee Raw.B.fee Raw.J.fee Raw.gamma.fee Raw.physD.fee Raw.stressToF.fee
  Raw.FToStress.fee Raw.det.fee Raw.adj.fee Raw.raiseBoth.fee

fee_rules [reckon_rule lift]
  half unpack pack Raw.aux Raw.conn Raw.T Raw.b Raw.mv Raw.tr Raw.rev Raw.symMul Raw.lorenz
  Raw.quadratic
  Raw.dLorenz Raw.ric Raw.physDDlow Raw.ricPhys Raw.einPhys Raw.gSourceUpper Raw.gSource
  Raw.dGSource Raw.C Raw.dC Raw.stress Raw.low Raw.reduced Raw.xFirst Raw.xPot
  Raw.trConn Raw.connAct Raw.cFirst Raw.cPot Raw.correction Raw.boxFirst Raw.eFirst Raw.bil
  Raw.quad Raw.pair Raw.deWitt Raw.symC Raw.symJ Raw.symEin Raw.partner Raw.liftC Raw.readX
  Raw.projTT Raw.readTT Raw.liftTT Raw.adapt

@[reckon_rule lift]
theorem wave {u : Ten R} {v : Ten S} (hu : ∀ i, P.rel a (u i) (v i))
    {p : Four (Four (κ → R))} {q : Four (Four (κ → S))}
    (hp : ∀ i j k, P.rel b (p i j k) (q i j k)) (k) :
    P.rel (a+b) (Raw.wave u p k) (Raw.wave v q k) :=
  RateLink.rel.sum _ fun i _ => RateLink.rel.sum _ fun j _ => (hu _).mul (hp i j k)

/-! ## Sheet operations -/

@[reckon_relax]
theorem budget_relax {d d' : ℝ} {x : Sheet R}
    (h : Sheet.Budget W d a x) (m : a ≤ b)
    (e : a+d ≤ b+d') (f : a+2*d ≤ b+2*d') :
    Sheet.Budget W d' b x :=
  ⟨h.metric.mono m, h.aux.mono e, h.lam.mono f, h.f.mono f⟩

@[reckon_relax]
theorem increment_relax {D : Diff (Fin 4) R} {E : Diff (Fin 4) S}
    {P : RateLink d D E} {x : Sheet R} {y : Sheet S}
    (h : P.Increment a x y) (e : a = b) :
    P.Increment b x y := e ▸ h

@[reckon_rule low]
theorem budget {x : Sheet R} (h : Sheet.Funded W a x) :
    Sheet.Budget W a 0 x := by
  refine ⟨h.metric, ?_, ?_, ?_⟩
  · rw [zero_add]; exact h.aux
  · rw [zero_add]; exact h.lam
  · rw [zero_add]; exact h.f

@[reckon_rule]
theorem waveBudget {x : Ten R} (h : W.vec a x) :
    Sheet.Budget W d a (Sheet.wave x) :=
  ⟨h, .zero, .zero, .zero⟩

attribute [reckon_rule]
  Sheet.Funded.u Sheet.Funded.r
  Sheet.Budget.metric Sheet.Budget.aux Sheet.Budget.lam Sheet.Budget.f
  RateLink.Fields.u RateLink.Fields.r
  RateLink.Increment.metric RateLink.Increment.aux RateLink.Increment.lam RateLink.Increment.f
  RateLink.vec.wave

attribute [reckon_rule low] RateLink.Fields.increment
attribute [reckon_unfold] Sheet.z

-- Fields through slope self link.

attribute [reckon_rule high] Sheet.Funded.links Sheet.Budget.links

attribute [reckon_rule slope]
  RateLink.Fields.F RateLink.Fields.C RateLink.Fields.ein RateLink.Fields.stress
  RateLink.Fields.linF RateLink.Fields.linC RateLink.Fields.linEin
  RateLink.Fields.J RateLink.Fields.B RateLink.Fields.xAux RateLink.Fields.cAux
  RateLink.Fields.div RateLink.Fields.act
  RateLink.vec.lieTen

attribute [reckon_unfold]
  Sheet.unacc Sheet.acc d4 dd4

end Reckon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
