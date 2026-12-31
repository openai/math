module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Poly

/-!
# Graded test families for the reduced operators

A single transfer principle to handle homogeneity, linearity, analytic
dependence, price rules and more: run the formulas simultaneously on a
family of components. For instance, a family of input metrics might be
tested for scaling homogeneity in one parameter (with differentiation
counting as degree `p`). Or a family of variations for linearity in its
parameters (variation degree `q`). One can test with a family of just
two components for a graph relation, with different rings at the different
indices. See also `EE.Rel`, which has a related purpose but a filtration
in lieu of grading.

Degrees are as follows: the metric, background and their inverses have
degree zero, the variation tensor (or vector) degree `q`, and each derivative
adds degree `p`. In particular if `p = 0` and `q = 1` then the operators
`waveForm` and `vecForm` have degree 1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix
open EE (half)

variable {A : Type} {E : A → Type} [∀ a, CommRing (E a)] [∀ a, Algebra ℚ (E a)]

/-- Graded test on families. -/
structure Grade (E : A → Type) [∀ a, CommRing (E a)] [∀ a, Algebra ℚ (E a)] where
  ok : ℕ → (∀ a, E a) → Prop
  zero (p) : ok p (fun _ => 0)
  one : ok 0 (fun _ => 1)
  half : ok 0 (fun _ => half)
  add {p f g} : ok p f → ok p g → ok p (fun a => f a + g a)
  neg {p f} : ok p f → ok p (fun a => -f a)
  mul {p q f g} : ok p f → ok q g → ok (p + q) (fun a => f a * g a)

namespace Grade

variable {ι : Type} (P : Grade E)

abbrev vec (p : ℕ) (v : ∀ a, Vec ι (E a)) := ∀ i, P.ok p (fun a => v a i)

abbrev mx (p : ℕ) (m : ∀ a, Mx ι (E a)) := ∀ i j, P.ok p (fun a => m a i j)

abbrev dm (p : ℕ) (m : ∀ a, ι → Mx ι (E a)) := ∀ i, P.mx p (fun a => m a i)

abbrev dv (p : ℕ) (m : ∀ a, ι → Vec ι (E a)) := ∀ i, P.vec p (fun a => m a i)

abbrev chr (p : ℕ) (m : ∀ a, Christ ι (E a)) := ∀ i j k, P.ok p (fun a => m a i j k)

/-- Tests on tensor states. -/
structure OnMS (p q : ℕ) (g : ∀ a, MS ι (E a)) : Prop where
  val : P.mx q (fun a => (g a).1)
  grad : P.dm (p+q) (fun a => (g a).2.1)
  hess : ∀ i, P.dm (p+(p+q)) (fun a => (g a).2.2 i)

/-- Tests on vector states. -/
structure OnVS (p q : ℕ) (g : ∀ a, VS ι (E a)) : Prop where
  val : P.vec q (fun a => (g a).1)
  grad : P.dv (p+q) (fun a => (g a).2.1)
  hess : ∀ i, P.dv (p+(p+q)) (fun a => (g a).2.2 i)

variable {p q r : ℕ} {f g : ∀ a, E a}

lemma sub (hf : P.ok p f) (hg : P.ok p g) :
    P.ok p (fun a => f a - g a) := by
  simp only [sub_eq_add_neg]
  exact P.add hf (P.neg hg)

lemma mul₀ (hf : P.ok 0 f) (hg : P.ok p g) : P.ok p (fun a => f a * g a) :=
  zero_add p ▸ P.mul hf hg

lemma mul' (hf : P.ok p f) (hg : P.ok q g) :
    P.ok (q+p) (fun a => f a * g a) :=
  add_comm p q ▸ P.mul hf hg

lemma two : P.ok 0 (fun _ => 2) := by
  simpa only [one_add_one_eq_two] using P.add P.one P.one

variable [Fintype ι]

lemma sum {f : ∀ a, ι → E a} (hf : ∀ i, P.ok p (fun a => f a i)) :
    P.ok p (fun a => ∑ i, f a i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact P.zero _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact P.add (hf i) ih

lemma mm {f g : ∀ a, Mx ι (E a)} (hf : P.mx p f) (hg : P.mx q g) :
    P.mx (p+q) (fun a => f a * g a) :=
  fun i j => P.sum fun k => P.mul (hf i k) (hg k j)

lemma mm₀ {f g : ∀ a, Mx ι (E a)} (hf : P.mx 0 f) (hg : P.mx q g) :
    P.mx q (fun a => f a * g a) :=
  zero_add q ▸ P.mm hf hg

variable {u h k s : ∀ a, Mx ι (E a)}
variable {dg dh : ∀ a, ι → Mx ι (E a)} {ddg ddh : ∀ a, ι → ι → Mx ι (E a)}
variable {Γ Δ : ∀ a, Christ ι (E a)} {dΓ : ∀ a, ι → Christ ι (E a)}

lemma linInv (hu : P.mx 0 u) (hh : P.mx q h) :
    P.mx q (fun a => EE.linInv (u a) (h a)) :=
  fun i j => P.neg (P.mm (P.mm₀ hu hh) hu i j)

lemma linRaise (hu : P.mx 0 u) (hh : P.mx q h) (hk : P.mx p k) (hs : P.mx (p+q) s) :
    P.mx (p+q) (fun a => EE.linRaise (u a) (h a) (k a) (s a)) := by
  have h₁ := P.mm (P.mm₀ hu hs) hu
  have h₂ := P.mm (P.mm (P.linInv hu hh) hk) hu
  rw [Nat.add_zero, add_comm q p] at h₂
  have h₃ := P.mm (P.mm₀ hu hk) (P.linInv hu hh)
  exact fun i j => P.add (P.add (h₁ i j) (h₂ i j)) (h₃ i j)

lemma christ (hu : P.mx q u) (hg : P.dm p dg) :
    P.chr (p+q) (fun a => EE.christ (u a) (dg a)) := by
  intro i j k
  unfold EE.christ
  exact P.mul₀ P.half (P.sum fun l => P.mul' (hu i l)
    (P.sub (P.add (hg j k l) (hg k j l)) (hg l j k)))

lemma linChrist (hu : P.mx 0 u) (hg : P.dm p dg)
    (hh : P.mx q h) (hd : P.dm (p+q) dh) :
    P.chr (p+q) (fun a => EE.linChrist (u a) (dg a) (h a) (dh a)) :=
  fun i j k => P.add (P.christ hu hd i j k) (P.christ (P.linInv hu hh) hg i j k)

lemma dChrist (hu : P.mx 0 u) (hg : P.dm p dg)
    (hgg : ∀ i, P.dm (p+p) (fun a => ddg a i)) (i : ι) :
    P.chr (p+p) (fun a => EE.dChrist (u a) (dg a) (ddg a) i) :=
  P.linChrist hu hg (hg i) (hgg i)

omit [Fintype ι] in
lemma negM (hh : P.mx p h) : P.mx p (fun a => -h a) :=
  fun i j => P.neg (hh i j)

lemma linDChrist (hu : P.mx 0 u) (hg : P.dm p dg)
    (hgg : ∀ i, P.dm (p+p) (fun a => ddg a i))
    (hh : P.mx q h) (hd : P.dm (p+q) dh)
    (hdd : ∀ i, P.dm (p+(p+q)) (fun a => ddh a i)) (i : ι) :
    P.chr (p+(p+q)) (fun a => EE.linDChrist (u a) (dg a) (ddg a)
      (h a) (dh a) (ddh a) i) := by
  have e := hdd i
  rw [← add_assoc] at e
  have h₁ := P.linChrist hu (hgg i) hh e
  rw [add_assoc] at h₁
  have h₂ := P.christ (P.linInv hu (hg i)) hd
  rw [add_comm (p+q) p] at h₂

  have h₃ := P.christ (P.negM (P.linRaise hu hh (hg i) (hd i))) hg
  exact fun j k l => P.add (P.add (h₁ j k l) (h₂ j k l)) (h₃ j k l)

omit [Fintype ι] in
lemma curl (h : ∀ i, P.chr p (fun a => dΓ a i)) (i j k l : ι) :
    P.ok p (fun a => EE.curl (dΓ a) i j k l) :=
  P.sub (h k i l j) (h l i k j)

lemma wedge (h : P.chr p Γ) (h' : P.chr q Δ) (i j k l : ι) :
    P.ok (p+q) (fun a => EE.wedge (Γ a) (Δ a) i j k l) :=
  P.sum fun m => P.sub (P.mul (h i k m) (h' m l j)) (P.mul (h i l m) (h' m k j))

lemma ricci (hu : P.mx 0 u) (hg : P.dm p dg)
    (hgg : ∀ i, P.dm (p+p) (fun a => ddg a i)) :
    P.mx (p+p) (fun a => EE.ricci (u a) (dg a) (ddg a)) := by
  have h₁ := P.curl (P.dChrist hu hg hgg)
  have h₂ := P.wedge (P.christ hu hg) (P.christ hu hg)
  intro i j
  unfold EE.ricci EE.contract
  simp only [Matrix.of_apply]
  exact P.sum fun k => P.add (h₁ k i k j) (h₂ k i k j)

lemma linRicci (hu : P.mx 0 u) (hg : P.dm p dg)
    (hgg : ∀ i, P.dm (p+p) (fun a => ddg a i))
    (hh : P.mx q h) (hd : P.dm (p+q) dh)
    (hdd : ∀ i, P.dm (p+(p+q)) (fun a => ddh a i)) :
    P.mx (p+(p+q)) (fun a => EE.linRicci (u a) (dg a) (ddg a)
      (h a) (dh a) (ddh a)) := by
  have h₁ := P.curl (P.linDChrist hu hg hgg hh hd hdd)
  have h₂ := P.wedge (P.linChrist hu hg hh hd) (P.christ hu hg)
  rw [add_comm (p+q)] at h₂
  have h₃ := P.wedge (P.christ hu hg) (P.linChrist hu hg hh hd)
  intro i j
  unfold EE.linRicci EE.contract
  simp only [Matrix.of_apply]
  exact P.sum fun k => P.add (P.add (h₁ k i k j) (h₂ k i k j)) (h₃ k i k j)

lemma gauge (hu : P.mx r u) (hΓ : P.chr p Γ)
    (hh : P.mx q h) (hd : P.dm (p+q) dh) :
    P.vec (r+(p+q)) (fun a => Reduced.gauge (u a) (Γ a) (h a) (dh a)) := by
  intro i
  unfold Reduced.gauge
  exact P.sum fun j => P.sum fun k => P.mul (hu j k) <| P.sub
    (P.sub (hd j k i) (P.mul₀ P.half (hd i j k)))
    (P.sum fun l => P.mul (hΓ l j k) (hh l i))

lemma gauge₀ (hu : P.mx 0 u) (hΓ : P.chr p Γ)
    (hh : P.mx q h) (hd : P.dm (p+q) dh) :
    P.vec (p+q) (fun a => Reduced.gauge (u a) (Γ a) (h a) (dh a)) :=
  zero_add (p+q) ▸ P.gauge hu hΓ hh hd

lemma gaugeD (hu : P.mx 0 u) (hg : P.dm p dg)
    (hΓ : P.chr p Γ) (hdΓ : ∀ i, P.chr (p+p) (fun a => dΓ a i))
    (hh : P.mx q h) (hd : P.dm (p+q) dh) :
    P.dv (p+(p+q))
      (fun a => Reduced.gaugeD (u a) (dg a) (Γ a) (dΓ a) (h a) (dh a)) := by
  intro r i
  unfold Reduced.gaugeD
  refine P.sub (P.gauge (P.linInv hu (hg r)) hΓ hh hd i) (P.sum fun j => P.sum fun k =>
    P.mul₀ (hu j k) (P.sum fun l => P.add ?_ (P.mul (hΓ l j k) (hd r l i))))
  rw [← add_assoc]
  exact P.mul (hdΓ r l j k) (hh l i)

variable {v : ∀ a, Vec ι (E a)} {dv : ∀ a, ι → Vec ι (E a)}

lemma sym (hΓ : P.chr p Γ) (hv : P.vec q v) (hd : P.dv (p+q) dv) :
    P.mx (p+q) (fun a => Reduced.sym (Γ a) (v a) (dv a)) := by
  have hn (i j : ι) : P.ok (p+q) (fun a => EE.nablaCov (Γ a) (v a) (dv a) i j) := by
    unfold EE.nablaCov
    exact P.sub (hd i j) (P.sum fun k => P.mul (hΓ k i j) (hv k))

  exact fun i j => P.mul₀ P.half (P.add (hn i j) (hn j i))

lemma symDiff (hΓ : P.chr p Γ) (hdΓ : ∀ i, P.chr (p+p) (fun a => dΓ a i))
    (hv : P.vec q v) (hd : P.dv (p+q) dv) :
    P.dm (p+(p+q)) (fun a => Reduced.symDiff (Γ a) (dΓ a) (v a) (dv a)) := by
  have z (n : ℕ) : P.dv n (fun a => (0 : ι → Vec ι (E a))) :=
    fun _ _ => P.zero n
  intro r i j
  have h₁ := P.sym hΓ (hd r) (z _) i j
  have h₂ := P.sym (hdΓ r) hv (z _) i j
  rw [add_assoc] at h₂
  exact P.add h₁ h₂

lemma tr_mx (hu : P.mx 0 u) (hd : ∀ i, P.dm r (fun a => ddg a i)) :
    P.mx r (fun a => tr (u a) (ddg a)) := by
  intro i j
  simp only [tr, Matrix.sum_apply, Matrix.smul_apply]
  exact P.sum fun k => P.sum fun l => P.mul₀ (hu k l) (hd k l i j)

lemma tr_vec (hu : P.mx 0 u) {H : ∀ a, ι → ι → Vec ι (E a)}
    (hd : ∀ i, P.dv r (fun a => H a i)) :
    P.vec r (fun a => tr (u a) (H a)) := by
  intro i
  simp only [tr, Finset.sum_apply, Pi.smul_apply]
  exact P.sum fun k => P.sum fun l => P.mul₀ (hu k l) (hd k l i)

variable [DecidableEq ι]
variable {g b : ∀ a, MS ι (E a)}

/-- Metric state test including the inverse (without requiring actual invertibility). -/
structure OnMetric (p : ℕ) (g : ∀ a, MS ι (E a)) : Prop extends P.OnMS p 0 g where
  inv : P.mx 0 (fun a => (g a).1⁻¹)

lemma gamma (hg : P.OnMetric p g) :
    P.chr p (fun a => Reduced.gamma (g a)) :=
  P.christ hg.inv hg.grad

lemma dGamma (hg : P.OnMetric p g) (i : ι) :
    P.chr (p+p) (fun a => Reduced.dGamma (g a) i) :=
  P.dChrist hg.inv hg.grad hg.hess i

lemma sGauge {g : ∀ a, Mx ι (E a)}
    (hu : P.mx 0 (fun a => (g a)⁻¹)) (hg : P.dm p dg)
    (hb : P.OnMetric p b) (hh : P.mx q h) (hd : P.dm (p+q) dh) :
    P.mx (p+(p+q)) (fun a => Reduced.sGauge (g a) (dg a) (b a) (h a) (dh a)) :=
  P.sym (P.christ hu hg) (P.gauge₀ hu (P.gamma hb) hh hd)
    (P.gaugeD hu hg (P.gamma hb) (P.dGamma hb) hh hd)

lemma redLower {g : ∀ a, Mx ι (E a)}
    (hg : P.mx 0 g) (hu : P.mx 0 (fun a => (g a)⁻¹)) (hd : P.dm p dg)
    (hb : P.OnMetric p b) :
    P.mx (p+p) (fun a => Reduced.redLower (g a) (dg a) (b a)) := by

  have hv : P.mx 0 (fun a => g a - (b a).1) :=
    fun i j => P.sub (hg i j) (hb.val i j)
  have hgv : P.dm p (fun a => dg a - (b a).2.1) :=
    fun i j k => P.sub (hd i j k) (hb.grad i j k)
  exact fun i j => P.add
    (P.sub (P.ricci hu hd hb.hess i j) (P.sGauge hu hd hb hv hgv i j))
    (P.mul₀ P.half (P.tr_mx hu hb.hess i j))

lemma redForm (hg : P.OnMetric p g) (hb : P.OnMetric p b) :
    P.mx (p+p) (fun a => Reduced.redForm (g a) (b a)) :=
  fun i j => P.sub (P.redLower hg.val hg.inv hg.grad hb i j)
    (P.mul₀ P.half (P.tr_mx hg.inv hg.hess i j))

lemma waveLower (hg : P.OnMetric p g) (hh : P.mx q h) (hd : P.dm (p+q) dh) :
    P.mx (p+(p+q)) (fun a => Reduced.waveLower (g a) (h a) (dh a)) := by
  have hdd (i : ι) : P.dm (p+(p+q)) (fun a => (0 : ι → ι → Mx ι (E a)) i) :=
    fun _ _ _ => P.zero _
  have hr := P.linRicci hg.inv hg.grad hg.hess hh hd (ddh := fun _ => 0) hdd
  have hs := P.sGauge hg.inv hg.grad hg hh hd
  exact fun i j => P.mul₀ (P.neg P.two) (P.sub (hr i j) (hs i j))

lemma waveForm (hg : P.OnMetric p g) (hb : P.OnMS p q b) :
    P.mx (p+(p+q)) (fun a => Reduced.waveForm (g a) (b a)) :=
  fun i j => P.add (P.tr_mx hg.inv hb.hess i j) (P.waveLower hg hb.val hb.grad i j)

lemma vecLower (hg : P.OnMetric p g) (hv : P.vec q v) (hd : P.dv (p+q) dv) :
    P.vec (p+(p+q)) (fun a => Reduced.vecLower (g a) (v a) (dv a)) := by
  have h := P.gamma hg
  exact fun i => P.mul₀ P.two (P.gauge₀ hg.inv h
    (P.sym h hv hd) (P.symDiff h (P.dGamma hg) hv hd) i)

variable {v : ∀ a, VS ι (E a)}

lemma vecForm (hg : P.OnMetric p g) (hv : P.OnVS p q v) :
    P.vec (p+(p+q)) (fun a => Reduced.vecForm (g a) (v a)) :=
  fun i => P.add (P.tr_vec hg.inv hv.hess i) (P.vecLower hg hv.val hv.grad i)

lemma bForm (hg : P.OnMetric p g) (hb : P.OnMS p q b) :
    P.vec (p+q) (fun a => Reduced.bForm (g a) (b a)) :=
  P.gauge₀ hg.inv (P.gamma hg) hb.val hb.grad

lemma symForm (hg : P.OnMetric p g) (hv : P.OnVS p q v) :
    P.mx (p+q) (fun a => Reduced.symForm (g a) (v a)) :=
  P.sym (P.gamma hg) hv.val hv.grad

lemma wForm (hg : P.OnMetric p g) (hb : P.OnMetric p b) :
    P.vec p (fun a => Reduced.wForm (g a) (b a)) := by

  have hv : P.mx 0 (fun a => (g a).1 - (b a).1) :=
    fun i j => P.sub (hg.val i j) (hb.val i j)
  have hgv : P.dm p (fun a => (g a).2.1 - (b a).2.1) :=
    fun i j k => P.sub (hg.grad i j k) (hb.grad i j k)
  exact P.gauge₀ hg.inv (P.gamma hb) hv hgv

end Grade

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced
