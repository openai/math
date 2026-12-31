module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Helm

/-!
# The high inverse operators are linear differential operators with coefficient bounds

All estimates are offered with explicit (though intentionally crude) derivative losses.
Here we prove purely syntactic results `Cooks`; in particular no arc regularity or
pointwise invertibility is required.

Finer terms are available separately (`sigB`, `trM`, `driftY`, etc.) to analyze the
normalized inverse as a perturbation and also to allow differences of phase parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc EE.Spot
open scoped Matrix
open Waves (X V M)

variable [Zoom] {Z A B : Type} [Bins A] [Bins B] {p q : ℝ}

/-! ## A few conveniences for Cooks -/

lemma price_half : Price 0 (EE.half : KC) := by
  simpa [EE.half, map_ofNat] using (Price.real (2:ℝ)⁻¹).ofK

section

variable {Y : Type} [Add Y] [SMul K Y] [Prices Y] {o : Oven Z Y}

namespace Oven.Holds

lemma half : o.Holds 0 (fun _ _ => EE.half) := .const price_half
lemma two : o.Holds 0 (fun _ _ => 2) := .const (.ofNat 2)
lemma I : o.Holds 0 (fun _ _ => KC.I) := .const .I

lemma mul_zero {c d} (hc : o.Holds 0 c) (hd : o.Holds p d) :
    o.Holds p (fun z x => c z x * d z x) :=
  (hc.mul hd).mono (by rw [zero_add])

end Oven.Holds

lemma Oven.Holds.total {ι : Type} [Fintype ι] {f : ι → Z → Y → KC}
    (hf : ∀ i, o.Holds p (f i)) :
    o.Holds p (fun z x => ∑ i, f i z x) := Oven.Holds.sum hf

lemma Mixes.total {ι : Type} [Fintype ι] {F : ι → Z → (Y → A) → Y → KC}
    (hf : ∀ i, Mixes o p (F i)) :
    Mixes o p (fun z h x => ∑ i, F i z h x) := Mixes.sum hf

lemma Cooks.total [AddCommGroup B] [SMul KC B] [Binned B]
    {ι : Type} [Fintype ι] {F : ι → Z → (Y → A) → Y → B}
    (hf : ∀ i, Cooks o p (F i)) :
    Cooks o p (fun z h x => ∑ i, F i z h x) := Cooks.sum hf

namespace Mixes

lemma pref {c F} (hc : o.Holds 0 c) (hf : Mixes (A := A) o p F) :
    Mixes o p (fun z h x => c z x * F z h x) :=
  (mul hc hf).mono (by rw [zero_add])

lemma finsum {ι : Type} [Finite ι] {F : ι → Z → (Y → A) → Y → KC}
    (hf : ∀ i, Mixes o p (F i)) :
    Mixes o p (fun z h x => ∑ᶠ i, F i z h x) := by
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  exact sum hf

end Mixes

namespace Cooks

variable {C ι : Type} [Bins C] [Finite ι]

lemma fst {F : Z → (Y → A) → Y → B × C} (hf : Cooks o p F) :
    Cooks o p (fun z h x => (F z h x).1) :=
  fun i => hf (Sum.inl i)

lemma snd {F : Z → (Y → A) → Y → B × C} (hf : Cooks o p F) :
    Cooks o p (fun z h x => (F z h x).2) :=
  fun i => hf (Sum.inr i)

lemma prod {F : Z → (Y → A) → Y → B} {G : Z → (Y → A) → Y → C}
    (hf : Cooks o p F) (hg : Cooks o p G) :
    Cooks o p (fun z h x => (F z h x, G z h x)) := by
  rintro (i|i)
  · exact hf i
  · exact hg i

lemma get {F : Z → (Y → A) → Y → ι → B} (hf : Cooks o p F) (i : ι) :
    Cooks o p (fun z h x => F z h x i) := fun j => hf (i,j)

lemma pref [AddCommGroup B] [SMul KC B] [Binned B]
    {c} {F : Z → (Y → A) → Y → B} (hc : o.Holds 0 c) (hf : Cooks o p F) :
    Cooks o p (fun z h x => c z x • F z h x) :=
  (smul hc hf).mono (by rw [zero_add])

lemma smul_right [AddCommGroup B] [SMul KC B] [Binned B]
    {F} {g : Z → Y → B} (hf : Mixes (A := A) o p F) (hg : o.Keeps q g) :
    Cooks o (p+q) (fun z h x => F z h x • g z x) := by
  intro i
  simp only [bin_smul]
  exact hf.mul_right (hg i)

lemma v {F : Z → (Y → A) → Y → V} (hf : Cooks o p F) (i) :
    Mixes o p (fun z h x => F z h x i) := hf (i,())

lemma m {F : Z → (Y → A) → Y → M} (hf : Cooks o p F) (i j) :
    Mixes o p (fun z h x => F z h x i j) := hf (i,j,())

end Cooks

namespace Oven.Keeps

lemma get {ι : Type} [Finite ι] {f : Z → Y → ι → B} (hf : o.Keeps p f) (i : ι) :
    o.Keeps p (fun z x => f z x i) := fun j => hf (i,j)

lemma v {f : Z → Y → V} (hf : o.Keeps p f) (i) :
    o.Holds p (fun z x => f z x i) := hf (i,())

lemma m {f : Z → Y → M} (hf : o.Keeps p f) (i j) :
    o.Holds p (fun z x => f z x i j) := hf (i,j,())

lemma dot {f g : Z → Y → V} (hf : o.Keeps p f) (hg : o.Keeps q g) :
    o.Holds (p+q) (fun z x => f z x ⬝ᵥ g z x) :=
  Oven.Holds.total fun i => (hf.v i).mul (hg.v i)

lemma pair {f g : Z → Y → M} (hf : o.Keeps p f) (hg : o.Keeps q g) :
    o.Holds (p+q) (fun z x => EE.pair (f z x) (g z x)) :=
  Oven.Holds.total fun i => Oven.Holds.total fun j => (hf.m i j).mul (hg.m i j)

lemma mat {f g : Z → Y → M} (hf : o.Keeps p f) (hg : o.Keeps q g) :
    o.Keeps (p+q) (fun z x => f z x * g z x) :=
  fun (i,j,_) => Oven.Holds.total fun a => (hf.m i a).mul (hg.m a j)

lemma mulVec {f : Z → Y → M} {g : Z → Y → V}
    (hf : o.Keeps p f) (hg : o.Keeps q g) :
    o.Keeps (p+q) (fun z x => f z x *ᵥ g z x) :=
  fun (i,_) => Oven.Holds.total fun j => (hf.m i j).mul (hg.v j)

end Oven.Keeps

namespace Cooks

variable {m : Z → Y → V} {v : Z → (Y → A) → Y → V}
  {g : Z → Y → M} {H : Z → (Y → A) → Y → M}

lemma dot (hm : o.Keeps p m) (hv : Cooks o q v) :
    Mixes o (p+q) (fun z h x => m z x ⬝ᵥ v z h x) :=
  Mixes.total fun i => .mul (hm.v i) (hv.v i)

lemma pair (hg : o.Keeps p g) (hh : Cooks o q H) :
    Mixes o (p+q) (fun z h x => EE.pair (g z x) (H z h x)) :=
  .total fun i => .total fun j => .mul (hg.m i j) (hh.m i j)

lemma pair_right (hh : Cooks o p H) (hg : o.Keeps q g) :
    Mixes o (p+q) (fun z h x => EE.pair (H z h x) (g z x)) :=
  .total fun i => .total fun j => (hh.m i j).mul_right (hg.m i j)

lemma mat (hg : o.Keeps p g) (hh : Cooks o q H) :
    Cooks o (p+q) (fun z h x => g z x * H z h x) :=
  fun (i,j,_) => .total fun a => .mul (hg.m i a) (hh.m a j)

lemma mat_right (hh : Cooks o p H) (hg : o.Keeps q g) :
    Cooks o (p+q) (fun z h x => H z h x * g z x) :=
  fun (i,j,_) => .total fun a => (hh.m i a).mul_right (hg.m a j)

lemma mulVec (hg : o.Keeps p g) (hv : Cooks o q v) :
    Cooks o (p+q) (fun z h x => g z x *ᵥ v z h x) :=
  fun (i,_) => .total fun j => .mul (hg.m i j) (hv.v j)

lemma slice (hm : o.Keeps p m) (hh : Cooks o q H) :
    Cooks o (p+q) (fun z h x => Waves.slice (m z x) (H z h x)) :=
  fun (i,_) => .total fun j => .mul (hm.v j) (hh.m j i)

lemma sym (hh : Cooks o p H) :
    Cooks o p (fun z h x => Waves.sym (H z h x)) :=
  fun (i,j,_) => .pref .half ((hh.m i j).add (hh.m j i))

lemma anti (hh : Cooks o p H) :
    Cooks o p (fun z h x => Waves.anti (H z h x)) :=
  hh.sub hh.sym

lemma eeSym (hm : o.Keeps p m) (hv : Cooks o q v) :
    Cooks o (p+q) (fun z h x => EE.sym (m z x) (v z h x)) :=
  fun (i,j,_) => .add (.mul (hm.v i) (hv.v j))
    (((hv.v i).mul_right (hm.v j)).mono (add_comm _ _).le)

lemma linInv (hg : o.Keeps p g) (hh : Cooks o q H) :
    Cooks o (p+q+p) (fun z h x => EE.linInv (g z x) (H z h x)) :=
  ((hh.mat hg).mat_right hg).neg

end Cooks

end

variable {o : Oven Z X}

lemma price_axis (i : Fin 4) : Price 0 (Pi.single i 1 : X) := by
  intro j
  by_cases hj : j = i
  · subst j; rw [Pi.single_eq_same]; exact .one
  · rw [Pi.single_eq_of_ne hj]; exact .zero

lemma Oven.Holds.D {f} (hf : o.Holds p f) (i) :
    o.Holds (p-o.cost) (fun z x => Cal.D i (f z) x) :=
  hf.diff (price_axis i)

lemma Mixes.D {F} (hf : Mixes (A := A) o p F) (i) :
    Mixes o (p-o.cost) (fun z h x => Cal.D i (F z h) x) :=
  hf.diff (price_axis i)

namespace Waves

/-! ## Algebraic and collar operators -/

lemma cooks_sym : Cooks o 0 (fun _ h x => sym (h x)) := Cooks.input.sym

lemma cooks_anti : Cooks o 0 (fun _ h x => anti (h x)) := Cooks.input.anti

variable {θ T : Z → X → V} {g : Z → X → M}

private theorem inpV : Cooks o 0 (fun _ h => (h : X → V)) := Cooks.input
private theorem inpM : Cooks o 0 (fun _ h => (h : X → M)) := Cooks.input

lemma cooks_slice (hT : o.Keeps p T) :
    Cooks o p (fun z h x => slice (T z x) (h x)) :=
  (inpM.slice hT).mono (by rw [add_zero])

lemma cooks_eeSym (hθ : o.Keeps p θ) :
    Cooks o p (fun z v x => EE.sym (θ z x) (v x)) :=
  (inpV.eeSym hθ).mono (by rw [add_zero])

lemma cooks_jump (hg : o.Keeps p g) (hT : o.Keeps q T) :
    Cooks o (p+q) (fun z => jump (g z) (T z)) :=
  cooks_eeSym (hg.mulVec hT)

lemma cooks_sigDiv (hu : o.Keeps p (fun z x => (g z x)⁻¹)) (hθ : o.Keeps q θ) :
    Cooks o (p+q) (fun z => sigDiv (g z) (θ z)) :=
  cooks_slice (hu.mulVec hθ)

section

variable {m n : Z → X → V}

lemma cooks_rankOne (hm : o.Keeps p m) (hn : o.Keeps q n) :
    Cooks o (p+q) (fun z v x => rankOne (m z x) (n z x) (v x)) := by
  have h₁ := inpV.smul (hm.dot hn)
  have h₂ := Cooks.smul_right (inpV.dot hm) hn
  rw [add_zero] at h₁ h₂
  exact (h₁.add h₂).pref .I

lemma cooks_rankInv {c : Z → X → KC} {r : ℝ}
    (hm : o.Keeps p m) (hn : o.Keeps q n) (hc : o.Holds r c) :
    Cooks o (min r (2*r+p+q)) (fun z v x => rankInv (m z x) (n z x) (c z x) (v x)) := by
  have h₂ := Cooks.smul_right (.mul (.mul_zero .half hc) (inpV.dot hm)) hn
  rw [add_zero] at h₂
  have h₁ := (inpV.mono (min_le_left _ _)).sub (h₂.mono (min_le_right _ _))
  exact (h₁.smul (.mul_zero (Oven.Holds.I.neg) hc)).mono
    (by rw [add_min, add_zero, two_mul, add_assoc, add_assoc, add_assoc])

end

section

variable {j : Z → Fin 4 → Belt A → Belt A → X → KC}
  {k : Z → Belt A → Belt A → X → KC} {r : ℝ}

lemma cooks_YY (hg : o.Keeps p g)
    (hj : ∀ a i l, o.Holds q (fun z => j z a i l))
    (hk : ∀ i l, o.Holds r (fun z => k z i l)) :
    Cooks o (min (p-o.cost-o.cost) (min (q-o.cost) r)) (fun z => YY (g z) (j z) (k z)) := by
  intro i
  simp only [YY, Bins.bin_rebin]
  have h₁ := Mixes.total fun a => Mixes.total fun b =>
    Mixes.mul (hg.m a b) (((Mixes.input i).D b).D a)
  have h₂ := Mixes.total fun a => Mixes.finsum fun l =>
    Mixes.mul (hj a i l) ((Mixes.input l).D a)
  have h₃ := Mixes.finsum fun l => Mixes.mul (hk i l) (Mixes.input l)
  simp only [← add_sub_assoc, add_zero] at h₁ h₂ h₃
  exact ((h₁.mono (min_le_left _ _)).add
    (h₂.mono ((min_le_right _ _).trans (min_le_left _ _)))).add
    (h₃.mono ((min_le_right _ _).trans (min_le_right _ _)))

lemma cooks_walkY (hg : o.Keeps p g) (hθ : o.Keeps q θ) :
    Cooks (A := A) o (p+q-o.cost) (fun z => walkY (g z) (θ z)) := by
  intro i
  simp only [walkY, Bins.bin_rebin]
  have h := Mixes.total fun a => Mixes.total fun b =>
    Mixes.mul ((hg.m a b).mul (hθ.v a)) ((Mixes.input i).D b)
  rw [← add_sub_assoc, add_zero] at h
  exact h.pref .two

lemma holds_bendY (hg : o.Keeps p g) (hθ : o.Keeps q θ) :
    o.Holds (p+q-o.cost) (fun z => bendY (g z) (θ z)) := by
  rw [add_sub_assoc]
  exact .total fun a => .total fun b => (hg.m a b).mul ((hθ.v b).D a)

lemma cooks_driftY (hj : ∀ a i l, o.Holds p (fun z => j z a i l)) (hθ : o.Keeps q θ) :
    Cooks o (p+q) (fun z => driftY (j z) (θ z)) := by
  intro i
  simp only [driftY, Bins.bin_rebin]
  have h := Mixes.total fun a => Mixes.finsum fun l =>
    Mixes.mul ((hj a i l).mul (hθ.v a)) (Mixes.input l)
  rw [add_zero] at h
  exact h

end

end Waves

/-! ## Christoffels and jet operations -/

namespace Cooks

lemma dm {F : Z → (X → A) → X → M} (hf : Cooks o p F) :
    Cooks o (p-o.cost) (fun z h => dm (F z h)) :=
  fun (i,j,k,_) => (hf.m j k).D i

lemma christ {u : Z → X → M} {F : Z → (X → A) → X → Fin 4 → M}
    (hu : o.Keeps p u) (hf : Cooks o q F) :
    Cooks o (p+q) (fun z h x => EE.christ (u z x) (F z h x)) := by
  have d := fun i => (hf.get i).m
  exact fun (i,j,k,_) => .pref .half (.total fun a => .mul (hu.m i a)
    (((d j k a).add (d k j a)).sub (d a j k)))

lemma christ_right {F : Z → (X → A) → X → M} {f : Z → X → Fin 4 → M}
    (hF : Cooks o p F) (hf : o.Keeps q f) :
    Cooks o (p+q) (fun z h x => EE.christ (F z h x) (f z x)) := by
  have d := fun i => (hf.get i).m
  exact fun (i,j,k,_) => .pref .half (.total fun a => (hF.m i a).mul_right
    (((d j k a).add (d k j a)).sub (d a j k)))

lemma three {F : Z → (X → A) → X → Fin 4 → Fin 4 → V}
    (hf : Cooks o p F) (i j k) :
    Mixes o p (fun z h x => F z h x i j k) :=
  hf (i,j,k,())

end Cooks

namespace Oven.Keeps

lemma christ {u : Z → X → M} {f : Z → X → Fin 4 → M}
    (hu : o.Keeps p u) (hf : o.Keeps q f) :
    o.Keeps (p+q) (fun z x => EE.christ (u z x) (f z x)) :=
  ((Cooks.input.christ hu).eval hf).mono (by rw [add_zero])

lemma three {f : Z → X → Fin 4 → Fin 4 → V}
    (hf : o.Keeps p f) (i j k) :
    o.Holds p (fun z x => f z x i j k) :=
  hf (i,j,k,())

end Oven.Keeps

namespace Waves

/-! ## Metric coefficients -/

/-- Moderate coefficients, at a loss scale `t`. -/
structure Fetch (o : Oven Z X) (t : ℝ) (g : Z → X → M) : Prop where
  nonneg : 0 ≤ t
  cost : o.cost ≤ t
  met : o.Keeps (-t) g
  u : o.Keeps (-t) (fun z x => (g z x)⁻¹)

namespace Fetch

variable {θ T : Z → X → V} {g : Z → X → M} {t : ℝ}
variable (s : Fetch o t g)
include s

lemma rev : Cooks o (-2*t) (fun z h x => rev (g z x) (h x)) :=
  (inpM.mono (by linarith [s.nonneg])).sub
    ((Cooks.smul_right ((inpM.pair s.u).pref .half) s.met).mono (by linarith))

lemma linInv : Cooks o (-2*t) (fun z h x => EE.linInv (g z x)⁻¹ (h x)) :=
  (inpM.linInv s.u).mono (by linarith)

lemma dg : o.Keeps (-2*t) (fun z => dm (g z)) :=
  (inpM.dm.eval s.met).mono (by linarith [s.cost])

lemma ddg : o.Keeps (-3*t) (fun z => ddm (g z)) :=
  fun (i,j,k,l,_) =>
    (((s.dg.get j).m k l).D i).mono (by linarith [s.cost])

lemma gamma : o.Keeps (-3*t) (fun z => christ (g z)) :=
  (s.u.christ s.dg).mono (by linarith)

lemma du (i) :
    o.Keeps (-4*t) (fun z x => EE.linInv (g z x)⁻¹ (dm (g z) x i)) :=
  (s.linInv.eval (s.dg.get i)).mono (by linarith)

lemma dGamma (i) : o.Keeps (-6*t) (fun z x => dChrist (g z) x i) :=
  ((s.u.christ (s.ddg.get i)).mono (by linarith [s.nonneg])).add
    (((s.du i).christ s.dg).mono (by linarith))

lemma rup (i j k l) :
    o.Holds (-6*t) (fun z x => riemannUp (g z) x i j k l) := by
  have d := fun b => (s.dGamma b).three
  have c := s.gamma.three
  have w := Oven.Holds.total fun a =>
    ((c i k a).mul (c a l j)).sub ((c i l a).mul (c a k j))
  exact ((d k i l j).sub (d l i k j)).add (w.mono (by linarith))

lemma riem (i j k l) :
    o.Holds (-7*t) (fun z x => riemann (g z) x i j k l) := by
  have h := Oven.Holds.total fun a => (s.met.m i a).mul (s.rup a j k l)
  exact h.mono (by linarith)

lemma ric : o.Keeps (-6*t) (fun z => ricci (g z)) :=
  fun (j,l,_) => .total fun i => s.rup i j i l

lemma scal : o.Holds (-7*t) (fun z => scalar (g z)) :=
  (s.u.pair s.ric).mono (by linarith)

lemma lower :
    o.Holds (-7*t) (fun z x => -3 - EE.half * scalar (g z) x) :=
  (Oven.Holds.mono (.const (.neg (.ofNat 3))) (by linarith [s.nonneg])).sub
    (.mul_zero .half s.scal)

lemma vac : o.Keeps (-8*t) (fun z => einstein (-3) (g z)) :=
  (s.ric.mono (by linarith [s.nonneg])).add
    ((s.met.smul s.lower).mono (by linarith))

lemma dvac :
    o.Keeps (-9*t) (fun z => dm (einstein (-3) (g z))) :=
  (inpM.dm.eval s.vac).mono (by linarith [s.cost])

/-! ## Linearization -/

lemma dh : Cooks o (-t) (fun _ => dm (κ := Fin 4) (σ := Fin 4) (E := KC)) :=
  inpM.dm.mono (by linarith [s.cost])

lemma ddh (i) : Cooks o (-2*t) (fun _ (h : X → M) x => ddm h x i) :=
  fun (j,k,l,_) =>
    (((s.dh.get j).m k l).D i).mono (by linarith [s.cost])

lemma linGamma : Cooks o (-4*t) (fun z => linChrist (g z)) :=
  ((s.dh.christ s.u).mono (by linarith [s.nonneg])).add
    ((s.linInv.christ_right s.dg).mono (by linarith))

lemma linDu (i) : Cooks o (-5*t)
    (fun z h x => -EE.linRaise (g z x)⁻¹ (h x) (dm (g z) x i) (dm h x i)) := by
  have l := ((s.dh.get i).mat s.u).mat_right s.u
  have m := (s.linInv.mat_right (s.dg.get i)).mat_right s.u
  have r := s.linInv.mat (s.u.mat (s.dg.get i))
  exact (((l.mono (by linarith [s.nonneg])).add (m.mono (by linarith))).add
    (r.mono (by linarith))).neg

lemma linDGamma (i) : Cooks o (-7*t) (fun z h x => linDChrist (g z) h x i) := by
  have l := (s.ddh i).christ s.u
  have m := s.linInv.christ_right (s.ddg.get i)
  have r := s.dh.christ (s.du i)
  have a := (s.linDu i).christ_right s.dg
  have t0 := s.nonneg
  exact (((l.mono (by linarith)).add (m.mono (by linarith))).add (r.mono (by linarith))).add
    (a.mono (by linarith))

lemma linRup (i j k l) :
    Mixes o (-7*t) (fun z h x => linRiemannUp (g z) h x i j k l) := by
  have d := fun b => (s.linDGamma b).three
  have c := s.gamma.three
  have f := s.linGamma.three
  have w := Mixes.total fun a =>
    ((f i k a).mul_right (c a l j)).sub ((f i l a).mul_right (c a k j))
  have w' := Mixes.total fun a =>
    ((f a l j).mul (c i k a)).sub ((f a k j).mul (c i l a))
  exact (((d k i l j).sub (d l i k j)).add (w.mono (by linarith))).add
    (w'.mono (by linarith))

lemma linRic : Cooks o (-7*t) (fun z => linRicci (g z)) :=
  fun (j,l,_) => .total fun i => s.linRup i j i l

lemma linScal : Mixes o (-8*t) (fun z => linScalar (g z)) :=
  ((s.linRic.pair s.u).mono (by linarith)).add
    ((s.linInv.pair_right s.ric).mono (by linarith))

lemma linE : Cooks o (-9*t) (fun z => linEinstein (-3) (g z)) := by
  have t0 := s.nonneg
  exact ((s.linRic.mono (by linarith)).add ((inpM.smul s.lower).mono (by linarith))).sub
    ((Cooks.smul_right (s.linScal.pref .half) s.met).mono (by linarith))

lemma jump (hT : o.Keeps (-t) T) :
    Cooks o (-2*t) (fun z => jump (g z) (T z)) :=
  (cooks_jump s.met hT).mono (by linarith)

lemma aug (hT : o.Keeps (-t) T) :
    Cooks o (-9*t) (fun z => Aug (g z) (T z)) := by
  have i : Cooks o 0 (fun _ h => (h : X → M × V)) := .input
  have t0 := s.nonneg
  have e := s.linE.comp i.fst.sym
  rw [add_zero] at e
  have l := e.add (i.fst.anti.mono (by linarith))
  exact (l.add (((s.jump hT).comp i.snd).mono (by linarith))).prod
    ((i.fst.sym.slice hT).mono (by linarith))

/-! ## Covariant derivatives -/

lemma gradV : Cooks o (-3*t) (fun z => nablaCov (g z)) := by
  rintro ⟨i,j,_⟩
  have w := Mixes.total fun a => Mixes.mul (s.gamma.three a i j) (inpV.v a)
  rw [add_zero] at w
  exact (((inpV.v j).D i).mono (by linarith [s.nonneg, s.cost])).sub w

lemma gradM : Cooks o (-3*t) (fun z => nabla (g z)) := by
  rintro ⟨i,j,k,_⟩
  have c := s.gamma.three
  have w := Mixes.total fun a =>
    ((inpM.m a k).mul (c a i j)).add ((inpM.m j a).mul (c a i k))
  rw [add_zero] at w
  exact (((inpM.m j k).D i).mono (by linarith [s.nonneg, s.cost])).sub w

lemma deform : Cooks o (-3*t) (fun z => deform (g z)) :=
  fun (i,j,_) => ((s.gradV.get i).v j).add ((s.gradV.get j).v i)

lemma div : Cooks o (-4*t) (fun z => divCov (g z)) := by
  rintro ⟨k,_⟩
  have h := Mixes.total fun i => Mixes.total fun j =>
    Mixes.mul (s.u.m i j) ((s.gradM.get i).m j k)
  exact h.mono (by linarith)

lemma axle (hT : o.Keeps (-t) T) :
    Cooks o (-4*t) (fun z => Axle (g z) (T z)) :=
  (s.deform.slice hT).mono (by linarith)

lemma rack (hT : o.Keeps (-t) T) :
    Cooks o (-6*t) (fun z => Rack (g z) (T z)) :=
  (s.div.comp (s.jump hT)).mono (by linarith)

lemma expand : Mixes o (-4*t) (fun z => expand (g z)) := by
  have h := Mixes.total fun i => Mixes.total fun j =>
    Mixes.mul (s.u.m i j) ((s.gradV.get i).v j)
  exact h.mono (by linarith)

lemma trV (hθ : o.Keeps p θ) :
    Cooks o (p-4*t) (fun z => trV (g z) (θ z)) := by
  have a := inpV.smul (s.expand.eval hθ)
  have b := Cooks.total fun i => Cooks.total fun j =>
    (s.gradV.get j).smul ((s.u.m i j).mul (hθ.v i))
  exact (a.mono (by linarith)).add ((b.pref .two).mono (by linarith))

lemma trM (hθ : o.Keeps p θ) :
    Cooks o (p-4*t) (fun z => trM (g z) (θ z)) := by
  have a := inpM.smul (s.expand.eval hθ)
  have b := Cooks.total fun i => Cooks.total fun j =>
    (s.gradM.get j).smul ((s.u.m i j).mul (hθ.v i))
  exact (a.mono (by linarith)).add ((b.pref .two).mono (by linarith))

lemma secondV : Cooks o (-6*t) (fun z => secondCov (g z)) := by
  have n : Cooks o (-3*t) (fun z v x => Matrix.of (nablaCov (g z) v x)) :=
    s.gradV
  exact (s.gradM.comp n).mono (by linarith)

lemma secondM : Cooks o (-6*t) (fun z => second (g z)) := by
  rintro ⟨i,j,k,l,_⟩
  have c := s.gamma.three
  have d := fun b => (s.gradM.get b).m
  have w := Mixes.total fun a =>
    (((d a k l).mul (c a i j)).add ((d j a l).mul (c a i k))).add
      ((d j k a).mul (c a i l))
  exact (((d j k l).D i).mono (by linarith [s.nonneg, s.cost])).sub
    (w.mono (by linarith))

/-! ## Waves -/

lemma boxV : Cooks o (-7*t) (fun z => waveCov (g z)) := by
  have h := Cooks.total fun i => Cooks.total fun j =>
    ((s.secondV.get i).get j).smul (s.u.m i j)
  exact h.mono (by linarith)

lemma boxM : Cooks o (-7*t) (fun z => wave (g z)) := by
  have h := Cooks.total fun i => Cooks.total fun j =>
    ((s.secondM.get i).get j).smul (s.u.m i j)
  exact h.mono (by linarith)

lemma sharp : Cooks o (-t) (fun z v x => (g z x)⁻¹ *ᵥ v x) :=
  (inpV.mulVec s.u).mono (by rw [add_zero])

lemma waveP : Cooks o (-7*t) (fun z => P (g z)) :=
  s.boxV.add ((s.sharp.mulVec s.ric).mono (by linarith))

lemma ricAct : Cooks o (-7*t)
    (fun z h x => EE.ricciAct (g z x)⁻¹ (ricci (g z) x) (h x)) :=
  ((inpM.mat (s.ric.mat s.u)).mono (by linarith)).add
    (((inpM.mat_right s.u).mat_right s.ric).mono (by linarith))

lemma riemAct : Cooks o (-9*t)
    (fun z h x => EE.riemannAct (g z x)⁻¹ (riemann (g z) x) (h x)) := by
  rintro ⟨i,j,_⟩
  have d := ((inpM.mat s.u).mat_right s.u).m
  have h := Mixes.total fun a => Mixes.total fun b =>
    Mixes.mul (s.riem i a j b) (d a b)
  exact h.mono (by linarith)

lemma remainder : Cooks o (-9*t) (fun z h x => remainder (g z) x (h x)) := by
  have a := inpM.smul s.lower
  have b := Cooks.smul_right ((s.linInv.pair_right s.ric).pref .half) s.met
  exact (a.mono (by linarith [s.nonneg])).sub (b.mono (by linarith))

lemma potential : Cooks o (-11*t) (fun z h x => potential (g z) x (h x)) := by
  have t0 := s.nonneg
  exact ((s.ricAct.neg.mono (by linarith)).add
      ((s.riemAct.pref .two).mono (by linarith))).sub
    (((s.rev.comp s.remainder).pref .two).mono (by linarith))

lemma waveF : Cooks o (-11*t) (fun z => F (g z)) :=
  (s.boxM.mono (by linarith [s.nonneg])).add
    ((s.potential.comp cooks_sym).mono (by rw [add_zero]))

/-! ## Divergence and Lie errors -/

-- The part from connection variation

lemma divPart {f : Z → (X → M) → X → Fin 4 → Fin 4 → V} (hf : Cooks o p f) :
    Cooks o (p-9*t) (fun z h x =>
      EE.divCov (g z x)⁻¹ (f z h x) (einstein (-3) (g z) x) 0) := by
  rintro ⟨k,_⟩
  have c := hf.three
  have d := s.vac.m
  have w := Mixes.total fun i => Mixes.total fun j =>
    Mixes.mul (s.u.m i j) (Mixes.zero.sub (.total fun a =>
      ((c a i j).mul_right (d a k)).add ((c a i k).mul_right (d j a))))
  exact w.mono (by linarith)

lemma errB : Cooks o (-13*t) (fun z => Waves.B (g z)) := by
  rintro ⟨k,_⟩
  have d := s.gradM.eval s.vac
  have w := Mixes.total fun i => Mixes.total fun j =>
    (s.linInv.m i j).mul_right ((d.get i).m j k)
  exact ((w.mono (by linarith)).add (((s.divPart s.linGamma).v k).mono (by linarith))).neg

lemma sigB (hθ : o.Keeps p θ) :
    Cooks o (p-10*t) (fun z => sigB (g z) (θ z)) := by
  have w : Cooks o (p+0) (fun z (h : X → M) x i => θ z x i • h x) :=
    fun (i,j) => inpM.smul (hθ.v i) j
  exact (s.divPart (w.christ s.u)).neg.mono (by linarith)

lemma errH : Cooks o (-10*t) (fun z => H (g z)) := by
  rintro ⟨i,j,_⟩
  have t0 := s.nonneg
  have cost := s.cost
  have b := s.sharp.v
  have d := s.vac.m
  exact .total fun a =>
    ((((b a).mul_right ((s.dvac.get a).m i j)).mono (by linarith)).add
      ((((b a).D i).mul_right (d a j)).mono (by linarith))).add
      ((((b a).D j).mul_right (d i a)).mono (by linarith))

lemma sigH (hθ : o.Keeps p θ) :
    Cooks o (p-9*t) (fun z => sigH (g z) (θ z)) := by
  rintro ⟨i,j,_⟩
  have b := fun a => (s.sharp.smul (hθ.v a)).v
  have d := s.vac.m
  have w := Mixes.total fun a =>
    ((Mixes.zero.mul_right .zero).add ((b i a).mul_right (d a j))).add
      ((b j a).mul_right (d i a))
  exact w.mono (by linarith)

end Fetch

end Waves

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
