module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Toll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Script.Encoding

/-!
# Building the ordinary and coarse terms

Work in a core arithmetic setup (extracted later from the seed):
surface X, level K, ordinary x_i and twisting cocycle c.
Gamma is the pad alphabet, the actual D-torsion.
An ordinary term is `delta`, evaluated on an encoder atom.
The single coarse term is `bar`, using also the switch y.
The height estimates are given here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Script

open Obs Common P2 Filter

variable {X : Surface} {k : Knob} {s : Stage k} {K K' : Level} {p : Nat.Primes}

/-- Pad alphabet. -/
abbrev Pad (X : Surface) (s : Stage k) := ↥(ntors X.Pt s.D)

namespace Pad

lemma card (X : Surface) (s : Stage k) :
    Nat.card (Pad X s) = s.D ^ (2 * X.g) :=
  X.A.card_ntors (algebraMap X.K Qbar) _

lemma card_bits (X : Surface) (s : Stage k) :
    Nat.card (Pad X s) = 2 ^ padLength s X.g := by
  rw [card, pow_padLength]

instance : BitSpace (Pad X s) := ⟨_, card_bits X s⟩

instance : Finite (Pad X s) := BitSpace.finite

def act (σ : Gal X.K) : Pad X s →+ Pad X s :=
  ntors.map _ (X.act σ)

lemma ht (z : Pad X s) : X.ht z.val = 0 :=
  X.ht_tors s.D_pos.ne' (ntors.smul_val z)

lemma ticker (X : Surface) (s : Stage k) : ∃ τ : Pad X s, addOrderOf τ = s.r := by
  let f := algebraMap X.K Qbar
  have h2 : 1 < Nat.card (ntors X.Pt 2) := by
    rw [X.A.card_ntors f]
    exact one_lt_pow₀ (by decide) (mul_ne_zero (by decide) X.pos.ne')
  have : Nontrivial (ntors X.Pt 2) := by
    by_contra! h
    exact h2.ne' (Nat.card_eq_one_iff_unique.mpr ⟨h, inferInstance⟩)
  obtain ⟨x, hx⟩ := exists_ne (0 : ntors X.Pt 2)
  let n := s.n - 1
  have hr : s.r = 2^(n+1) := by rw [Nat.sub_add_cancel s.hn]; exact s.r_eq
  obtain ⟨y, hy⟩ := X.A.surjective_nsmul f (2 ^ n) x.val
  beta_reduce at hy
  have : addOrderOf y = s.r := by
    rw [hr]
    refine addOrderOf_eq_prime_pow ?_ ?_
    · rw [hy]
      exact fun h => hx (Subtype.ext h)
    · rw [pow_succ', mul_smul, hy, ntors.smul_val]
  have hy' : s.D • y = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, this]
    exact s.r_dvd_D
  exact ⟨⟨y, hy'⟩, (AddSubgroup.addOrderOf_mk ..).trans this⟩

lemma not_dvd (s : Stage k) {p : Nat.Primes} (hp : 2 < p.val) : ¬ p.val ∣ s.D := by
  rw [Stage.D, s.pow_two_eq]
  exact fun h => hp.not_ge (Nat.le_of_dvd (by decide) (p.property.dvd_of_dvd_pow h))

lemma eq_of_close {z z' : Pad X s} {u : Above p} (h : X.Good p) (hp : 2 < p.val)
    {r : ℝ} (hr : r < 1) (hc : X.Close u r z.val z'.val) : z = z' :=
  Subtype.ext (h.tors_eq (not_dvd _ hp) hr hc
    ((ntors.smul_val z).trans (ntors.smul_val z').symm))

end Pad

/-- Core extracted from a seed. -/
structure Core (X : Surface) (s : Stage k) (K : Level) where
  le : X.K ≤ K
  x : Fin s.m → X.Pt
  c : Gal X.K → X.Pt
  cocycle (σ τ) : c (σ * τ) = X.act σ (c τ) + c σ
  base (σ) : σ.val ∈ Gal K → c σ = 0
  x_over (i) : X.Over K.toIntermediateField (x i)
  pad_over (z : Pad X s) : X.Over K.toIntermediateField z.val
  ht_c (σ) : X.ht (c σ) = 0

namespace Core

variable (D : Core X s K)

def word (e : Row s) : X.Pt := dot D.x e

lemma word_over (e : Row s) : X.Over K.toIntermediateField (D.word e) := by
  rw [word, dot_apply]
  exact Surface.Over.sum (fun i _ => (D.x_over i).zsmul _)

/-- Coarse term point, for edge d and switching point y. -/
def bar (d : Row s) (y : X.Pt) := D.word d - y

/-- Branch reduction. -/
def res : Gal X.K →* Branch D.le where
  toFun σ := ⟨K.res σ.val, by
    change Level.restr D.le (K.res σ.val) = 1
    rw [Level.restr_res]
    exact mem_gal_iff.mp σ.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma res_surjective : Function.Surjective D.res := by
  intro g
  obtain ⟨σ, he⟩ := K.surjective_res g.val
  have hm : σ ∈ Gal X.K := by rw [mem_gal_iff, ← Level.restr_res D.le σ, he, g.restr]
  exact ⟨⟨σ, hm⟩, Subtype.ext he⟩

lemma res_val (σ) : (D.res σ).val = K.res σ.val := rfl

lemma target_res (σ) {v : Place ℚ} (u : PlaceOver v) :
    (D.res σ).target (Fiber.res K u) = Fiber.res K (σ.val⁻¹ • u) := by
  rw [Branch.target, Branch.color, res_val, Fiber.res_smul, map_inv]

lemma twist_ident {σ τ : Gal X.K} (h : D.res σ = D.res τ)
    {x : X.Pt} (hx : X.Over K.toIntermediateField x) :
    X.act σ x = X.act τ x ∧ D.c σ = D.c τ := by
  obtain ⟨ι, rfl⟩ : ∃ ι, τ * ι = σ := ⟨_, mul_inv_cancel_left τ σ⟩
  rw [map_mul, mul_eq_left] at h
  have hi : ι.val ∈ Gal K := mem_gal_iff.mpr (congrArg Subtype.val h)
  rw [Surface.act_mul, hx ι hi, D.cocycle, D.base ι hi, map_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- Ordinary term point. -/
def delta (g : Branch D.le) (a : Row s × Pad X s) : X.Pt :=
  let σ := (D.res_surjective g).choose
  X.act σ (D.word a.1 + a.2.val) + multiple a.1 • D.c σ - D.word a.1

lemma delta_res (σ) (a) :
    D.delta (D.res σ) a =
      X.act σ (D.word a.1 + a.2.val) + multiple a.1 • D.c σ - D.word a.1 := by
  have h := D.twist_ident (D.res_surjective (D.res σ)).choose_spec
    ((D.word_over a.1).add (D.pad_over a.2))
  rw [delta, h.1, h.2]

/-! ### Height -/

lemma word_small {E : ℕ} (he : ∀ i, X.ht (D.x i) ≤ tiny s E) {d : Row s}
    (hd : Small d) :
    X.ht (D.word d) ≤ (s.m : ℝ)^2 * (s.P^2 * tiny s E) := by
  rw [word, dot_apply]
  apply (X.ht_sum _ _).trans
  rw [pow_two, mul_assoc, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _i : Fin s.m, s.P^2 * tiny s E := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Surface.ht_zsmul]
      exact mul_le_mul (sq_le_sq.mpr ((hd i).trans (le_abs_self _)))
        (he i) (X.ht_nonneg _) (sq_nonneg _)
    _ = _ := by simp

variable {deg nBad C E : ℕ} (M : Margins s X.g deg nBad C E)
  (he : ∀ i, X.ht (D.x i) ≤ tiny s E)
include M he

lemma word_ht {d : Row s} (hd : Small d) :
    12 * X.ht (D.word d) ≤ (s.D : ℝ)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (D.word_small he hd) (by norm_num)).trans ?_
  rw [mul_left_comm, mul_left_comm 12]
  exact M.fine

lemma bar_ht {d : Row s} (hd : Small d) {y : X.Pt}
    (hy : X.ht y ≤ s.P ^ (0.6 - 0.1 / (X.g : ℝ))) :
    X.ht (D.bar d y) ≤ s.P ^ (0.6 - 100 * k.a) := by
  rw [bar, sub_eq_add_neg]
  refine (X.ht_add_le ..).trans (le_trans ?_ M.coarse)
  rw [Surface.ht_neg]
  have h : X.ht (D.word d) ≤ (s.D : ℝ)⁻¹ := by
    linarith [D.word_ht M he hd, X.ht_nonneg (D.word d)]
  gcongr

lemma delta_ht (g : Branch D.le) {a : Row s × Pad X s} (h : Small a.1) :
    X.ht (D.delta g a) ≤ (s.D : ℝ)⁻¹ := by
  obtain ⟨σ,rfl⟩ := D.res_surjective g
  rw [delta_res, sub_eq_add_neg]
  apply (X.ht_add_le ..).trans
  rw [Surface.ht_neg]
  have h1 := X.ht_add_le (X.act σ (D.word a.1 + a.2.val)) (multiple a.1 • D.c σ)
  rw [Surface.ht_act, Surface.ht_zsmul, D.ht_c, mul_zero] at h1
  have h2 := X.ht_add_le (D.word a.1) a.2.val
  rw [Pad.ht] at h2
  linarith [X.ht_nonneg (D.word a.1), D.word_ht M he h]

end Core

/-- Centers at a single good prime. -/
structure Charts (D : Core X s K) (p : Nat.Primes) (r : ℝ) where
  good : X.Good p
  odd : 2 < p.val
  nonneg : 0 ≤ r
  lt : r < 1
  center : Above p → X.Pt
  equivariant (σ : Gal X.K) (u) : center (σ.val • u) = X.act σ (center u) + D.c σ
  rare (i) : (PlaceOver.μ _).real
    {u : Above p | ¬ ∃ z : Pad X s, X.Close u r (D.x i)
      ((2 ^ i.val : ℕ) • center u + z.val)} ≤ s.P ^ (-1000 : ℝ)
  lifts (L : Level) {u v : Above p} : Fiber.res L u = Fiber.res L v →
    ∃ σ : Gal L, σ.val • u = v

namespace Charts

variable {D : Core X s K} {r : ℝ} (C : Charts D p r)

/-- An approximation at one extension, hence at all. -/
def Seen (u : Pins K' p) (y : X.Pt) (n : ℤ) (z : Pad X s) : Prop :=
  ∃ x : Above p, Fiber.res K' x = u ∧ X.Close x r y (n • C.center x + z.val)

lemma seen_res {x : Above p} (h : K ≤ K') {y : X.Pt}
    (hy : X.Over K'.toIntermediateField y) (n z) :
    C.Seen (Fiber.res K' x) y n z ↔ X.Close x r y (n • C.center x + z.val) := by
  refine ⟨?_, fun hc => ⟨_, rfl, hc⟩⟩
  rintro ⟨u, hu, hc⟩
  obtain ⟨g, rfl⟩ := C.lifts K' hu
  have hg := Gal.antitone h g.property
  let σ : Gal X.K := ⟨g.val, Gal.antitone D.le hg⟩
  change X.Close _ _ _ (n • C.center (σ.val • u) + z.val)
  rw [C.equivariant, D.base σ hg, add_zero]
  have hc' := (Surface.close_act σ).mpr hc
  rwa [hy σ g.property, map_add, map_zsmul, D.pad_over z σ hg] at hc'

lemma seen_unique {u : Pins K' p} (h : K ≤ K') {y : X.Pt}
    (hy : X.Over K'.toIntermediateField y) {n z z'}
    (hz : C.Seen u y n z) (hz' : C.Seen u y n z') : z = z' := by
  obtain ⟨x, rfl⟩ := Fiber.res_surjective K' u
  rw [C.seen_res h hy] at hz hz'
  have hc := C.good.sub (hz.symm.trans hz') (.refl (n • C.center x) C.nonneg)
  simpa using Pad.eq_of_close C.good C.odd C.lt (by simpa using hc)

/-- Simultaneous ordinary success at the pin. -/
def Win (v : Pins K p) : Prop :=
  ∀ i, ∃ z, C.Seen v (D.x i) (2 ^ i.val) z

open Classical in
def label (v : Pins K p) : Row s →+ Pad X s :=
  if h : C.Win v then dot (fun i => (h i).choose) else 0

lemma failure :
    (PlaceOver.μ _).real {x : Above p | ¬ C.Win (Fiber.res K x)} ≤ loss s := by
  rw [show {x : Above p | ¬ C.Win (Fiber.res K x)} =
      ⋃ i, {x | ¬ ∃ z, C.Seen (Fiber.res K x) (D.x i) (2 ^ i.val) z} from by
        ext; simp [Win]]
  refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _i : Fin s.m, s.P ^ (-1000 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp_rw [C.seen_res le_rfl (D.x_over i),
        ← show ((2 ^ i.val : ℕ) : ℤ) = 2 ^ i.val from by simp, natCast_zsmul]
      exact C.rare i
    _ = _ := by simp [loss]

lemma word {x : Above p} (h : C.Win (Fiber.res K x)) (d : Row s) :
    X.Close x r (D.word d)
      (multiple d • C.center x + (C.label (Fiber.res K x) d).val) := by
  rw [Core.word, label, _root_.dite_eq_left h, multiple_smul]
  let z (i) := (h i).choose
  have eq : (dot z d).val = dot (fun i => (z i).val) d :=
    map_dot z (ntors _ _).subtype d
  rw [eq, dot_apply, dot_apply, dot_apply, ← Finset.sum_add_distrib]
  refine C.good.sum C.nonneg (fun i _ => ?_)
  rw [← smul_add]
  apply C.good.zsmul
  have seen : C.Seen (Fiber.res K x) (D.x i) _ (z i) := (h i).choose_spec
  rw [C.seen_res le_rfl (D.x_over i)] at seen
  simpa only [natCast_zsmul, ← show ((2 ^ i.val : ℕ) : ℤ) = 2 ^ i.val from by simp] using seen

lemma bar {x : Above p} (h : C.Win (Fiber.res K x)) (d : Row s) (z : Pad X s)
    {y : X.Pt} (hy : X.Close x r y (multiple d • C.center x + z.val)) :
    X.Close x r (D.bar d y) (C.label (Fiber.res K x) d - z).val := by
  simpa [Core.bar] using C.good.sub (C.word h d) hy

/-- Approximate from the vertical. -/
lemma from_target (σ : Gal X.K) {x : Above p}
    (h : C.Win ((D.res σ).target (Fiber.res K x))) (a : Row s × Pad X s) :
    X.Close x r (D.delta (D.res σ) a)
      (multiple a.1 • C.center x +
        X.act σ (C.label ((D.res σ).target (Fiber.res K x)) a.1 + a.2).val - D.word a.1) := by
  rw [D.target_res] at h
  rw [D.target_res, D.delta_res]
  apply C.good.sub _ (.refl _ C.nonneg)
  have hc := (Surface.close_act σ).mpr
    (C.good.add (C.word h a.1) (.refl a.2.val C.nonneg))
  rw [smul_inv_smul, add_assoc, map_add _ (multiple a.1 • _), map_zsmul] at hc
  have he := C.equivariant σ (σ.val⁻¹ • x)
  rw [smul_inv_smul] at he
  have he' := C.good.add hc (.refl (multiple a.1 • D.c σ) C.nonneg)
  rw [add_right_comm (_ • _), ← smul_add, ← he] at he'
  exact he'

lemma delta (σ : Gal X.K) {x : Above p}
    (h : C.Win ((D.res σ).target (Fiber.res K x)))
    (hx : C.Win (Fiber.res K x)) (a : Row s × Pad X s) :
    X.Close x r (D.delta (D.res σ) a)
      (endpoint (C.label (Fiber.res K x))
        (C.label ((D.res σ).target (Fiber.res K x))) (Pad.act σ) a).val := by
  refine (C.from_target σ h a).trans ?_
  have h2 := C.good.sub (.refl (multiple a.1 • C.center x +
    X.act σ (C.label ((D.res σ).target (Fiber.res K x)) a.1 + a.2).val) C.nonneg)
      (C.word hx a.1)
  rw [add_sub_add_left_eq_sub] at h2
  exact h2

lemma compare {σ σ' : Gal X.K} (he : ∀ z : Pad X s, X.act σ z.val = X.act σ' z.val)
    {x : Above p}
    (ht : (D.res σ).target (Fiber.res K x) = (D.res σ').target (Fiber.res K x))
    (hw : C.Win ((D.res σ).target (Fiber.res K x))) (a : Row s × Pad X s) :
    X.Close x r (D.delta (D.res σ) a) (D.delta (D.res σ') a) := by
  refine (C.from_target σ hw a).trans ?_
  rw [ht, he]
  exact (C.from_target σ' (ht ▸ hw) a).symm

end Charts

namespace Core
variable (D : Core X s K)

/-! Comparison σ with σi, for i from inertia with trivial pad action
and no twisting. -/

lemma delta_eq (σ i : Gal X.K) (he : ∀ z : Pad X s, X.act i z.val = z.val)
    (hc : D.c i = 0) (hx : ∀ j, X.act i (D.x j) = D.x j) (a) :
    D.delta (D.res σ) a = D.delta (D.res (σ * i)) a := by
  have h : X.act i (D.word a.1) = D.word a.1 := by simp [word, map_dot, hx]
  rw [delta_res, delta_res, Surface.act_mul, map_add (X.act i), he, h, D.cocycle, hc,
    map_zero, zero_add]

lemma delta_close (σ i : Gal X.K) (he : ∀ z : Pad X s, X.act i z.val = z.val)
    (hc : D.c i = 0) {x : Above p} {r : ℝ} (hp : X.Good p) (a)
    (hw : X.Close (σ.val⁻¹ • (x:AbsPlace)) r (D.word a.1) (X.act i (D.word a.1))) :
    X.Close x r (D.delta (D.res σ) a) (D.delta (D.res (σ * i)) a) := by
  have hr := hw.nonneg
  rw [delta_res, delta_res, Surface.act_mul, map_add (X.act i), he, D.cocycle, hc,
    map_zero, zero_add]
  apply hp.sub _ (.refl _ hr)
  apply hp.add _ (.refl _ hr)
  have ha := (hp.add (u := σ.val⁻¹ • x) hw (.refl a.2.val hr)).act σ
  simpa using ha

end Core

/-!
## Events for the script

At the prime p, use the two outcomes of the switch, requiring also
ordinary success to help generate matches. This lemma also packages
the estimate that at *each* such event, all but a tiny fraction of
branches have vertical success.
-/

variable {D : Core X s K} {r : ℝ} {C : Charts D p r}
  {deg nBad cost E : ℕ}

open MeasureTheory

/-- Switch outcomes, packaged with the edge `d` actually used. -/
structure Beat (C : Charts D p r) (d : Row s) where
  ticker : Pad X s
  order : addOrderOf ticker = s.r
  y : X.Pt
  ht : X.ht y ≤ s.P ^ (0.6 - 0.1 / (X.g : ℝ))
  freq (t : Bool) : 2 * s.P ^ (-0.4 : ℝ) ≤ (PlaceOver.μ _).real
    {u : Above p | X.Close u r y
      (multiple d • C.center u + (if t then ticker else 0).val)}

namespace Beat

variable {d : Row s} (B : Beat C d)

lemma drum_exists (M : Margins s X.g deg nBad cost E) (h : K ≤ K')
    (hy : X.Over K'.toIntermediateField B.y) :
    ∃ drum : Drum s p K', ∀ (x : Above p) (t : Bool),
      drum.side (Fiber.res K' x) = some t →
        C.Win (Fiber.res K x) ∧
        X.Close x r B.y (multiple d • C.center x +
          (if t then B.ticker else 0).val) := by
  classical
  let z (t : Bool) := if t then B.ticker else 0
  have hn : B.ticker ≠ 0 := by
    intro h0
    exact s.one_lt_r.ne (by rw [← B.order, h0, addOrderOf_zero])
  have hj : Function.Injective z := by rintro (_|_) (_|_) <;> simp [z, hn, Ne.symm hn]
  let A (u : Pins K' p) (t : Bool) :=
    C.Win (u.down h) ∧ C.Seen u B.y (multiple d) (z t)
  let side u := if ha : ∃ t, A u t then some ha.choose else none
  have hs u t : side u = some t ↔ A u t := by
    unfold side
    split
    case isTrue h' =>
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ h'.choose_spec,
        fun a => hj (C.seen_unique h hy h'.choose_spec.2 a.2)⟩
    case isFalse h' =>
      exact iff_of_false (by simp) (fun h'' => h' ⟨t, h''⟩)
  have hres x t : side (Fiber.res K' x) = some t ↔
      C.Win (Fiber.res K x) ∧
      X.Close x r B.y (multiple d • C.center x + (z t).val) := by
    rw [hs]
    unfold A
    rw [Fiber.down_res, C.seen_res h hy]
  refine ⟨⟨side, ?_⟩, fun x t => (hres x t).mp⟩
  intro t
  rw [Finset.sum_filter, ← Fiber.prob_res]
  let G := {x : Above p | side (Fiber.res K' x) = some t}
  let F := {x : Above p | ¬C.Win (Fiber.res K x)}
  refine M.events.trans (sub_le_iff_le_add.mpr ?_)
  calc
    _ ≤ (PlaceOver.μ _).real (G ∪ F) := (B.freq t).trans (measureReal_mono (by
      intro x hx
      by_cases hw : C.Win (Fiber.res K x)
      · exact Or.inl ((hres x t).mpr ⟨hw, hx⟩)
      · exact Or.inr hw))
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add le_rfl C.failure)

end Beat

lemma Charts.high_rate (C : Charts D p r) (M : Margins s X.g X.K.degree nBad cost E)
    (u : Pins K p) (ok : Branch D.le → Prop)
    (hok : ∀ σ, C.Win (σ.target u) → ok σ) :
    (Nat.card {σ // ¬ ok σ} : ℝ) ≤
      Nat.card (Branch D.le) * s.P ^ (-400 : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans ?_ ((Branch.count_target_le D.le u (fun v => ¬ C.Win v)).trans ?_)
  · refine Nat.cast_le.mpr (Finset.card_le_card (fun σ h => ?_))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hw => (Finset.mem_filter.mp h).2 (hok _ hw)⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ M.branch
    rw [Finset.sum_filter, ← Fiber.prob_res]
    exact mul_le_mul_of_nonneg_left C.failure (by positivity)

end Script
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
