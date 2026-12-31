module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution.ExistenceOfParabolicSolve

/-!
# Prices through a grade

Duhamel estimates for the solve, tangent, and quadratic remainder.
We use a slightly formal Duhamel calculus. At time t we follow the
solution propagated from s to t, as a function of s. This gives a
path from some datum (propagated initial condition) to the value
we want to estimate. The right derivative is a current term (e.g.
propagated drift RHS). To take a variation, we have to vary
both the solution and the propagator.

Our propagators include a spatially constant drift (time varying).
This can be chosen as needed; in differencing solutions, we use
a common choice.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ParabolicEvolution

open Set
open scoped Real FastNormed FastVector FastSheet

section

/-- Charge in diffusion units. -/
def fee (k : ℕ) (σ : ℝ) (w : Wire) : ℝ :=
  ‖w.1.atOrder k‖ / σ + ‖w.2‖ / σ ^ 2

/-- History norm at grade k. -/
abbrev weight (k : ℕ) (x : Lane) := ‖x.atOrder k‖

lemma weight_at (k) (x : Lane) (t) : mass k (x t) ≤ weight k x :=
  (x.atOrder k).norm_apply_le t

lemma weight_nonneg (k) (x : Lane) : 0 ≤ weight k x := norm_nonneg _

abbrev Datum := ℝ → Sheet
abbrev Current := ℝ → ℝ → Sheet
abbrev Kernel := ℝ → ℝ → Op

/-- Representation of a history by Duhamel paths. A path to time t
runs from the datum to the value, with right derivative the current. -/
structure Response (a b : ℝ) (x : Lane) (z : Datum) (j : Current) : Prop where
  pad : Padded a b x
  path (t) : t ∈ Icc a b → ∃ f, Moves a t f (fun s => j s t) ∧ f a = z t ∧ f t = x t

variable {a b σ A B : ℝ} {k : ℕ} {x y : Lane} {z d : Datum} {j i : Current}

lemma Response.sub (h : Response a b x z j) (g : Response a b y d i) :
    Response a b (x - y) (z - d) (j - i) := by
  refine ⟨h.pad.sub g.pad, fun t ht => ?_⟩
  obtain ⟨_, m, e, s⟩ := h.path t ht
  obtain ⟨_, n, d, f⟩ := g.path t ht
  exact ⟨_, m.sub n, by rw [e, d]; rfl, by rw [s, f]; rfl⟩

def Funds (k : ℕ) (a b : ℝ) (z : Datum) (A : ℝ) : Prop :=
  ∀ t ∈ Icc a b, mass k (z t) ≤ A

/-- Current price: the quoted price is still to be divided by a root. -/
structure Rate (k : ℕ) (a b : ℝ) (j : Current) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound (t) : t ∈ Icc a b → ∀ s ∈ Ico a t, mass k (j s t) ≤ A / √(t - s)

lemma Funds.add (h : Funds k a b z A) (g : Funds k a b d B) :
    Funds k a b (z + d) (A + B) :=
  fun t ht => mass_add (h t ht) (g t ht)

lemma Rate.add (h : Rate k a b j A) (g : Rate k a b i B) :
    Rate k a b (j + i) (A + B) :=
  ⟨add_nonneg h.nonneg g.nonneg, fun t ht s hs => by
    rw [add_div]
    exact mass_add (h.bound t ht s hs) (g.bound t ht s hs)⟩

lemma Response.bound (h : Response a b x z j) (sp : Span a b)
    (hz : Funds k a b z A) (hj : Rate k a b j B) :
    weight k x ≤ A + 2 * B := by
  refine h.pad.bound sp.le fun t ht => ?_
  obtain ⟨_, m, e, d⟩ := h.path t ht
  have u := m.quick ⟨ht.1, (sub_le_sub_right ht.2 a).trans sp.length⟩ hj.nonneg (hj.bound t ht)
  rw [d, e] at u
  exact u.trans (add_le_add (hz t ht) le_rfl)

variable {L : Kernel}

structure Drift (k : ℕ) (a b σ : ℝ) (d : Datum) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  cost (t) : t ∈ Ico a b → driftFactor k * (mass k (d t) / σ) ≤ A

def seed (a : ℝ) (L : Kernel) (p : Sheet) : Datum := fun t => L a t p

/-- Current for a drift under a propagator. -/
def carry (L : Kernel) (d : Datum) (x : Lane) : Current :=
  fun s t => L s t (eddy (d s) (x s))

structure Permits (k : ℕ) (a b σ : ℝ) (L : Kernel) (A : ℝ) : Prop where
  span : Span a b
  pos : 0 < σ
  gain {s t} : a ≤ s → s ≤ t → t ≤ b →
    Gain k (σ * √(t - s)) (L s t) A

lemma Permits.funds (h : Permits k a b σ L A) (p : Sheet) :
    Funds k a b (seed a L p) (A * mass k p) :=
  fun _ ht => (h.gain le_rfl ht.1 ht.2).plain le_rfl

lemma Permits.rate (h : Permits k a b σ L A) (hd : Drift k a b σ d B)
    {X : ℝ} (hx : weight k x ≤ X) :
    Rate k a b (carry L d x) (A * (B * X)) :=
  ⟨mul_nonneg (h.gain le_rfl h.span.le le_rfl).nonneg
      (mul_nonneg hd.nonneg ((weight_nonneg ..).trans hx)), fun _ ht s hs =>
    (h.gain hs.1 hs.2.le ht.2).drift h.pos (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))
      (hd.cost s ⟨hs.1, hs.2.trans_le ht.2⟩) ((weight_at k x s).trans hx)⟩

/-! ### Moving solutions -/

variable {p dp : Sheet} {w v : Wire}

def drift (c : Cad R3) (w : Wire) : Datum := fun s => w.1 s - Sm.const (c s)

lemma drift_add (c) (w v : Wire) : drift c (w + v) = drift c w + ⇑v.1 :=
  funext fun _ => add_sub_right_comm ..

lemma generator_diff (c w t) {x} (hx : Sol x) :
    gen t w x - coreGen c w t x = eddy (drift c w t) x := by
  rw [hx.recenter w t (c t), coreGen, LinearMap.sub_apply, add_sub_cancel_left]
  rfl

lemma Solves.response (hx : Solves a b w p x) (h : Elliptic a b w σ) (c) :
    Response a b x (seed a (sweep c w) p) (carry (sweep c w) (drift c w) x) :=
  ⟨hx.pad, fun t ht => ⟨_, ((hx.motion.mono (Icc_subset_Icc_right ht.2)).swept c
    (h.first ht)).vel (fun s _ => by rw [generator_diff _ _ _ (hx.closed s)]; rfl),
    by rw [hx.start]; rfl, sweep_self ..⟩⟩

lemma Elliptic.variation_response (h : Elliptic a b w σ) (hp : Sol p) (v) (hd : Sol dp) (c) :
    let x := flow a b w p
    let y := tangent a b w p v dp
    let j :=
      carry (sweep c w) (drift c w) y + carry (sweep c w) v.1 x +
      carry (rake c w v) (drift c w) x
    Response a b y (seed a (sweep c w) dp + seed a (rake c w v) p) j := by
  have hx := h.solve hp
  have hy := h.linearized hp v hd
  refine ⟨hy.pad, fun t ht => ?_⟩
  have e : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine ⟨_, (((hy.motion.mono e).swept c (h.first ht)).add
    ((hx.motion.mono e).raked c (h.first ht) v)).vel (fun s _ => ?_),
    by rw [hx.start, hy.start]; rfl, by rw [rake_self, sweep_self, add_zero]⟩
  beta_reduce
  rw [add_sub_right_comm, generator_diff _ _ _ (hy.closed s), generator_diff _ _ _ (hx.closed s),
    gen_eq, add_comm (K _ _), ← add_assoc, map_add, map_add, add_add_sub_cancel]
  rfl

/-! ### Difference algebra -/

section

variable {x' : Lane} {d' e : Datum} {M V : Kernel}

/-- Pure algebra. Difference the response identities and
subtract the linearized one; arrange so remainder r is
propagated by M with drift d', and d (which may be too expensive)
does not appear in the new current. -/
lemma Response.taylor
    (hx : Response a b x (seed a L p) (carry L d x))
    (hx' : Response a b x' (seed a M (p + dp)) (carry M d' x'))
    (hy : Response a b y (seed a L dp + seed a V p)
      (carry L d y + carry L e x + carry V d x))
    (hd : d' = d + e) :
    let r := x' - x - y
    Response a b r
      (seed a (M - L) dp + seed a (M - L - V) p)
      (carry M d' r + carry (M - L) d' y + carry L e y +
        carry V e x + carry (M - L - V) d' x) := by
  subst d'
  dsimp only
  convert (hx'.sub hx).sub hy using 1
  · funext t
    simp only [seed, Pi.add_apply, Pi.sub_apply, LinearMap.sub_apply, map_add]
    abel
  · funext s t
    simp only [carry, Pi.add_apply, Pi.sub_apply, Breeze.sub_apply,
      LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
    abel

end

/-! ### Sharp estimates -/

def firstBill (δ P Q : ℝ) := 2 * Q + 12 * δ * P

def overhead (k) := max 1 (max (driftFactor k) (loadFactor k))
lemma overhead_ge (k) : 1 ≤ overhead k := le_max_left ..
lemma overhead_pos (k) : 0 < overhead k := zero_lt_one.trans_le (overhead_ge _)

/-- Cost of changing the wire, in diffusion units, including per-grade factors. -/
def bill (k : ℕ) (σ : ℝ) (v : Wire) : ℝ := overhead k * fee k σ v

lemma fee_nonneg (k) (v) (hs : 0 < σ) : 0 ≤ fee k σ v := by
  unfold fee; positivity

lemma bill_nonneg (k) (v) (hs : 0 < σ) : 0 ≤ bill k σ v :=
  mul_nonneg (overhead_pos _).le (fee_nonneg _ _ hs)

lemma bill_load (k) (v) (hs : 0 < σ) :
    loadFactor k * (‖v.2‖ / σ^2) ≤ bill k σ v :=
  mul_le_mul ((le_max_right ..).trans (le_max_right ..))
    (le_add_of_nonneg_left (by positivity)) (by positivity) (overhead_pos _).le

lemma bill_drift (k) (v) (hs : 0 < σ) : Drift k a b σ v.1 (bill k σ v) :=
  ⟨bill_nonneg _ _ hs, fun t _ =>
    mul_le_mul ((le_max_left ..).trans (le_max_right ..))
      ((div_le_div_of_nonneg_right (weight_at _ _ t) hs.le).trans
        (le_add_of_nonneg_right (by positivity)))
      (div_nonneg (mass_nonneg ..) hs.le) (overhead_pos _).le⟩

namespace Elliptic

variable (h : Elliptic a b w σ) (h' : Elliptic a b (w + v) σ)
include h

lemma sweep_permits (k c) : Permits k a b σ (sweep c w) 1 :=
  ⟨h.span, h.pos, fun hs hst ht => (h.shorter hs hst ht).sweep_gain ..⟩

lemma rake_permits (k c v) : Permits k a b σ (rake c w v) (bill k σ v) :=
  ⟨h.span, h.pos, fun hs hst ht => (h.shorter hs hst ht).rake_gain _ _ (bill_load _ _ h.pos)⟩

include h'

lemma taylor_permits (k c) :
    Permits k a b σ (sweep c (w + v) - sweep c w) (bill k σ v) ∧
    Permits k a b σ (sweep c (w + v) - sweep c w - rake c w v) (bill k σ v * bill k σ v) := by
  have d {s t} hs (hst : s ≤ t) ht :=
    (h.shorter hs hst ht).taylor_gain k c (h'.shorter hs hst ht) (bill_load _ _ h.pos)
  exact ⟨⟨h.span, h.pos, fun hs hst ht => (d hs hst ht).1⟩,
    ⟨h.span, h.pos, fun hs hst ht => (d hs hst ht).2⟩⟩

end Elliptic

def center (w : Wire) : Cad R3 :=
  Cad.mk (fun t => w.1 t 0) (w.1.isCad.map (Sm.eval 0).continuous)

/-- Readiness for sharp estimates: elliptic and nonconstant drift
small in diffusion units. -/
structure Ready (k : ℕ) (a b σ : ℝ) (w : Wire) : Prop where
  ok : Elliptic a b w σ
  cheap : Drift k a b σ (drift (center w) w) (1 / 4)

lemma Elliptic.ready (h : Elliptic a b w σ) {C} (small : 4 * driftFactor k * C ≤ σ)
    (osc : ∀ t ∈ Ico a b, ‖(w.1 t).atOrder k - Sm.const (w.1 t 0)‖ ≤ C) :
    Ready k a b σ w := by
  refine ⟨h, by norm_num, fun t ht => ?_⟩
  have e : 4 * driftFactor k * mass k (drift (center w) w t) ≤ σ :=
    (mul_le_mul_of_nonneg_left (osc t ht)
      (mul_nonneg (by norm_num) (driftFactor_pos k).le)).trans small
  rw [← mul_div_assoc, div_le_div_iff₀ h.pos (by norm_num)]
  linarith only [e]

namespace Ready

variable (r : Ready k a b σ w) (hp : Sol p)
include r hp

lemma bound : weight k (flow a b w p) ≤ 2 * mass k p := by
  have u := r.ok.sweep_permits k (center w)
  have h := ((r.ok.solve hp).response r.ok _).bound
    r.ok.span (u.funds p) (u.rate r.cheap le_rfl)
  linarith only [h]

/-- Tangent estimate at this same grade. -/
lemma variation (v) (hd : Sol dp) :
    weight k (tangent a b w p v dp) ≤
      firstBill (bill k σ v) (mass k p) (mass k dp) := by
  have u := r.ok.sweep_permits k (center w)
  have g := r.ok.rake_permits k (center w) v
  have h := (r.ok.variation_response hp v hd _).bound r.ok.span
    ((u.funds dp).add (g.funds p))
    (((u.rate r.cheap le_rfl).add (u.rate (bill_drift k v r.ok.pos) (r.bound hp))).add
      (g.rate r.cheap (r.bound hp)))
  unfold firstBill
  linarith only [h]

variable (s : Ready k a b σ (w + v)) (hd : Sol dp)
include s hd

/-- Quadratic estimate assuming readiness of both endpoints.
Use variation bound (already known); in forming the Duhamel
response of the remainder use the centre from the second solution. -/
lemma taylor :
    weight k (flow a b (w + v) (p + dp) - flow a b w p - tangent a b w p v dp) ≤
      6 * bill k σ v * firstBill (bill k σ v) (mass k p) (mass k dp) := by
  let c := center (w + v)
  have u := r.ok.sweep_permits k c
  have v' := r.ok.rake_permits k c v
  have m := s.ok.sweep_permits k c
  obtain ⟨d, e⟩ := r.ok.taylor_permits s.ok k c
  have hx := r.bound hp
  have hy := r.variation hp v hd
  have hd' := s.cheap
  have bv : Drift k a b σ v.1 _ := bill_drift k v r.ok.pos
  have h := (((r.ok.solve hp).response r.ok c).taylor
    ((s.ok.solve (hp.add hd)).response s.ok _)
    (r.ok.variation_response hp v hd _) (drift_add ..)).bound r.ok.span
      ((d.funds dp).add (e.funds p))
      (((m.rate hd' le_rfl).add (d.rate hd' hy)).add (u.rate bv hy)
        |>.add (v'.rate bv hx) |>.add (e.rate hd' hx))
  unfold firstBill at h ⊢
  linarith only [h]

end Ready

end

/-! ### Low order forcing

Through very low grade, changes in coefficients can also be paid
without reference to the smoothing rates. -/

lemma mass_mono (x : Sheet) {k l} (h : k ≤ l) : mass k x ≤ mass l x :=
  x.norm_atOrder_mono h

/-- At very low grade the field pays velocity at a good rate. -/
lemma mass_gen {k : ℕ} (hk : k ≤ 2) (x : Sheet) {w : Wire} {A} (hw : ‖w‖ ≤ A) (t) :
    mass k (gen t w x) ≤ 200 * A * mass (k + 2) x := by
  obtain ⟨hb, hg⟩ := max_le_iff.mp hw
  have a := (norm_nonneg _).trans hw
  have b : mass (k + 1) (w.1 t) ≤ A :=
    (mass_mono _ (show k + 1 ≤ grade from by unfold grade; omega)).trans
      ((w.1.norm_apply_le _).trans hb)
  rw [gen_eq]
  refine (mass_add (mass_K ..) (mass_eddy ..)).trans ?_
  suffices c : kFee k + 3 * (k + 1 : ℝ) ≤ 200 by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right c a) (mass_nonneg ..))
    rw [mul_assoc, mul_assoc (_ + _), add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((norm_G_le ..).trans hg) (mass_nonneg ..))
      (by unfold kFee; positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul b (mass_mono _ (by omega))
        (mass_nonneg ..) a) (by positivity))
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  unfold kFee
  push_cast
  nlinarith only [hk', Nat.cast_nonneg (α := ℝ) k]

variable {a b σ : ℝ} {k : ℕ} {w v : Wire} {p : Sheet}

lemma Ready.force (r : Ready grade a b σ w) (hp : Sol p) (hk : k ≤ 2) {A} (hv : ‖v‖ ≤ A) (t) :
    mass k (gen t v (flow a b w p t)) ≤ 200 * A * (2 * ‖p‖) :=
  (mass_gen hk _ hv _).trans (mul_le_mul_of_nonneg_left
    ((mass_mono _ (show k + 2 ≤ grade from by unfold grade; omega)).trans
      ((weight_at ..).trans (r.bound hp)))
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans hv)))

/-- Low grade stability. Write the difference as a response
using a single propagator and generate a forcing term from
the wire change acting on the second solution. -/
lemma Ready.renew (r : Ready k a b σ w) (hk : k ≤ 2) (r' : Ready grade a b σ v) (hp : Sol p) :
    weight k (flow a b w p - flow a b v p) ≤ 1600 * ‖w - v‖ * ‖p‖ := by
  let x := flow a b w p
  let y := flow a b v p
  let c := center w
  have hx := r.ok.solve hp
  have hy := r'.ok.solve hp
  let j u t := sweep c w u t (gen u (w - v) (y u))
  have m : Response a b (x - y) 0 (carry (sweep c w) (drift c w) (x - y) + j) := by
    refine ⟨hx.pad.sub hy.pad, fun t ht => ⟨_, (((hx.motion.sub hy.motion).mono
      (Icc_subset_Icc_right ht.2)).swept c (r.ok.first ht)).vel (fun s _ => ?_),
      by rw [hx.start, hy.start, sub_self, map_zero]; rfl, sweep_self ..⟩⟩
    have e : gen s w (x s) - gen s v (y s) =
        gen s w (x s - y s) + gen s (w - v) (y s) := by
      rw [map_sub (gen s w), map_sub (gen s), LinearMap.sub_apply, sub_add_sub_cancel]
    rw [e, add_sub_right_comm, generator_diff _ _ _ ((hx.closed s).sub (hy.closed s)), map_add]
    rfl

  have u := r.ok.sweep_permits k c
  have f : Rate k a b j (200 * ‖w - v‖ * (2 * ‖p‖)) := by
    have g := r'.force hp hk (le_refl ‖w - v‖)
    have z := (mass_nonneg ..).trans (g a)
    refine ⟨z, fun t ht s hs => ?_⟩
    refine le_trans ?_ (le_div_self z (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))
      (Real.sqrt_le_one.mpr ((sub_le_sub ht.2 hs.1).trans r.ok.span.length)))
    exact ((u.gain hs.1 hs.2.le ht.2).plain (g s)).trans_eq (one_mul _)
  have e := m.bound r.ok.span (fun _ _ => (mass_zero _).le) ((u.rate r.cheap le_rfl).add f)
  change weight k (x - y) ≤ _
  linarith only [e]

end StableCascade.ParabolicEvolution

end

end OAI.MathematicalPhysics.NavierStokes
