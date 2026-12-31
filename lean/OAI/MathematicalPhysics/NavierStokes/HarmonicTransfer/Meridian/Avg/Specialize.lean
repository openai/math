module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.MixedCoordinateNormalFormEquation
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Taylor
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus

/-!
# Specialization of the fast time

Assume a prescription for the mean in strain coordinates; specialize
the two-scale normal form and read off the estimates on the program.
The intertwining is by exactness in spacetime.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Avg
open NavierStokes Analysis.AsymptoticField Set Filter
open scoped FastNormed FastCol FastAv

variable [Scale]

abbrev Y := 𝓡 × Pair

/-! ## Generating function criterion for intertwining -/

private theorem wedge_injective {u v : Pair} (h : ∀ w, wedge u w = wedge v w) : u = v :=
  Prod.ext (by simpa [wedge] using h (0, 1)) (by simpa [wedge] using h (1, 0))

/-- Characteristic spacetime form. -/
private def form (H : Y → 𝓡) (x d e : Y) :=
  wedge d.2 e.2 + dirDerivWithin univ e H x * d.1 - dirDerivWithin univ d H x * e.1

section
variable {W H K : Y → 𝓡} {F : Y → Pair} {x : Y}

def Generates (W H K : Y → 𝓡) (F : Y → Pair) (x : Y) : Prop := ∀ d,
  dirDerivWithin univ d W x = x.2.2 * d.2.1 + (F x).1 * (dirDerivWithin univ d F x).2 +
    (K x - H (x.1, F x)) * d.1

/-- Exterior differentiation of the identity. -/
private theorem exact_form (hw : RegularAt W x) (hh : RegularAt H (x.1, F x)) (hk : RegularAt K x)
    (hf : RegularAt F x) (hg : ∀ᶠ y in nhds x, Generates W H K F y)
    (d e : Y) :
    form K x d e = form H (x.1, F x) (d.1, dirDerivWithin univ d F x)
      (e.1, dirDerivWithin univ e F x) := by
  have diff (d e : Y) :
      cds univ [d, e] W x =
        d.2.2 * e.2.1 + ((dirDerivWithin univ d F x).1 * (dirDerivWithin univ e F x).2 +
          (F x).1 * (cds univ [d, e] F x).2) +
        (dirDerivWithin univ d K x - dirDerivWithin univ
          (d.1, dirDerivWithin univ d F x) H (x.1, F x)) * e.1 := by
    let r (y : Y) := y.2.2 * e.2.1 + (F y).1 * (dirDerivWithin univ e F y).2 +
      (K y - H (y.1, F y)) * e.1
    have er : dirDerivWithin univ e W =ᶠ[nhds x] r := hg.mono fun _ h => h e
    change dirDerivWithin univ d (dirDerivWithin univ e W) x = _
    rw [dirDerivWithin_univ, er.fderiv_eq, ← dirDerivWithin_univ]
    have h1 := hf.cdat d
    have h2 := (HasRegularDerivAlongAt.id.fst.prod h1).after H hh
    simpa only [mul_zero, add_zero] using!
      (((HasRegularDerivAlongAt.id.snd.snd.mul (.const e.2.1)).add
        (h1.fst.mul ((hf.cd e).cdat d).snd)).add
        (((hk.cdat d).sub h2).mul (.const e.1))).eqn
  have h := hw.cds_perm (.swap e d [])
  rw [diff, diff, hf.cds_perm (.swap e d [])] at h
  simp only [form, wedge]
  linear_combination -h

private theorem characteristic (hh : RegularAt H x) (v : Pair) :
    (∀ w, form H x (1, v) (0, w) = 0) ↔ v = ham (fun z => H (x.1, z)) x.2 := by
  let u := ham (fun z => H (x.1, z)) x.2
  have he (w) : dirDerivWithin univ (0, w) H x = -wedge u w := by
    rw [wedge_comm, neg_neg, wedge_ham]
    have h : HasRegularDerivAlongAt x.2 w (fun z => (x.1, z)) (0, w) := .prod (.const _) .id
    exact (h.after H hh).eqn.symm.trans (dirDerivWithin_univ ..)
  simp only [form, mul_one, mul_zero, sub_zero, he, ← sub_eq_add_neg, sub_eq_zero]
  exact ⟨wedge_injective, fun h w => congrArg (wedge · w) h⟩

theorem canonical_intertwines (hw : RegularAt W x) (hh : RegularAt H (x.1, F x)) (hk : RegularAt K x)
    (hf : RegularAt F x) (hg : ∀ᶠ y in nhds x, Generates W H K F y) :
    fderiv 𝓡 F x (1, ham (fun z => K (x.1, z)) x.2) = ham (fun z => H (x.1, z)) (F x) := by
  let J : Pair →ₗ[𝓡] Pair :=
    (fderiv 𝓡 F x).toLinearMap.comp (LinearMap.inr 𝓡 𝓡 Pair)
  have eq w : dirDerivWithin univ (0, w) F x = J w := dirDerivWithin_univ ..
  have symp (v w) : wedge v w = wedge (J v) (J w) := by
    simpa [form, eq] using exact_form hw hh hk hf hg (0, v) (0, w)
  have surj : Function.Surjective J := by
    refine LinearMap.injective_iff_surjective.mp (fun v w e => wedge_injective fun z => ?_)
    rw [symp v, symp w, e]
  rw [← dirDerivWithin_univ]
  refine (characteristic hh _).mp (fun w => ?_)
  obtain ⟨w, rfl⟩ := surj w
  rw [← eq]
  exact (exact_form hw hh hk hf hg (1, _) (0, w)).symm.trans
    ((characteristic hk _).mpr rfl w)

end

/-! ## Restrict symbols to the fast diagonal -/

variable {p : Params} {k : ℕ} {f : Symb} {x : Y}

def embed (p : Params) (x : Y) : X := ((x.1, p.N * x.1), x.2)
def diag (p : Params) (f : Symb) (x : Y) := f (embed p x)
def dial (p : Params) (f : Symb) (t : 𝓡) := diag p f (t, 0)

theorem tube_av : AOpen tube :=
  fun x hx => (AvMapAt.id (x := x)).snd.tendsto (aopen_limited hx)

theorem tube_nhds (hx : x ∈ tube) : tube ∈ nhds x :=
  tube_av.isOpen.mem_nhds hx

theorem embed_mem (p : Params) (hx : x ∈ tube) : embed p x ∈ Ω := hx

theorem tube_zero (t) : (t, 0) ∈ tube := limited_zero

theorem step_zero (n) : 0 ∈ steps n := by
  simp only [steps, mem_ofPred_eq, zero_mul]
  exact VScale.arch.zero _

theorem embed_jet (p : Params) (x) :
    PositiveOrderJetBound (frame p.N) (embed p) x {z | Limited z} := by
  let L : Y →L[𝓡] X :=
    LinearMap.toContinuousLinearMap
      { toFun := embed p
        map_add' := by simp [embed, mul_add]
        map_smul' := by simp [embed, mul_left_comm p.N] }
  have hz : 0 ∈ frame p.N := ⟨step_zero _, limited_zero⟩
  refine (PositiveOrderJetBound.id hz Subset.rfl).clm L (fun d hd => ?_)
  have hf : Limited (p.N * d.1) := by rw [mul_comm]; exact limited_real.mpr hd.1
  have ht : Limited d.1 := by simpa [Params.δ, p.ne] using p.limited.mul hf
  exact (ht.prod hf).prod hd.2

namespace Order

theorem diag_reg (h : Order p k f) : RegularOn (diag p f) tube :=
  h.reg.comp (f := embed p) (by unfold embed; fun_prop) (fun _ => embed_mem p)

theorem diag_period (h : Order p k f) (t y) (hy : Limited y) :
    diag p f (t + 1, y) = diag p f (t, y) := by
  simpa [diag, embed, mul_add] using
    h.translate (.inl cInt.one_mem) p.int (embed_mem p (x := (t, y)) hy)

theorem diag_bound (h : Order p k f) (hx : x ∈ tube) :
    VJet .arch (frame p.N) (fun y => p.N ^ k * diag p f y) x 1 :=
  (h.bound (embed_mem p hx)).vjet.comp (embed_jet p x)

theorem diag_first (h : Order p 1 f) (hx : x ∈ tube) :
    VJet .arch (frame p.N) (diag p f) x p.N⁻¹ := by
  have ho : VScale.arch.le (cmag p.N⁻¹) p.N⁻¹ := VScale.scalar.mpr (VScale.arch.refl _)
  simpa [p.ne] using (VJet.const ho).mul (h.diag_bound hx)

theorem dial_regular (h : Order p k f) : Regular (dial p f) :=
  h.diag_reg.comp (f := fun t => (t, 0)) (by fun_prop) (fun _ _ => tube_zero _)

theorem dial_period (h : Order p k f) : Function.Periodic (dial p f) 1 :=
  fun _ => h.diag_period _ _ limited_zero

theorem dial_bound (h : Order p k f) (t) : VJet .arch (steps p.N) (dial p f) t 1 := by
  have hj : PositiveOrderJetBound (steps p.N) (fun u => (u, 0)) t (frame p.N) :=
    .prod (.id (step_zero _) Subset.rfl) (.const _ limited_zero)
  simpa using! (CJetMap.thenVJet hj) (h.base.diag_bound (tube_zero t))

theorem diag_slow (h : Order p k f) (hs : Slow f) (hx : x ∈ tube) :
    AvRegAt (fun y => p.N ^ k * diag p f y) x := by
  have hj : AvMapAt (fun y => ((y.1, (0 : 𝓡)), y.2)) x := by fun_prop
  refine (hj.thenAv (h.bound hx)).congr ?_
  filter_upwards [tube_av hx] with y hy
  exact congrArg _ (hs (embed_mem p hy) 0).symm

/-- Even on slow derivative scale the residual is still small to all orders. -/
theorem diag_flat (h : ∀ n, Order p n f) (hx : x ∈ tube) (n : ℕ) :
    AvRegAt (fun y => p.N ^ n * diag p f y) x := by
  have hr := (h n).diag_reg
  have ha : RegularOn (fun y => p.N ^ n * diag p f y) tube := .mul (.const _) hr
  have hf d (hd : Limited d) : p.δ • d ∈ frame p.N := by
    refine ⟨?_, (p.limited.smul hd).snd⟩
    change (p.δ * d.1) * p.N ≼ₐ 1
    simpa [mul_right_comm p.δ, Params.δ, p.ne] using limited_real.mp hd.fst
  refine .intro ⟨tube, tube_av hx, ha⟩ ?_
  filter_upwards [tube_av hx] with y hy
  refine ⟨ha.regAt (tube_nhds hy), fun ds hs => ?_⟩
  have hl := ((h (n + ds.length)).diag_bound hy).bound (ds.map (p.δ • ·))
    (fun d hd => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd; exact hf w (hs w hw))
  have hcd := (hr.regAt (tube_nhds hy)).cdr
  rw [hcd.cds_const_mul, hcd.cds_smul_dirs, smul_eq_mul, pow_add, mul_assoc,
    Params.δ, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ p.ne)] at hl
  rwa [hcd.cds_const_mul]

end Order

/-! ## Input for specialization -/

variable {m : ℕ}
abbrev Command (m : ℕ) := 𝓡 → Fin (m + 1) → 𝓡

/-- Fast-time oscillation. -/
def rapid (p : Params) (b : 𝓡 → 𝓡) (t : 𝓡) := b (p.N * t)

/-- Strain rate. -/
def rate (s : 𝓡 → 𝓡) (t : 𝓡) := deriv s t / s t

def physical (c : Command m) (x : Y) := (fieldPoly (c x.1)).stream x.2

/-- Specification remaining for program realization. In particular one
must achieve the desired mean after removing the strain. -/
structure Prep (p : Params) (b d : 𝓡 → 𝓡) (c : Command m) (P : Symb)
    (σ : 𝓡) (M : 𝓡 → PolyB m 𝓡) : Prop where
  regular : Regular c
  period : Function.Periodic c 1
  constant : ∀ t, c t 0 = 0
  linear : ∀ t k, k.val = 1 → c t k = σ + rate (rapid p d) t
  bound : ∀ t, VJet .arch (steps p.N) c t p.N
  lower : ∀ t k, k.val ≠ 1 →
    VJet .arch (steps p.N) (fun t => c t k) t 1

  fits : Fits p b d
  zero : d 0 = 1
  range : ∀ s, d s ∈ Icc (1 / 2) 2

  smooth : Order p 0 P
  even : EvenS P
  origin : Origin P
  stationary : ((∀ t, M t = M 0) → p.stationary)
  prescribed : ∀ x, mean P x = (M x.1.1).eval x.2
  stream : ∀ t a z,
    physical c (t, ((rapid p b t)⁻¹ * a, rapid p b t * z)) =
      a * (diag p P (t, (a, z)) + rate (rapid p b) t * z)

variable {b d : 𝓡 → 𝓡} {P : Symb} {c : Command m} {σ : 𝓡} {M : 𝓡 → PolyB m 𝓡}

theorem physical_regular {c : 𝓡 → Fin (m + 1) → 𝓡} (hc : Regular c) : Regular (physical c) := by
  unfold physical PolyB.stream PolyB.eval Bin.eval fieldPoly
  fun_prop

open Classical in
/-- Arbitrary extension to have formal periodicity on all inputs. -/
def clipSpace (y : Pair) := if Limited y then y else 0

private theorem clip_limited (y) : Limited (clipSpace y) := by
  unfold clipSpace
  split
  · assumption
  · exact limited_zero

namespace Lift
variable (L : Lift p P b d)

def stream (x : Y) := diag p L.eff (x.1, clipSpace x.2)
def map (x : Y) := (L.forth (embed p (x.1, clipSpace x.2))).2

def program (c : Command m) : Program m where
  cmd := c
  d := rapid p d
  eff t y := L.stream (t, y)
  F t y := L.map (t, y)
  scale t y := diag p L.scale (t, y)
  G t y := (L.reverseX (embed p (t, y))).2

theorem stream_eq (hx : x ∈ tube) : L.stream x = diag p L.eff x := by
  simp [stream, clipSpace, show Limited x.2 from hx]

theorem stream_reg : RegularOn L.stream tube :=
  L.eff_order.diag_reg.congr fun _ => L.stream_eq

theorem map_eq (hx : x ∈ tube) : L.map x = (L.forth (embed p x)).2 := by
  simp [map, clipSpace, show Limited x.2 from hx]

theorem map_reg : RegularOn L.map tube :=
  (L.area_order.diag_reg.prod L.axial_order.diag_reg).congr fun _ => L.map_eq

theorem map_limited (hx : x ∈ tube) : Limited (L.map x) :=
  (L.map_eq hx).symm ▸ (show Limited _ from L.forth_mem (embed_mem p hx))

/-! ## Estimates with slow time derivatives -/

theorem error_av (hx : x ∈ tube) (n : ℕ) :
    AvRegAt (fun y => p.N ^ n * (L.stream y - diag p L.Q y)) x :=
  (Order.diag_flat L.flat hx n).congr
    (by filter_upwards [tube_av hx] with y hy; rw [L.stream_eq hy]; rfl)

theorem stream_av (hx : x ∈ tube) : AvRegAt L.stream x := by
  simpa using (L.error_av hx 0).add (L.normal.stream.diag_slow L.normal.slow hx)

theorem mean_av (h : Prep p b d c P σ M) (hx : x ∈ tube) :
    AvRegAt (fun y => p.N ^ 2 * (L.stream y - (M y.1).eval y.2)) x := by
  have hs : Slow (fun y => L.Q y - mean P y) :=
    fun y hy s => congrArg₂ (· - ·) (L.normal.slow hy s) rfl
  refine ((L.error_av hx 2).add (L.normal.accuracy.diag_slow hs hx)).congr ?_
  apply Eventually.of_forall
  intro y
  simp [← mul_add, diag, h.prescribed, embed]

theorem stationary_av (hp : p.stationary) (hx : x ∈ tube) (n : ℕ) :
    AvRegAt (fun y => p.N ^ n * (L.stream y - L.stream (0, y.2))) x := by
  have ht : AvMapAt (fun y => ((0 : 𝓡), y.2)) x := by fun_prop
  refine ((L.error_av hx n).sub (ht.thenAv (L.error_av (x := (0, x.2)) hx n))).congr ?_
  filter_upwards [tube_av hx] with y hy
  have e : diag p L.Q (0, y.2) = diag p L.Q y :=
    (L.normal.stream.stable.2.2 hp _ (at_mem (embed_mem p hy) (p.N * 0))).trans
      (L.normal.slow (embed_mem p hy) _)
  rw [← mul_sub, e]
  ring

theorem stationary (hp : p.stationary) (hx : x ∈ tube) (ds) (hs : ∀ d ∈ ds, Limited d) :
    cds univ ds (fun y => L.stream y - L.stream (0, y.2)) x ≺ₚ 1 := by
  have h0 : RegularAt (fun y => L.stream y - L.stream (0, y.2)) x := by
    simpa using (L.stationary_av hp hx 0).reg
  refine p.tiny _ (fun n => ?_)
  rw [← h0.cdr.cds_const_mul]
  exact (L.stationary_av hp hx n).vjet.bound ds hs

/-! ## Generating identity -/

/-- Height in mixed coordinates. -/
def z (x : Y) := x.2.2 + diag p L.up x

def pt (x : Y) : X := ((x.1, p.N * x.1), (x.2.1, L.z x))
def area (x : Y) := x.2.1 * (1 + kick p L.f (L.pt x))
def flux (x : Y) := D eS L.f (L.pt x) + p.δ * D eT L.f (L.pt x)
def gen (x : Y) := x.2.1 * (L.z x + p.δ * L.f (L.pt x))
def K (x : Y) := x.2.1 * L.stream x

theorem z_reg (hx : x ∈ tube) : RegularAt L.z x :=
  .add (.snd (.snd .id)) (L.upOrd.diag_reg.regAt (tube_nhds hx))

theorem mid_diag (x) : L.mid (embed p x) = L.pt x := L.mid_eq _

theorem pt_mem (hx : x ∈ tube) : L.pt x ∈ Ω :=
  (L.mid_diag x) ▸ L.mid_mem (embed_mem p hx)

theorem rise_eq (hx : x ∈ tube) :
    L.z x + rise p L.f (L.pt x) = x.2.2 := by
  have h := L.target_mid (embed_mem p hx)
  rw [L.mid_eq, target, pushZ] at h
  exact congrArg (fun y => y.2.2) h

theorem source_eq (x) :
    source p L.f (L.pt x) = embed p (x.1, (L.area x, L.z x)) := by
  simp [source, pt, slide, area, embed, mul_add]

theorem map_repr (hx : x ∈ tube) :
    L.map x = ((rapid p b x.1)⁻¹ * L.area x, rapid p b x.1 * L.z x) := by
  rw [L.map_eq hx, forth, L.mid_diag, L.source_eq]
  rfl

theorem drift_eq (h : Prep p b d c P σ M) (hx : x ∈ tube) :
    L.K x - physical c (x.1, L.map x) =
      x.2.1 * L.flux x - L.area x * (rate (rapid p b) x.1 * L.z x) := by
  rw [L.map_repr hx, h.stream, K, L.stream_eq hx, diag, eff, L.mid_diag, mixed, L.source_eq]
  unfold diag area flux
  ring

private theorem split_direction (v : X) (f : Symb) (x) :
    dirDerivWithin univ v f x = v.1.1 * D eT f x + v.1.2 * D eS f x +
      v.2.1 * D eA f x + v.2.2 * D eZ f x := by
  have h : v.1.1 • eT + v.1.2 • eS + v.2.1 • eA + v.2.2 • eZ = v := by
    ext <;> simp [eT, eS, eA, eZ, timeVec, spaceVec]
  simpa only [dirDerivWithin_univ, D, map_add, map_smul,
    smul_eq_mul] using congrArg (fderiv 𝓡 f x) h.symm

private theorem gen_diff (hx : x ∈ tube) (v : Y) :
    HasRegularDerivAlongAt x v L.gen (x.2.2 * v.2.1 + L.area x *
      dirDerivWithin univ v L.z x + x.2.1 * L.flux x * v.1) := by
  have hi := HasRegularDerivAlongAt.id (x := x) (v := v)
  have hz := (L.z_reg hx).cdat v
  have hp : HasRegularDerivAlongAt x v L.pt
    ((v.1, p.N * v.1), (v.2.1, dirDerivWithin univ v L.z x)) :=
    .prod (.prod hi.fst (((HasRegularDerivAlongAt.const p.N).mul hi.fst).of_eq
      (by simp))) (.prod hi.snd.fst hz)
  have hf := hp.after L.f (L.normal.gen.regAt (L.pt_mem hx))
  refine (hi.snd.fst.mul (hz.add ((HasRegularDerivAlongAt.const p.δ).mul hf))).of_eq ?_
  have hri : L.z x + p.δ * (L.f (L.pt x) + x.2.1 * D eA L.f (L.pt x)) = x.2.2 :=
    L.rise_eq hx
  have hN : p.δ * p.N = 1 := inv_mul_cancel₀ p.ne
  rw [split_direction _ L.f]
  simp only [area, kick, flux]
  linear_combination v.2.1 * hri + x.2.1 * v.1 * D eS L.f (L.pt x) * hN

private theorem axial_diff (hx : x ∈ tube) (v : Y) :
    (dirDerivWithin univ v L.map x).2 =
      v.1 * deriv (rapid p b) x.1 * L.z x + rapid p b x.1 * dirDerivWithin univ v L.z x := by
  have hr : Regular (rapid p b) := L.fits.base.dial_regular
  have h := (HasRegularDerivAlongAt.id (x := x) (v := v)).fst.after _ (hr.regAt univ_mem)
  rw [dirDerivWithin_univ, fderiv_eq_smul_deriv, smul_eq_mul] at h
  have he : (fun y => (L.map y).2) =ᶠ[nhds x] (fun y => rapid p b y.1 * L.z y) := by
    filter_upwards [tube_nhds hx] with y hy
    rw [L.map_repr hy]
  rw [← ((L.map_reg.regAt (tube_nhds hx)).cdat v).snd.eqn,
    dirDerivWithin_univ, he.fderiv_eq, ← dirDerivWithin_univ]
  exact (h.mul ((L.z_reg hx).cdat v)).eqn

theorem generates (h : Prep p b d c P σ M) (hx : x ∈ tube) :
    Generates L.gen (physical c) L.K L.map x := by
  intro v
  rw [(L.gen_diff hx v).eqn, L.drift_eq h hx, L.axial_diff hx, L.map_repr hx]
  have hn : (rapid p b x.1)⁻¹ * rapid p b x.1 = 1 := inv_mul_cancel₀ (L.fits.ne _)
  simp only [rate, div_eq_mul_inv]
  linear_combination -L.area x * dirDerivWithin univ v L.z x * hn

theorem intertwine (h : Prep p b d c P σ M) (hx : x ∈ tube) :
    fderiv 𝓡 L.map x (1, (L.program c).drift x.1 x.2) =
      (L.program c).velocity x.1 (L.map x) :=
  canonical_intertwines (K := L.K) (L.gen_diff hx 0).reg
    ((physical_regular h.regular).regAt univ_mem)
    (.mul (.fst (.snd .id)) (L.stream_reg.regAt (tube_nhds hx)))
    (L.map_reg.regAt (tube_nhds hx))
    (mem_of_superset (tube_nhds hx) (fun _ => L.generates h))

/-! ## Assembly -/

private theorem embeds_forth (hx : x ∈ tube) :
    embed p (x.1, L.map x) = L.forth (embed p x) :=
  Prod.ext (L.time_forth (embed p x)).symm (L.map_eq hx)

private theorem map_right (hx : x ∈ tube) :
    L.map (x.1, (L.reverseX (embed p x)).2) = x.2 := by
  have e : embed p (x.1, (L.reverseX (embed p x)).2) = L.reverseX (embed p x) :=
    Prod.ext (L.time_reverse (embed p x)).symm rfl
  have hm : (x.1, (L.reverseX (embed p x)).2) ∈ tube := L.reverse_mem (embed_mem p hx)
  rw [L.map_eq hm, e, L.right (embed_mem p hx)]
  rfl

theorem works (h : Prep p b d c P σ M) : Works (L.program c) p.N σ M where
  regular_cmd := h.regular
  period_cmd := h.period
  const_cmd := h.constant
  linear_cmd := h.linear
  bound_cmd := h.bound
  lower_cmd := h.lower

  regular_d := L.fits.reported.dial_regular
  period_d := L.fits.reported.dial_period
  zero_d := by simp [program, rapid, h.zero]
  range_d _ := h.range _
  bound_d := L.fits.reported.dial_bound

  reg_eff := L.stream_reg
  period_eff t := funext fun y => L.eff_order.diag_period t _ (clip_limited y)
  origin_eff t := (L.stream_eq (tube_zero t)).trans (L.eff_origin _)
  avr_eff _ := L.stream_av
  error_eff _ := L.mean_av h
  autonomous hm _ := L.stationary (h.stationary hm)

  reg_F := L.map_reg
  period_F t := funext fun y => Prod.ext (L.area_order.diag_period t _ (clip_limited y))
    (L.axial_order.diag_period t _ (clip_limited y))
  origin_F t := (L.map_eq (tube_zero t)).trans (congrArg Prod.snd (L.forth_origin _))
  zero_F y hy := by
    have hx : (0, y) ∈ tube := hy
    exact (L.map_eq hx).trans (congrArg Prod.snd (L.forth_seam (embed_mem p hx) (mul_zero _)))
  reg_scale := L.scale_order.diag_reg
  scale_F t y hy := (congrArg Prod.fst (L.map_eq (x := (t, y)) hy)).trans (L.forth_area _)
  error_scale _ := L.scale_error.diag_first
  error_axial q hq := (L.axial_error.diag_first hq).congr (by
    filter_upwards [tube_nhds hq] with y hy
    dsimp only [program]
    rw [L.map_eq hy]
    rfl)

  limited_F t y := L.map_limited (x := (t, y))
  limited_G t y hy := L.reverse_mem (embed_mem p (x := (t, y)) hy)
  left_inv t y hy := by
    have hx : (t, y) ∈ tube := hy
    dsimp only [program]
    rw [L.embeds_forth hx, L.left (embed_mem p hx)]
    rfl
  right_inv t y := L.map_right (x := (t, y))
  reg_G := L.reverse_area.diag_reg.prod L.reverse_axial.diag_reg
  error_G _ hx := (L.reverse_error_area.diag_first hx).prod (L.reverse_error_axial.diag_first hx)
  intertwine t y := L.intertwine (x := (t, y)) h

end Lift

theorem Prep.realize (h : Prep p b d c P σ M) :
    ∃ q : Program m, Works q p.N σ M ∧ q.cmd = c ∧ q.d = rapid p d := by
  obtain ⟨L⟩ := exists_lift h.fits h.smooth h.origin h.even
  exact ⟨_, L.works h, rfl, rfl⟩

end HarmonicTransfer.Meridian.Avg

end

end OAI.MathematicalPhysics.NavierStokes
