module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Through
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc

/-!
# Stress moments

* Carrying transverse-divergence witnesses through the fold
* Weak estimates during play
* Putting it together: launch and weak estimates on going down one step
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set Filter
open scoped FastCol FastNormed FastMatrix Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Carrying transverse-divergence witnesses

See `Negative`. To carry small witnesses on going to a deeper
page, strip their constant and first horizontal orders. Use
planarity to see the same impulse variation is obtained. After
squeezing the parameter, get r^(-4) on the horizontal contributions,
r^(-2) axial. Fold change of variables is easy in horizontal
directions, with the covector matrix depending only on longitude.
-/

namespace Spool

variable {e : EvalParams} {M : ℝ} {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

/-- Remove the constant and the horizontal part at degree one. -/
def trim (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (z : 𝓡) (q : AsymptoticVector3) :=
  f z q - f 0 q - z • inj2 (hor (dcoeff (fun z => f z q) 1))

variable {z : 𝓡}

namespace Pad

lemma bdisc (hf : Pad e M f) (q) : BDisc (fun z => f z q) M :=
  (hf.disc q).bdisc fun _ hz => (hf.band hz).bound q

lemma cdr (hf : Pad e M f) (hz : ‖z‖ < 1) (q) : CDR (f z) univ q :=
  ((hf.band hz).reg.regAt univ_mem).cdr

lemma smul (hf : Pad e M f) {a : 𝓡 → 𝓡} (ha : Disc a)
    (hb : ∀ z, ‖z‖ < 1 → ‖a z‖ ≤ 1) : Pad e M (fun z q => a z • f z q) where
  band hz := (hf.band hz).smul_le (hb _ hz)
  tube hz := InTube.of_zero fun q hq => by rw [(hf.tube hz).eq_zero hq, smul_zero]
  disc q := ha.smul (hf.disc q)

lemma trimmed (hf : Pad e M f) : Pad e M (trim f) := by
  let L := inj2.comp hor
  have hd := Band.dcoeff (fun _ => hf.band) hf.disc 1
  exact (hf.sub hf.freeze).sub ((Pad.const (hd.map L fun q =>
    (norm_inj2 _).trans_le ((norm_hor_le _).trans (hd.bound q)))
    (InTube.of_zero fun q hq => by
      rw [(InTube.dcoeff (fun _ => hf.tube) 1).eq_zero hq, map_zero]))
    |>.smul Disc.id fun _ hz => hz.le)

lemma disc_dirDerivWithin (hf : Pad e M f) (i q) :
    Disc (fun z => dirDerivWithin univ (asymptoticUnitVec i) (f z) q) :=
  Band.disc_dirDerivWithin (fun _ => hf.band) hf.disc _ _

lemma dirDerivWithin_trim (hf : Pad e M f) (hz : ‖z‖ < 1) (d q) :
    dirDerivWithin univ d (trim f z) q = trim (fun w => dirDerivWithin univ d (f w)) z q := by
  let L := z • inj2.comp hor
  let u := fun q => dcoeff (fun z => f z q) 1
  have du : RegularAt u q :=
    ((Band.dcoeff (fun _ => hf.band) hf.disc 1).reg.regAt univ_mem)
  have d0 : CDR (f 0) univ q := hf.cdr (by simp) q
  have dz := hf.cdr hz q
  change dirDerivWithin univ d (fun x => (f z x - f 0 x) - L (u x)) q = _
  rw [((hf.sub hf.freeze).cdr hz q).dirDerivWithin_sub (du.clm L).cdr,
    dz.dirDerivWithin_sub d0, du.cdr.dirDerivWithin_clm]
  unfold u
  rw [Band.dirDerivWithin_dcoeff (fun _ => hf.band) hf.disc]
  rfl

end Pad

lemma trim_add (z q) (hf : Disc (fun z => f z q))
    (hg : Disc (fun z => g z q)) :
    trim (fun z q => f z q + g z q) z q = trim f z q + trim g z q := by
  unfold trim
  rw [hf.dcoeff_add hg, map_add, map_add, smul_add]
  rw [add_sub_add_comm, add_sub_add_comm]

variable {δ : ℝ} {s : 𝓡 → Spool}

lemma Launch.trim_N (h : Launch e δ s) (b z q) :
    trim (fun z => (s z).w.N b - (s 0).w.N b) z q =
    (s z).w.N b q - (s 0).w.N b q := by
  let u := fun z => (s z).w.N b q
  have hu : Disc (fun z => u z - u 0) := (h.plot.1.N b q).sub (Disc.const _)
  have d (i : Fin 3) (hi : i ≠ 2) :
      dcoeff (fun z => u z - u 0) 1 i = 0 := by
    let L : AsymptoticVector3 →L[𝓡] 𝓡 := .proj i
    change L (dcoeff (fun z => u z - u 0) 1) = 0
    rw [← hu.dcoeff_map, dcoeff_one]
    change deriv (fun z => u z i - u 0 i) 0 = 0
    rw [deriv_sub_const]
    exact h.planar.tangent ⟨b, q, .n, i⟩ hi
  have dh : hor (dcoeff (fun z => u z - u 0) 1) = 0 := by
    funext i
    fin_cases i
    · exact d 0 (by decide)
    · exact d 1 (by decide)
  unfold trim
  simp only [Pi.sub_apply]
  rw [dh, map_zero, smul_zero, sub_zero, sub_self, sub_zero]

lemma Launch.trim_witness (h : Launch e δ s) (b) {k : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hf : Pad e M f) (hg : Pad e M g) (hk : Pad e M k)
    (hw : ∀ z, ‖z‖ < 1 → ∀ q, ((s z).w.N b - (s 0).w.N b) q =
      f z q + dirDerivWithin univ (asymptoticUnitVec 0)
        (g z) q + dirDerivWithin univ (asymptoticUnitVec 1) (k z) q)
    (hz : ‖z‖ < 1) (q) :
    (s z).w.N b q - (s 0).w.N b q =
      trim f z q + dirDerivWithin univ (asymptoticUnitVec 0)
        (trim g z) q + dirDerivWithin univ (asymptoticUnitVec 1) (trim k z) q := by
  rw [← h.trim_N, hg.dirDerivWithin_trim hz, hk.dirDerivWithin_trim hz,
    ← trim_add z q (hf.disc q) (hg.disc_dirDerivWithin 0 q)]
  rw [← trim_add (f := fun z q => f z q + dirDerivWithin univ (asymptoticUnitVec 0) (g z) q) z q
    ((hf.disc q).add (hg.disc_dirDerivWithin 0 q)) (hk.disc_dirDerivWithin 1 q)]
  unfold trim
  dsimp only
  rw [hw z hz, hw 0 (by simp), dcoeff_congr (fun _ h => hw _ h q)]

lemma Pad.trim_bounds (hf : Pad e M f) (hz : ‖z‖ < 1) (q) :
    ‖trim f z q‖ ≤ ‖z‖ * M ∧ ‖hor (trim f z q)‖ ≤ ‖z‖ ^ 2 * M := by
  constructor
  · have k := (hf.trimmed.bdisc q).norm_sub_le hz (y := 0) (by simp)
    have w : trim f 0 q = 0 := by rw [trim, sub_self, zero_smul, sub_zero]
    rwa [w, sub_zero, sub_zero] at k
  · have k := (hf.bdisc q).norm_sub_sub_deriv_le hz (y := 0) (by simp)
    rw [sub_zero, ← dcoeff_one] at k
    rw [trim, map_sub, map_smul, hor_inj2, ← map_smul, ← map_sub]
    exact (norm_hor_le _).trans k

end Spool

/-! ### Horizontal derivatives -/

namespace Pass

variable {p : Pass} {e e' : EvalParams}
  {f : AsymptoticVector3 → AsymptoticVector3} {v : AsymptoticVector3} {A : ℝ}

lemma Along.dirDerivWithin_load (hp : p.Along e e')
    (hb : Band e.R⁻¹ f A) (hs : InTube f (3 / 4))
    (hv : v 2 = 0) (y) :
    dirDerivWithin univ v (fun q => p.h • p.load f q) y =
      p.load (dirDerivWithin univ v f) y := by
  have hl := hp.load_band hb hs
  rw [(hl.reg.regAt univ_mem).cdr.dirDerivWithin_const_smul]
  by_cases hy : y ∈ Fold.Sat p.E (tube (4 / 5))
  · obtain ⟨q, hq, k⟩ := hy
    rw [hp.ok.load_same (hb.cd v).repeats (mem_of_mem_nhds (tube_expanded hq)) k,
      ← (hl.cd v).repeats.on_same k]
    have he : p.load f ∘ p.E =ᶠ[𝓝 q] f :=
      mem_of_superset (tube_expanded hq) fun _ hx => hp.ok.load_at hb.repeats hx
    have d := jacobianWithin_congr he
    rw [jacobianWithin_comp (hl.reg.regAt univ_mem).diff (hp.ok.diff q)] at d
    symm
    rw [← jacobianWithin_mulVec, ← d, ← Matrix.mulVec_mulVec, hp.ok.jac_transverse _ hv,
      Matrix.mulVec_smul, jacobianWithin_mulVec]
  · rw [(hp.ok.off (hs.cd v) hy).self_of_nhds,
      dirDerivWithin_congr_near (hp.ok.off hs hy), dirDerivWithin_const, smul_zero]

lemma OK.dirDerivWithin_wrap (hp : p.OK e)
    (hb : Band e.R⁻¹ f A) (hv : v 2 = 0) :
    dirDerivWithin univ v (p.wrap f) = p.wrap (dirDerivWithin univ v f) := by
  funext q
  let L := ((p.cov q).mulVecLin).toContinuousLinearMap
  have he : (fun z : 𝓡 => p.wrap f (q + z • v)) = fun z => L (f (q + z • v)) := by
    funext z
    have k : (q + z • v) 2 = q 2 := by
      rw [Pi.add_apply, Pi.smul_apply, hv, smul_zero, add_zero]
    rw [wrap, hp.cov_congr k]
    rfl
  have k := L.hasFDerivAt.comp_hasDerivAt (0 : 𝓡)
    (hasDerivAt_dirDerivWithin_line (hb.reg.regAt (x := q) univ_mem).diff v)
  have dv := hasDerivAt_dirDerivWithin_line (((hp.wrap_band hb).reg.regAt (x := q) univ_mem).diff) v
  rw [he] at dv
  exact dv.unique k

lemma asymptoticUnitVec_transverse {i : Fin 3} (hi : i ≠ 2) : asymptoticUnitVec i 2 = 0 := by
  change (Pi.single i 1 : AsymptoticVector3) 2 = 0
  rw [Pi.single_eq_of_ne hi.symm]

lemma transverse_div
    (q) (hb : RegularAt f q) (hz : ∀ q, f q 2 = 0) :
    cdiv univ f q = dirDerivWithin univ (asymptoticUnitVec 0) f q 0 +
      dirDerivWithin univ (asymptoticUnitVec 1) f q 1 := by
  rw [cdiv, Fin.sum_univ_three, ← hb.cdr.dirDerivWithin_apply 2,
    funext hz, dirDerivWithin_const, add_zero]

lemma Along.div_load (hp : p.Along e e')
    (hb : Band e.R⁻¹ f A) (hs : InTube f (3 / 4))
    (hz : ∀ q, f q 2 = 0) (hd : cdiv univ f = 0) :
    cdiv univ (fun q => p.h • p.load f q) = 0 := by
  have hw (q) : (p.h • p.load f q) 2 = 0 := by
    rcases p.sample q with k | ⟨q, k⟩
    · rw [k, smul_zero]; rfl
    · rw [k, Pi.smul_apply, hz, smul_zero]
  funext q
  rw [transverse_div q (((hp.load_band hb hs).smul_le hp.ok.slim).reg.regAt univ_mem) hw,
    hp.dirDerivWithin_load hb hs (asymptoticUnitVec_transverse (i := 0) (by decide)),
    hp.dirDerivWithin_load hb hs (asymptoticUnitVec_transverse (i := 1) (by decide))]
  rcases p.sample q with k | ⟨x, k⟩
  · rw [k, k, Pi.zero_apply, zero_add]; rfl
  · rw [k, k, ← transverse_div x (hb.reg.regAt univ_mem) hz, hd]
    rfl

lemma Along.force_div (hp : p.Along e e') {δ : ℝ} {s : Spool}
    (h : s.Fit e δ) (b)
    (hd : cdiv univ (fun q => s.F.a b q • s.F.W b q) = 0) :
    cdiv univ (fun q => (s.carried p).F.a b q • (s.carried p).F.W b q) = 0 := by
  let f := fun q => s.F.a b q • s.F.W b q
  have he : (fun q => (s.carried p).F.a b q • (s.carried p).F.W b q) =
      fun q => p.h • p.load f q := by
    funext q
    change p.load (fun q => p.h * s.F.a b q) q • p.load (s.F.W b) q = _
    rcases p.sample q with k | ⟨x, k⟩
    · rw [k, k, k, zero_smul, smul_zero]
    · rw [k, k, k, mul_smul]
  rw [he]
  unfold f
  exact hp.div_load ((h.force.ba b).smul (h.force.bW b))
    (InTube.of_zero fun q hq => by rw [(h.force.supp b).eq_zero hq, zero_smul])
    (fun q => by rw [Pi.smul_apply, h.transverse, smul_zero]) hd

end Pass

/-! ### Trimming then sending -/

namespace Spool

def send (p : Pass) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (z : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  p.load (p.wrap (trim f (p.squeeze * z)))

variable {p : Pass} {e e' : EvalParams}
    {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {K δ : ℝ}

lemma send_pad (hp : p.Along e e') (hf : Pad e (K * δ ^ 3) f)
    (hk : 0 ≤ K) (hd : 0 < δ) :
    Pad e' (K * (δ * p.factor⁻¹) ^ 3) (send p f) where
  tube _ := hp.ok.load_inTube _
  disc := p.load_disc fun x => (Disc.const _).mulVec
    ((hf.trimmed.disc x).compose_open ((Disc.const p.squeeze).mul Disc.id) (fun _ => hp.ok.shrink))
  band {z} hz := by
    have h := hp.ok.shrink hz
    refine hp.load_band ((hp.ok.wrap_band (hf.trimmed.band h)).rebind fun x => ?_)
      (p.wrap_supp ((hf.trimmed.tube h).mono Pass.half_wide))
    obtain ⟨ha, hb⟩ := hf.trim_bounds h x
    rw [norm_mul, p.norm_squeeze] at ha hb
    have := hp.ok.ge
    exact (hp.ok.cov_bound _ _).trans (by trop)

lemma dirDerivWithin_send (hp : p.Along e e') (hf : Pad e (K * δ ^ 3) f)
    {z : 𝓡} (hz : ‖z‖ < 1) {i : Fin 3} (hi : i ≠ 2) (q) :
    dirDerivWithin univ (asymptoticUnitVec i) (fun q => p.h • send p f z q) q =
      p.load (p.wrap (dirDerivWithin univ (asymptoticUnitVec i) (trim f (p.squeeze * z)))) q := by
  have h := hp.ok.shrink hz
  have hv := Pass.asymptoticUnitVec_transverse hi
  have hb := hf.trimmed.band h
  unfold send
  rw [hp.dirDerivWithin_load (hp.ok.wrap_band hb)
    (p.wrap_supp ((hf.trimmed.tube h).mono Pass.half_wide)) hv, hp.ok.dirDerivWithin_wrap hb hv]

public lemma Weak.carried {s : 𝓡 → Spool} (hw : Weak e δ K s)
    (hp : p.Along e e') (h : Launch e δ s) :
    Weak e' (δ * p.factor⁻¹) K (fun z => (s (p.squeeze * z)).carried p) where
  ample := hw.ample
  div hz b := hp.force_div (h.fit (hp.ok.shrink hz)) b (hw.div (hp.ok.shrink hz) b)
  neg b := by
    obtain ⟨f, g, k, hf, hg, hk, we⟩ := hw.neg b
    have ht := (h.fit (z := 0) (by simp)).pos
    have hs := zero_le_one.trans hw.ample
    refine ⟨_, _, _, send_pad hp hf hs ht,
      (send_pad hp hg hs ht).smul (Disc.const p.h) (fun _ _ => hp.ok.slim),
      (send_pad hp hk hs ht).smul (Disc.const p.h) (fun _ _ => hp.ok.slim),
      fun z hz q => ?_⟩
    dsimp only
    rw [Pi.sub_apply, mul_zero, dirDerivWithin_send (i := 0) hp hg hz (by decide),
      dirDerivWithin_send (i := 1) hp hk hz (by decide)]
    dsimp only [Spool.carried]
    rw [State.carried_N, State.carried_N, send]
    rcases p.sample q with m | ⟨x, m⟩
    · simp only [m, sub_zero, add_zero]
    · simp only [m, Pass.wrap]
      rw [← Matrix.mulVec_sub, h.trim_witness b hf hg hk we (hp.ok.shrink hz),
        Matrix.mulVec_add, Matrix.mulVec_add]

end Spool

/-!
## Weak estimates during play

Here we preserve the smallness (scale δ³ rather than δ²)
of positive-degree impulse modulo transverse divergence.
Spatial integration by parts uses the divergence-free weight.
-/

namespace Spool

namespace Negative

variable {e : EvalParams} {M : ℝ} {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

lemma freeze (hf : Negative e M f) : Negative e M (fun _ => f 0) :=
  let ⟨_, _, _, a, b, c, d⟩ := hf
  ⟨_, _, _, a.freeze, b.freeze, c.freeze, fun _ _ => d 0 (by simp)⟩

lemma sub (hf : Negative e M f) (hg : Negative e M g) :
    Negative e M (fun z => f z - g z) := by
  obtain ⟨_, _, _, a, b, c, d⟩ := hf
  obtain ⟨_, _, _, a', b', c', d'⟩ := hg
  refine ⟨_, _, _, a.sub a', b.sub b', c.sub c', fun z hz q => ?_⟩
  dsimp only
  rw [Pi.sub_apply, d z hz, d' z hz, (b.cdr hz q).dirDerivWithin_sub (b'.cdr hz q),
    (c.cdr hz q).dirDerivWithin_sub (c'.cdr hz q), add_sub_add_comm, add_sub_add_comm]

end Negative

namespace Flux

/-! ### Divergence identity -/

variable (B : AsymptoticVector3 → AsymptoticVector3)
  (A : AsymptoticVector3 → AsymptoticMatrix3) (D : AsymptoticVector3 → AsymptoticVector3)

/-- Optionally differentiate A. -/
def matrix (A : AsymptoticVector3 → AsymptoticMatrix3)
    (i : Fin 3) : Bool → AsymptoticVector3 → AsymptoticMatrix3
  | false => A
  | true => dirDerivWithin univ (asymptoticUnitVec i) A

/-- i-th flux (false) or payment (true); scaled by the
spatially constant c. -/
def item (c : 𝓡) (i : Fin 3) (pay : Bool) (x : AsymptoticVector3) :=
  c • (B x i • ((matrix A i pay x)ᵀ *ᵥ D x))

lemma split (w : AsymptoticVector3) (h : w 2 = 0) :
    w 0 • asymptoticUnitVec 0 + w 1 • asymptoticUnitVec 1 = w := by
  simpa [Fin.sum_univ_three, h] using sum_smul_asymptoticUnitVec w

lemma balance (c : 𝓡) (x) (hb : RegularAt B x) (ha : RegularAt A x) (hd : RegularAt D x)
    (hz : ∀ x, B x 2 = 0) (hm : cdiv univ B = 0) :
    c • ((A x)ᵀ *ᵥ dirDerivWithin univ (B x) D x) =
      (dirDerivWithin univ (asymptoticUnitVec 0) (item B A D c 0 false) x - item B A D c 0 true x)
      + (dirDerivWithin univ (asymptoticUnitVec 1)
        (item B A D c 1 false) x - item B A D c 1 true x) := by
  have hi (i : Fin 3) :
      dirDerivWithin univ (asymptoticUnitVec i) (item B A D c i false) x - item B A D c i true x =
      c • (dirDerivWithin univ (asymptoticUnitVec i) B x i • ((A x)ᵀ *ᵥ D x) +
        (A x)ᵀ *ᵥ dirDerivWithin univ (B x i • asymptoticUnitVec i) D x) := by
    unfold item
    simp only [matrix]
    have u := hb.apply i
    have v := ha.transpose.mulVec hd
    rw [(u.smul v).cdr.dirDerivWithin_const_smul,
      u.cdr.dirDerivWithin_smul v.cdr, hb.cdr.dirDerivWithin_apply,
      ha.transpose.cdr.dirDerivWithin_mulVec hd.cdr, ha.cdr.dirDerivWithin_transpose,
      dirDerivWithin_smul_dir, Matrix.mulVec_smul, ← smul_sub,
      smul_add (B x i), add_sub_assoc, add_sub_cancel_left]
  have hv := congrFun hm x
  rw [Pass.transverse_div x hb hz, Pi.zero_apply] at hv
  rw [hi, hi, ← smul_add, add_add_add_comm, ← add_smul, hv, zero_smul, zero_add,
    ← Matrix.mulVec_add, ← dirDerivWithin_add_dir, split _ (hz x)]

end Flux

namespace Flux

/-! ### Estimates and accumulation on one play -/

structure Play where
  e : EvalParams
  δ : ℝ
  K : ℝ
  T : Tape
  u : 𝓡
  b : Bool
  s : 𝓡 → Spool
  weak : Weak e δ K s
  plot : Plot s
  fit {z} : ‖z‖ < 1 → (s z).Fit e δ
  ok : T.OK e
  physical : T.Physical e
  clock : ‖u‖ ≤ 1

namespace Play

variable (p : Play)

def w (z : 𝓡) (q : Slot) := ((p.s z).during p.T p.e p.u q).w
def slope (z : 𝓡) := p.T.slope p.e (p.s z).F p.u (p.w z)

def B (z : 𝓡) (x : AsymptoticVector3) := (p.s z).F.a p.b x • (p.s z).F.W p.b x
def A (z : 𝓡) (q : Slot) := (p.T.scene q).J (p.w z q) p.b
def D (z : 𝓡) (q : Slot) := (p.T.scene q).dir (p.w z q) (p.s z).F p.b
def c (q : Slot) := (p.u * p.T.gain q.1) * (p.T.scene q).gate

def term (z : 𝓡) (q : Slot) := item (p.B z) (p.A z q) (p.D z q) (p.c q)

variable {z : 𝓡} {q : Slot}

def tiny := p.e.L⁻¹ ^ 64 * p.e.R⁻¹ ^ 3
def cost := p.e.L ^ 2 * (p.e.R * p.δ)
def small := p.K * p.δ ^ 3

lemma pos : 0 ≤ p.small :=
  mul_nonneg (zero_le_one.trans p.weak.ample)
    (pow_nonneg (p.fit (z := 0) (by simp)).pos.le _)

lemma budget : p.tiny * (p.cost * 1) ≤ p.small := by
  unfold tiny cost small
  trop [p.e.one_lt, p.e.R_pos, (p.fit (z := 0) (by simp)).floor, p.weak.ample]

lemma bB (hz : ‖z‖ < 1) :
    Band p.e.R⁻¹ (p.B z) p.tiny :=
  ((((p.fit hz).force.ba p.b).rebind ((p.fit hz).tiny p.b)).smul
    ((p.fit hz).force.bW p.b)).weaken (by rw [mul_one]; rfl)

lemma supp (hz : ‖z‖ < 1) (q i j) : InTube (p.term z q i j) (1 / 2) := by
  refine InTube.of_zero fun x hx => ?_
  unfold term item B
  rw [((p.fit hz).supp_a _).eq_zero hx, zero_smul, Pi.zero_apply, zero_smul, smul_zero]

lemma sol (hz : ‖z‖ < 1) : p.T.Run p.e true (p.s z).F (p.s z).w p.u :=
  ((p.fit hz).runSetup p.ok p.physical p.clock)

variable [NearlyInternal.ColKernelTheory]

lemma stays (hz : ‖z‖ < 1) (hq : q ∈ p.T.slots) :
    Fit p.e p.δ ⟨p.w z q, (p.s z).F⟩ :=
  (p.fit hz).during p.ok p.physical p.clock (p.T.slots_subset_times hq)

lemma bD (hz : ‖z‖ < 1) (hq : q ∈ p.T.slots) :
    Band p.e.R⁻¹ (p.D z q) 1 :=
  (p.ok.scene hq).bDir (p.stays hz hq).state (p.fit hz).force p.b

lemma bA (hz : ‖z‖ < 1) (hq : q ∈ p.T.slots) :
    Band p.e.R⁻¹ (p.A z q) p.e.L :=
  (p.ok.scene hq).bJ (p.stays hz hq).state p.b

lemma matrix_band (hz : ‖z‖ < 1) (hq : q ∈ p.T.slots) (i j) :
    Band p.e.R⁻¹ (matrix (p.A z q) i j) p.cost := by
  have h := p.stays hz hq
  have hr : 1 ≤ p.e.R * p.δ := by trop [p.e.R_pos, h.floor]
  cases j
  · exact (p.bA hz hq).weaken (by unfold cost; trop [p.e.one_lt, p.e.R_pos, h.pos, hr])
  · exact (p.ok.scene hq).bJ_dirDerivWithin h.state p.b
      (fun _ => (h.x _ _).trans (by trop [p.e.one_lt, h.pos, h.small]))
      (fun _ => (h.dx _ _).trans (by trop [p.e.one_lt, h.pos])) hr i

lemma band (hz : ‖z‖ < 1) (hq : q ∈ p.T.slots) (i j) :
    Band p.e.R⁻¹ (p.term z q i j) p.small := by
  have hc : ‖p.c q‖ ≤ 1 := by
    unfold c
    rw [norm_mul, norm_mul]
    trop [p.clock, p.ok.bound hq.1, (p.ok.scene hq).gate_le]
  exact ((((p.bB hz).apply i).smul
    ((p.matrix_band hz hq i j).transpose.mulVec (p.bD hz hq))).weaken p.budget).smul_le hc

lemma slope_eq (hz : ‖z‖ < 1) (hq : q ∈ p.T.slots) (x) :
    (p.slope z q).N p.b x =
      (dirDerivWithin univ (asymptoticUnitVec 0) (p.term z q 0 false) x - p.term z q 0 true x)
      + (dirDerivWithin univ (asymptoticUnitVec 1) (p.term z q 1 false) x - p.term z q 1 true x) := by
  have hb (x) : p.B z x 2 = 0 := by
    rw [B, Pi.smul_apply, (p.fit hz).transverse, smul_zero]
  unfold term
  rw [← balance _ _ _ _ _ ((p.bB hz).reg.regAt univ_mem)
    ((p.bA hz hq).reg.regAt univ_mem) ((p.bD hz hq).reg.regAt univ_mem)
    hb (p.weak.div hz p.b), B, dirDerivWithin_smul_dir, Matrix.mulVec_smul, c, mul_smul]
  rfl

lemma ni (hz : ‖z‖ < 1) (i j) :
    NearlyInternalOn (fun qx : Slot × AsymptoticVector3 => p.term z qx.1 i j qx.2)
      (p.T.slots ×ˢ univ) := by
  let S := p.T.slots ×ˢ (univ : Set AsymptoticVector3)
  have l : Scene.LabNI p.e p.T.scene (p.w z) p.T.slots :=
    ⟨p.ok.ni_scene, (p.sol hz).valid.ni.comp NearlyInternalOn.id p.T.slots_subset_times,
      p.ok.scene, fun hq => (p.stays hz hq).state⟩
  have hd : NearlyInternalOn (fun x => p.D z x.1 x.2) S :=
    l.ni_dir (.const (p.fit hz).force) (fun _ _ => (p.fit hz).force) p.b
  have ha : NearlyInternalOn (fun x => p.A z x.1 x.2) S := l.ni_J p.b
  have hm : NearlyInternalOn (fun x => matrix (p.A z x.1) i j x.2) S := by
    cases j
    · exact ha
    · exact Band.ni_dirDerivWithin (fun _ hq => p.bA hz hq) ha _
  have hb : NearlyInternalOn (fun x => p.B z x.2) S :=
    (p.bB hz).ni.comp NearlyInternalOn.id.snd (mapsTo_univ _ _)
  have hc : NearlyInternalOn (fun x => p.c x.1) S :=
    ((NearlyInternalOn.const p.u).mul
      (p.ok.ni_gain.comp NearlyInternalOn.id.fst.fst (fun _ h => h.1.1))).mul
      (l.scene.gate.comp NearlyInternalOn.id.fst (fun _ h => h.1))
  exact hc.smul ((hb.apply i).smul (hm.transpose.mulVec hd))

lemma bdisc (hq : q ∈ p.T.slots) (i j x) :
    BDisc (fun z => p.term z q i j x) p.small := by
  have l : Scene.LabPlot p.e (fun _ => p.T.scene q) (fun z => p.w z q) :=
    ⟨.const .., ⟨fun hz => (p.stays hz hq).state,
      (p.plot.during (fun _ => p.fit) p.ok p.physical p.clock
        (p.T.slots_subset_times hq)).1⟩, fun _ => p.ok.scene hq⟩
  have f : Force.Disk p.e (fun z => (p.s z).F) := ⟨fun hz => (p.fit hz).force, p.plot.2⟩
  have hd : Disc (fun z => p.D z q x) := l.disc_dir f p.b x
  have ha (y) : Disc (fun z => p.A z q y) := l.disc_J p.b y
  have hm : Disc (fun z => matrix (p.A z q) i j x) := by
    cases j
    · exact ha x
    · exact Band.disc_dirDerivWithin (fun _ hz => p.bA hz hq) ha _ x
  have hb : Disc (fun z => p.B z x) :=
    (p.plot.2.a p.b x).smul (p.plot.2.W p.b x)
  refine Disc.bdisc ?_ (fun _ hz => (p.band hz hq i j).bound x)
  exact (Disc.const _).smul ((hb.apply i).smul (hm.transpose.mulVec hd))

/-- The small witnesses. -/
def acc (q : Slot) (i : Fin 3) (j : Bool) (z : 𝓡) (x : AsymptoticVector3) :=
  p.T.integral (fun r => p.term z r i j x) q

lemma pad (hq : q ∈ p.T.times) (i j) : Pad p.e p.small (p.acc q i j) where
  band hz := Tape.band_integral p.ok.small (inv_pos.mpr p.e.R_pos) p.pos
    (fun _ hr => p.band hz hr i j) (p.ni hz i j) hq
  tube hz := Tape.supp_integral p.ok.small (fun _ _ => p.supp hz _ i j) hq
  disc x := (Tape.bdisc_integral p.ok.small p.pos (fun _ hr => p.bdisc hr i j x)
    (fun _ hz => (p.ni hz i j).holdRight (mem_univ x)) hq).disc

def changeField (q : Slot) (z : 𝓡) :=
  (p.w z q).N p.b - (p.s z).w.N p.b

lemma accounts (hq : q ∈ p.T.times) (hz : ‖z‖ < 1) (x) :
    p.changeField q z x =
      (dirDerivWithin univ (asymptoticUnitVec 0) (p.acc q 0 false z) x - p.acc q 0 true z x)
      + (dirDerivWithin univ (asymptoticUnitVec 1) (p.acc q 1 false z) x - p.acc q 1 true z x) := by
  have tr : p.T.Trace (p.s z).w (p.w z) (p.slope z) := (p.sol hz).trace
  let F i r := dirDerivWithin univ (asymptoticUnitVec i) (p.term z r i false) x
  let G i r := p.term z r i true x
  have hF (i) : NearlyInternalOn (F i) p.T.slots :=
    (Band.ni_dirDerivWithin (fun _ hr => p.band hz hr i false)
      (p.ni hz i false) (asymptoticUnitVec i)).holdRight (mem_univ x)
  have hG (i) : NearlyInternalOn (G i) p.T.slots := (p.ni hz i true).holdRight (mem_univ x)
  have l := Tape.functional (Y := AsymptoticVector3) p.ok.small hq
  have hi (i) :
      dirDerivWithin univ (asymptoticUnitVec i) (p.acc q i false z) x - p.acc q i true z x =
      p.T.integral (fun r => F i r - G i r) q := by
    rw [l.sub (hF i) (hG i)]
    exact congrArg (· - _) (Tape.dirDerivWithin_integral p.ok.small
      (fun _ hr => p.band hz hr i false) (p.ni hz i false) hq (asymptoticUnitVec i) x)
  have n (i) := (hF i).sub (hG i)
  rw [changeField, Pi.sub_apply,
    (tr.impulse (p.sol hz).valid.ni p.b x).value p.ok.small hq, tr.zero,
    add_sub_cancel_left, hi, hi, ← l.add (n 0) (n 1)]
  exact l.congr (fun _ hr => p.slope_eq hz hr x)

lemma paid (hq : q ∈ p.T.times) : Negative p.e p.small (p.changeField q) := by
  have a := (p.pad hq 0 true).smul (Disc.const (-1)) (fun _ _ => by simp)
  have r := a.sub (p.pad hq 1 true)
  refine ⟨_, _, _, r, p.pad hq 0 false, p.pad hq 1 false, fun z hz x => ?_⟩
  rw [p.accounts hq hz, neg_one_smul]
  abel

lemma record (hq : q ∈ p.T.times) :
    Negative p.e p.small (fun z => (p.w z q).N p.b - (p.w 0 q).N p.b) := by
  have he :
      (fun z => (p.w z q).N p.b - (p.w 0 q).N p.b) =
      fun z => ((p.s z).w.N p.b - (p.s 0).w.N p.b) -
        (p.changeField q 0 - p.changeField q z) := by
    funext z
    unfold changeField
    abel
  rw [he]
  exact (p.weak.neg p.b).sub ((p.paid hq).freeze.sub (p.paid hq))

end Play
end Flux

public lemma Weak.during [NearlyInternal.ColKernelTheory] {e : EvalParams} {δ K : ℝ} {f : 𝓡 → Spool}
    {T : Tape} {u : 𝓡} {q : Slot}
    (hw : Weak e δ K f) (hp : Plot f) (hf : ∀ z, ‖z‖ < 1 → (f z).Fit e δ)
    (ht : T.OK e) (h : T.Physical e) (hu : ‖u‖ ≤ 1) (hq : q ∈ T.times) :
    Weak e δ K (fun z => (f z).during T e u q) where
  ample := hw.ample
  div hz := hw.div hz
  neg b :=
    let p : Flux.Play := ⟨e, δ, K, T, u, b, f, hw, hp, fun hz => hf _ hz, ht, h, hu⟩
    p.record hq

end Spool

/-! ## Going down the skein -/

public section
variable [NearlyInternal.ColKernelTheory] {u : 𝓡} {δ K : ℝ} {f : 𝓡 → Spool}

lemma Page.OK.weak_correct {e : EvalParams} {P : Page}
    (h : P.OK e) (hc : P.reader.Fits P.correction)
    (hu : ‖u‖ ≤ 1) (hf : Spool.Launch e δ f) (hw : Spool.Weak e δ K f) :
    Spool.Weak e δ K (fun z => P.correct (f z) e u) :=
  hw.during hf.plot (fun _ => hf.fit) (h.ok.tape_ok hc) (h.tape_phys rfl hc) hu (Tape.end_mem _)

namespace Skein
namespace OK

variable {r : Skein} {e : ℕ → EvalParams} {i : ℕ}
  (h : r.OK e) (hu : ‖u‖ ≤ 1)
include h hu

lemma step_plot (hi : i < r.top) (hf : Spool.Plot f)
    (hs : ∀ z, ‖z‖ < 1 → (f z).Fit (e (i + 1)) δ) :
    Spool.Plot (fun z => r.advance e u i (f z)) :=
  ((h.page hi).plot_correct hf hs hu (h.correction hi)).carried
    (fun _ hz => (h.page hi).correct (hs _ hz) hu (h.correction hi)) (h.above hi).ok

lemma step_launch (hi : i < r.top) (hf : Spool.Launch (e (i + 1)) δ f)
    (hw : Spool.Weak (e (i + 1)) δ K f) :
    let g := fun z => r.advance e u i (f (r.pass.squeeze * z))
    Spool.Launch (e i) (δ * r.pass.factor⁻¹) g ∧
      Spool.Weak (e i) (δ * r.pass.factor⁻¹) K g :=
  have good := (h.peel hi (h.page hi) (h.correction hi) hu hf).1
  have weak := (h.page hi).weak_correct (h.correction hi) hu hf hw
  ⟨good.carried (h.above hi).along, weak.carried (h.above hi).along good⟩

end OK
end Skein
end

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
