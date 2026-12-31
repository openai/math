module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.PairOfPolynomialPrograms
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CaptureActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReferenceCore.ReferenceCoreTrack
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Proof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Main
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ConeBarrierTestAndPolynomialFamily
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Projection

/-!
# Common degree and price

A diagonal argument on scales. At any scale we can choose the disk and neck
programs **through the ordinary-scale stages** so that they'll be reusable
at any lesser scale. This is enough to get an absolute degree and price.
The very-long-time play itself doesn't have to project.
-/

open OAI.Analysis.AsymptoticField.ChangeOfScale OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open scoped Zoom

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Asymptotic.Zoom Meridian Meridian.Disk MovingLoop
open scoped FastNormed FastCol FastAv

namespace Meridian.Disk.Guard

/-!
## Effective prescriptions

An effective polynomial target decorated with a barrier and top command.
Also the leading sign for near-identity strain. These project to lesser
scales.
-/

section
variable {b : ℕ}

section

variable [Scale]

structure Wish (Z : Bin b 𝓡) (c h s σ : 𝓡) (M : 𝓡 → PolyB b 𝓡) : Prop where
  target : Avg.Target M σ
  top (t) : M t (Fin.last b) = (s * h ^ 2) • Z
  guard (t) : barrier c h ((-s) • M t)

def Ray (b : ℕ) (ε : ℝ) (c : 𝓡) :=
  ∀ d : 𝓡, 0 < d → |d - 1| < fixed ε → Fat (-(zon 𝓡 b).eval (c / d, d))

end

variable [Zoom]
variable {P : ↑z[PolyB b 𝓡]} {P' : ↓z[PolyB b 𝓡]}

variable {c h : ↑z[𝓡]} {c' h' : ↓z[𝓡]}

private lemma descend_barrier (hc : c ↡ c') (hh : h ↡ h')
    (pc : c' ≠ 0) (ph : h' ≠ 0) (hp : P ↡ P') (w : ↑z[barrier c h P]) :
    ↓z[barrier c' h' P'] := by
  intro a' z' pn hl pz e
  obtain ⟨a, ha, pa⟩ : ∃ a : ↑z[𝓡], a ↡ a' ∧ 0 ≤ a := by
    refine ⟨_, ?_, le_max_left 0 (Zoom.raise _ a')⟩
    simpa [pn] using Zoom.Rel.zero.max (Zoom.rel_raise ↑z[𝓡] a')
  have l := ((hh.inv ph).pow 2).add (ha.div hc pc)
  rw [← e] at l
  let z := ↑z[csqrt (h⁻¹ ^ 2 + a / c)]
  have hz : z ↡ z' := by
    simpa only [csqrt_sq_eq_abs, abs_of_pos pz] using l.csqrt
  have d := (((Zoom.Rel.ofNat 2).mul hc).mul hz).inv (by simp [pc, pz.ne'])
  have dc := ((copy_stream hp).cd (Zoom.Rel.one.prod d)).value (ha.prod hz)
  simp only [dirDerivWithin_univ] at dc
  exact descend_fat dc (w pa (ha.limited_iff.mpr hl) (hz.pos pz)
    ↑z[sq_csqrt (l.pos (pow_pos pz _)).le])

lemma descend_wish {Z : ↑z[Bin b 𝓡]} {s σ M Z' s' σ' M'}
    (w : ↑z[Wish Z c h s σ M])
    (hc : c ↡ c') (hh : h ↡ h') (pc : c' ≠ 0) (ph : h' ≠ 0)
    (hz : Z ↡ Z') (hs : s ↡ s') (hd : σ ↡ σ') (hm : Avg.Sends M M') :
    ↓z[Wish Z' c' h' s' σ' M'] := by
  refine @Wish.mk _ Zoom.wee _ _ _ _ _ _ (Avg.descend_target ↑z[w.target] hm hd) ?_ ?_
  · intro t
    apply (Copied.row (hm (Zoom.rel_raise _ t)) _).eq
    rw [↑z[w.top]]
    exact (hs.mul (hh.pow 2)).smul hz
  · intro t
    exact descend_barrier hc hh pc ph (hs.neg.smul (hm (Zoom.rel_raise _ t))) ↑z[w.guard _]

lemma descend_ray {ε : ℝ} (hc : c ↡ c') (w : ↑z[Ray b ε c]) : ↓z[Ray b ε c'] := by
  intro d p small
  have hr := Zoom.rel_raise ↑z[𝓡] d
  have hz : zon 𝓡 b ↡ zon 𝓡 b := ⟨_, ↑z[represents_zon b], ↓z[represents_zon b]⟩
  exact descend_fat ((Copied.bin hz).value ((hc.div hr p.ne').prod hr)).neg
    (w _ (hr.pos p) ((hr.sub .one).abs.lt (.fixed _) small))

end

section

/-! Fixing an amplification scheme reusable across scales. -/

structure Ink [Score] (ε : ℝ) where
  Z : Bin voice ℝ
  K : ℝ
  pos : 0 < K
  amplify [Scale] {c h s σ M} :
    Ray voice ε c → Fat h → Limited s →
    Wish (fun i => fixed (Z i)) c h s σ M →
      ∃ p, MovingLoop.Side s c h⁻¹ (h ^ 2) ε p M σ ∧
        ∀ t i, i.val ≠ 1 → |p.cmd t i| ≤ fixed K * (cmag (M t) + |s * h ^ 2|)

abbrev Ink.bin [Score] {ε : ℝ} (w : Ink ε) [Scale] : Bin voice 𝓡 :=
  fun i => fixed (w.Z i)

variable [Scale] {b : ℕ}

private theorem ray {c : 𝓡} (hc : Fat c) (h : Fat (-(zon 𝓡 b).eval (c, 1))) :
    ∀ᶠ d in aNhd 1, Fat (-(zon 𝓡 b).eval (c / d, d)) := by
  have l := hc.limited
  have z := limited_zon b
  have i := AvRegAt.id limited_one
  have p := (((AvRegAt.const (x := (1 : 𝓡)) l).div i fat_one.unit).prod i)
  have av : AvRegAt (fun d => -(zon 𝓡 b).eval (c / d, d)) 1 :=
    (AvRegAt.after Bin.avReg_eval ((AvRegAt.const z).prod p)).neg
  exact av.tendsto.eventually (Fat.eventually (by simpa using h))

private theorem smul_dirDerivWithin (P : PolyB b 𝓡) (s : 𝓡) (x d : Plane) :
    s * dirDerivWithin univ d P.stream x = fderiv 𝓡 (s • P : PolyB b 𝓡).stream x d := by
  have e : (s • P : PolyB b 𝓡).stream = fun x => s * P.stream x := by
    ext; simp [PolyB.stream, mul_left_comm]
  rw [e, dirDerivWithin_univ, fderiv_const_mul (P.diff_stream _)]
  rfl

lemma supply [Avg.UniformCost] [Score]
    (he : Even voice) (hb : 200 ≤ voice) {tol : ℝ} (ht : 0 < tol) :
    ∃ (ε : ℝ) (w : Ink ε) (S : Split voice),
      ε ≤ tol ∧ S.Z = w.bin ∧ Ray voice ε S.c := by
  obtain ⟨c, near⟩ := zon_split he hb
  obtain ⟨S, rfl, eq⟩ := of_aNhd near
  obtain ⟨e, pos, hray⟩ := (aNhd_basis _).eventually_iff.mp
    (ray S.hc (by rw [← eq]; exact S.signZ))
  obtain ⟨f, pos', hnear⟩ := (aNhd_basis _).eventually_iff.mp near
  obtain ⟨Z, K, hK, amp⟩ := Avg.guarded (by omega : 1 < voice) (lt_min ht (lt_min pos pos'))
  obtain ⟨S', c', eq'⟩ :=
    hnear (amp.1.trans_le (fixed_le.mpr (min_le_of_right_le (min_le_right ..))))
  refine ⟨_, ⟨Z, K, hK, ?_⟩, S', min_le_left tol (min e f), eq', c'.symm ▸ ?_⟩
  · intro _ c h s σ M ray hh ls wish
    obtain ⟨p, works, small, top, seam, cost⟩ := amp.2 wish.target
      (ls.mul (hh.pow 2).limited) wish.top ticks_int ticks_pos ticks_squared
    refine ⟨p, ⟨wish.target, works, fun t => (small t).le, top, seam, ?_, ?_⟩, cost⟩
    · intro t a z ha la hz eq
      rw [smul_dirDerivWithin]
      exact wish.guard t ha la hz eq
    · exact fun t => ray _ (lt_of_lt_of_le (by norm_num) (works.range_d t).1) (small t)
  · intro d _ small
    apply hray
    rw [mem_ofPred, cmag_real]
    exact small.trans_le (fixed_le.mpr (min_le_of_right_le (min_le_left ..)))

end

/-!
## Matching disk and neck

Given: degree available for deformation; a backdrop and family of disk targets
setting the top command and enforcing the cone test; initial disk radius
within the range supported by the neck mechanism. Both families work for
all small final parameters (amplitude of the very top command).
-/

section
variable [Scale]

private theorem pick {P : 𝓡 → Prop} (h : ∀ᶠ t in aNhd (0 : 𝓡), P t) :
    ∃ t, Fat t ∧ P t := by
  obtain ⟨r, hr, he⟩ := (aNhd_basis_closed _).mem_iff.mp h
  refine ⟨fixed r, fat_fixed hr, he ?_⟩
  simp [cmag_real, abs_of_pos (fat_fixed hr).pos]

private theorem tiny {r : 𝓡} (hr : Fat r) : ∀ᶠ t in aNhd 0, t < r :=
  (near_scalar hr).mono fun t => lt_of_le_of_lt (le_abs_self t)

private theorem fat_small {r : 𝓡} (hr : r ∈ Ioo 0 1) (lo : 1 ≼ₐ r) : Fat r :=
  ⟨hr.1, VScale.arch.of_le hr.1.le hr.2.le, lo⟩

private theorem disks {m : Long.Design} {d b}
    (hd : CanDeform m.D m.marks m.ε d)
    (hb : d + 30 ≤ b) (S : Split b) {r₀ : 𝓡} (hr₀ : Fat r₀) :
    ∃ r, Fat r ∧ r ≤ r₀ ∧ ∀ᶠ h in aNhd 0, Fat h →
      ∃ M, Wish S.Z S.c h (-1) 0 M ∧ Long.Replayable r M := by
  have hε := m.fat
  obtain ⟨l, B, hl, hB, hprof⟩ := S.backdrop hb hε
  obtain ⟨R, hR, hreal⟩ := hd B hB
  have tile := hprof.and hreal
  rw [aNhd_prod] at tile
  obtain ⟨δ, hδ, grid, small, small'⟩ :=
    pick (tile.curry.and ((tiny hr₀).and (tiny (fat_one.div (fat_num 20)))))
  refine ⟨δ * m.L, hδ.mul m.fatL, ?_, ?_⟩
  · exact (mul_le_of_le_one_right hδ.pos.le m.smallL).trans small.le
  have al := hl.comp ((AvReg.const hδ.limited).prod .id)
  filter_upwards [grid, S.family_barrier hb hδ al hR.limited] with h tile' bar hh
  obtain ⟨prof, P, av, reg, per, bound, good⟩ := tile'
  let M := fun t => S.family δ h (l (δ, h)) (P t)
  refine ⟨M, ⟨?_, ?_, ?_⟩, m.replay hδ small'.le
    (good δ hδ (small'.le.trans (by norm_num)) M (prof hδ.ne P))⟩
  · exact S.family_target hb hδ al hh.limited av reg per (fun t => lim_ball hR.limited (bound t))
  · intro t; rw [neg_one_mul]; exact S.family_top _ _ _ _ hb
  · intro t; rw [neg_neg, one_smul]; exact bar hh _ (bound t)

/-- One-degree-lower neck barrier. -/
private theorem wall (k : ℕ) {c δ : 𝓡} (hc : Fat c) (hδ : Fat δ) :
    ∃ W : Bin k 𝓡, cmag W ≤ δ ∧ ∀ r ∈ Icc 0 c, Fat (test c W r) := by
  let W : Bin k 𝓡 := fun i => if i = 0 then δ else 0
  refine ⟨W, ?_, fun r hr => Positive.pass ?_ hc hr⟩
  · obtain ⟨i, e⟩ := cmag_pi_max W
    rw [e, cmag_real]
    dsimp [W]
    split
    · exact (abs_of_pos hδ.pos).le
    · exact abs_zero.trans_le hδ.pos.le
  · have e : W.eval = fun x => δ * x.2 ^ k := by
      ext x; simp [Bin.eval, W, ite_mul]
    rw [e]
    exact (Positive.const hδ).mul ((Positive.axis hc).pow _)

private theorem neck [Neck.Theory] :
    ∃ r₀, Fat r₀ ∧ ∀ {b} (S : Split b) {r}, Fat r → r ≤ r₀ →
      ∀ᶠ h in aNhd 0, Fat h → ∃ m, Wish S.Z S.c h 1 1 (fun _ => m) ∧ Neck.Replayable r m := by
  obtain ⟨r₀, hr₀, lo, h⟩ := Neck.Theory.production
  refine ⟨r₀, fat_small hr₀ lo, ?_⟩
  intro b S r hr le
  obtain ⟨δ, small, low, hneck⟩ := h r ⟨hr.pos, le⟩ hr.unit b S.big
  have hδ := fat_small small low
  obtain ⟨W, wsmall, wpos⟩ := wall (b - 1) S.hc hδ
  have hW := lim_ball hδ.limited wsmall
  have hb : 0 < b := lt_of_lt_of_le (by decide) S.big
  have hP : AvReg (fun p : 𝓡 × PolyB b 𝓡 => -p.2) := by fun_prop
  have av : AvReg (fun h : 𝓡 => h ^ 2 • S.Z) := by fun_prop (disch := first | exact S.hZ | simp)
  filter_upwards [
    (av_tend av limited_zero (y := 0) (by simp)).eventually (near_zero hδ),
    barrier_uniform hb S.hc S.hZ S.signZ hP (.const hW) (fun _ _ => wpos) hδ.inv.limited]
    with h smallz bar hh
  obtain ⟨m, tgt, succ, top, next, bound⟩ := hneck _ _ smallz.le ((cmag_neg W).trans_le wsmall)
  refine ⟨m, ⟨tgt, fun _ => by rw [one_mul]; exact top, fun _ => ?_⟩, succ⟩
  rw [neg_one_smul]
  apply bar hh _ bound
  · rw [neg_smul]
    exact congrArg Neg.neg top
  · exact (congrArg Neg.neg next).trans (neg_neg _)

private lemma high : ∀ᶠ h in aNhd (0 : 𝓡), Fat h → 10000000 ≤ h⁻¹ := by
  filter_upwards [tiny (fat_num 10000000).inv] with h small hh
  simpa using one_div_le_one_div_of_le hh.pos small.le

abbrev score (d : ℕ) : Score := ⟨(d + 200) + (d + 200)⟩

private lemma ceil {a b c : 𝓡} (x : Limited a) (y : Limited b) (z : Limited c) :
    ∃ N : ℕ, 1 ≤ (N : ℝ) ∧ a ≤ fixed (N : ℝ) ∧ b ≤ fixed (N : ℝ) ∧ c ≤ fixed (N : ℝ) := by
  obtain ⟨A, _, h⟩ := ((x.prod y).prod z).bound
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 A)
  obtain ⟨l, g⟩ := max_le_iff.mp hN.le
  have q := h.le.trans (fixed_le.mpr g)
  simp only [cmag_prod, cmag_real, max_le_iff] at q
  exact ⟨N, l, (le_abs_self _).trans q.1.1, (le_abs_self _).trans q.1.2, (le_abs_self _).trans q.2⟩

end

/-!
## Joint replay

We choose and bound **both** mean targets at scale A.
Their guard, degree and price are sustainable down to lesser scales;
there, run the actual amplification and geometric engines.
-/

lemma tune [Zoom] [Score] (ev : Even voice) (big : 200 ≤ voice)
    {tol ε : ℝ} (w : Ink ε) (e : ε ≤ tol)
    {c h} (fc : ↑z[Fat c]) (le : c ≤ 1) (fh : ↑z[Fat h]) (hi : 10000000 ≤ h⁻¹)
    (ray : ↑z[Ray voice ε c]) {M m}
    (d : ↑z[Wish w.bin c h (-1) 0 M]) (n : ↑z[Wish w.bin c h 1 1 (fun _ => m)])
    {r} (long : ↑z[Long.Replayable r M]) (neck : ↑z[Neck.Replayable r m])
    {N : ℝ} (a : 1 ≤ N) (b : (h ^ 2)⁻¹ ≤ ↑z[fixed N])
    (dmax : ↑z[∀ t, fixed w.K * (cmag (M t) + h ^ 2) ≤ fixed N])
    (nmax : ↑z[fixed w.K * (cmag m + h ^ 2) ≤ fixed N]) :
    ↓z[Tuned tol N] := by
  have lm := ↑z[n.target.avr.limited limited_zero]
  obtain ⟨M', hm⟩ := Avg.sends ↑z[d.target]
  obtain ⟨m', hx⟩ := (Zoom.m_of_limited lm).exists ↓z[PolyB voice 𝓡]
  obtain ⟨c', hc⟩ := (Zoom.m_of_limited ↑z[fc.limited]).exists ↓z[𝓡]
  obtain ⟨h', hh⟩ := (Zoom.m_of_limited ↑z[fh.limited]).exists ↓z[𝓡]
  have pc := descend_fat hc fc
  have ph := descend_fat hh fh
  have hz : w.bin ↡ w.bin := .pi fun _ => .fixed _
  have cn := ↓z[pc.ne]
  have hn := ↓z[ph.ne]
  have d' := descend_wish d hc hh cn hn hz Zoom.Rel.one.neg .zero hm
  have n' := descend_wish n hc hh cn hn hz .one .one (M' := fun _ => m') (fun _ _ _ => hx)
  have dmax' : ↓z[∀ t, fixed w.K * (cmag (M' t) + h' ^ 2) ≤ fixed N] := fun t =>
    ((Zoom.Rel.fixed _).mul ((hm (Zoom.rel_raise _ t)).cmag.add (hh.pow 2))).le (.fixed _) (dmax _)
  have nmax' : ↓z[fixed w.K * (cmag m' + h' ^ 2) ≤ fixed N] :=
    ((Zoom.Rel.fixed _).mul (hx.cmag.add (hh.pow 2))).le (.fixed _) nmax
  have ray' := descend_ray hc ray

  -- Replaying. The two designs still give geometry, still matched in radius.
  let := Zoom.wee
  obtain ⟨dp, ds, dc⟩ := w.amplify ray' ph limited_one.neg d'
  obtain ⟨np, ns, nc⟩ := w.amplify ray' ph limited_one n'
  obtain ⟨r', hr, ld⟩ := Long.Replayable.descend long hm
  obtain ⟨atlas, good, geom⟩ := ld ticks_pos ticks_low ds.works
  have necks := Neck.Replayable.descend neck hr hx ticks_pos ticks_low ns.works
  let session : Session := {
    dp := dp, np := np, dm := M', nm := fun _ => m'
    beta := h' ^ 2, cone := c', high := h'⁻¹, error := ε
    even := ev, big := big, beta_ok := ph.pow _, cone_ok := pc, cone_le := hc.le .one le
    high_ok := ph.inv, high_ge := (Zoom.Rel.ofNat _).le (hh.inv ph.ne) hi
    dw := ds, nw := ns }
  let base : Base := ⟨atlas, good⟩
  refine ⟨base, session, e, ⟨a, ?_, ?_, ?_⟩, ⟨⟨r', geom, necks⟩⟩⟩
  · exact ((hh.pow 2).inv (pow_ne_zero _ ph.ne)).le (.fixed _) b
  · exact fun t i h => (dc t i h).trans (by simpa using dmax' t)
  · exact fun t i h => (nc t i h).trans (by simpa using nmax')

end Meridian.Disk.Guard

namespace MovingLoop

open Disk.Guard

/-- We may require a degree-dependent tolerance for the axial strains. -/
theorem choose_session [Neck.Theory] [Avg.UniformCost]
    (E : ℕ → ℝ) (he : ∀ b, 0 < E b) :
    ∃ _ : Score, ∃ K : ℝ, ∀ [Scale], Tuned (E voice) K := by
  let P (k : ℕ × ℕ) (s : Scale) :=
    letI := s; letI := score k.1; Tuned (E voice) k.2
  refine (Zoom.uniform_scale _ P ?_).elim (fun k h => ⟨score k.1, (k.2 : ℝ), fun {s} => h s⟩)
  intro a
  let := a

  obtain ⟨p⟩ := Long.design
  obtain ⟨d, hd⟩ := deform p.sample p.fat
  let := score d
  obtain ⟨r₀, hr₀, hn⟩ := neck
  have ev : Even voice := ⟨d + 200, rfl⟩
  have big : 200 ≤ voice := by change 200 ≤ (d + 200) + (d + 200); omega
  have gap : d + 30 ≤ voice := by change _ ≤ (d + 200) + (d + 200); omega
  obtain ⟨ε, w, S, e, z, ray⟩ := supply ev big (he voice)
  obtain ⟨r, hr, le, day⟩ := disks (m := p) hd gap S hr₀
  obtain ⟨h, hh, hi, dw, nw⟩ := pick (high.and (day.and (hn S hr le)))
  obtain ⟨M, md, long⟩ := dw hh
  obtain ⟨m, mn, rp⟩ := nw hh
  rw [z] at md mn

  -- Fixing a price.
  obtain ⟨A, j⟩ := md.target.bound
  have l := (hh.pow 2).limited
  have k := limited_fixed w.K
  have lm : Limited m := mn.target.avr.limited limited_zero
  obtain ⟨N, lo, b, dmax', nmax⟩ := ceil (hh.pow 2).inv.limited
    (k.mul ((limited_fixed A).add l))
    (k.mul ((limited_cmag.mpr lm).add l))
  have dmax (t) : fixed w.K * (cmag (M t) + h ^ 2) ≤ fixed (N : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by gcongr; exact j t)
      (fat_fixed w.pos).pos.le) dmax'
  refine ⟨(d, N), fun s smaller => ?_⟩

  let : Zoom := ⟨a, s, smaller⟩
  exact ↑z[tune ev big w e S.hc S.cone_le hh (hi hh) ray md mn long rp lo b dmax nmax]

/-!
## First choices at acceleration

Arrange for the long-loop and neck motions: choose the two programs, the atlas,
and the supply of geometry; simultaneously have capture and the reference
bounds available. The programs are made to a strain tolerance dictated
by capture, depending only on degree.

The degree and price can be fixed first (uniform over scales); consequently
we can require any needed separation of exponents even relative to those
same numbers. We use this only here. Subsequent steps have the programs
at a single scale and the required inequalities for the separated parameters.
-/

public theorem start [Neck.Theory] [Avg.UniformCost]
    [HarmTheory] [HarmCol] [Capture.Theory] :
    WStep () (Score Base Session Pool Ready Capture.Active : ReferenceCore.Prepared) := by
  choose E he tol using Capture.Theory.choose
  obtain ⟨score, K, pick⟩ := choose_session E he
  filter_upwards [eventually_ready, tol voice rfl K,
    ReferenceCore.eventually_prepared K] with p ready cap prep
  intro _
  obtain ⟨base, session, small, price, pool⟩ := @pick _
  exact ⟨score, base, session, pool, ready, cap small price, prep price⟩

end MovingLoop

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
