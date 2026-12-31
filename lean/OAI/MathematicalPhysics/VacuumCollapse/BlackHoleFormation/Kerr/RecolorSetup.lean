module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Path
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TJetBJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Recoloring estimates in a test family

We organize regularity by grades (ribbons), in particular grading
different slots of the Cartan connection. For the path we give
estimates on the velocity, as well as the upgrade leading to full
direct estimates upon arrival (assuming certain basic estimates
there).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

section

open SmoothBranching.Ultra Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Cartan SmoothBranching.CEFE

/-!
## Some operations on ribbons
-/

section

variable {ι E F G H X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

section
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {s : JetScene ι E X} {k : ℕ}
  {f : Hy (ι → X → F)} {g : Hy (ι → X → G)}

omit [FiniteDimensional ℝ G] in
lemma Ribbon.rcLin (hf : Ribbon s k f) (L : F → G) (h : IsLinearMap ℝ L := by poly_fam) :
    Ribbon s k (fun i y => L (f i y)) :=
  hf.map (h.mk' _).toContinuousLinearMap

lemma Ribbon.rcBi (hf : Ribbon s (k+1) f) (hg : Ribbon s (k+1) g) (L : F → G → H)
    (h : IsBilinearMap ℝ L := by poly_fam) :
    Ribbon s (k+1) (fun i y => L (f i y) (g i y)) :=
  hf.bilinear h.toContinuousBilinearMap hg

lemma Ribbon.rcBiL (hf : Ribbon s (k+1) f) (hg : Ribbon s k g) (L : F → G → H)
    (h : IsBilinearMap ℝ L := by poly_fam) :
    Ribbon s k (fun i y => L (f i y) (g i y)) :=
  hf.bilinear_left h.toContinuousBilinearMap hg

lemma Ribbon.rcBiR (hf : Ribbon s k f) (hg : Ribbon s (k+1) g) (L : F → G → H)
    (h : IsBilinearMap ℝ L := by poly_fam) :
    Ribbon s k (fun i y => L (f i y) (g i y)) :=
  hf.bilinear_right h.toContinuousBilinearMap hg

variable {ρ : Rate ι} {a b : Hy ℝ} {z : Hy (ι → X)}

omit [FiniteDimensional ℝ G] in
lemma TJet.rcLin (hf : TJet ρ a f z) (L : F → G) (h : IsLinearMap ℝ L := by poly_fam) :
    TJet ρ a (fun i y => L (f i y)) z :=
  hf.map (h.mk' _).toContinuousLinearMap

lemma TJet.rcBi (hf : TJet ρ a f z) (hg : TJet ρ b g z) (L : F → G → H)
    (h : IsBilinearMap ℝ L := by poly_fam) :
    TJet ρ (a*b) (fun i y => L (f i y) (g i y)) z :=
  hf.bilinear h.toContinuousBilinearMap hg
end

variable {k n m p : ℕ}

lemma Ribbon.rcPd {s : JetScene ι E (V n)} {f : Hy (ι → V n → F)}
    (hf : Ribbon s (k+1) f) (i : Fin n) :
    Ribbon s k (fun l => pd i (f l)) :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ F (Pi.single i 1))

private lemma mm : IsBilinearMap ℝ (fun a : Mat m n => fun b : Mat n p => a * b) := by
  poly_fam

private lemma mv : IsBilinearMap ℝ (fun a : Mat m n => fun v : V n => a *ᵥ v) := by
  poly_fam

variable {s : JetScene ι E X} {ρ : Rate ι} {z : Hy (ι → X)} {a b : Hy ℝ}
  {A : Hy (ι → X → Mat m n)} {B : Hy (ι → X → Mat n p)} {v : Hy (ι → X → V n)}

lemma Ribbon.rcMat (h : Ribbon s (k+1) A) (hg : Ribbon s (k+1) B) :
    Ribbon s (k+1) (fun i y => A i y * B i y) :=
  h.rcBi hg _ mm

lemma Ribbon.rcMatL (h : Ribbon s (k+1) A) (hg : Ribbon s k B) :
    Ribbon s k (fun i y => A i y * B i y) :=
  h.rcBiL hg _ mm

lemma Ribbon.rcMatR (h : Ribbon s k A) (hg : Ribbon s (k+1) B) :
    Ribbon s k (fun i y => A i y * B i y) :=
  h.rcBiR hg _ mm

lemma TJet.rcMat (h : TJet ρ a A z) (hg : TJet ρ b B z) :
    TJet ρ (a*b) (fun i y => A i y * B i y) z :=
  h.rcBi hg _ mm

lemma Ribbon.rcVec (h : Ribbon s (k+1) A) (hg : Ribbon s (k+1) v) :
    Ribbon s (k+1) (fun i y => A i y *ᵥ v i y) :=
  h.rcBi hg _ mv

lemma Ribbon.rcVecL (h : Ribbon s (k+1) A) (hg : Ribbon s k v) :
    Ribbon s k (fun i y => A i y *ᵥ v i y) :=
  h.rcBiL hg _ mv

lemma TJet.rcVec (h : TJet ρ a A z) (hg : TJet ρ b v z) :
    TJet ρ (a*b) (fun i y => A i y *ᵥ v i y) z :=
  h.rcBi hg _ mv

variable {M : Hy (ι → X → Mat n n)} {D : Mat n n} {i : ι}

lemma Recolor.smoothMatInv (hd : D.det ≠ 0) :
    ∀ᶠ y in 𝓝 D, ContDiffAt ℝ ∞ (·⁻¹) y :=
  (continuous_id.matrix_det.continuousAt.eventually_ne hd).mono fun _ => contDiffAt_matrix_inv

lemma Ribbon.rcInv (h : Ribbon s (k+1) M) (hn : Near (𝓝 D) (M i (s.center i))) (hd : D.det ≠ 0) :
    Ribbon s (k+1) (fun i y => (M i y)⁻¹) :=
  h.map_near hn (Recolor.smoothMatInv hd)

end

namespace Recolor

/-!
## Slots of a connection on a test scene

We track simultaneous estimates through a `Ribbon`. The order of
the ribbon here (two, one, or zero) records ordinary regularity in
addition to many conormal derivatives. Its last derivative may have
a loss, in use here inverse square root of depth.
-/

section

abbrev Label := Fin 3
abbrev Test := JetScene Label BCoord (V 4)
abbrev Family (E : Type) := Hy (Label → V 4 → E)

structure Bounds (s : Test) (u : Family Raw) : Prop where
  legs : Ribbon s 2 (fun i y => legs (u i y).A)
  lam : Ribbon s 1 (fun i y j => ((u i y).A j).lam)
  gamma : Ribbon s 1 (fun i y j => ((u i y).A j).γ)
  a : Ribbon s 0 (fun i y => (u i y).A)

variable {s : Test} {u : Family Raw}

lemma Bounds.cof (b : Bounds s u) : Ribbon s 2 (fun i y => (u i y).cof) :=
  b.legs.rcLin legsMat

lemma Bounds.conn (b : Bounds s u) : Ribbon s 0 (fun i y => (u i y).conn) :=
  Ribbon.pi fun j => (b.a.apply j).map TAlg.matCL

lemma of_p (he : Ribbon s 2 (fun i y => legs (u i y).A))
    (hl : Ribbon s 1 (fun i y j => ((u i y).A j).lam))
    (hg : Ribbon s 1 (fun i y j => ((u i y).A j).γ))
    (hp : Ribbon s 0 (fun i y j => ((u i y).A j).p)) : Bounds s u :=
  ⟨he, hl, hg, Ribbon.pi fun j =>
    (hl.apply j).down.prodMk ((he.apply j).down.down.prodMk ((hp.apply j).prodMk (hg.apply j).down))⟩

/-- Bounds needed on a gauge transformation, including a
nondegenerate limit at the reference label. -/
structure Safe (s : Test) (H : Family (Mat 6 6)) : Prop where
  matrix : Ribbon s 1 H
  fac : Ribbon s 2 (fun i => factor ∘ H i)
  quot : Ribbon s 2 (fun i => quotientMap ∘ H i)
  gauge : ∀ i, Ev (∀ᶠ y in 𝓝 (s.center i), IsGauge (H i y))
  anchor : ∃ h, IsGauge h ∧ Near (𝓝 h) (H 0 (s.center 0))

section
open SmoothBranching.Extensions
variable {h : Mat 6 6}

lemma smoothFactor (hg : IsGauge h) :
    ∀ᶠ k in 𝓝 h, ContDiffAt ℝ ∞ factor k :=
  ((cd_factor (k := ∞) contDiffAt_id hg.factor_ne).continuousAt.eventually_ne
    hg.factor_ne).mono fun _ hk => cd_factor contDiffAt_id hk

lemma smoothShift (hg : IsGauge h) :
    ∀ᶠ k in 𝓝 h, ContDiffAt ℝ ∞ shift k :=
  (((cd_quotientMap (k := ∞) contDiffAt_id).matrix_det).continuousAt.eventually_ne
    hg.det_quotientMap).mono fun _ hk => cd_shift contDiffAt_id hk
end

variable {H : Family (Mat 6 6)}

lemma safe {h : Mat 6 6} (hr : Ribbon s 2 H)
    (hg : ∀ i, Ev (∀ᶠ y in 𝓝 (s.center i), IsGauge (H i y)))
    (gh : IsGauge h) (hn : Near (𝓝 h) (H 0 (s.center 0))) : Safe s H :=
  ⟨hr.down, hr.map_near (i := 0) hn (smoothFactor gh), hr.rcLin quotientMap, hg, h, gh, hn⟩

lemma Safe.inv (a : Safe s H) : Ribbon s 1 (fun i y => (H i y)⁻¹) := by
  obtain ⟨h, gh, hn⟩ := a.anchor
  exact a.matrix.rcInv (i := 0) hn gh.det_ne

lemma Safe.sh (a : Safe s H) : Ribbon s 1 (fun i y => shift (H i y)) := by
  obtain ⟨h, gh, hn⟩ := a.anchor
  exact a.matrix.map_near (i := 0) hn (smoothShift gh)

lemma Safe.qInv (a : Safe s H) : Ribbon s 2 (fun i y => (quotientMap (H i y))⁻¹) := by
  obtain ⟨h, gh, hn⟩ := a.anchor
  exact a.quot.rcInv (i := 0)
    (hn.map_nhds (cd_quotientMap (k := ∞) contDiffAt_id).continuousAt) gh.det_quotientMap

lemma Safe.fInv (a : Safe s H) : Ribbon s 2 (fun i y => (factor (H i y))⁻¹) := by
  obtain ⟨h, gh, hn⟩ := a.anchor
  exact a.fac.map_near (i := 0) (v := (·⁻¹))
    (hn.map_nhds (smoothFactor gh).self_of_nhds.continuousAt)
    ((eventually_ne_nhds gh.factor_ne).mono fun _ hk => contDiffAt_id.inv hk)

lemma Safe.slot (a : Safe s H) (u : Family Raw) (j : Fin 4) (i : Label) :
    Ev (∀ᶠ y in 𝓝 (s.center i),
      let h := H i y
      let Q := quotientMap h
      let t := (u i y).A j
      let v := (gaugeRaw (u i) (H i) y).A j
      v.e = gaugeM h *ᵥ t.e ∧
      v.lam = t.lam + mdot (shift h) t.e - pd j (factor ∘ H i) y * (factor h)⁻¹ ∧
      v.γ = LorAlg.ofMat ((Q * (t.γ + CEFE.skew t.e (shift h)).mat -
        pd j (quotientMap ∘ H i) y) * Q⁻¹)) := by
  filter_upwards [a.gauge i, a.matrix.cd i] with _ hg hc
  filter_upwards [hg.eventually_nhds, oftenDiff hc] with y gy dy
  simp only [gaugeRaw_A, ← div_eq_mul_inv]
  exact slots dy gy _ _

lemma Bounds.gauge (b : Bounds s u) (a : Safe s H) :
    Bounds s (fun i => gaugeRaw (u i) (H i)) where
  legs := Ribbon.pi fun j =>
    ((a.fac.smul a.quot).rcVec (b.legs.apply j)).congr fun i =>
      (a.slot u j i).mono fun e => e.mono fun _ h => h.1
  lam := Ribbon.pi fun j =>
    (((b.lam.apply j).add (a.sh.rcBi (b.legs.apply j).down mdot)).sub
      ((a.fac.rcPd j).mul a.fInv.down)).congr fun i =>
        (a.slot u j i).mono fun e => e.mono fun _ h => h.2.1
  gamma := Ribbon.pi fun j => by
    have u' := (b.gamma.apply j).add ((b.legs.apply j).down.rcBi a.sh CEFE.skew)
    have v := a.quot.down.rcMat (u'.map LorAlg.matCL)
    exact (((v.sub (a.quot.rcPd j)).rcMat a.qInv.down).rcLin LorAlg.ofMat).congr fun i =>
      (a.slot u j i).mono fun e => e.mono fun _ h => h.2.2
  a := Ribbon.pi fun j =>
    (((a.matrix.rcMatL (b.conn.apply j)).sub (a.matrix.rcPd j)).rcMatR a.inv).rcLin TAlg.ofMat

variable {Y : Family (V 4)}

lemma ribbonJac {k : ℕ} (hy : Ribbon s (k+1) Y) : Ribbon s k (fun i => jacmat (Y i)) :=
  hy.fderiv.map (matCL 4 4).symm.toContinuousLinearMap

lemma Bounds.post (hy : Ribbon s 2 Y) (b : Bounds hy.push u) :
    Bounds s (fun i y => u i (Y i y)) where
  legs := hy.post b.legs
  lam := hy.post_inner b.lam
  gamma := hy.post_inner b.gamma
  a := hy.down.post_inner b.a

lemma pull_bounds (hy : Ribbon s 3 Y) (b : Bounds hy.push u) :
    Bounds s (fun i => pullRaw (u i) (Y i)) :=
  have c := Bounds.post hy.down b
  have j := ribbonJac hy
  ⟨j.rcBi c.legs pull₁, j.down.rcBi c.lam pull₁, j.down.rcBi c.gamma pull₁,
    j.down.rcBiL c.a pull₁⟩

/-! Curvature estimate from these slots. -/

private lemma gammaCurv (a : Frm TAlg) (d : Frm (Frm TAlg)) :
    map₂ TAlg.γ (curv a (d₁ d)) = d₁ (fun j k => (d j k).γ) +
      two (fun j k => ((a j).br (a k)).γ) :=
  Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)

lemma Bounds.connDG (b : Bounds s u) (j k : Fin 4) :
    Ribbon s 0 (fun i y => (parts (fun x => (u i x).A) y j k).γ) := by
  let L := ((plin% (fun a : Frm TAlg => (a k).γ)).mk' _).toContinuousLinearMap
  refine ((b.gamma.apply k).rcPd j).congr fun i => (b.a.cd i).mono fun h => ?_
  exact (oftenDiff h).mono fun _ d => (pd_clm_comp L d).symm

lemma Bounds.connBr (b : Bounds s u) (j k : Fin 4) :
    Ribbon s 0 (fun i y => (((u i y).A j).br ((u i y).A k)).γ) :=
  have p j := (b.a.apply j).rcLin TAlg.p
  have e j := (b.legs.apply j).down
  ((((b.gamma.apply j).rcBi (b.gamma.apply k) LorAlg.br).down.sub
    ((p j).rcBiR (e k) CEFE.skew)).sub ((e j).rcBiL (p k) CEFE.skew))

lemma Bounds.curvature (b : Bounds s u)
    (h : ∀ i, Ev (∀ᶠ y in 𝓝 (s.center i), unsplitAt (u i) y 0 = 0 ∧ (u i y).I.Ω = x y)) :
    Ribbon s 0 (fun i y => x y • (u i y).r) := by
  have d : Ribbon s 0 (fun i y j k => (parts (fun w => (u i w).A) y j k).γ) :=
    Ribbon.pi fun j => Ribbon.pi (b.connDG j)
  have q : Ribbon s 0 (fun i y j k => (((u i y).A j).br ((u i y).A k)).γ) :=
    Ribbon.pi fun j => Ribbon.pi (b.connBr j)
  refine ((d.rcLin d₁).add (q.rcLin two)).congr fun i =>
    (h i).mono fun e => e.mono fun y hy => ?_
  dsimp only
  rw [← hy.2, r_eq hy.1, gammaCurv]

end

/-!
## Bounds on the canonical and corrected lifts
-/

section

variable {s : Test} {g : Family (Mat 4 4)} {g₀ : Mat 4 4}

structure MetricBounds (s : Test) (g : Family (Mat 4 4)) (g₀ : Mat 4 4) : Prop where
  metric : Ribbon s 2 g
  near : Near (𝓝 g₀) (g 0 (s.center 0))
  sliced : Sliced g₀

namespace MetricBounds
variable (b : MetricBounds s g g₀)
include b

lemma inv : Ribbon s 2 (fun i y => (g i y)⁻¹) :=
  b.metric.rcInv b.near b.sliced.det_ne

lemma tetr : Ribbon s 2 (fun i => tetrad (g i)) :=
  b.metric.map_near (v := sliceCoframe) b.near
    ((b.sliced.contDiffAt_sliceCoframe (k := ω)).eventually (by simp)
      |>.mono fun _ h => h.of_le le_top)

lemma tetrInv : Ribbon s 2 (fun i y => (tetrad (g i) y)⁻¹) :=
  b.tetr.rcInv (i := 0) (b.near.map_nhds (b.sliced.contDiffAt_sliceCoframe (k := ∞)).continuousAt)
    b.sliced.det_sliceCoframe_pos.ne'

lemma christ : Ribbon s 1 (fun i => Coord.christ (g i)) := by
  have d : Ribbon s 1 (fun i y j => pd j (g i) y) :=
    Ribbon.pi b.metric.rcPd
  exact b.inv.down.rcBi d (fun a m i j k => 2⁻¹ * ∑ l,
    a i l * (m j k l + m k j l - m l j k))

lemma ricci : Ribbon s 0 (fun i => Coord.ricci (g i)) := by
  have d : Ribbon s 0 (fun i y j => pd j (Coord.christ (g i)) y) :=
    Ribbon.pi b.christ.rcPd
  have d' := d.rcLin (fun p i j k l => p k i l j - p l i k j)
  have q := b.christ.rcBi b.christ (fun A B i j k l =>
    ∑ a, (A i k a * B a l j - A i l a * B a k j))
  exact (d'.add q.down).rcLin (fun R => Matrix.of fun j l => ∑ i, R i j i l)

lemma schouten : Ribbon s 0 (fun i => Coord.schouten (g i)) := by
  have sc := b.inv.down.rcBiL b.ricci (fun a R => ∑ i, ∑ j, a i j * R i j)
  have m := sc.rcBiR b.metric.down (fun r a => (r / 6) • a)
  exact (b.ricci.sub m).rcLin ((1 / 2 : ℝ) • ·)

lemma norm (hx : Ribbon s 3 (fun _ => x)) :
    Ribbon s 2 (fun i => normal (g i)) :=
  b.tetr.rcVec (b.inv.rcVec (Ribbon.pi hx.rcPd))

lemma plain [BridgeAPI] (hv : ∀ i, Ev (∀ᶠ y in 𝓝 (s.center i), Valid (g i) y)) :
    Bounds s (fun i => plain (g i)) := by
  apply of_p
  · exact Ribbon.pi fun j =>
      (b.tetr.rcLin (fun a => a.col j)).congr fun i =>
        (hv i).mono fun e => e.mono fun _ v => (v.slots j).1
  · exact Ribbon.pi fun j =>
      Ribbon.zero.congr fun i => (hv i).mono fun e => e.mono fun _ v => (v.slots j).2.1
  · refine Ribbon.pi fun j => ?_
    have Γ := b.christ.rcLin (christMat j)
    have γ := ((b.tetr.down.rcMat Γ).sub (b.tetr.rcPd j)).rcMat b.tetrInv.down
    exact (γ.rcLin LorAlg.ofMat).congr fun i =>
      (hv i).mono fun e => e.mono fun _ v => (v.slots j).2.2.2
  · refine Ribbon.pi fun j => ?_
    have p := b.schouten.rcLin (fun a => a j)
    exact (b.tetr.down.rcVecL (b.inv.down.rcVecL p)).congr fun i =>
      (hv i).mono fun e => e.mono fun _ v => (v.slots j).2.2.1

end MetricBounds

structure Spot (s : Test) (z : V 4) : Prop where
  path : TJet s.rate 1 s.path (fun _ => 0)
  near : Near (𝓝 z) (s.center 0)
  ok : OK 0 z

namespace Spot
variable {z : V 4} (h : Spot s z) (T : Template) {p : Hy (V 4)} (hp : Near (𝓝 0) p)
include h

lemma nearAll (i : Label) : Near (𝓝 z) (s.center i) := h.path.near (i := 0) h.near i

lemma ident (k : ℕ) : Ribbon s k (fun _ => id) := .id h.path

lemma depth (k : ℕ) : Ribbon s k (fun _ => x) :=
  .of_near h.path h.nearAll (h.ok.eventually.mono fun _ o => contDiffAt_x o.lt)

include hp

lemma smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → V 4 → E) (k : ℕ)
    (hf : ∀ p y, OK p y → ContDiffAt ℝ ∞ (fun w => f w.1 w.2) (p, y)) :
    Ribbon s k (fun _ => f p) :=
  have r : Ribbon s (k+1) (fun _ _ => p) := .const (.same (near_bound hp))
  ((r.prodMk (h.ident _)).map_near (v := fun w => f w.1 w.2) (i := 0)
    (hp.prodMk h.near) (h.ok.eventually₂.mono fun _ => hf _ _)).down

lemma dst (k : ℕ) : Ribbon s k (fun _ => T.raw p) :=
  h.smooth hp T.raw k fun _ _ => T.smoothRaw

lemma ref : MetricBounds s (fun _ => T.g p) (T.g 0 z) :=
  ⟨h.smooth hp T.g 2 fun _ _ => T.smooth,
    (hp.prodMk h.near).map_nhds (T.smooth h.ok).continuousAt, T.sliced h.ok⟩

lemma inp (hg : Ribbon s 2 g) (h0 : Ev (g 0 = T.g p)) :
    MetricBounds s g (T.g 0 z) :=
  ⟨hg, (h.ref T hp).near.congr (h0.mono fun e => congrFun e.symm _), T.sliced h.ok⟩

lemma start (hg : Ribbon s 2 g) (h0 : Ev (g 0 = T.g p)) :
    Safe s (fun i => T.startGauge p (g i)) := by
  have align := h.smooth hp T.align 2 (fun _ _ => T.smoothAlign)
  have corr : Ribbon s 2 (fun i => T.correction p (g i)) :=
    ((h.depth 2).smooth cd_trim).smul
      (((h.ref T hp).norm (h.depth 3)).sub ((h.inp T hp hg h0).norm (h.depth 3)))
  refine safe (align.rcMat (corr.smooth (v := parabolic 1 1) ?_)) ?_ (T.gaugeAlign h.ok)
    (((hp.prodMk h.near).map_nhds (T.smoothAlign h.ok).continuousAt).congr ?_)
  · exact contDiff_iff_contDiffAt.mpr fun _ =>
      cd_parabolic contDiffAt_const one_ne_zero contDiffAt_const contDiffAt_id
  · exact fun i => ((hp.prodMk (h.nearAll i)).mem h.ok.eventually₂).mono
      fun ok => ok.eventually.mono fun _ o => T.gauge_start o _
  · exact h0.mono fun e => by rw [e, T.start_eq]

lemma src [BridgeAPI] (hg : Ribbon s 2 g) (h0 : Ev (g 0 = T.g p))
    (hv : ∀ i, Ev (∀ᶠ y in 𝓝 (s.center i), Valid (g i) y)) :
    Bounds s (fun i => T.src p (g i)) :=
  ((h.inp T hp hg h0).plain hv).gauge (h.start T hp hg h0)

end Spot

end

end Recolor
end

namespace Recolor

open SmoothBranching.Ultra Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Cartan SmoothBranching.CEFE

/-!
## Sampling in the slab
-/

section

lemma slab_bound {z : V 4} (hz : z ∈ InSlab) : ‖z‖ ≤ 2 := by
  nth_rw 1 [← tx_sp z]
  rw [norm_tx]
  refine max_le (abs_le.mpr ⟨le_trans (by norm_num) hz.1.1.le,
    le_trans hz.1.2.le (by norm_num)⟩) ((norm_le_rad _).trans ?_)
  rw [← two_sub_x]
  exact sub_le_self _ hz.2.1.le

structure Sample where
  z : Hy (V 4)
  slab : Ev (z ∈ InSlab)

namespace Sample

variable (p : Sample)

lemma exists_near : ∃ a, Near (𝓝 a) p.z := exists_near_bound
  (bound_one_iff.mpr ⟨2, p.slab.mono fun h => (abs_norm _).trans_le (slab_bound h)⟩)

def lim : V 4 := p.exists_near.choose
lemma near : Near (𝓝 p.lim) p.z := p.exists_near.choose_spec

lemma xPos : Ev (0 < x p.z) := p.slab.mono fun h => h.2.1
lemma xNe : Ev (x p.z ≠ 0) := p.xPos.mono fun h => h.ne'
lemma xNear : Near (𝓝 (x p.lim)) (x p.z) := p.near.map_nhds continuous_x.continuousAt
lemma xBand : x p.lim ∈ Icc 0 0.51 :=
  p.xNear.closed isClosed_Icc (p.slab.mono fun h => Ioo_subset_Icc_self h.2)
lemma xLt : x p.lim < 2 := lt_of_le_of_lt p.xBand.2 (by norm_num)

lemma ok : OK 0 p.lim :=
  ⟨by norm_num, lt_of_lt_of_le (by norm_num) p.xBand.1, lt_of_le_of_lt p.xBand.2 (by norm_num)⟩

def w : Hy ℝ := (√(x p.z))⁻¹

lemma large : 1 ≲ p.w := by
  refine Bound.of_le (Eventually.of_forall fun _ => zero_le_one) ?_
  filter_upwards [p.slab] with _ h
  exact (one_le_inv₀ (Real.sqrt_pos.mpr h.2.1)).mpr
    (Real.sqrt_le_one.mpr (le_trans h.2.2.le (by norm_num)))

def Clear : Prop :=
  p.lim 0 ∈ Ioo (-0.01) 0.01 ∧ x p.lim < 0.51

lemma clear_of (h : Ev (p.z 0 ∈ Icc 0 0.008 ∧ x p.z < 0.507)) : p.Clear := by
  have t := (p.near.apply 0).closed isClosed_Icc (h.mono fun h => h.1)
  exact ⟨⟨lt_of_lt_of_le (by norm_num) t.1, lt_of_le_of_lt t.2 (by norm_num)⟩,
    lt_of_le_of_lt (p.xNear.le (.const _) (h.mono fun h => h.2.le)) (by norm_num)⟩

lemma clear_target (h : Ev (Target p.z)) : p.Clear :=
  p.clear_of (h.mono fun h => ⟨⟨h.pos.le, h.1.2.le⟩, h.2.2⟩)

lemma Clear.slab {p} (hp : Clear p) {y : Hy (V 4)}
    (hy : Near (𝓝 p.lim) y) (hx : Ev (0 < x y)) : Ev (y ∈ InSlab) := by
  have t := (hy.apply 0).open isOpen_Ioo hp.1
  have b := (hy.map_nhds continuous_x.continuousAt).ev_lt (.const _) hp.2
  filter_upwards [t, hx, b] with _ t hx b
  exact ⟨t, hx, b⟩

abbrev Path := Hy (Label → BCoord → V 4)
abbrev Jet0 (ρ : Rate Label) (a : Hy ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Hy (Label → BCoord → E)) := TJet ρ a Y (fun _ => 0)

structure Probe (ρ : Rate Label) (Y : Path) : Prop where
  jet : Jet0 ρ 1 Y
  depth : Jet0 ρ (x p.z) (fun i v => x (Y i v))
  anchor : Ev (Y 0 0 = p.z)
  mem : ∀ i, Ev (Y i 0 ∈ InSlab)

def chart : Path := fun _ => recenter p.z

lemma probe (ρ : Rate Label) : p.Probe ρ p.chart :=
  ⟨TJet.chart p.near p.xLt (.const _), TJet.chart_x p.near p.xLt (.const _),
    Eventually.of_forall fun _ => recenter_zero _, fun _ =>
    p.slab.mono fun h => by simpa only [chart, recenter_zero]⟩

variable {p} {ρ σ : Rate Label} {Y : Path}

def Probe.test (h : p.Probe ρ Y) : Test where
  rate := ρ
  w := p.w
  large := p.large
  path := Y
  cont i := (h.jet.cd i).mono fun hc => hc.continuousAt

lemma Probe.spot (h : p.Probe ρ Y) : Spot h.test p.lim :=
  ⟨h.jet, p.near.congr (h.anchor.mono fun e => e.symm), p.ok⟩

variable (p)

def test (ρ : Rate Label) := (p.probe ρ).test

lemma spot (ρ : Rate Label) : Spot (p.test ρ) p.lim := (p.probe ρ).spot

lemma center [UIdx] (i : Label) : (p.test ρ).center i = p.z := recenter_zero _

variable {p} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Family E} {n : ℕ}

lemma smoothAt (hf : Ribbon (p.test ρ) n f) (i : Label) : Ev (ContDiffAt ℝ ∞ (f i) p.z) :=
  (hf.cd i).mono fun h => by rwa [center] at h

lemma congr (hf : Ribbon (p.test ρ) n f) (he : ∀ i, Ev (g i =ᶠ[𝓝 p.z] f i)) :
    Ribbon (p.test ρ) n g :=
  hf.congr fun i => (he i).mono fun h => by rwa [center]

lemma sqrt_bound {x y : Hy ℝ} (h : x ≲ y) (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y)) :
    √x ≲ √y := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨√C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hx, hy, h] with _ hx hy h
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_mul hC.le]
  exact Real.sqrt_le_sqrt h

private lemma recenterMem (hp : p.Clear) (v : Hy BCoord) (hv : Near (𝓝 0) v) :
    Ev (recenter p.z v ∈ InSlab) := by
  refine hp.slab (near_recenter p.near p.xLt hv) ?_
  have n : Near (𝓝 (1 : ℝ)) (1 + v.2.1) := by simpa using (Near.const (1 : ℝ)).add hv.snd.fst
  filter_upwards [p.xPos, n.ev_pos zero_lt_one,
    (p.near.prodMk hv).mem (recenter_x_joint p.xLt)]
    with _ x y e
  exact e.symm ▸ mul_pos x y

private lemma wt {q : Sample} (h : x p.z ≲ x q.z) :
    Ribbon.weight (q.test ρ) n ≲ Ribbon.weight (p.test ρ) n := by
  cases n
  · exact (sqrt_bound h (p.xPos.mono fun x => x.le) (q.xPos.mono fun x => x.le)).inv_rev
      (p.xPos.mono fun x => (Real.sqrt_pos.mpr x).ne')
  · exact Bound.rfl

/-- Transport estimates from canonical sampling to paths with
slightly differing centers across labels, still anchored at label zero. -/
lemma transport (hp : p.Clear) (h : p.Probe σ Y) (hr : ρ.Full) (hw : ρ.Allows σ)
    (hf : ∀ q : Sample, Ribbon (q.test ρ) n f) : Ribbon h.test n f := by
  induction n using Nat.strong_induction_on generalizing E with | h n ih =>
  refine Ribbon.mk (fun i => smoothAt (hf ⟨_, h.mem i⟩) i) ?_ ?_
  · have e : @Eq (Hy ℝ) (Ribbon.weight h.test n) (Ribbon.weight (p.test ρ) n) := by cases n <;> rfl
    rw [e]
    exact BJet.transport (f := f) hr hw p.near p.xLt p.xNe
      (fun v hv => (hf ⟨_, recenterMem hp v hv⟩).test.mono
        (wt (p := p) (order_recenter_x p.near p.xLt hv).2))
      h.jet h.depth (i := 0) h.anchor
  · intro k e
    subst n
    exact ih k (Nat.lt_succ_self _) (fun q => (hf q).fderiv)

end Sample

end

/-!
## Set-up for simultaneous estimates

The `Setup` data are a reference and two other plans, at a hyperindex.
The reference (label zero) repaints itself trivially. We assume canonical
tests throughout the slab. `Setup.source` is the transported control as
needed along moving paths.
-/

section

open Sample

structure Setup where
  ρ : Rate Label
  m : Hy (Label → Plan)
  full : ρ.Full
  ready : ∀ i, Ev (m i).Ready
  ideal : Ev (m 0).Ideal
  dst (p : Sample) (n : ℕ) : Ribbon (p.test ρ) n (fun i => (m i).dst)
  src (p : Sample) : Bounds (p.test ρ) (fun i => (m i).src)
  frame (p : Sample) : ∃ A : Mat 4 4, A.det ≠ 0 ∧ Near (𝓝 A) ((m 0).dst p.z).cof
  slab (p : Sample) : Ribbon (p.test ρ) 2 (fun i => (m i).g)

namespace Setup
variable (a : Setup) {p : Sample} {σ : Rate Label} {P : Sample.Path}

lemma source (hp : p.Clear) (hw : a.ρ.Allows σ) (h : p.Probe σ P) :
    Bounds h.test (fun i => (a.m i).src) where
  legs := transport hp h a.full hw fun q => (a.src q).legs
  lam := transport hp h a.full hw fun q => (a.src q).lam
  gamma := transport hp h a.full hw fun q => (a.src q).gamma
  a := transport hp h a.full hw fun q => (a.src q).a

lemma invFrame (hp : p.Clear) (hw : a.ρ.Allows σ) (h : p.Probe σ P) :
    Ribbon h.test 2 (fun i y => ((a.m i).src y).cof⁻¹) := by
  obtain ⟨A, hd, hn⟩ := a.frame p
  refine (a.source hp hw h).cof.rcInv (i := 0) (hn.congr ?_) hd
  filter_upwards [a.ideal, h.anchor, p.slab] with _ i e hy
  change _ = ((a.m 0).src (P 0 0)).cof
  rw [e, i.agree hy]
end Setup

lemma valid_template {T : Template} {p z : V 4} (hp : ‖p‖ < 1/100) (hz : z ∈ InSlab) :
    Valid (T.g p) z :=
  T.valid ⟨hp, lt_trans (by norm_num) hz.2.1, lt_trans hz.2.2 (by norm_num)⟩ hz.2.1

lemma param_ok {p : Hy (V 4)} (hp : Near (𝓝 0) p) : Ev (‖p‖ < 1/100) :=
  (hp.map_nhds continuous_norm.continuousAt).ev_lt (.const _) (by norm_num)

/-- From input metrics. -/
def Template.setup [BridgeAPI] [GaugeAPI] [TransformAPI] (T : Template)
    {p : Hy (V 4)} {g : Family (Mat 4 4)} {ρ : Rate Label}
    (hp : Near (𝓝 0) p) (hr : ρ.Full) (hg : ∀ q : Sample, Ribbon (q.test ρ) 2 g)
    (h0 : Ev (g 0 = T.g p)) (hv : ∀ i, Ev (∀ z ∈ InSlab, Valid (g i) z)) : Setup where
  ρ := ρ
  m i := T.plan p (g i)
  full := hr

  ready i := ((param_ok hp).and (hv i)).mono fun h => T.ready h.1 h.2
  ideal := ((param_ok hp).and h0).mono fun h => by rw [h.2]; exact T.ideal h.1
  dst q n := (q.spot ρ).dst T hp n
  src q := (q.spot ρ).src T hp (hg q) h0 fun i =>
    (q.slab.and (hv i)).mono fun h => by
      rw [Sample.center]
      exact (Plan.slabOpen.eventually_mem h.1).mono h.2
  frame q := by
    have c : ContDiff ℝ ∞ Raw.cof := by poly_fam
    exact ⟨_, (T.sound q.ok).exact.det,
      ((hp.prodMk q.near).map_nhds (T.smoothRaw q.ok).continuousAt).map_nhds c.continuous.continuousAt⟩
  slab := hg

end

/-!
## In transit along a path: estimating velocities
-/

section

open Sample

abbrev Route := Hy (Label → BCoord → Plan.State)

/-- Conditions obtained on paths, under a bootstrap jet bound. -/
structure Transit (p : Sample) (σ : Rate Label) (z : Sample.Path) (d : Route) : Prop where
  probe : p.Probe σ z
  state : Jet0 σ 1 d
  anchor : Ev (d 0 0 = (p.z, 1))
  slab : ∀ i, Ev ((d i 0).1 ∈ InSlab)
  eqn : ∀ i, Ev (∀ᶠ v in 𝓝 0, IsGauge (d i v).2 ∧
    factor (d i v).2 * x (d i v).1 = x (z i v))

variable {p : Sample} {σ : Rate Label} {z : Sample.Path} {d : Route}

/-- Depth relation prevents exit and permits use of conormal bounds. -/
lemma Transit.probe_state (h : Transit p σ z d) :
    p.Probe σ (fun i v => (d i v).1) := by
  have top := h.state.snd.rcLin (fun H => (H *ᵥ Cartan.X) 1)
  refine ⟨h.state.fst, (top.mul h.probe.depth).of_one_mul.congr fun i => (h.eqn i).mono ?_,
    h.anchor.mono fun e => congrArg Prod.fst e, h.slab⟩
  exact fun e => e.mono fun v h => by
    have eq : (factor (d i v).2)⁻¹ = ((d i v).2 *ᵥ Cartan.X) 1 := inv_inv _
    dsimp only
    rw [← h.2, ← eq, inv_mul_cancel_left₀ h.1.factor_ne]

lemma Spot.thread {s : Test} {z : V 4} (h : Spot s z) (n : ℕ) :
    Ribbon s n (fun _ => Thread.X) :=
  .of_near h.path h.nearAll (h.ok.eventually.mono fun _ ho => Thread.contDiffAt_X ho.lt)

private lemma estimate {A : Hy (Label → BCoord → Fiber)}
    {B H : Hy (Label → BCoord → Mat 6 6)}
    (ha : Jet0 σ p.w A)
    (hm : Jet0 σ 1 (fun i v => (coframe (A i v))⁻¹))
    (hb : Jet0 σ 1 B) (hh : Jet0 σ 1 H) :
    Jet0 σ p.w (fun i v => cartanField (A i v) (B i v) (H i v)) := by
  have hadj := hh.rcLin adj
  have hmat := ((hadj.rcMat hb).of_mul_one.rcMat hh).of_mul_one
  have hy : Jet0 σ 1 (fun i v => cartanVel (A i v) (B i v) (H i v)) :=
    (hm.rcVec (hmat.rcLin (fun m => middle (m *ᵥ Cartan.X)))).of_mul_one
  exact (hy.mono p.large).prodMk
    ((hh.rcMat (ha.rcBi hy evalOne).of_mul_one).of_one_mul.sub
      ((hb.rcMat hh).of_mul_one.mono p.large))

lemma Setup.conn (a : Setup) (p : Sample) (n : ℕ) :
    Ribbon (p.test a.ρ) n (fun i y => ((a.m i).dst y).conn) :=
  Ribbon.pi fun j => ((a.dst p n).rcLin (fun u => u.A j)).map TAlg.matCL

lemma Setup.rhs (a : Setup) (hp : p.Clear) (hw : a.ρ.Allows σ) (h : Transit p σ z d) :
    Jet0 σ p.w (fun i v => (a.m i).rhs (z i v) (d i v)) := by
  have dst := transport hp h.probe a.full hw (fun q => a.conn q 1)
  refine estimate (A := fun i v => rawConn (a.m i).src (d i v).1)
    (B := fun i v => (a.m i).B (z i v)) (H := fun i v => (d i v).2)
    (a.source hp hw h.probe_state).conn.top ?_
    (dst.rcBi (h.probe.spot.thread 1) evalOne).jet h.state.snd
  exact (a.invFrame hp hw h.probe_state).jet.congr' fun i v =>
    congrArg Inv.inv (Raw.coframe_conn _)

end

/-!
## Upgrade regularity by trading derivatives for `X`
-/

section

namespace Sample

variable {p : Sample} {ρ : Rate Label} {b : Hy ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Family E}

lemma goodX (p : Sample) : Ev (x p.z < 2) :=
  p.slab.mono fun h => lt_trans h.2.2 (by norm_num)

lemma getFull (hr : ρ.Full) (hf : BJet ρ b f p.z)
    (hX : BJet ρ b (fun i => Xder (f i)) p.z) :
    BJet ρ b (fun i => fderiv ℝ (f i)) p.z := by
  by_cases h : x p.lim = 0
  · have sn : Near (𝓝 (Thread.speed 0)) (fderiv ℝ x p.z (Thread.X p.z)) :=
      h ▸ (p.xNear.map_nhds
        (Thread.contDiff_speed (n := ∞)).continuous.continuousAt).congr
          (p.goodX.mono fun hx => (Thread.fderiv_x_X hx).symm)
    exact hf.upgrade hr p.near p.xLt p.xNe (X := fun _ => Thread.X)
      ((p.spot ρ).thread 1).jet (i := 0) (near_same_order sn
        (Thread.speed_neg (by norm_num)).ne).2 hX
  · have dx := ((p.spot ρ).depth 2).fderiv.jet
    refine TJet.of_apply fun v =>
      hf.directional hr p.near p.xLt p.xNe (T := fun _ _ => v) (.fixed v)
        (((dx.clm_apply (.fixed v)).of_mul_one).mono (near_same_order p.xNear h).2)

private lemma commute {z : V 4} (hz : x z < 2) {g : V 4 → E} (hg : ContDiffAt ℝ 2 g z) :
    Xder (fderiv ℝ g) z =
      fderiv ℝ (Xder g) z - (fderiv ℝ g z).comp (fderiv ℝ Thread.X z) := by
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold Xder
  rw [fderiv_clm_apply dg ((Thread.contDiffAt_X hz).differentiableAt one_ne_zero),
    add_sub_cancel_left]
  exact ContinuousLinearMap.ext fun _ => hg.isSymmSndFDerivAt (by simp) _ _

lemma toZero (hf : BJet ρ p.w f p.z) : Ribbon (p.test ρ) 0 f :=
  .of_zero (fun i => (hf.smooth_at p.xNe p.goodX i).mono fun h => by rwa [center]) hf

lemma succ {k : ℕ} (hf : BJet ρ 1 f p.z)
    (hd : Ribbon (p.test ρ) k (fun i => fderiv ℝ (f i))) :
    Ribbon (p.test ρ) (k+1) f :=
  .succ (fun i => (hf.smooth_at p.xNe p.goodX i).mono fun h => by rwa [center]) hf hd

lemma upgrade (hr : ρ.Full) {k : ℕ} (hf : BJet ρ 1 f p.z)
    (hx : Ribbon (p.test ρ) k (fun i => Xder (f i))) :
    Ribbon (p.test ρ) (k+1) f := by
  induction k generalizing E with
  | zero => exact succ hf (toZero (getFull hr (hf.mono p.large) hx.top))
  | succ k ih =>
    have low := (ih hf hx.down).fderiv
    have comp := low.bilinear_right (ContinuousLinearMap.compL ℝ _ _ _)
      ((p.spot ρ).thread (k+2)).fderiv
    refine succ hf (ih (getFull hr hf hx.jet) (congr (hx.fderiv.sub comp) fun i => ?_))
    filter_upwards [hf.smooth_at p.xNe p.goodX i, p.goodX] with _ h g
    filter_upwards [(h.of_le (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)).eventually
        (by simp), continuous_x.continuousAt (gt_mem_nhds g)]
      with y hy gy
    exact commute gy hy

end Sample

end

/-!
## Recovering normal derivatives on reaching a target
-/

section

open Sample

structure Arrival (a : Setup) (p : Sample) : Prop where
  target : Ev (Target p.z)
  runs : ∀ i, Ev ((a.m i).Runs p.z)
  state : BJet a.ρ 1 (fun i => (a.m i).endState) p.z

namespace Arrival
variable {a : Setup} {p : Sample} (h : Arrival a p)
include h

local notation "s" => p.test a.ρ

lemma clear : p.Clear := p.clear_target h.target

lemma Hlim : Near (𝓝 1) ((a.m 0).H ((s).center 0)) :=
  (Near.const _).congr ((a.ideal.and h.target).mono fun ht => by rw [p.center, ht.1.H ht.2])

variable [GaugeAPI]

lemma transit : Transit p a.ρ p.chart (fun i v => (a.m i).endState (p.chart i v)) where
  probe := p.probe a.ρ
  state := h.state
  anchor := (a.ideal.and h.target).mono fun ht => by rw [Sample.chart, recenter_zero]; exact ht.1.end ht.2
  slab i := (h.runs i).mono fun hr => by rw [Sample.chart, recenter_zero]; exact hr.slab
  eqn i := (h.runs i).mono fun hr =>
    ((tendsto_recenter _).eventually hr.ev).mono fun _ hy => ⟨hy.gauge, hy.depth⟩

lemma probeY : p.Probe a.ρ (fun i v => (a.m i).Y (p.chart i v)) :=
  h.transit.probe_state

private lemma first :
    Ribbon s 1 (fun i => (a.m i).Y) ∧ Ribbon s 1 (fun i => (a.m i).H) := by
  have r : BJet a.ρ p.w (fun i y => ((a.m i).rhs y ((a.m i).endState y))) p.z :=
    a.rhs h.clear .rfl h.transit
  have d : BJet a.ρ p.w (fun i y => (Xder (a.m i).Y y, Xder (a.m i).H y)) p.z :=
    r.congr_at fun i => (h.runs i).mono fun hr => hr.ev.mono fun _ hy => hy.velocity
  exact ⟨upgrade a.full h.state.fst (toZero d.fst), upgrade a.full h.state.snd (toZero d.snd)⟩

private lemma f1 : Ribbon s 1 (fun i => factor ∘ (a.m i).H) :=
  h.first.2.map_near h.Hlim (smoothFactor isGauge_one)

private lemma q1 : Ribbon s 1 (fun i => quotientMap ∘ (a.m i).H) :=
  h.first.2.rcLin quotientMap

private lemma b1 : Ribbon s 1 (fun i => shift ∘ (a.m i).H) :=
  h.first.2.map_near h.Hlim (smoothShift isGauge_one)

omit h [GaugeAPI] in
private lemma outgoing (a : Setup) (p : Sample) :
    Ribbon (p.test a.ρ) 2 (fun i => (a.m i).outgoing) :=
  ((a.dst p 2).rcLin Raw.A).rcBi ((p.spot a.ρ).thread 2) evalOne

private lemma xy {k : ℕ} (hk : k+1 ≤ 2)
    (hi : Ribbon s (k+1) (fun i y => ((a.m i).src ((a.m i).Y y)).cof⁻¹))
    (hf : Ribbon s (k+1) (fun i => factor ∘ (a.m i).H))
    (hq : Ribbon s (k+1) (fun i => quotientMap ∘ (a.m i).H)) :
    Ribbon s (k+1) (fun i => Xder (a.m i).Y) := by
  have m : Ribbon s (k+1) (fun i y => (gaugeM ((a.m i).H y))⁻¹) :=
    (hf.smul hq).rcInv (i := 0)
      (h.Hlim.map_nhds (f := gaugeM)
        (((smoothFactor isGauge_one).self_of_nhds.smul (cd_quotientMap contDiffAt_id)).continuousAt))
      (gaugeM_det isGauge_one)
  exact Sample.congr (hi.rcVec (m.rcVec (((outgoing a p).of_le hk).rcLin TAlg.e)))
    (fun i => (h.runs i).mono fun hr => hr.ev.mono fun _ hy => hy.XY)

private lemma xy1 : Ribbon s 1 (fun i => Xder (a.m i).Y) :=
  h.xy (by decide) (h.first.1.post_outer (a.invFrame h.clear .rfl h.probeY)) h.f1 h.q1

private lemma y2 : Ribbon s 2 (fun i => (a.m i).Y) :=
  upgrade a.full h.state.fst h.xy1

private lemma post : Bounds s (fun i y => (a.m i).src ((a.m i).Y y)) :=
  Bounds.post h.y2 (a.source h.clear .rfl h.probeY)

private lemma ein : Ribbon s 1 (fun i y => ((a.m i).incoming y).e) :=
  (h.post.cof.down.rcVec h.xy1).congr' fun _ _ => e_eval _ _

lemma factor2 : Ribbon s 2 (fun i => factor ∘ (a.m i).H) := by
  have l : Ribbon s 1 (fun i y => ((a.m i).incoming y).lam) :=
    (h.post.lam.rcBi h.xy1 evalOne).congr' fun _ _ => lam_eval _ _
  exact upgrade a.full h.f1.jet (Sample.congr
    (((l.add (h.b1.rcBi h.ein mdot)).sub ((outgoing a p).down.rcLin TAlg.lam)).mul h.f1)
    fun i => (h.runs i).mono fun hr => hr.ev.mono fun _ hy => hy.law.factorD)

lemma quotient2 : Ribbon s 2 (fun i => quotientMap ∘ (a.m i).H) := by
  have l : Ribbon s 1 (fun i y => ((a.m i).incoming y).γ) :=
    (h.post.gamma.rcBi h.xy1 evalOne).congr' fun _ _ => gamma_eval _ _
  have r := ((outgoing a p).down.rcLin TAlg.γ).map LorAlg.matCL
  exact upgrade a.full h.q1.jet (Sample.congr
    ((h.q1.rcMat ((l.add (h.ein.rcBi h.b1 CEFE.skew)).map LorAlg.matCL)).sub (r.rcMat h.q1))
    fun i => (h.runs i).mono fun hr => hr.ev.mono fun _ hy => hy.law.quotientD)

lemma y3 : Ribbon s 3 (fun i => (a.m i).Y) :=
  upgrade a.full h.state.fst
    (h.xy le_rfl (h.y2.post (a.invFrame h.clear .rfl h.probeY)) h.factor2 h.quotient2)

lemma safe : Safe s (fun i => (a.m i).H) :=
  ⟨h.first.2, h.factor2, h.quotient2,
    fun i => (h.runs i).mono fun hr => by rw [p.center]; exact hr.evGauge,
    _, isGauge_one, h.Hlim⟩

end Arrival

end

end Recolor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
