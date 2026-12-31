module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.ReapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Ideal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Probe
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Beam
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.SlabMono
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology

/-!
# Applications on the old slab

* Around the cut, assemble perturbed solutions (early part from the news
  filling, late part from evolution) in a preliminary gauge, with good
  ramified convergence; then solve again for AP gauge. Result: `reap`.
* For the ideal seed, complete the cap at the corner by filling in
  divided curvature. Result: `completion`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set SmoothBranching.Cartan Kerr SmoothBranching.Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Single-patch lemma for the preliminary gauge
-/
section

variable {z y : V 4} {k j : ℕ∞ω} {c b : Cap}

variable {ε : ℝ} {Y : V 4 → V 4} {L : V 4 → ℝ}

/-- The main fields (as opposed to divided curvature) agree. -/
def Main (c b : Cap) (z : V 4) : Prop := c.g z = b.g z ∧ c.Ω z = b.Ω z

lemma Main.physical (h : Main c b z) : c.physical z = b.physical z := by
  rw [Cap.physical, Cap.physical, h.1, h.2]

lemma Law.same_d (h : Law c z) (h' : Law b z) (e : ∀ᶠ q in 𝓝 z, Main c b q) :
    c.d z = b.d z := by
  apply smul_right_injective _ h.pos.ne'
  beta_reduce
  rw [← h.divided, e.self_of_nhds.2, ← h'.divided]
  exact weyl_congr (e.mono fun _ => And.left)

lemma same_pack (hk : 2 ≤ k) (hj : 2 ≤ j) (hz : x z ∈ Ico 0 2)
    (h : ∀ᶠ q in 𝓝[side] z, Clear k c q q)
    (h' : ∀ᶠ q in 𝓝[side] z, Clear j b q q)
    (e : ∀ᶠ q in 𝓝[side] z, Main c b q) :
    pack c =ᶠ[𝓝[side] z] pack b := by
  have d : ∀ᶠ q in 𝓝[side] z, 0 < x q → c.d q = b.d q := by
    filter_upwards [h, h', eventually_eventually_nhdsWithin.mpr e] with q h h' e hq
    exact (h.law hq).same_d (h'.law hq) ((ev_inside hq) ▸ e)
  refine pack_agree ((h.self_of_nhdsWithin hz.1).metric.contDiffAt.of_le hk)
    ((h'.self_of_nhdsWithin hz.1).metric.contDiffAt.of_le hj) (e.mono fun _ => And.left) ?_
  filter_upwards [h, h', eventually_eventually_nhdsWithin.mpr d,
    eventually_mem_nhdsWithin, (ev_lt hz.2).filter_mono nhdsWithin_le_nhds]
      with q h h' e lo hi
  exact side_close ⟨lo, hi⟩ h.cd.continuousAt h'.cd.continuousAt e

/-- Same boundary calibration. -/
def Sync (c b : Cap) (z : V 4) : Prop :=
  c.g z = b.g z ∧ fderiv ℝ c.Ω z = fderiv ℝ b.Ω z

lemma Sync.trans {a : Cap} (e : Sync c b z) (f : Sync b a z) : Sync c a z :=
  ⟨e.1.trans f.1, e.2.trans f.2⟩

lemma Clear.admits (h : Clear j c z z) (g : Center k b z)
    (e : x z = 0 → Sync c b z) : Admits j c z where
  lt := g.lt
  toClear := h
  pairing hz := by rw [(e hz).1, (e hz).2]; exact g.pairing hz
  round hz := by rw [(e hz).1]; exact g.round hz

lemma Clear.sync (h : Clear j c z z) (g : Center k b z)
    (e : ∀ᶠ q in 𝓝[side] z, Main c b q) (hz : x z = 0) : Sync c b z :=
  ⟨(e.self_of_nhdsWithin hz.ge).1,
    side_deriv hz.ge (h.Ω_diff hz) (g.Ω_diff hz) (e.mono fun _ => And.right)⟩

lemma Sync.transfer (ε : ℝ) {M : V 4 → ℝ}
    (hz : x z = 0) (h : Ready j Y L c z) (h' : Ready j Y M b z)
    (e : Sync c b (Y z)) (em : L z = M z) :
    Sync (transfer ε Y L c) (transfer ε Y M b) z := by
  constructor
  · simp only [Collar.transfer, Coord.pullback, em, e.1]
  · rw [h.face ε hz, h'.face ε hz, em, e.2]

variable {m : ℕ}

lemma Ram.change (ev : Even m)
    {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {f g : ι → V 4 → F} {f₀ g₀ : V 4 → F}
    (h : Ram m k l f f₀ z)
    (e : ∀ᶠ p in l ×ˢ 𝓝[side] z, f p.1 p.2 = g p.1 p.2)
    (e₀ : f₀ =ᶠ[𝓝[side] z] g₀) : Ram m k l g g₀ z := by
  rintro p hp ht rfl
  have t := tendsto_power ev hp ht
  exact (h p hp ht rfl).congr ((tendsto_fst.prodMk (t.comp tendsto_snd)).eventually e)
    (t.eventually e₀)

/-- Adequate input to AP normalization (near z). -/
structure Input (k : ℕ∞ω) (m : ℕ) (u : ℕ → Cap) (c : Cap) (z : V 4) : Prop where
  valid : ∀ᶠ p in atTop ×ˢ 𝓝[side] z, Admits k (u p.1) p.2
  conv : ∀ᶠ q in 𝓝[side] z, Ram m k atTop (fun i => pack (u i)) (pack c) q

/-- Source in the slab, pulled into the preliminary chart and giving
appropriate input there. -/
structure Patch (k : ℕ∞ω) (m : ℕ) (ε : ℝ) (Y : V 4 → V 4)
    (M : ℕ → V 4 → ℝ) (u : ℕ → Cap) (c : Cap) (z : V 4) : Prop
    extends Input k m (fun i => transfer ε Y (M i) (u i)) c z where
  span : ∀ᶠ p in atTop ×ˢ 𝓝[side] z, Span k Y (M p.1) p.2

variable {ι : Type}

lemma again {X : Type} [TopologicalSpace X] {l : Filter ι} {P : ι × X → Prop}
    {S : Set X} {p : X} (h : ∀ᶠ z in l ×ˢ 𝓝[S] p, P z) :
    ∀ᶠ q in 𝓝[S] p, ∀ᶠ z in l ×ˢ 𝓝[S] q, P z := by
  obtain ⟨I, hI, T, hT, H⟩ := mem_prod_iff.mp h
  have e : ∀ᶠ q in 𝓝[S] p, ∀ᶠ z in 𝓝[S] q, z ∈ T := eventually_eventually_nhdsWithin.mpr hT
  exact e.mono fun _ h => mem_prod_iff.mpr ⟨I, hI, T, h, H⟩

lemma Ram.transfer (ε : ℝ) (hj : k+1+1 ≤ j) (ev : Even m)
    {r : Root ι} {M : ι → V 4 → ℝ} {u : ι → Cap}
    (h : ∀ᶠ p in r.l ×ˢ 𝓝[side] z, Ready j Y (M p.1) (u p.1) p.2)
    (scale : r.At (k+1+1) M z)
    (conv : Ram m k r.l (fun i => pack (u i) ∘ Y) (pack (u r.ref) ∘ Y) z) :
    Ram m k r.l (fun i => pack (transfer ε Y (M i) (u i)))
      (pack (transfer ε Y (M r.ref) (u r.ref))) z := by
  rintro p hp ht rfl
  let s : Probe ι (V 4 × ℝ) (V 4) := ⟨r, p, fun _ => power m⟩
  have cs : s.Converges k := (cd_power m hp).tendsCAt
  have t := tendsto_power ev hp ht
  have h' := (tendsto_fst.prodMk (t.comp tendsto_snd)).eventually h
  have cy := ((r.focus _).eventually h').self_of_nhds.chart
  have hj2 : 2 ≤ j := le_trans (by rw [add_assoc]; exact le_add_self) hj
  have f : (s.push fun _ => Y).Fields k u := Probe.fields
    (h'.mono fun _ h => h.metric.contDiffAt.of_le hj2) (conv p hp ht rfl)
  exact (Probe.fields_transfer ε (Probe.two_fixed cs (cy.of_le (hj.trans le_self_add)))
    (Probe.two_fixed cs (cy.fderiv_right (by gcongr))) (Probe.two_of_at cs scale) f).pack_val

/-- If the pull at the reference gives the centered solution, it suffices
to have ramified convergence of the original pack (as seen from the preliminary
chart, i.e., precomposing by Y here); calibration at scri synchronized, and
sufficiently good convergence of the scale multiplier. -/
lemma prepare [CurvatureAPI] (hk : 2 ≤ k) (hj : k+1+1 ≤ j) (ev : Even m)
    (he : ε ≠ 0)
    (center : ∀ᶠ q in 𝓝[side] z, Center k c q)
    (a : ℕ → ι) (o : ι) (M : ι → V 4 → ℝ) (u : ι → Cap)
    (ready : ∀ᶠ p in (Root.adjoin atTop a o).l ×ˢ 𝓝[side] z,
      Ready j Y (M p.1) (u p.1) p.2 ∧ (x p.2 = 0 →
        Sync (u p.1) (u o) (Y p.2) ∧ M p.1 p.2 = M o p.2))
    (ref : ∀ᶠ q in 𝓝[side] z, Main (transfer ε Y (M o) (u o)) c q)
    (scale : ∀ᶠ q in 𝓝[side] z, TendsCAt (k+1+1) atTop (M ∘ a) (M o) q)
    (conv : ∀ᶠ q in 𝓝[side] z, Ram m k atTop (fun i => pack (u (a i)) ∘ Y)
      (pack (u o) ∘ Y) q) :
    Patch k m ε Y (M ∘ a) (u ∘ a) c z := by
  have low : k ≤ j := le_self_add.trans (le_self_add.trans hj)
  have hj2 : 2 ≤ j := hk.trans low
  let r := Root.adjoin atTop a o
  have tr : Tendsto a atTop r.l := Root.tendsto_adjoin
  have h := ready.mono fun _ => And.left
  have r₀ := (r.focus _).eventually h
  have c₀ := r₀.mono fun _ h => h.clear hj2 he
  have new := ((tr.comp tendsto_fst).prodMk tendsto_snd).eventually ready
  have ref' := eventually_eventually_nhdsWithin.mpr ref
  refine ⟨⟨?_, ?_⟩, new.mono fun _ h => h.1.toSpan.mono low⟩
  · filter_upwards [new, tendsto_snd.eventually r₀, tendsto_snd.eventually c₀,
      tendsto_snd.eventually ref', tendsto_snd.eventually center] with p hp r₀ c₀ e g
    exact ((hp.1.clear hj2 he).mono low).admits g fun hz =>
      (Sync.transfer ε hz hp.1 r₀ (hp.2 hz).1 (hp.2 hz).2).trans (c₀.sync g e hz)
  · filter_upwards [again h, scale, conv, eventually_mem_nhdsWithin,
      eventually_eventually_nhdsWithin.mpr c₀, eventually_eventually_nhdsWithin.mpr center,
      ref'] with q h s t hq c₀ g ref
    have e := same_pack hj2 hk ⟨hq, (g.self_of_nhdsWithin hq).lt⟩ c₀
      (g.mono fun _ g => g.toClear) ref
    have p := Ram.transfer ε hj ev h (Root.at_adjoin s)
      (fun p hp ht e => Root.at_adjoin (t p hp ht e))
    have w := p.change (g := fun i => pack (transfer ε Y (M i) (u i))) ev
      (.of_forall fun _ => rfl) e
    exact fun p hp ht e => (w p hp ht e).reindex tr

lemma replace_cap (h : Admits j c z) (e : fields c =ᶠ[𝓝 z] fields b) :
    Admits j b z ∧ pack c z = pack b z := by
  have g : c.g =ᶠ[𝓝 z] b.g := e.mono fun _ => congrArg Prod.fst
  have o : c.Ω =ᶠ[𝓝 z] b.Ω := e.mono fun _ => congrArg (Prod.fst ∘ Prod.snd)
  have d : c.d =ᶠ[𝓝 z] b.d := e.mono fun _ => congrArg (Prod.snd ∘ Prod.snd)
  have p : c.physical =ᶠ[𝓝 z] b.physical :=
    (g.and o).mono fun _ => Main.physical
  refine ⟨{ h with
    metric := h.metric.congr g.symm
    Ω := h.Ω.congr_of_eventuallyEq o.symm
    cd := h.cd.congr_of_eventuallyEq d.symm
    law := fun hz => ⟨o.eq_of_nhds ▸ (h.law hz).pos, ricci_congr p ▸ (h.law hz).ricci, by
      rw [← d.eq_of_nhds, ← o.eq_of_nhds, ← weyl_congr g, (h.law hz).divided]⟩
    scri := o.eq_of_nhds ▸ h.scri
    pairing := by rw [← g.eq_of_nhds, ← o.fderiv_eq]; exact h.pairing
    round := g.eq_of_nhds ▸ h.round
    smooth := fun hz => ((h.smooth hz).and e.symm.eventually_nhds).mono
      fun _ h => h.1.congr_of_eventuallyEq h.2 }, ?_⟩
  exact Prod.ext g.eq_of_nhds (Prod.ext (funext fun i => (g.pd i).eq_of_nhds)
    (Prod.ext (funext fun i => funext fun j => ((g.pd j).pd i).eq_of_nhds) d.eq_of_nhds))

lemma puff_near {X : Type} [TopologicalSpace X] {l : Filter ι} {P : ι × X → Prop} {p : X}
    (h : ∀ᶠ z in l ×ˢ 𝓝 p, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 p, ∀ᶠ q in 𝓝 z.2, P (z.1, q) := by
  simpa only [nhdsWithin_univ] using puffWithin (s := univ) (nhdsWithin_univ p ▸ h)

lemma near_side {l : Filter ι} {P : ι × V 4 → Prop}
    (h : ∀ᶠ p in l ×ˢ 𝓝 z, P p) : ∀ᶠ p in l ×ˢ 𝓝[side] z, P p :=
  h.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)

lemma Input.replace (ev : Even m) {u v : ℕ → Cap} (h : Input k m u c z)
    (e : ∀ᶠ p in atTop ×ˢ 𝓝 z, fields (u p.1) p.2 = fields (v p.1) p.2) :
    Input k m v c z := by
  have h' := (h.valid.and (near_side (puff_near e))).mono fun p h =>
    replace_cap (b := v p.1) h.1 h.2
  refine ⟨h'.mono fun _ => And.left, ?_⟩
  filter_upwards [h.conv, again (h'.mono fun _ => And.right)] with q h e
  exact h.change ev e .rfl

end

/-!
## The early image in the news filling
-/
section

variable {r : NP.Rig} {k : ℕ∞ω} {b : Slab} {z y : V 4}

/-- Good position of the image y of z in the filling's coordinates. -/
public structure Land (r : NP.Rig) (z y : V 4) : Prop where
  room : x z < 2
  ne : y ≠ 0
  interior : 0 < x z → y ∈ interior r.K
  scri : x z = 0 → y ∈ NP.scri
  outside : x z < 0 → y ∉ NP.cone

public lemma land (hr : r.Good) (h : b.Early k r) (hz : z ∈ b.lo) :
    ∀ᶠ q in 𝓝 z, Land r q (b.past.χ q) := by
  obtain ⟨mem, e⟩ := h.cut.mapsTo hz
  obtain ⟨m, f, _⟩ := (h.local_iff mem).self_of_nhds.mp mem
  have ne : b.past.χ z ≠ 0 := fun a => h.vertex.2.ne ((congrArg _ a).symm.trans e)
  have c := (h.chart hz).1.continuousAt
  have fw := ((hr.cd_F _ (hr.sub m)).continuousAt.comp c).eventually
    (lt_mem_nhds ((neg_neg_of_pos hr.wall_pos).trans_le f))
  filter_upwards [ev_lt hz.1.2.1, c.eventually_ne ne, h.scri_cut hz,
    fw, c.eventually (hr.local_iff _ m)] with q room ne s w e
  refine ⟨room, ne, fun hz => hr.interior_iff.mpr ?_, s.2.mpr,
    fun hz => mt s.1.mp hz.not_ge⟩
  have m := e.mpr ⟨s.1.mpr hz.le, w.le⟩
  exact ⟨m, (hr.scri_or_inside m).resolve_left (mt s.2.mp hz.ne'), w⟩

public lemma sliced_metric {g : V 4 → Mat 4 4} (hc : ContDiffAt ℝ k g y)
    (h : ∀ᶠ q in 𝓝 y, Sliced (g q)) : IsMetricAt k g y :=
  ⟨hc, h.mono fun _ h => h.isSymm, h.self_of_nhds.toLorentz.det_ne⟩

variable {a : V 4 → V 4} {f g : Filling}

public lemma Land.clear (hr : r.Good) (hf : f.Good r a) (h : Land r z y)
    (hz : 0 ≤ x z) : Clear ∞ f.toCap z y := by
  have m : y ∈ r.K ∧ y ∈ hf.U := by
    rcases hz.eq_or_lt with e | p
    · exact ⟨hr.lower (h.scri e.symm), hf.valid.sub (h.scri e.symm)⟩
    · exact ⟨interior_subset (h.interior p), (hf.in_body (h.interior p)).1⟩
  have c := hf.cd_d m.1 h.ne
  have g := hf.regular m.2
  refine ⟨g.1, g.2, c.self_of_nhds, fun p => ?_,
    fun e => hf.valid.zero _ (h.scri e), fun _ => ?_⟩
  · have hi := hf.in_body (h.interior p)
    exact ⟨hf.valid.positive _ hi, hf.valid.vacuum _ hi, hf.divided m.1 h.ne⟩
  · filter_upwards [hf.valid.isOpen.mem_nhds m.2, c] with q hq d
    have g := hf.regular hq
    exact g.1.contDiffAt.prodMk (g.2.prodMk d)

lemma Land.sync (hf : f.Good r a) (hg : g.Good r a) (h : Land r z y)
    (hz : x z = 0) : Sync f.toCap g.toCap y :=
  let s := hf.face (h.scri hz)
  let t := hg.face (h.scri hz)
  ⟨s.1.trans t.1.symm, s.2.trans t.2.symm⟩

def sep (y : V 4) := y 0 - rad (sp y)

lemma sep_zero (h : Land r z y) (hz : x z = 0) : sep y = 0 :=
  sub_eq_zero.mpr (h.scri hz).1.symm

lemma sep_sign (hr : r.Good) (h : Land r z y) :
    ∃ c : ℝ, 0 < c ∧ sep y = c * x z := by
  rcases lt_trichotomy 0 (x z) with hz | hz | hz
  · have hy : 0 < sep y := sub_pos.mpr (hr.interior_iff.mp (h.interior hz)).2.1.1
    exact ⟨_, div_pos hy hz, (div_mul_cancel₀ _ hz.ne').symm⟩
  · exact ⟨1, zero_lt_one, by rw [sep_zero h hz.symm, ← hz, mul_zero]⟩
  · have hy : sep y < 0 := sub_neg.mpr (not_le.mp (h.outside hz))
    exact ⟨_, div_pos_of_neg_of_neg hy hz, (div_mul_cancel₀ _ hz.ne).symm⟩

variable {Y : V 4 → V 4}

lemma sep_diff (hy : sp (Y z) ≠ 0) (cy : DifferentiableAt ℝ Y z)
    (hd : (jacmat Y z).det ≠ 0) : fderiv ℝ (sep ∘ Y) z ≠ 0 := by
  let v := (jacmat Y z)⁻¹ *ᵥ e₀
  have t : HasTan z v Y e₀ := ⟨cy, by
    rw [← jacmat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]⟩
  have hx : x (Y z) < 2 := (sub_lt_self_iff _).mpr (rad_pos_iff.mpr hy)
  have s : HasTan z v (sep ∘ Y) 1 := by
    rw [show sep = fun y => y 0 - (2 - x y) from
      funext fun _ => by rw [x, sub_sub_cancel]; rfl]
    exact tan_adjust ((t.eval 0).sub ((HasTan.const z v 2).sub
      (t.comp ⟨differentiableAt_x hx, xe₀ hx⟩))) (by rw [e₀_time, sub_zero, sub_zero])
  exact fun h => one_ne_zero ((s.eq).symm.trans (DFunLike.congr_fun h v))

open SmoothBranching.Division
variable {m : ℕ}

/-- Lift the transition through depth ramifications at scri. The depth
functions differ by a positive smooth multiplier. -/
lemma lift_face {p : V 4 × ℝ} (hk : k ≤ ∞) (hm : 0 < m) (hr : r.Good)
    (hp : x p.1 < 2) (ht : p.2 ^ m < 2) (e : power m p = z)
    (hz : x z = 0) (cy : ContDiffAt ℝ (k+1) Y z) (hd : (jacmat Y z).det ≠ 0)
    (h : ∀ᶠ q in 𝓝 z, Land r q (Y q)) :
    ∃ φ : V 4 × ℝ → V 4, φ p 0 = 0 ∧ sp (φ p) ≠ 0 ∧ ContDiffAt ℝ k φ p ∧
      Filling.ram m ∘ φ =ᶠ[𝓝 p] Y ∘ power m := by
  subst z
  have l := h.self_of_nhds
  have ne : sp (Y (power m p)) ≠ 0 := by
    intro e
    apply l.ne
    nth_rewrite 1 [← tx_sp (Y (power m p))]
    rw [← (l.scri hz).1, e, rad_zero, tx_zero_zero]
  let D := quot x (sep ∘ Y)
  have c : ContDiffAt ℝ (k+1) (sep ∘ Y) (power m p) :=
    ((contDiffAt_apply ℝ ℝ 0 _).sub ((contDiffAt_rad ne).comp _ contDiff_sp.contDiffAt)).comp _ cy
  have cd := contDiffAt_quot hk (contDiffAt_x l.room) c (dx_ne l.room)
    (h.mono fun _ => sep_zero)
  have pos : 0 < D (power m p) :=
    quot_pos (contDiffAt_x l.room) (c.of_le le_add_self) (dx_ne l.room)
      (sep_diff ne ((cy.of_le le_add_self).differentiableAt one_ne_zero) hd) hz
      (h.mono fun _ => sep_sign hr)
  have cp := cd_power (k := k) m hp
  have t := cp.continuousAt
  refine ⟨fun q => tx (D (power m q) ^ (m : ℝ)⁻¹ * q.2) (sp (Y (power m q))), ?_,
    by rwa [sp_tx], ?_, ?_⟩
  · exact mul_eq_zero_of_right _ (eq_zero_of_pow_eq_zero ((x_power hp ht).symm.trans hz))
  · exact (((cd.comp p cp).rpow_const_of_ne pos.ne').mul contDiffAt_snd).tx
      (contDiff_sp.contDiffAt.comp _ ((cy.of_le le_self_add).comp p cp))
  · filter_upwards [t.eventually h, t.eventually (cd.continuousAt.eventually
      (le_mem_nhds pos)), ev_power hp ht] with q h pos hq
    have e : D (power m q) * x (power m q) = sep (Y (power m q)) :=
      quot_mul (u := sep ∘ Y) (sep_zero h)
    rw [Function.comp_apply, Function.comp_apply, Filling.ram, sp_tx, tx_zero, mul_pow,
      Real.rpow_inv_natCast_pow pos hm.ne', ← x_power hq.1 hq.2, e, sep, add_sub_cancel, tx_sp]

lemma pd_tends {g : ℕ → V 4 → Mat 4 4} {g₀ : V 4 → Mat 4 4}
    (h : TendsCAt (k+1) atTop g g₀ z) (i : Fin 4) :
    TendsCAt k atTop (fun a => pd i (g a)) (pd i g₀) z :=
  (h.fderiv_right le_rfl).clm_apply (tendsCAt_const tendsto_const_nhds)

lemma pack_conv {c : Cap} {u : ℕ → Cap}
    (g : TendsCAt (k+1+1) atTop (fun a => (u a).g) c.g z)
    (d : TendsCAt k atTop (fun a => (u a).d) c.d z) :
    TendsCAt k atTop (fun a => pack (u a)) (pack c) z :=
  (g.of_le (by rw [add_assoc]; exact le_self_add)).prodMk
    ((TendsCAt.pi fun i => (pd_tends g i).of_le le_self_add).prodMk
      ((TendsCAt.pi fun i => TendsCAt.pi fun j => pd_tends (pd_tends g j) i).prodMk d))

variable {u : ℕ → Filling} {j : ℕ}

/-- Convergence on the original pack of the early patch. At scri we use
the lift and ramified convergence in filling coordinates. -/
lemma fill_ram (hk : k ≤ j) (hm : 4*j+4 ≤ m) (ev : Even m)
    (hr : r.Good) (hc : Filling.Conv r atTop u f)
    (hz : z ∈ side) (cy : ContDiffAt ℝ (k+1) Y z) (hd : (jacmat Y z).det ≠ 0)
    (h : ∀ᶠ q in 𝓝 z, Land r q (Y q)) :
    Ram m k atTop (fun i => pack (u i).toCap ∘ Y) (pack f.toCap ∘ Y) z := by
  have hk' : k ≤ ∞ := hk.trans (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  have l := h.self_of_nhds
  rcases (show 0 ≤ x z from hz).lt_or_eq with hz | hz
  · obtain ⟨g, _, d⟩ := hc.bulk _ (l.interior hz)
    apply Ram.of_local
    exact (cy.of_le le_self_add).tendsCAt.andThen ((pack_conv (k := ∞) g d).of_le hk')
  rintro p hp ht rfl
  obtain ⟨φ, h0, ne, cd, e⟩ := lift_face hk' (by omega) hr hp ht rfl hz.symm cy hd h
  have hs : (Filling.ram m ∘ φ) p ∈ NP.scri := e.eq_of_nhds.symm ▸ l.scri hz.symm
  have t := hc.face j m hm ev _ h0 ne hs
  exact (cd.tendsCAt.andThen (t.of_le hk)).congr
    ((tendsto_snd.eventually e).mono fun q => congrArg (pack (u q.1).toCap))
    (e.mono fun _ => congrArg (pack f.toCap))

end

/-!
## The two source charts
-/
section

-- Setup for applying the solver to perturbed solutions.

set_option genSizeOf false in
set_option genInjectivity false in
structure Frame where
  k : ℕ
  m : ℕ
  hk : 10 ≤ k
  even : Even m
  hm : 4*(k+100)+4 ≤ m
  ε : ℝ
  he : ε ≠ 0
  r : NP.Rig
  hr : r.Good
  a : V 4 → V 4
  f : Filling
  u : ℕ → Filling
  hf : f.Good r a
  hu : ∀ᶠ i in atTop, (u i).Good r a
  hc : Filling.Conv r atTop u f
  s : Sol
  row : ADS.Star.Row
  hs : s.Good (k+100) row ε r f
  G : ℕ → V 4 → Mat 4 4
  hG : Evolved (k+100) s u G
  θ : V 4 → ℝ
  cutoff : ContDiff ℝ ∞ θ
  θ_bound (z) : θ z ∈ Icc 0 1
  off {z} : x z = 0 → θ =ᶠ[𝓝 z] 0
  on {z} : z ∈ s.b.hi → θ =ᶠ[𝓝 z] 1

variable {z : V 4}

lemma on_high {k : ℕ∞ω} {b : Cut} (h : b.Regular k) (hz : z ∈ b.hi) : 0 < x z :=
  (h.bounds (rad_N hz.1.2.1)).1.trans_le hz.2

lemma finite_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

lemma ev_chart {k : ℕ} (hk : 1 ≤ (k : ℕ∞ω)) {Y : V 4 → V 4}
    (h : ContDiffAt ℝ k Y z ∧ (jacmat Y z).det ≠ 0) :
    ∀ᶠ q in 𝓝 z, ContDiffAt ℝ k Y q ∧ (jacmat Y q).det ≠ 0 :=
  have j := h.1.jacmat (show 0+1 ≤ (k : ℕ∞ω) by rwa [zero_add])
  (h.1.eventually (by simp)).and (j.continuousAt.matrix_det.eventually_ne h.2)

namespace Frame

variable (t : Frame)

-- Y, Z : maps into early and late coordinates, respectively, same as
-- for the reference solution. R : reference scale multiplier.

abbrev b := t.s.b
abbrev Y := t.b.past.χ
abbrev Z := t.b.late.χ
abbrev R := t.s.R

-- Orders k < J (input convergence) < D (regularity) < high (supplied)

def J : ℕ∞ω := t.k+10

def D : ℕ∞ω := t.J+1+1
abbrev high : ℕ := t.k + 100

lemma two : 2 ≤ t.J := (show (2 : ℕ∞ω) ≤ 10 by decide).trans le_add_self

lemma slack : t.D + 2 ≤ t.high := by
  unfold D J high
  rw [Nat.cast_add, Nat.cast_ofNat]
  simp only [add_assoc]
  exact add_le_add le_rfl (by decide)

lemma d_one : t.D + 1 ≤ t.high := (add_le_add le_rfl (by decide)).trans t.slack

lemma d_le : t.D ≤ t.high := le_self_add.trans t.slack

lemma jd : t.J ≤ t.D := le_self_add.trans le_self_add

lemma j_le : t.J ≤ t.high := t.jd.trans t.d_le

lemma one : 1 ≤ (t.high : ℕ∞ω) := le_add_self.trans t.d_one

lemma center (hz : z ∈ t.b.cut) : ∀ᶠ q in 𝓝[side] z, Center t.J t.s.cap q :=
  (t.hs.center _ hz).mono fun _ h => h.mono t.j_le

lemma early_span (hz : z ∈ t.b.lo) :
    ∀ᶠ q in 𝓝 z, Span t.D t.Y t.R q := by
  have c := ev_chart t.one (t.hs.shape.past.chart hz)
  have e := t.hs.fits.early hz
  have d : ∀ᶠ q in 𝓝 z, x q = 0 → ∀ᶠ y in 𝓝 q,
      ContDiffAt ℝ ∞ t.Y y ∧ ContDiffAt ℝ ∞ t.R y := by
    by_cases h : x z = 0
    · exact (t.hs.fits.scri hz h).eventually_nhds.mono fun _ s _ =>
        s.mono fun _ h => ⟨h.1, h.2.1⟩
    · exact (continuous_x.continuousAt.eventually_ne h).mono fun _ ne h => absurd h ne
  filter_upwards [c, e, d] with q c e d using
    ⟨c.1.of_le t.d_one, c.2, e.1.of_le t.d_le, e.2.1, d⟩

/--
Use the reference R unchanged near scri, where we shouldn't attempt
high ordinary continuity of division by transverse coordinates; further
inside, blend into a scale that fixes the provisional conformal factor
to x, simplifying gluing to the late patch.
-/
def scale (u : Filling) (z : V 4) :=
  (1 - t.θ z) * t.R z + t.θ z * (x z / u.Ω (t.Y z))

abbrev M := t.scale ∘ t.u
abbrev past := Filling.toCap ∘ t.u

lemma off' (h : t.θ z = 0) (u : Filling) : t.scale u z = t.R z := by
  rw [scale, h, zero_mul, add_zero, sub_zero, one_mul]

lemma scale_scri (hz : x z = 0) (u : Filling) : t.scale u =ᶠ[𝓝 z] t.R :=
  (t.off hz).mono fun _ h => t.off' h u

lemma scale_ready {j : ℕ∞ω} (hj : j ≤ ∞) (s : Span j t.Y t.R z)
    (h : Land t.r z (t.Y z)) (hz : 0 ≤ x z)
    {u : Filling} (g : u.Good t.r t.a) : Ready j t.Y (t.scale u) u.toCap z := by
  have c := (h.clear t.hr g hz).mono hj
  rcases hz.eq_or_lt with hz | hz
  · have e := t.scale_scri hz.symm u
    refine ⟨⟨s.chart, s.det, s.factor.congr_of_eventuallyEq e, e.eq_of_nhds.symm ▸ s.pos,
      fun hz => ?_⟩, c⟩
    filter_upwards [s.sm hz, e.eventually_nhds] with _ s e using
      ⟨s.1, s.2.congr_of_eventuallyEq e⟩
  have d := (t.cutoff.of_le hj).contDiffAt (x := z)
  refine ⟨⟨s.chart, s.det, ?_, ?_, fun e => absurd e hz.ne'⟩, c⟩
  · exact ((contDiffAt_const.sub d).mul s.factor).add (d.mul ((contDiffAt_x h.room).div
      (c.Ω.comp _ (s.chart.of_le le_self_add)) (c.law hz).pos.ne'))
  · have b := t.θ_bound z
    exact convex_Ioi (0 : ℝ) s.pos (div_pos hz (c.law hz).pos)
      (sub_nonneg.mpr b.2) b.1 (sub_add_cancel _ _)

lemma scale_tends (s : Span t.D t.Y t.R z) (h : Land t.r z (t.Y z)) (hz : 0 ≤ x z) :
    TendsCAt t.D atTop t.M (t.scale t.f) z := by
  rcases hz.eq_or_lt with hz | hz
  · exact s.factor.tendsCAt.congr
      ((tendsto_snd.eventually (t.off hz.symm)).mono fun p h => (t.off' h (t.u p.1)).symm)
      (t.scale_scri hz.symm t.f).symm
  have o := (t.hc.bulk _ (h.interior hz)).2.1
  have le := t.d_le.trans (finite_inf _)
  have q := (s.chart.of_le le_self_add).tendsCAt.andThen (o.of_le le)
  have p := t.hf.valid.positive _ (t.hf.in_body (h.interior hz))
  have d := (t.cutoff.of_le le).contDiffAt (x := z)
  exact ((contDiffAt_const.sub d).mul s.factor).tendsCAt.add (d.tendsCAt.mul
    ((contDiffAt_x h.room).tendsCAt.div q p.ne'))

lemma scale_ref (hz : 0 ≤ x z) (e : t.R z * t.f.Ω (t.Y z) = x z) :
    t.scale t.f z = t.R z := by
  rcases hz.eq_or_lt with h | h
  · exact (t.scale_scri h.symm _).eq_of_nhds
  have ne := (mul_ne_zero_iff.mp (e.symm ▸ h.ne')).2
  rw [scale, (div_eq_iff ne).mpr e.symm, ← add_mul, sub_add_cancel, one_mul]

lemma early_patch [CurvatureAPI] (hz : z ∈ t.b.lo) :
    Patch t.J t.m t.ε t.Y t.M t.past t.s.cap z := by
  have hi := t.d_le.trans (finite_inf _)
  have l := land t.hr t.hs.shape.past hz
  have setup := (eventually_mem_nhdsWithin (a := z) (s := side)).and
    (((t.early_span hz).and l).filter_mono nhdsWithin_le_nhds)
  have c := t.center hz.1
  refine prepare t.two le_rfl t.even t.he c t.u t.f t.scale Filling.toCap ?_ ?_ ?_ ?_
  · have ev : ∀ᶠ u in (Root.adjoin atTop t.u t.f).l, u.Good t.r t.a := ⟨t.hu, t.hf⟩
    filter_upwards [tendsto_snd.eventually setup, tendsto_fst.eventually ev]
      with ⟨u, q⟩ ⟨hq, s, h⟩ g
    exact ⟨t.scale_ready hi s h hq g, fun e => ⟨h.sync g t.hf e,
      ((t.scale_scri e u).trans (t.scale_scri e t.f).symm).eq_of_nhds⟩⟩
  · have e := t.hs.fits.early hz
    filter_upwards [c, eventually_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with q c hq e
    obtain ⟨o, g⟩ := e.2.2 hq
    simp only [Main, transfer, t.scale_ref hq o, c.omega]
    exact ⟨g.symm, o⟩
  · exact setup.mono fun _ h => t.scale_tends h.2.1 h.2.2 h.1
  · filter_upwards [setup, l.eventually_nhds.filter_mono nhdsWithin_le_nhds]
      with q ⟨hq, s, _⟩ l
    exact fill_ram t.j_le t.hm t.even t.hr t.hc hq (s.mono t.jd).chart s.det l

abbrev Geo := V 4 → Mat 4 4

/-- Use the physical metric itself in the late patch. -/
def bare (g : Geo) : Cap where
  g := g
  Ω := 1
  d := riemann g

lemma bare_phys (g : Geo) : (bare g).physical = g := by
  funext z
  simp [bare, Cap.physical]

lemma bare_clear {k : ℕ∞ω} {g : Geo} {y : V 4} (hz : 0 < x z)
    (h : IsMetricAt (k+2) g y) (hr : ricci g y = 0) : Clear k (bare g) z y :=
  ⟨h.of_le le_self_add, contDiffAt_const, h.riemann_contDiffAt le_rfl,
    fun _ => ⟨zero_lt_one, by rwa [bare_phys], by
      have e := h.schouten_eq_iff 0
      rw [zero_div, zero_smul] at e
      change weyl g y = (1:ℝ) • riemann g y
      rw [one_smul, weyl, e.mpr hr, kulkarni_zero, sub_zero]⟩,
    fun e => absurd e hz.ne', fun e => absurd e hz.ne'⟩

abbrev late := bare ∘ t.G

lemma pos (hz : z ∈ t.b.hi) : 0 < x z := on_high t.hs.shape.cut hz

lemma late_patch [CurvatureAPI] (hz : z ∈ t.b.hi) :
    Patch t.J t.m t.ε t.Z (fun _ => x) t.late t.s.cap z := by
  have c := t.center hz.1
  have s : ∀ᶠ q in 𝓝[side] z, 0 < x q ∧ Span t.D t.Z x q := by
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [ev_pos (t.pos hz), ev_lt hz.1.2.1,
      ev_chart t.one (t.hs.shape.late.chart hz)] with q h l a
    exact ⟨h, a.1.of_le t.d_one, a.2, contDiffAt_x l, h, fun e => absurd e h.ne'⟩
  have m := (t.hs.shape.late.cut.mapsTo hz).1
  have v := t.hs.fits.future.vacuum m
  have a : Tendsto t.Z (𝓝[side] z) (𝓝 (t.Z z)) :=
    (t.hs.shape.late.chart hz).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

  refine prepare t.two le_rfl t.even t.he c t.G t.s.G (fun _ => x) bare
    ?_ ?_ (s.mono fun _ h => h.2.factor.tendsCAt) ?_
  · have e : ∀ᶠ p in (Root.adjoin atTop t.G t.s.G).l ×ˢ 𝓝 (t.Z z),
        ContDiffAt ℝ t.high p.1 p.2 ∧ Sliced (p.1 p.2) ∧ ricci p.1 p.2 = 0 :=
      Root.ev_adjoin (t.hG.vac m) v
    filter_upwards [tendsto_snd.eventually s,
      (tendsto_fst.prodMk (a.comp tendsto_snd)).eventually (puff_near e)]
        with ⟨g, q⟩ ⟨h, s⟩ e
    have d := e.self_of_nhds
    have r := sliced_metric (d.1.of_le t.slack) (e.mono fun _ h => h.2.1)
    exact ⟨⟨s, bare_clear h r d.2.2⟩, fun e => absurd e h.ne'⟩
  · filter_upwards [c, (t.hs.fits.later hz).filter_mono nhdsWithin_le_nhds] with q c e
    exact ⟨e.symm, (mul_one _).trans c.omega.symm⟩
  · filter_upwards [s, a.eventually v, a.eventually (t.hG.tends m)] with q s v h
    have hj : t.J+2 ≤ t.high := by rw [show (2 : ℕ∞ω) = 1+1 from rfl, ← add_assoc]; exact t.d_le
    exact Ram.of_local (((s.2.mono t.jd).chart.of_le le_self_add).tendsCAt.andThen
      (pack_conv (u := t.late) (c := bare t.s.G) (h.of_le t.d_le)
        (h.riemann hj v.2.1.toLorentz.det_ne)))

end Frame

end

/-!
## Resetting the AP chart after the finite-order evolution
-/
section

namespace Frame

variable (t : Frame) {z : V 4}

abbrev earlyCap (i : ℕ) := transfer t.ε t.Y (t.M i) (t.past i)
abbrev lateCap (i : ℕ) := transfer t.ε t.Z x (t.late i)

def chooseCap (i : ℕ) (z : V 4) : Cap :=
  if W z ≤ t.b.seam (N z) then t.earlyCap i else t.lateCap i

/-- Preliminary cap, to become input to the solver. -/
def blend (i : ℕ) : Cap where
  g z := (t.chooseCap i z).g z
  Ω z := (t.chooseCap i z).Ω z
  d z := (t.chooseCap i z).d z

lemma main_of_physical {a b : Cap}
    (p : a.physical z = b.physical z) (e : a.Ω z = b.Ω z) (h : a.Ω z ≠ 0) : Main a b z := by
  rw [Cap.physical, Cap.physical, ← e] at p
  exact ⟨smul_right_injective _ (pow_ne_zero _ (inv_ne_zero h)) p, e⟩

lemma late_omega (i z) : (t.lateCap i).Ω z = x z := mul_one _

lemma early_omega (h : t.θ z = 1) (i : ℕ)
    (ne : (t.earlyCap i).Ω z ≠ 0) : (t.earlyCap i).Ω z = x z := by
  change t.scale (t.u i) z * (t.u i).Ω (t.Y z) = _
  rw [scale, h, sub_self, zero_mul, one_mul, zero_add]
  exact div_mul_cancel₀ _ (mul_ne_zero_iff.mp ne).2

variable [CurvatureAPI]

/-- The two sources agree in a neighborhood of the seam. Here the scale
is just x, and the physical metrics agree by `Evolved.overlap`. -/
lemma overlap (hl : z ∈ t.b.lo) (hr : z ∈ t.b.hi) :
    ∀ᶠ p in atTop ×ˢ 𝓝 z, fields (t.earlyCap p.1) p.2 = fields (t.lateCap p.1) p.2 := by
  have e := t.early_patch hl
  have d := t.late_patch hr
  have ev := e.valid.and (d.valid.and e.span)
  rw [ev_inside (t.pos hr)] at ev
  have a : ∀ᶠ p in atTop ×ˢ 𝓝 z, Law (t.earlyCap p.1) p.2 ∧ Law (t.lateCap p.1) p.2 ∧
      Main (t.earlyCap p.1) (t.lateCap p.1) p.2 := by
    filter_upwards [ev, tendsto_snd.eventually (ev_pos (t.pos hr)),
      tendsto_snd.eventually (t.on hr), t.hG.overlap hl hr]
      with ⟨i, q⟩ ⟨e, d, s⟩ h on g
    have ne := (e.law h).pos.ne'
    refine ⟨e.law h, d.law h, main_of_physical ?_
      ((t.early_omega on i ne).trans (t.late_omega i q).symm) ne⟩
    have u : (t.late i).physical = t.G i := bare_phys _
    rw [physical_transfer _ s.pos.ne', physical_transfer _ h.ne', u]
    exact congrArg _ g.symm
  filter_upwards [puff_near a] with p h
  obtain ⟨e, d, g, o⟩ := h.self_of_nhds
  exact Prod.ext g (Prod.ext o (e.same_d d (h.mono fun _ h => h.2.2)))

lemma early_eq (hl : z ∈ t.b.lo) :
    ∀ᶠ p in atTop ×ˢ 𝓝 z, fields (t.earlyCap p.1) p.2 = fields (t.blend p.1) p.2 := by
  change ∀ᶠ p : ℕ × V 4 in _, _ = fields (t.chooseCap p.1 p.2) p.2
  unfold chooseCap
  rcases hl.2.lt_or_eq with h | h
  · have ev := continuous_W.continuousAt.eventually_lt
      ((t.hs.shape.cut.seam_cd (rad_N hl.1.2.1)).comp z (cd_N hl.1.2.1)).continuousAt h
    filter_upwards [tendsto_snd.eventually ev] with _ h
    rw [Function.comp_apply] at h
    rw [ite_eq_left h.le]
  · filter_upwards [t.overlap hl ⟨hl.1, h.ge⟩] with _ e
    split
    · rfl
    · exact e

lemma late_eq (hr : z ∈ t.b.hi) :
    ∀ᶠ p in atTop ×ˢ 𝓝 z, fields (t.lateCap p.1) p.2 = fields (t.blend p.1) p.2 := by
  change ∀ᶠ p : ℕ × V 4 in _, _ = fields (t.chooseCap p.1 p.2) p.2
  unfold chooseCap
  rcases hr.2.lt_or_eq with h | h
  · have ev := ((t.hs.shape.cut.seam_cd (rad_N hr.1.2.1)).comp z
      (cd_N hr.1.2.1)).continuousAt.eventually_lt continuous_W.continuousAt h
    filter_upwards [tendsto_snd.eventually ev] with _ h
    rw [Function.comp_apply] at h
    rw [ite_eq_right h.not_ge]
  · filter_upwards [t.overlap ⟨hr.1, h.ge⟩ hr] with _ e
    split
    · exact e.symm
    · rfl

lemma input (hz : z ∈ t.b.cut) : Input t.J t.m t.blend t.s.cap z := by
  rcases le_total (W z) (t.b.seam (N z)) with h | h
  · exact (t.early_patch ⟨hz, h⟩).toInput.replace t.even (t.early_eq ⟨hz, h⟩)
  · exact (t.late_patch ⟨hz, h⟩).toInput.replace t.even (t.late_eq ⟨hz, h⟩)

-- Now ready for the solver.

def σ (i : ℕ) := solve (t.blend i)
abbrev y (i) := (t.σ i).map
abbrev View (i) := (t.σ i).cap (t.blend i)

abbrev Out := Works t.k t.m atTop t.blend t.s.cap

structure In (z : V 4) : Prop where
  center : Center t.J t.s.cap z
  req : ∀ᶠ p in atTop ×ˢ 𝓝[side] z, Admits t.J (t.blend p.1) p.2
  ram : Ram t.m t.J atTop (fun i => pack (t.blend i)) (pack t.s.cap) z

omit [CurvatureAPI] in
lemma m_pos : 0 < t.m := by have := t.hm; omega

variable [Seeley.Theory]

/-- All requirements along full segments, hence local success by stability. -/
lemma out_near (hz : z ∈ t.b.cut) : ∀ᶠ q in 𝓝[side] z, t.Out q := by
  have a : Along t.In z := by
    refine ⟨⟨hz.2.2.1, hz.2.1⟩, fun y hy => ?_⟩
    have m : y ∈ t.b.cut := by
      obtain ⟨u, hu, rfl⟩ := hy
      change ap (z 0) u (N z) ∈ _
      rw [hz.1]
      exact t.hs.shape.cut.ap_cut (rad_N hz.2.1) ⟨hu.1, hu.2.trans hz.2.2.2⟩
    have i := t.input m
    filter_upwards [t.center m, again i.valid, i.conv] with _ c h p using ⟨c, h, p⟩
  filter_upwards [a.eventually] with q a
  exact works t.hk t.m_pos t.even a.1
    (fun _ h => (a.2 _ h).mono fun _ => In.center)
    (fun _ h => (a.earlier h).self.req) (fun _ h => (a.earlier h).self.ram)

lemma out (hz : z ∈ t.b.cut) : t.Out z := (t.out_near hz).self_of_nhdsWithin hz.2.2.1

lemma send (hz : z ∈ t.b.cut) {P : ℕ × V 4 → Prop}
    (h : ∀ᶠ p in atTop ×ˢ 𝓝[side] z, P p) :
    ∀ᶠ p in atTop ×ˢ 𝓝[side] z, P (p.1, t.y p.1 p.2) := by
  have o := t.out hz
  have e := (tendsto_fst.prodMk o.tends.tendsto).eventually (puffWithin h)
  filter_upwards [near_side e, o.solved, tendsto_snd.eventually eventually_mem_nhdsWithin]
    with _ e s h using e.self_of_nhdsWithin (s.sign.self_of_nhds.1.mpr h)

/-- Total scale multiplier (for use with early chart). -/
def multiplier (i : ℕ) (z : V 4) := (t.σ i).factor z * t.M i (t.y i z)

def take (i : ℕ) : Reap := ⟨t.y i, t.View i, t.multiplier i⟩

lemma reap : Reap.Conv t.k t.ε t.s t.u t.G t.take where
  cap := {
    valid := fun hz => (t.out hz).solved.mono fun _ s => s.toCenter
    tends := ⟨_, t.m_pos, t.even, fun _ hz => (t.out_near hz).mono fun _ o => o.pack⟩
  }
  through hz := eventually_nhdsWithin_iff.mp ((t.out_near hz).mono fun _ o => o.tends)
  bulk hz h := (t.out hz).map.interior t.m_pos ⟨h, hz.2.1⟩
  fixed i {_} hz := (solve_fixed hz).1
  early {z} h := by
    filter_upwards [(t.out h.1).solved, t.send h.1 (near_side (t.early_eq h)),
      t.send h.1 (t.early_patch h).span] with _ s e a
    exact s.link (a.mono le_self_add) e
  later {z} h := by
    rw [← ev_inside (t.pos h)]
    filter_upwards [(t.out h.1).solved, t.send h.1 (near_side (t.late_eq h)),
      t.send h.1 (t.late_patch h).span] with ⟨i, q⟩ s e a
    have link := s.link (a.mono le_self_add) e
    have eq : (t.σ i).factor q * x (t.y i q) = W q :=
      (mul_one _).symm.trans link.scale
    rw [← eq]; exact link.metric

end Frame

public theorem reap [CurvatureAPI] [Seeley.Theory] {k : ℕ} (hk : 10 ≤ k)
    {ε : ℝ} (he : 0 < ε) {r : NP.Rig} (hr : r.Good)
    {a : V 4 → V 4} {f : Filling} {u : ℕ → Filling}
    (hf : f.Good r a) (hu : ∀ᶠ i in atTop, (u i).Good r a)
    (hc : Filling.Conv r atTop u f)
    {s : Sol} {row : ADS.Star.Row} (hs : s.Good (k+100) row ε r f)
    {G : ℕ → V 4 → Mat 4 4} (hG : Evolved (k+100) s u G) :
    ∃ t, Reap.Conv k ε s u G t := by
  obtain ⟨θ, c, b, on, off⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    hs.shape.cut.compact_hi.isClosed (isClosed_eq continuous_x (continuous_const (y := 0)))
    (Set.disjoint_left.mpr fun _ h => (on_high hs.shape.cut h).ne')
  have even : Even (4*(k+100)+4) := ⟨2*(k+100)+2, by omega⟩
  let t : Frame := ⟨k, _, hk, even, le_rfl, ε, he.ne', r, hr, a, f, u,
    hf, hu, hc, s, row, hs, G, hG, θ, c, b,
    fun {z} h => off.filter_mono (nhds_le_nhdsSet (show z ∈ {q | x q = 0} from h)),
    fun h => on.filter_mono (nhds_le_nhdsSet h)⟩
  exact ⟨_, t.reap⟩

end

/-!
## Completing the centered chart
-/
section

variable {z : V 4} {k j : ℕ∞ω} {ε : ℝ} {g : V 4 → Mat 4 4} {c : Cap}

/-- Complete the interior data, using the d-field of c at and through scri. -/
def finish (g : V 4 → Mat 4 4) (c : Cap) : Cap where
  g := g
  Ω := W
  d z := if 0 < W z then (W z)⁻¹ • weyl g z else c.d z

lemma finish_law (h : Ideal.ValidAt j g z) (hz : 0 < W z) : Law (finish g c) z :=
  ⟨hz, h.ricci hz, by simp only [finish, ite_eq_left hz]; rw [smul_inv_smul₀ hz.ne']⟩

lemma finish_cd (hk : k+2 ≤ j) (h : Ideal.ValidAt j g z)
    (hz : 0 < W z) : ContDiffAt ℝ k (finish g c).d z := by
  exact (((Old.cd_W h.lt).inv hz.ne').smul (h.metric.weyl_contDiffAt hk)).congr_of_eventuallyEq
    ((ev_pos hz).mono fun _ h => ite_eq_left h)

lemma finish_eq
    (h : ∀ᶠ q in 𝓝 z, 0 < W q →
      Ideal.ValidAt j g q ∧ Law c q ∧ Main (finish g c) c q) :
    (finish g c).d =ᶠ[𝓝 z] c.d := by
  filter_upwards [h.eventually_nhds] with q h
  by_cases e : 0 < W q
  · have a := h.self_of_nhds e
    exact (finish_law a.1 e).same_d a.2.1 (((ev_pos e).mp h).mono fun _ a => a.2.2)
  · exact ite_eq_right e

/-- Exact static metric on the screen fields, hence trace constant. -/
lemma static_trace (hz : x z < 2) (h : ∀ᶠ q in 𝓝 z, Ideal.SchwarzAt ε g q) :
    TraceZero g z := by
  have e : (fun q => ∑ i, bil (g q) (screen i q) (screen i q)) =ᶠ[𝓝 z] fun _ => 2 := by
    filter_upwards [ev_lt hz, h] with q h s
    refine Eq.trans ?_ (axis_trace h)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s, show screen i q 0 = 0 from rfl, mul_zero, zero_mul, add_zero, sub_zero, zero_add]
    change (fderiv ℝ ang q _) ⬝ᵥ fderiv ℝ ang q _ = _
    rw [ang_screen h]
  rw [TraceZero, e.fderiv_eq, fderiv_fun_const]
  rfl

lemma finish_center (ε : ℝ) (hk : k ≤ j) (h : Ideal.ValidAt j g z)
    (cd : ContDiffAt ℝ k (finish g c).d z)
    (s : W z = 0 → ∀ᶠ q in 𝓝 z, Ideal.SchwarzAt ε g q ∧
      ContDiffAt ℝ ∞ (fields (finish g c)) q) :
    Center k (finish g c) z where
  lt := h.lt
  metric := h.metric.of_le hk
  Ω := Old.cd_W h.lt
  cd := cd
  law := finish_law h
  scri := id
  smooth hz := (s hz).mono fun _ => And.right
  omega := rfl
  cross := h.cross
  trace hz := static_trace h.lt ((s hz).mono fun _ => And.left)
  pairing hz ξ := by
    change W z = 0 at hz
    change bil (g z) e₀ ξ = -fderiv ℝ W z ξ
    have e : fderiv ℝ W z e₀ = 0 := xe₀ h.lt
    have f : fderiv ℝ N z e₀ = 0 := ange₀ h.lt
    rw [(s hz).self_of_nhds.1, e₀_time, e, f, hz]
    simp
  round hz ξ η e f := by
    change W z = 0 at hz
    change fderiv ℝ W z _ = 0 at e f
    change bil (g z) ξ η = _
    rw [(s hz).self_of_nhds.1, e, f, hz]
    simp
    rfl

/-- Near the ideal scri corner, `finish` simply takes divided curvature
from the filling (after transfer). Smoothness follows. -/
lemma finish_corner (hz : W z = 0)
    (h : ∀ᶠ q in 𝓝 z, Ideal.ValidAt ∞ g q ∧ Ideal.SchwarzAt ε g q)
    (m : ∀ᶠ q in 𝓝 z, 0 ≤ W q → Clear ∞ c q q ∧ Main (finish g c) c q) :
    ∀ᶠ q in 𝓝 z, Center ∞ (finish g c) q := by
  have e : (finish g c).d =ᶠ[𝓝 z] c.d := finish_eq ((h.and m).mono fun _ a h =>
    ⟨a.1.1, (a.2 h.le).1.law h, (a.2 h.le).2⟩)
  have sm := (m.self_of_nhds hz.ge).1.smooth hz
  have s : ∀ᶠ q in 𝓝 z, Ideal.SchwarzAt ε g q ∧ ContDiffAt ℝ ∞ (fields (finish g c)) q := by
    filter_upwards [h, sm, e.eventually_nhds] with q h sm e using
      ⟨h.2, h.1.metric.contDiffAt.prodMk
        ((Old.cd_W h.1.lt).prodMk (sm.snd.snd.congr_of_eventuallyEq e))⟩
  filter_upwards [h, s.eventually_nhds] with _ h s using
    finish_center ε le_rfl h.1 s.self_of_nhds.2.snd.snd (fun _ => s)

open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

variable {r : NP.Rig} {b : Slab} {g : Fields} {row : Row} {seed : Core} {mass : ℝ}
    {D : V 3 → ℝ} {m δ : ℝ} {n : V 3} {w : ℝ}

lemma finish_start [CurvatureAPI] (hk : k+2 ≤ j) (hk' : k ≤ ∞)
    (hs : Ideal.Start j m ε b g D δ r seed mass) (hr : r.Good)
    {f : Filling} {a : V 4 → V 4} (hf : f.Good r a)
    (gg : g.g = f.g) (go : g.Ω = f.Ω)
    (hn : rad n = 1) (hw : w ∈ Icc 0 (Ideal.level m ε (D n + δ))) :
    ∀ᶠ q in 𝓝 (ap b.v w n), Center k (finish g.a (transfer ε b.past.χ g.R f.toCap)) q := by
  have wz := W_ap b.v (hw.2.trans_lt (hs.buffered.roof hn).2) hn
  rcases hw.1.lt_or_eq with hw' | hw'
  · filter_upwards [hs.buffered.valid hn hw, ev_pos (hw'.trans_eq wz.symm)] with q h pos
    exact finish_center ε (le_self_add.trans hk) h (finish_cd hk h pos)
      (fun e => absurd e pos.ne')
  subst w
  have l := land hr hs.shape.past
    (hs.shape.cut.ap_lo hn ⟨le_rfl, (hs.shape.cut.bounds hn).1.le⟩)
  obtain ⟨_, t⟩ := hs.tail
  have e := t.beam (fill := f) gg go (p := ap b.v 0 n) t.margin wz
  refine (finish_corner wz (e.mono fun _ h => ⟨h.valid, h.static⟩) ?_).mono fun _ h => h.mono hk'
  filter_upwards [l, e] with q l e hq
  have s := e.link hq
  exact ⟨Ready.clear (by decide) hs.buffered.pos.ne' ⟨s.toSpan, l.clear hr hf hq⟩,
    s.metric, s.scale.symm⟩

public lemma edge_below {d : ℝ} (hs : Ideal.Start j m ε b g D δ r seed mass)
    (hn : rad n = 1) (hd : δ/4 ≤ d)
    (pos : 0 < Ideal.level m ε (D n + d)) :
    b.edge n < Ideal.level m ε (D n + d) := by
  have e := (hs.edge hn).2.trans_le (add_le_add le_rfl hd)
  rw [Ideal.depthEdge, dir_eq hn, Ideal.depth, div_lt_iff₀' hs.buffered.pos,
    sub_lt_comm] at e
  obtain ⟨l, u, _⟩ := hs.shape.cut.bounds hn
  exact (lt_inv_comm₀ (l.trans u) (inv_pos.mp pos)).mpr e

public theorem completion [CurvatureAPI] [CoreKit]
    {j k N : ℕ} (hk : k + 2 ≤ N) (hd : 0 < δ)
    (hr : r.Good) {f : Filling} {a : V 4 → V 4}
    (hf : f.Good r a) (hf₀ : f.Center r) (hrow : row.Valid j)
    (hs : Ideal.Start N m ε b g D δ r row.sample row.mass) :
    ∃ s : Sol, s.b = b ∧ s.fields f = g ∧ s.Good k row ε r f := by
  have slack : (k : ℕ∞ω)+2 ≤ N := by exact_mod_cast hk
  have low : (k : ℕ∞ω) ≤ N := le_self_add.trans slack
  have gg := hs.ref.1.trans hf₀.1.symm
  have go := hs.ref.2.trans hf₀.2.symm
  let s : Sol := ⟨b, g.G, g.R, row.sample, finish g.a (transfer ε b.past.χ g.R f.toCap)⟩
  have e : s.fields f = g := by unfold Sol.fields; rw [← gg, ← go]; rfl
  refine ⟨s, rfl, e, hs.shape.mono low, e.symm ▸ hs.joins, e.symm ▸ hs.atlas.mono low,
    hrow.sample, hrow.zero, ?_⟩
  change OnCut k b.toCut _
  intro z hz
  have hn := rad_N hz.2.1
  rw [← ap_WN z, hz.1]
  have h := edge_below hs hn (div_lt_self hd (by norm_num)).le (hs.buffered.roof hn).1
  exact (finish_start slack (finite_inf _) hs hr hf gg go hn
    ⟨hz.2.2.1, hz.2.2.2.trans h.le⟩).filter_mono nhdsWithin_le_nhds

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar
