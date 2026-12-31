module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Response
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Trace extraction

From through-order-(n−1) accuracy in both faces, extract sources
(residual traces at order n) with tame regularity including at
the radial boundary of each face. In the inner step we are also
accurate through order n on the outer face; we have the crucial
one-order gain in radial decay of inner sources. Oscillatory parts
of sources also have directional localization.

Here we also discuss compatibility with Cartesian regularity:
there is a smooth substitute for the mean source near the axis
away from the focusing event, and at such times the inner trace vanishes on
the wave side.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {s : Face} {d d' : ℝ} {n : ℕ} {z : V 4}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Pier

/-- Common part of source quality. -/
structure Common (d : ℝ) (s : Face) (n : ℕ) (S : Hy Res) : Prop where
  parity : Ev (Parity d s n S)
  trig : ∃ m : ℕ, Ev (∀ z, s.Site d z → Trig m (fun θ => S.2 (z,θ)))

structure OuterSource (c : Pier) (d : ℝ) (n : ℕ) (S : Hy Res) : Prop
    extends Common d .ext n S where
  phase (h : Half) : Axis c.cost d (S.1 h)
  wave (θ : Hy ℝ) : Axis c.cost d (fun z => rz z ^ 2 • S.2 (z,θ))
  quiet (z : Hy (V 4)) : Ev (punct d z) → c.Cold z →
    Ev (∀ θ τ, S.2 (z,θ) = S.2 (z,τ))

/-- Unit-radius ray outside aiming caps. -/
def stray (ε : ℝ) (z : V 4) := rz z = 1 ∧ |sp z 2| < 1 - ε

structure InnerSource (c : Pier) (d : ℝ) (n : ℕ) (S : Hy Res) : Prop
    extends Common d .int n S where
  phase (h : Half) : Far c.cost d (fun z => kap 1 z * S.1 h z)
  wave (θ : Hy ℝ) : Far c.cost d (fun z => kap 1 z ^ 3 • S.2 (z,θ))
  rapid (ε : ℝ) : 0 < ε → Ev (∀ z, slab d z → stray (ε * c.width) z → ∀ θ τ,
    FarFlat (fun x => S.2 (x,θ) - S.2 (x,τ)) z)

variable {c : Pier}

/-- A B profile silent at cold points has rapidly decreasing
inner coefficients on rays outside aiming caps. -/
lemma stray_rapid {r : c.Hall d} {f : Hy (ℝ → V 4 → E)}
    (b : B c.cost c.a d f) (q : r.ink.Quiet f) {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ z, slab d z → stray (ε * c.width) z → ∀ j L, FarFlat (inside j f L) z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hs => ?_
  have hr := hs.mono fun a => a.1
  have h := r.cold_ray hz hr (not_spotting hε hr (hs.mono fun a => a.2))
    (p := fun x => Flat (fun b => f b x))
    (fun x hx hc => (q x hx hc).mono fun a => flat_iff_weak.mpr a)
  filter_upwards [b.shape c.a_pos, hz, hr, h] with i bf hz hr h j L
  exact bf.inside_rapid hz (by norm_num [ann, hr]) h j L

lemma trace_trig {m} {f g : ℝ → ℝ → E} (hf : ∀ᶠ b in 𝓝[≠] (0:ℝ), Trig m (f b))
    (ht : ∀ θ, Trace n (fun b => f b θ) (fun L => g L θ)) (L) : Trig m (g L) := by
  refine .of_reconstruct fun t => ?_
  have h := Trace.sum (s := Finset.univ)
    (fun i (_ : i ∈ _) => (ht (Trig.node (n := m) i)).const_smul (Trig.wt i t))
  exact congrFun ((h.congr (hf.mono fun _ a => a.reconstruct t)).unique (ht t)) L

/-! ### Tempered leading profiles and face traces -/

def expose (s : Face) (f : ℝ → V 4 → E) : ℝ → V 4 → E :=
  match s with
  | .ext => outside 0 f
  | .int => inside 0 f

open Classical in
def impression (s : Face) (d : ℝ) (n : ℕ) (v : Reel E) : Reel E := fun L z θ =>
  if s.Site d z then
    Classical.epsilon (Trace n (fun b => v b (s.path z b) θ)) L
  else 0

lemma expose_trace {f : ℝ → V 4 → E} (hf : BShape d f) (hz : s.Site d z) :
    Trace 0 (fun b => f b (s.path z b)) (fun L => expose s f L z) := by
  cases s
  · exact hf.outside_trace_zero hz
  · exact hf.inside_trace_zero hz

namespace Leading

variable {r : c.Hall d} {f v : Hy (Reel E)} (p : Leading r n f v)
include p

lemma both (s : Face) : Ev (∀ z, s.Site d z → ∀ θ,
    Trace n (fun b => f b (s.path z b) θ) (fun L => impression s d n f L z θ) ∧
    ∀ L, impression s d n f L z θ = expose s (fun b y => v b y θ) L z) := by
  have h : Ev (∀ θ, BShape d (fun b z => v b z θ)) :=
    ev_forall.mpr fun θ => (p.temper.slice θ).shape c.a_pos
  filter_upwards [h, p.error.paths] with i h a z hz θ
  have t : Trace n (fun b => f b (s.path z b) θ)
      (fun L => expose s (fun b y => v b y θ) L z) := by
    refine Trace.of_sub ?_ (a s z hz θ)
    simpa using (Trace.mon n).smul (expose_trace (h θ) hz)
  simp only [impression, hz, ↓reduceIte]
  have k := Classical.epsilon_spec (p := Trace n (fun b => f b (s.path z b) θ)) ⟨_,t⟩
  exact ⟨k,congrFun (k.unique t)⟩

lemma poly (s : Face) :
    ∃ k : ℕ, Ev (∀ θ z, P1 k (fun L => impression s d n f L z θ)) := by
  refine uniformize _ (.of_forall fun θ k l e h z => (h z).mono e) fun θ => ?_
  obtain ⟨k, h⟩ : ∃ k : ℕ, Ev (∀ z, s.Site d z →
      P1 k (fun L => expose s (fun b y => v b y θ) L z)) := by
    cases s
    · exact ((p.temper.slice θ).outside_poly c.a_pos).imp fun _ h =>
        h.mono fun a z hz => a z hz 0
    · exact ((p.temper.slice θ).inside_poly c.a_pos).imp fun _ h =>
        h.mono fun a z hz => a z hz 0
  refine ⟨k, ?_⟩
  filter_upwards [h, p.both s] with i a e z
  by_cases hz : s.Site d z
  · simp only [(e z hz θ).2]; exact a z hz
  · simp only [impression, hz, ↓reduceIte]; exact .const _

lemma trig (s : Face) :
    ∃ m : ℕ, Ev (∀ z, s.Site d z → ∀ L, Trig m (impression s d n f L z)) := by
  obtain ⟨m,k⟩ := p.temper.trig
  refine ⟨m, ?_⟩
  have h : Ev (∀ θ, BShape d (fun b z => v b z θ)) :=
    ev_forall.mpr fun θ => (p.temper.slice θ).shape c.a_pos
  filter_upwards [h, k, c.a_pos, p.both s] with i h k ha e z hz L
  refine trace_trig (n := 0) (f := fun b => v b (s.path z b))
    (g := fun t => impression s d n f t z) ?_ (fun θ => ?_) L
  · filter_upwards [hz.dia, eventually_bOK ha] with b hz hb using k b hb _ hz
  · simp only [(e z hz θ).2]; exact expose_trace (h θ) hz

lemma axis (θ : Hy ℝ) (L : ℝ) :
    Axis c.cost d (fun z => impression .ext d n f L z θ) :=
  ((p.temper.slice θ).outside_axis c.a_pos (.const L)).congr
    ((p.both .ext).mono fun e z hz => ((e z hz θ).2 L).symm)

lemma quiet {z : Hy (V 4)} (hz : Ev (punct d z)) (hc : c.Cold z) :
    Ev (∀ θ τ L, impression .ext d n f L z θ = impression .ext d n f L z τ) := by
  refine ev_forall.mpr fun θ => ev_forall.mpr fun τ => ?_
  filter_upwards [(p.temper.slice θ).shape c.a_pos, (p.temper.slice τ).shape c.a_pos,
    p.temper.quiet θ τ z hz hc, hz, p.both .ext] with i a b k hz e L
  simp only [(e z hz θ).2,(e z hz τ).2]
  exact congrFun ((a.outside_trace_zero hz).unique ((b.outside_trace_zero hz).of_sub (k 1))) L

lemma gain [CompleteSpace E] (ho : Ev (∀ z, punct d z → ∀ θ, Weak (n+1) (fun b => f b z θ)))
    (θ : Hy ℝ) (L : ℝ) :
    Far c.cost d (fun z => kap 1 z • impression .int d n f L z θ) := by
  refine ((p.temper.slice θ).inside_gain c.a_pos ?_ (.const L)).congr
    ((p.both .int).mono fun e z hz => by rw [(e z hz θ).2]; rfl)
  filter_upwards [ho, p.error.paths] with i ho he z hz
  exact Weak.cancel (m := n) (((ho z hz θ).sub (he .ext z hz θ)).congr' fun _ =>
    sub_sub_cancel ..)

lemma rapid {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ θ τ z, slab d z → stray (ε * c.width) z → ∀ L,
      FarFlat (fun x => impression .int d n f L x θ - impression .int d n f L x τ) z) := by
  refine ev_forall.mpr fun θ => ev_forall.mpr fun τ => ?_
  have b := (p.temper.slice θ).sub (p.temper.slice τ)
  filter_upwards [(p.temper.slice θ).shape c.a_pos, (p.temper.slice τ).shape c.a_pos,
    b.shape c.a_pos, stray_rapid b (p.temper.quiet θ τ) hε, p.both .int]
    with i a₁ a₂ a w e z hz he L
  refine FlatAlong.congr (w z hz he 0 L) (.of_forall fun x => ?_)
  have hx : Face.int.Site d (sh x⁻¹ z) := hz
  simp only [(e _ hx θ).2,(e _ hx τ).2]
  exact congrFun ((a.inside_trace_zero hx).unique
    ((a₁.inside_trace_zero hx).sub (a₂.inside_trace_zero hx))) L

end Leading

/-! ### Assembly of traces -/

/-- Clipped eikonals and wave prepared up to their leading terms. -/
structure Prepared (r : c.Hall d) (n : ℕ) (l : ℝ) (R : Hy (ℝ → Res))
    (e : Hy (Half → Reel ℝ)) (w : Hy (Reel (Ten ℝ))) : Prop where
  pos : 0 < l
  cut : l < Shop.guard d
  phase (h : Half) : Leading r n (clipped l d R h) (e h)
  wave : Leading r n (signal R) w
  turn : Ev (HalfTurn d R)

def still (s : Face) (d l : ℝ) (n : ℕ) (R : ℝ → Res) (L : ℝ) : Res :=
  (fun h z => impression s d n (clipped l d R h) L z 0,
   fun y => (s.size 0 y.1 ^ 2)⁻¹ • impression s d n (signal R) L y.1 y.2)

lemma unweight_trace {R : ℝ → Res} {S : ℝ → Ten ℝ} {θ}
    (hz : s.Site d z) (h : Trace n (fun b => signal R b (s.path z b) θ) S) :
    Trace n (fun b => s.sample z θ b (R b)) (fun L => (s.size 0 z ^ 2)⁻¹ • S L) := by
  refine (trace_smul (trace_cd ((hz.smooth.pow 2).inv (pow_ne_zero _ (hz.size_pos _).ne'))) h).congr
    (.of_forall fun b => ?_)
  change (s.size b z ^ 2)⁻¹ • (weigh .out b (s.path z b) θ (R b)).2 = _
  rw [Face.weigh_wave, inv_smul_smul₀ (pow_ne_zero _ (hz.size_pos _).ne')]

variable {l : ℝ} {R : Hy (ℝ → Res)}

namespace Prepared

variable {r : c.Hall d} {e : Hy (Half → Reel ℝ)} {w : Hy (Reel (Ten ℝ))}
  (p : Prepared r n l R e w)
include p

lemma poly (s : Face) : ∃ k : ℕ, Ev (P1 k (still s d l n R)) := by
  let := Fintype.ofFinite Half
  obtain ⟨k,x⟩ := p.wave.poly s
  choose m y using fun h => (p.phase h).poly s
  refine ⟨max k (Finset.univ.sup m), ?_⟩
  filter_upwards [x, eventually_all.mpr y] with i x y
  exact P1.prodMk
    (.pi fun h => .pi fun z => (y h 0 z).mono (le_max_of_le_right
      (Finset.le_sup (f := m) (Finset.mem_univ h))))
    (.pi fun a => ((x a.2 a.1).mono (le_max_left ..)).const_smul _)

lemma image (hd : d' ≤ d) (hl : s = .int → Shop.guard d' ≤ l) :
    Ev (Image d' s n R (still s d l n R)) := by
  filter_upwards [p.wave.both s, eventually_all.mpr fun h => (p.phase h).both s]
    with i x y
  refine .full (fun h z hz => (y h z (hz.site.mono hd) 0).1.congr ?_)
    (fun z θ hz => unweight_trace hz (x z (hz.mono hd) θ).1)
  cases s
  · exact clipped_punct p.pos p.cut _ _ hz.2 _
  · exact clipped_inside p.cut _ _ (hz.2.le.trans (hl rfl)) _

lemma common (hd : d' ≤ d) (hl : s = .int → Shop.guard d' ≤ l) (L : ℝ) :
    Common d' s n (still s d l n R L) where
  parity := by
    filter_upwards [p.image hd hl, p.turn] with i a t
    refine HalfTurn.parity ?_ a L
    exact t.mono fun _ h z hz => h z (hz.mono hd)
  trig := (p.wave.trig s).imp fun _ h =>
    h.mono fun a z hz => (a z (hz.mono hd) L).const_smul (s.size 0 z ^ 2)⁻¹

lemma outer (L : ℝ) : OuterSource c d n (still .ext d l n R L) where
  toCommon := p.common le_rfl (by simp) L
  phase h := (p.phase h).axis 0 L
  wave θ := (p.wave.axis θ L).congr (.of_forall fun z hz => by
    simp only [still, Face.size, rho_zero, smul_inv_smul₀ (pow_ne_zero _ hz.2.ne')])
  quiet _ hz hc := (p.wave.quiet hz hc).mono fun a θ τ => by simp [still, a θ τ]

lemma inner (hd : d' ≤ d) (hl : Shop.guard d' ≤ l) (ho : Ev (At d .ext (n+1) R)) (L : ℝ) :
    InnerSource c d' n (still .int d l n R L) where
  toCommon := p.common hd (fun _ => hl) L
  phase h := by
    refine ((p.phase h).gain ?_ 0 L).mono hd
    filter_upwards [ho] with i o z hz θ
    exact (o.eik h z hz).congr (EventuallyEq.symm (clipped_punct p.pos p.cut R h hz.2 θ))
  wave θ := by
    have b := p.wave.gain (ho.mono fun o z hz θ => o.weigh_wave .out θ hz) θ L
    refine (b.mono hd).congr (.of_forall fun z _ => ?_)
    simp only [still, Face.size]
    rw [show kap 1 z ^ 3 = kap 1 z * kap 1 z ^ 2 by ring, mul_smul,
      smul_inv_smul₀ (pow_ne_zero _ (kap_one_pos _).ne')]
  rapid ε hε := by
    filter_upwards [p.wave.rapid hε] with i a z hz he θ τ
    refine FlatAlong.of_isBigO (a θ τ z (hz.mono hd) he L) (Asymptotics.isBigO_of_le _ fun x => ?_)
    simp only [still, Face.size, ← smul_sub, norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [abs_inv, abs_of_nonneg (sq_nonneg _)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_kap ..))

end Prepared

namespace Valid

variable [Reduced.ReducedAPI] (r : c.Hall d) (v : c.Valid d R) (ord : Ev (Order d n R))
include r v ord

lemma prepare (hl0 : 0 < l) (hl : l < Shop.guard d) :
    ∃ (e : Hy (Half → Reel ℝ)) (w : Hy (Reel (Ten ℝ))), Prepared r n l R e w := by
  obtain ⟨w,x⟩ := v.wave_model r ord
  choose e y using v.branch_model r ord hl0 hl
  exact ⟨fun h => e h, w, hl0, hl, y, x, v.turn r⟩

theorem extract_outer :
    let S : Hy (ℝ → Res) := still .ext d (1/2) n R
    ∃ k : ℕ, Ev (Image d .ext n R S) ∧ Ev (P1 k S) ∧
      ∀ L : ℝ, OuterSource c d n (S L) := by
  obtain ⟨_,_,p⟩ := v.prepare r ord (l := 1/2) (by norm_num) (lt_add_of_pos_right _ r.pos)
  obtain ⟨k,a⟩ := p.poly .ext
  exact ⟨k, p.image le_rfl (by simp), a, p.outer⟩

theorem extract_inner (hd' : 0 < d') (hd : d' < d) (ho : Ev (At d .ext (n+1) R)) :
    let S : Hy (ℝ → Res) := still .int d (Shop.guard d') n R
    ∃ k : ℕ, Ev (Image d' .int n R S) ∧ Ev (P1 k S) ∧
      ∀ L : ℝ, InnerSource c d' n (S L) := by
  obtain ⟨_,_,p⟩ := v.prepare r ord (l := Shop.guard d') (add_pos (by norm_num) hd')
    (by unfold Shop.guard; gcongr)
  obtain ⟨k,a⟩ := p.poly .int
  exact ⟨k, p.image hd.le (fun _ => le_rfl), a, p.inner hd.le le_rfl ho⟩

end Valid

/-!
## Cartesian regularity off the halo

On cold sets away from the focusing halo, regular means are solid
and wave oscillations are absent. We construct a smooth substitute
for the wave source there, by redoing the secular calculation for the
Cartesian residual.

In fact our axial results will need this only close to the axis at
times away from focus, but we give a more general result.
-/

/-- Cartesian substitute. `match_cold` holds even on the axis. -/
structure Glass (c : Pier) (d : ℝ) (n : ℕ) (R : Hy (ℝ → Res))
    (p : Hy (V 4 × ℝ → Ten ℝ)) : Prop where
  grain : Grain c.cost d p
  match_cold (z : Hy (V 4)) : Ev (diamond d z) → Away z → c.Cold z →
    Ev (∀ θ, Trace n (fun b => (R b).2 (z,θ)) (fun L => p (z,L)))
  inner_silent (t : Hy ℝ) : Ev (|t| < d) → Away t →
    Ev (∀ x θ, Weak (n+1) (fun b => b^8 • (R b).2 (sh (b^4) (tx t x),θ)))

namespace Glass
open SmoothBranching.Extensions

/-- Unweighted wave surrogate with accuracy on slowly moving paths. -/
structure Model (c : Pier) (d : ℝ) (k : ℕ) (R : Hy (ℝ → Res))
    (f : Hy (ℝ → MeanFn)) : Prop where
  packed : Packed c.cost d f
  approx (z : Hy (V 4)) : Ev (diamond d z) → Away z → c.Cold z →
    Ev (∀ w : ℝ → V 4, Weak 1 (fun b => w b - z) → ∀ θ,
      Weak k (fun b => (R b).2 (w b,θ) - f b (w b)))

lemma of_cart (r : c.Hall d)
    {U : Set E} {u : Hy (V 4 → E)} (hu : ∀ z : Hy (V 4), Ev (diamond d z) → SoftAt U u z)
    {F : E → Ten ℝ} (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F x)
    {v : Hy (ℝ → V 4 → E)} (hv : Packed c.cost d v)
    (match_cold : ∀ z : Hy (V 4), Ev (diamond d z) → Away z → c.Cold z →
      Ev (∀ b, bOK c.a b → ∀ θ, (R b).2 (z,θ) = F (u z + b^2 • v b z))) (k) :
    ∃ f : Hy (ℝ → MeanFn), Model c d k R f := by
  refine ⟨_, Packed.sec_packed k hu hF ((Packed.mon 2).smul hv), ?_⟩
  intro z hz ha hc
  have he := r.local_cold hz ha hc
    (p := fun x => ∀ b, bOK c.a b → ∀ θ, (R b).2 (x,θ) = F (u x + b^2 • v b x)) match_cold
  filter_upwards [he, hv.weak_move, c.a_pos, (hu z hz).jet.sm, (hu z hz).mem, hz]
    with i e wk hp s mem hz w hw θ
  have hv : Weak 1 (fun b => b^2 • v b (w b)) :=
    ((Weak.mon 2).smul (wk z hz w hw.tendsto_of_sub)).mono (by decide)
  refine (weak_sec k (hF _ mem) (hw.comp s) hv).congr ?_
  filter_upwards [hw.tendsto_of_sub.eventually e, eventually_bOK hp] with b e hb
  rw [e b hb]

lemma punct_close {U : Set (V 4)} (h : ∀ᶠ x in 𝓝 z, 0 < rz x → x ∈ U) :
    z ∈ closure U := by
  by_cases hz : sp z = 0
  · have hc : Continuous (tx (z 0) : V 3 → V 4) :=
      (show ContDiff ℝ ∞ _ from contDiff_const.tx contDiff_id).continuous
    have ht : Tendsto (tx (z 0)) (𝓝[≠] (0:V 3)) (𝓝 z) := by
      rw [← hz]; simpa only [tx_sp] using hc.continuousWithinAt (x := sp z)
        (s := {sp z}ᶜ) |>.tendsto
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with x h hx
    exact h (rz_pos_iff.mpr (by rw [sp_tx]; exact hx))
  · exact subset_closure (h.self_of_nhds (rz_pos_iff.mpr hz))

variable {f : Hy (ℝ → MeanFn)}

lemma Model.persists (r : c.Hall d) (v : Model c d (n+1) R f)
    (ord : Ev (At d .ext n R))
    {z : Hy (V 4)} (hz : Ev (diamond d z)) (ha : Away z) (hc : c.Cold z) :
    Ev (∀ w : ℝ → V 4, Tendsto w (𝓝[≠] (0:ℝ)) (𝓝 z) →
      Weak n (fun b => f b (w b))) := by
  have h := r.local_cold hz ha hc
    (p := fun x => Weak (n+1) (fun b => (R b).2 (x,0) - f b x))
    (fun x a b c => (v.approx x a b c).mono fun h =>
      h (fun _ => _) (by simp; exact .zero) 0)
  filter_upwards [hz, h, ord, v.packed.persist n] with i hz h ord k w tw
  refine k z hz w tw (tw.eventually ?_)
  refine (hz.eventually.and h).eventually_nhds.mono fun _ e =>
    punct_close (e.mono fun x ⟨a,b⟩ h => ⟨a, ?_⟩)
  exact ((ord.wave x 0 ⟨a,h⟩).sub (b.mono (Nat.le_succ _))).congr' fun _ => sub_sub_cancel ..

lemma inner_path (t : ℝ) (x : V 3) :
    Weak 1 (fun b => sh (b^4) (tx t x) - tx t 0) := by
  have k : ContDiffAt ℝ ∞ (fun b : ℝ => tx t (b^4 • x)) 0 :=
    (contDiff_const.tx ((contDiff_id.pow _).smul contDiff_const)).contDiffAt
  simpa using (Weak.comp (f := id) (by simpa using Weak.id) k)

lemma Model.glass (r : c.Hall d) (v : Model c d (n+1) R f)
    (ord : Ev (At d .ext n R)) :
    ∃ p : Hy (V 4 × ℝ → Ten ℝ), Glass c d n R p := by
  obtain ⟨p,hp,k⟩ := v.packed.trace n
  refine ⟨p,hp,?_,?_⟩
  · intro z hz ha hc
    filter_upwards [hz, k, v.approx z hz ha hc, v.persists r ord hz ha hc] with i hz k a h θ
    exact (k z hz (h _ tendsto_const_nhds)).of_sub (a (fun _ => z) (by simp; exact .zero) θ)
  · intro t ht ha
    have hz : Ev (diamond d (tx t 0)) := ht.mono fun h => by simpa [diamond]
    have xa : Away (tx t (0:V 3)) := fun h => ha (by
      simpa using h.map ((continuous_apply 0).tendsto _))
    have xc := r.cold_near_axis hz xa (by simpa using (Near.const (0:ℝ)))
    filter_upwards [v.approx _ hz xa xc, v.persists r ord hz xa xc] with i a h x θ
    have j := inner_path t x
    have k : Weak n (fun b => (R b).2 (sh (b^4) (tx t x),θ)) :=
      (((a _ j θ).mono (Nat.le_succ _)).add (h _ j.tendsto_of_sub)).congr' fun _ =>
        sub_add_cancel ..
    exact ((Weak.mon 8).smul k).mono (by omega)

end Glass

end Pier

/-! ### The cold residual -/

lemma beat_nil (p : ℝ) (j : Jet2 E) (ξ : Cov) : beatFull p j ξ 0 = j := by
  have k : crossJet ξ (0 : Jet1 E) = 0 := by
    ext <;> simp [crossJet, modGrad]
  have h : topHess ξ.1 (0 : E) = 0 := by ext; simp [topHess]
  simp [beatFull, beat, k, h]

abbrev PayloadJet := Reduced.Param × Jet2 (Ten ℝ)

namespace Cove

variable {c : Cove}

lemma defect_sleep (b : ℝ) (u : State) (θ : ℝ)
    (w : ∀ᶠ x in 𝓝 (c.chart z), ∀ t, c.wave u (x,t) = 0) :
    c.defect b u (z,θ) =
      Reduced.form.resid (c.param (c.chart z), j2 (c.media u) (c.chart z)) := by
  have j : jFast (c.wave u) (c.chart z,θ) = 0 := by
    rw [← jFast_zero (c.chart z,θ)]
    exact jFast_congr ((continuousAt_fst.eventually w).mono fun _ a => a _)
  simp [defect, j, beat_nil]

/-- A site where the wave is absent; remember also the mean increment jet. -/
structure Sleeps (c : Cove) (z : V 4) (u : State) (q : PayloadJet) : Prop where
  wave : ∀ᶠ x in 𝓝 (c.chart z), ∀ θ, c.wave u (x,θ) = 0
  slow : ContDiffAt ℝ ∞ (c.slow u) (c.chart z)
  eqn : q = (0, j2 (c.slow u) (c.chart z))

namespace Sleeps

variable {u v : State} {q q' : PayloadJet}

lemma add (a : c.Sleeps z u q) (b : c.Sleeps z v q') :
    c.Sleeps z (u+v) (q+q') where
  wave := (a.wave.and b.wave).mono fun x h θ =>
    show c.wave u _ + c.wave v _ = _ from by rw [h.1, h.2, add_zero]
  slow := by rw [map_add]; exact a.slow.add b.slow
  eqn := by rw [a.eqn, b.eqn, map_add, jet_add a.slow b.slow]; simp

lemma smul (a : c.Sleeps z u q) (x : ℝ) : c.Sleeps z (x • u) (x • q) where
  wave := a.wave.mono fun _ h _ => show x • c.wave u _ = _ from by rw [h, smul_zero]
  slow := by rw [map_smul]; exact a.slow.const_smul x
  eqn := by rw [a.eqn, map_smul, jet_smul]; simp

lemma defect (a : c.Sleeps z u q) (r : c.Shell d) (hz : Polar.diamond d z) (b θ : ℝ) :
    c.defect b u (z,θ) = Reduced.form.resid (c.state (c.chart z) + q) := by
  rw [defect_sleep b u θ a.wave, media_eq, jet_add (r.core.base_cd (r.zone hz)) a.slow, a.eqn]
  simp [state]

end Sleeps

end Cove

lemma deriv_at_zero_cd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ → F} {x : E} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,0)) :
    ContDiffAt ℝ ∞ (fun y => deriv (f y) 0) x :=
  (hf.fderiv (g := fun _ => 0) contDiffAt_const (by simp)).clm_apply contDiffAt_const

/-- Variation computation, including a force slot in the output units. -/
def varyAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (p : E × E × F) :=
  deriv (fun t : ℝ => f (p.1 + t • p.2.1)) 0 - p.2.2

lemma varyAt_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hx : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (varyAt f) (x,0,0) := by
  unfold varyAt
  refine (deriv_at_zero_cd ?_).sub contDiffAt_id.snd.snd
  exact ContDiffAt.fun_comp (f := fun p : (E × E × F) × ℝ => p.1.1 + p.2 • p.1.2.1)
    (g := f) ((x,0,0),0) (by simpa using hx)
    (contDiffAt_fst.fst.add (contDiffAt_snd.smul contDiffAt_fst.snd.fst))

set_option synthInstance.maxSize 2048

namespace Pier

variable {c : Pier} {R : Hy (ℝ → Res)}

variable {H T : Hy Story} {j : ℕ}

lemma Fit.packed (r : c.Hall d) (u : c.Fit d j H) :
    ∃ v : Hy (ℝ → V 4 → PayloadJet), Packed c.cost d v ∧
      ∀ z : Hy (V 4), Ev (diamond d z) → Away z → c.Cold z →
        Ev (∀ b, bOK c.a b → c.c.Sleeps z (H b) (b^2 • v b z)) := by
  obtain ⟨v,hv,h⟩ := u.trimmed.solid.substitute r
  refine ⟨_, Packed.zero.prodMk hv, ?_⟩
  intro z hz ha hc
  filter_upwards [r.shell, hz, h z hz ha, r.hush_germ u.reg hz ha hc, u.reg.smooth r]
    with i r hz h e a b hb
  refine ⟨((r.core.lim (r.dia hz)).eventually e).mono (fun _ p => p b hb),
    (a b hb z hz).slow, ?_⟩
  have he : j2 ((b^2)⁻¹ • c.c.slow (H b)) (c.c.chart z) = v b z := (h b hb).2
  simp [← he, jet_smul, pow_ne_zero _ hb.1]

open scoped DeckInstances

def payloadZone : Set PayloadJet := Set.univ ×ˢ {j | Reduced.Good j.1.1}

lemma Hall.payload_soft (r : c.Hall d) (z : Hy (V 4)) (hz : Ev (diamond d z)) :
    SoftAt payloadZone (c.c.state ∘ c.c.chart) z :=
  (SoftAt.plain ((r.chart_jet hz).comp_left (r.core.param (r.chart hz)))).pair (r.soft_base hz)

lemma payload_cd (x : PayloadJet) (hx : x ∈ payloadZone) :
    ContDiffAt ℝ ∞ Reduced.form.resid x :=
  Reduced.form_resid_cd contDiffAt_id hx.2

lemma Valid.model (r : c.Hall d) (v : c.Valid d @R) (k) :
    ∃ f : Hy (ℝ → MeanFn), Glass.Model c d k R f := by
  cases v with
  | main u =>
    obtain ⟨v,hv,e⟩ := u.packed r
    refine Glass.of_cart r r.payload_soft payload_cd hv ?_ k
    intro z hz ha hc
    filter_upwards [r.shell, hz, e z hz ha hc] with i r hz a b hb θ
    exact (a b hb).defect r hz _ _
  | @variation H T f u v hf =>
    obtain ⟨w,hw,e⟩ := u.packed r
    obtain ⟨y,hy,e'⟩ := v.packed r
    let W : Set (PayloadJet × PayloadJet × Ten ℝ) := payloadZone ×ˢ {(0,0)}
    have cd : ∀ x ∈ W, ContDiffAt ℝ ∞ (varyAt Reduced.form.resid) x := by
      rintro ⟨x,y⟩ ⟨hx,(rfl : y = _)⟩
      exact varyAt_cd (payload_cd x hx)
    refine Glass.of_cart r
      (u := fun z => (c.c.state (c.c.chart z), 0, 0))
      (fun z hz => (r.payload_soft z hz).map (W := W) (k := fun x => (x,0,0))
        (fun _ hx => ⟨contDiffAt_id.prodMk contDiffAt_const,hx,rfl⟩)) cd
      (hw.prodMk (hy.prodMk ((Packed.mon 2).smul (Packed.cart hf)))) ?_ k
    intro z hz ha hc
    filter_upwards [r.shell, hz, e z hz ha hc, e' z hz ha hc] with i r hz a a' b hb θ
    have eq (t : ℝ) := ((a b hb).add ((a' b hb).smul t)).defect r hz b θ
    simp only [Cove.dResidual, Cove.dError, varyAt, eq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, zero_add, add_assoc, smul_smul,
      ← pow_add, Function.comp_apply]

theorem Valid.glass (r : c.Hall d) (v : c.Valid d R) (ord : Ev (At d .ext n R)) :
    ∃ p : Hy (V 4 × ℝ → Ten ℝ), Glass c d n R p :=
  (v.model r (n+1)).elim fun _ h => h.glass r ord

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
