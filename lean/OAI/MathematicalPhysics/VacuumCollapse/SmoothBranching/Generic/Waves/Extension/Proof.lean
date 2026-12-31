module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Probe extension through the second chamber

Here we apply the propagation results to a station with deployed probes.
Cf. Xp2, Ah5.

## Regularity of solution squares
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

section

open _root_.Set _root_.Filter Topology Ultra WJ Ha EAlg
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Ground (Iso Iso_valid)
open Stab.Laser

abbrev Packed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (v : HC (Ground E)) : Prop :=
  v ≲g[poly, (Iso k univ).box (box axes)] 1

namespace Packed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k n : ℕ} {v : HC (Ground E)} {u : Ground E}

lemma lower (h : Packed k v) (le : n ≤ k) : Packed n v :=
  GBound.box_iso_of_le h le

lemma origin (h : Packed k v) (e : Ev (vertex ∅ v = u)) :
    u ≲g[Iso k univ] 1 := by
  have g := GBound.vertex h (s := ∅) (.of_forall (by intro _; exact Finset.empty_subset _))
  have m := (g.congr e).mem
  obtain ⟨_, hm⟩ := m.exists
  exact Iso_valid.bound_const hm

lemma mesh [UIdx] : (box axes).mesh = step := by
  simp [Box.mesh, box, axes, step_pos.le]

lemma tight (h : Packed k v) (e : Ev (vertex ∅ v = u))
    {t : Hy (Finset ℕ)} (ht : Ev (t ⊆ axes)) :
    vertex t v - u ≺₀g[Iso k univ] 1 := by
  obtain ⟨p, hp, g⟩ := GBound.vertex_sub h (.of_forall Iso_valid) (.const _) ht
  simp only [mesh, one_mul] at g
  refine GBound.congr ⟨p, hp, ?_⟩ (e.mono fun h => congrArg (_ - ·) h)
  apply Or.inr
  apply Budget.strict_base.mpr
  exact fun hb => step_tiny ((poly.of_bound hb).trans g)

lemma dn (h : Packed k v) (e : Ev (vertex ∅ v = u))
    {t : Hy (Finset ℕ)} (ht : Ev (t ⊆ axes)) :
    vertex t v ≲g[Iso k univ] 1 := by
  have hp : EvValid (Iso (E := E) k univ) := Ev.of_forall Iso_valid
  simpa only [sub_add_cancel] using hp.add (GBound.bound (tight h e ht)) (origin h e)

lemma live {F : Hy (V 4 → E)}
    (h : ∀ x : Hy (V 4), JetAt poly k 1 F x) : Ev (ContDiff ℝ k F) := by
  have g := ev_forall.mpr fun x => (h x).cd
  exact g.mono fun h => contDiff_iff_contDiffAt.mpr h

section
variable [CompleteSpace E]

lemma vertex_cd (h : Packed k v) (l : n < k) : Ev (OnCube axes (ContDiff ℝ n v.uncurry)) :=
  ev_cube.mpr fun t ht =>
    live (GBound.iso_univ_jet (GBound.vertex (lower h l) (s := t)
      (.of_forall (by intro; exact ht))))

lemma class_ev (h : Packed k v) (l : n < k) : Ev ((box axes).At (v.Class n univ)) :=
  (vertex_cd h l).mono fun h _ ht _ _ _ => (h ht).contDiffAt

lemma coef_jet (h : Packed k v) (l : n < k) {t} (ht : t ⊆ axes) (x : Hy (V 4)) :
    JetAt poly n 1 (coef t v).uncurry x :=
  (GBound.coeff (lower h l) (s := t) (.of_forall (by intro; exact ht))).iso_univ_jet x

lemma first (h : Packed (k + 2) v) : Packed k v.j1 :=
  GBound.box_iso_j1 (lower h (by omega)) (class_ev h (by omega)) (.of_forall .univ)

lemma second (h : Packed (k + 3) v) : Packed k v.j2 :=
  GBound.box_iso_j2 (lower h (by omega)) (class_ev h (by omega)) (.of_forall .univ)

end

lemma plain (h : Packed k v) (e : Ev (vertex ∅ v = u)) :
    Wiring.SafeValues (box axes) univ v := by
  intro t ht z _
  obtain ⟨_, h, b⟩ := dn h e ht
  apply Bound.trans _ (Budget.bound_base.mp b)
  apply Bound.of_le (.of_forall (norm_nonneg _))
  exact h.mono fun g => Ground.Iso_eval g (mem_univ _) _

lemma close (h : Packed k v) (e : Ev (vertex ∅ v = u)) {ε : ℝ} (he : 0 < ε) :
    Ev (OnCube axes (∀ t x, ‖v t x - u t x‖ < ε)) := by
  refine ev_cube.mpr fun t ht => ?_
  obtain ⟨p, hp, b⟩ := tight h e (t := t) (.of_forall (by intro; exact ht))
  filter_upwards [hp, (Budget.little_base.mp b) (half_pos he)] with _ hp b
  rw [abs_one, mul_one] at b
  exact fun t x => ((Ground.Iso_eval hp (mem_univ _) _).trans ((le_abs_self _).trans b)).trans_lt
    (half_lt_self he)

lemma unc [UIdx] (t) (v : Cu (Ground E)) (x : V 4) :
    coef t (v.uncurry x) = (coef t v).uncurry x := by
  let L : Ground E →ₗ[ℝ] E := ⟨⟨fun f => f.uncurry x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact coef_map t L v

lemma j2 [CompleteSpace E] (h : Packed k v) (l : 2 < k) {t} (ht : t ⊆ axes) :
    Ev (coef t v.j2 = (coef t v).j2) := by
  filter_upwards [class_ev h l] with _ hv
  have hf : (Ultra.Face.full t).In (box axes).axes := ⟨ht, by simp, by simp⟩
  have a : EqOn (coef t ((Ultra.Face.full t).pull v)).j2
      (coef t ((Ultra.Face.full t).pull v.j2)) univ :=
    hf.j2_coeff hv
  rw [coef_congr (fun _ h => Ultra.Face.pull_full v h),
    coef_congr (fun _ h => Ultra.Face.pull_full v.j2 h)] at a
  exact (.symm (funext fun _ => a trivial))

end Packed

namespace Screen

structure Stock (w : Screen) : Prop where
  shape : Shape (↑(roof + 1 : ℕ) + (1 : ℕ∞)) w.s
  per : w.s.Periodic w.P
  origin : Ev (vertex ∅ w.v = w.u)
  field : Packed (roof + 4) w.v
  time : Ev (OnCube axes (Function.Periodic w.v w.P))

namespace Stock
variable [ClipAPI] [Wiring.API] {w : Screen} (h : Stock w)
include h

omit [ClipAPI] [Wiring.API] in
lemma j : Packed (roof + 1) w.v.j2 := Packed.second h.field

lemma env : Packed (roof + 1) (w.D.env w.s w.v) := by
  have mix (B) : Wiring.Mix B (box axes) (roof + 1) w.s.setup w.s :=
    Wiring.Mix.fixed (b := box axes) (.const _) h.shape h.per
  have touch := Wiring.touch_of_iso (Packed.lower h.field (by decide))
    (Packed.class_ev h.field (by decide)) (.of_forall .univ)
  apply (mix poly).env _ touch (.of_forall Wiring.Time.univ)
  refine Wiring.CReady.of_smooth (ClipAPI.C_cd _) (.of_forall fun _ _ _ => trivial)
    (mix .base).envBase_safe ?_
  exact Packed.plain (Packed.first (k := roof + 2) h.field) (u := w.u.j1)
    (h.origin.mono fun e => congrArg Ground.j1 e)

lemma input : Ev (OnCube axes (ContDiff ℝ roof w.cube)) := by
  filter_upwards [Packed.vertex_cd h.j (Nat.lt_succ_self _),
    Packed.vertex_cd h.env (Nat.lt_succ_self _)] with _ jf nf
  intro _ ht
  have j' : ContDiff ℝ roof w.v.j2.uncurry := jf ht
  rw [Ground.uncurry_j2] at j'
  exact contDiff_id.prodMk ((nf ht).prodMk j')

lemma cont : Ev (OnCube axes (Continuous w.cube)) := h.input.mono fun h _ hx => (h hx).continuous

omit [ClipAPI] [Wiring.API] in
lemma coeff_j {t} (f : Face t) : Ev ((coef t w.v.j2).uncurry = j2 (w.f t)) := by
  filter_upwards [Packed.j2 h.field (by decide) f.2] with _ h
  rw [h, Ground.uncurry_j2]
  rfl

theorem sound : w.Sound where
  origin := h.origin
  base := by
    obtain ⟨_, hv, e⟩ := ((ev_cube.mp h.input ∅ (Finset.empty_subset _)).and h.origin).exists
    change ContDiff ℝ roof (w.input (vertex ∅ w.v)) at hv
    rw [e] at hv
    exact hv
  cd f := Packed.live (Packed.coef_jet h.field (by decide) f.2)
  per f := by
    filter_upwards [h.time] with _ h
    intro x
    unfold Screen.f
    rw [← Packed.unc, ← Packed.unc]
    exact coef_congr (fun _ ht => per_uncurry (h (ht.trans f.2)) x)
  coeff {t} f := by
    filter_upwards [h.coeff_j f] with _ e
    intro x
    simp only [cube, Screen.input, ← Ground.uncurry_j2]
    rw [coef_pair, coef_const f.1, coef_pair, Packed.unc _ (w.v.j2), e]
    rfl
  modest {t} f x := by
    unfold change n
    simp only [Packed.unc]
    refine JetAt.prodMk (Packed.coef_jet h.env (by decide) f.2 x) ?_
    exact (Packed.coef_jet h.j (by decide) f.2 x).congr
      ((h.coeff_j f).mono fun h => .of_forall (congrFun h.symm))

end Stock

lemma Stock.base {w} (h : Stock w) :
    ContDiff ℝ roof w.u.uncurry ∧ Function.Periodic w.u w.P := by
  obtain ⟨_, ⟨c, p⟩, e⟩ :=
    (((ev_cube.mp (Packed.vertex_cd h.field (n := roof) (by decide)) ∅ (by simp)).and
    (ev_cube.mp h.time ∅ (by simp))).and h.origin).exists
  rw [← e]
  exact ⟨c, p⟩

lemma Stock.exact [ClipAPI] {w} (h : Stock w) {K : Set (V 3)} (cp : IsCompact K)
    (ready : Ready w.γ K w.u) (sensor : ∀ z ∈ w.s.setup.sensors, sp z ∈ K)
    (vac : Ev (OnCube axes (∀ t, EqOn (w.s.F w.v t) 0 K)))
    {S : Set (V 4)} (sub : S ⊆ sp ⁻¹' K) :
    w.Exact S := by
  obtain ⟨ε, he, hall⟩ := ClipAPI.ready_open cp h.base.1.continuous h.per.setup.pos h.base.2 ready
  filter_upwards [vac, Packed.close h.field h.origin he] with _ f c
  intro _ ht z hz
  have hr : Ready w.γ K w.v := hall _ fun t x _ => c ht t x
  exact ((ClipAPI.match_ready hr sensor).eval (hr _ _ (sub hz))).trans (f ht _ (sub hz))

end Screen

/-! ## Transfer across the overlap -/

open Focus World

variable {ι : Type} [Fintype ι] {S T : Set (V 4)} {k : ℕ} {p : Ray} {P a : ℝ} {f : Hy (Field ι)}

def Ray.flip (p : Ray) : Ray := ⟨p.φ ∘ switch, p.ρ ∘ switch⟩

lemma Through.flip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Hy (V 4 → E)}
    {A : Hy ℝ} (h : Through S k A g) (s : MapsTo switch T S) :
    Through T k A (g ∘ switch) := by
  intro z x hn hx
  have e := h (hn.map_nhds continuous_switch.continuousAt) (hx.mono fun h => s h)
  exact (JetAt.of_near ((contDiff_switch.of_le cd_level).contDiffAt) hn).comp_left e (.const _)

lemma Represented.flip (h : Represented p P a S k f) (s : MapsTo switch T S) :
    Represented p.flip P a T k (f ∘ switch) := by
  obtain ⟨A, h⟩ := h
  refine ⟨A ∘ switch, ?_, h.mask.mono fun h _ hx => h _ (s hx), h.amp.flip s, h.error.flip s⟩
  filter_upwards [h.per] with _ h x
  rw [Function.comp_apply, switch_add (by simp [shift]), h.sub_eq]
  rfl

def dark : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp (.proj i)

def blend : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj i).prodMap (.proj i))

lemma read_smul (z : ℂ) (x : ι → ℂ) :
    readout (z • x) = z.re • readout x - z.im • dark x :=
  funext fun i => Complex.mul_re z (x i)

lemma blend_map (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : ι → ℂ) (z : ℂ) :
    readout (z • blend (L (readout x), L (dark x))) = L (readout (z • x)) := by
  simp only [read_smul, map_sub, map_smul]; rfl

lemma Represented.edit (h : Represented p P a S k f)
    {L : V 4 → (ι → ℝ) →L[ℝ] (ι → ℝ)} (per : Per P L) (reg : Through S k 1 L) :
    Represented p P a S k (fun z => L z (f z)) := by
  obtain ⟨A, h⟩ := h
  refine ⟨fun z => blend (L z (readout (A z)), L z (dark (A z))), ?_, ?_, ?_, ?_⟩
  · exact h.per.mono fun h z => by dsimp only; rw [per, h]
  · exact h.mask.mono fun h z hz hb => by simp only [h z hz hb, map_zero]; exact map_zero blend
  · intro _ _ hn hx
    have a := h.amp hn hx
    have l := reg hn hx
    have b := l.clm_apply (a.map readout) (.const _)
    have c := l.clm_apply (a.map dark) (.const _)
    simp only [one_mul] at b c
    exact (b.prodMk c).map blend
  · intro _ _ hn hx
    have b := (reg hn hx).clm_apply (h.error hn hx) (.const _)
    simp only [one_mul] at b
    exact b.congr (.of_forall (.of_forall fun z => by simp [pulse, modulate, blend_map]))

namespace Screen
abbrev State0 := Ten ℝ
abbrev Raw0 := V 4 × State0

def raw0 : Input →L[ℝ] Raw0 :=
  (.fst .. : Input →L[ℝ] V 4).prod
    ((.fst .. : _ →L[ℝ] _).comp ((.snd .. : _ →L[ℝ] _).comp raw))

variable {w : Screen} {t : Finset ℕ}

/-- Read the field in another encoding. -/
lemma Sound.convert (h : w.Sound) (per : Function.Periodic w.u w.P) (ht : Face t) (hk : k ≤ roof)
    (wave : Represented p w.P a S k (w.f t)) (away : w.Away S t k)
    {G : Raw0 → State0} (gp : Function.Periodic G (shift w.P, 0))
    (cd : ∀ z ∈ closure S, ContDiffAt ℝ (k + 2 : ℕ) G (z, w.u.uncurry z)) :
    Represented p w.P a S k (fun z => coef t (G (z, w.v.uncurry z))) := by
  let b z := (z, w.u.uncurry z)
  let L z : State0 →L[ℝ] State0 := (fderiv ℝ G (b z)).comp (.inr ..)
  refine (wave.edit (L := L) ?_ ?_).close ?_
  · intro z
    have e : b (z + shift w.P) = b z + (shift w.P, 0) :=
      Prod.ext rfl ((per_uncurry per z).trans (add_zero _).symm)
    simp only [L, e]
    rw [← fderiv_comp_add_right, funext gp]
  · intro z x hn hx
    have hz := isClosed_closure.mem_of_tendsto hn (hx.mono fun h => subset_closure h)
    have cb : ContDiff ℝ k b := (raw0.contDiff.comp h.base).of_le (by exact_mod_cast hk)

    have c : ContDiffAt ℝ k L z :=
      (((cd z hz).fderiv_right (by norm_cast; omega)).comp z cb.contDiffAt).clm_comp
        contDiffAt_const
    exact .of_near c hn
  · intro z x hn hx
    exact h.look ht away hn hx hk raw0 (cd _ (isClosed_closure.mem_of_tendsto hn
      (hx.mono fun h => subset_closure h)))

def duplex : Set (V 4) := {z | r z ∈ Ioo 0.123 0.133}

lemma switchMat_same {x y : V 4} (e : sp x = sp y) : switchMat x = switchMat y := by
  funext q
  simp only [switchMat, e, jacmat, pd, fderiv_switch_eq e]

def G : Raw0 → State0 := fun d => pass d.1 d.2

lemma periodic : Function.Periodic G (shift P, 0) := by
  intro z
  have e : sp (z.1 + shift P) = sp z.1 := by simp [sp_add, shift]
  simp [G, pass, switchMat_same e]

lemma gateway {u} (t : Tunnel u) {z} (hz : z ∈ closure duplex) :
    ContDiffAt ℝ ∞ G (z, u.uncurry z) := by
  have h : r (switch z) ∈ Icc 0.123 0.133 := by
    rw [r, sp_switch]
    exact closure_minimal (show duplex ⊆ r ⁻¹' Icc 0.123 0.133 from
      fun _ h => Ioo_subset_Icc_self h)
      (isClosed_Icc.preimage continuous_r) hz
  have g := t.sliced (switch z) h
  rw [switched, switch_switch, switchMat_same (sp_switch z)] at g
  have cj : ContDiffAt ℝ ∞ (fun d : Raw0 => jacmat switch d.1) (z, u.uncurry z) :=
    (contDiff_switch.contDiffAt.jacmat (by simp)).comp _ contDiffAt_fst
  refine Reduced.encode_cd ?_ ?_
  swap; exact (Reduced.sliced_entry g).ne'
  exact ((contDiffAt_const (c := (-2 : ℝ))).mul
    (contDiff_radClock.comp (contDiff_sp.comp contDiff_fst)).contDiffAt).exp.smul
      ((cj.matrix_transpose.matrix_mul (Reduced.decode_cd contDiffAt_snd)).matrix_mul cj)

lemma Stock.cross [ClipAPI] [Wiring.API] (h : w.Stock) (ht : Face t) (hk : k ≤ roof)
    (wave : Represented p w.P a S k (w.f t)) (away : w.Away S t k) (sub : duplex ⊆ S)
    {v : HC State} {east : Setup} {ξ} {R}
    (pair : Ev (OnCube axes (Pairing east ξ R w.v v))) :
    Represented p.flip w.P a duplex k (coef t v).uncurry := by
  have tn : Tunnel w.u := by
    obtain ⟨_, e, hv⟩ := (h.origin.and (ev_cube.mp pair ∅ (by simp))).exists
    rw [← e]
    exact hv.tunnel
  have old := h.sound.convert h.base.2 ht hk (wave.drop sub le_rfl) (away.mono sub le_rfl) periodic
    (fun _ hz => (gateway tn hz).of_le cd_level)
  have s : MapsTo switch duplex duplex := by
    intro z hz; simpa [duplex, r] using hz
  refine (old.flip s).congr (isOpen_Ioo.preimage continuous_r) ?_
  filter_upwards [pair] with _ h z hz
  rw [← Packed.unc, Function.comp_apply]
  apply coef_congr
  intro _ h'
  have e := (h (h'.trans ht.2)).rim (z 0) (sp z) (Ioo_subset_Icc_self hz)
  rw [across, tx_sp] at e
  rw [G, pass, switchMat_same (sp_switch z)]
  exact e

end Screen
end

/-!
## Passage geometry of deployed probe rays
-/

section

open _root_.Set _root_.Filter Topology Ultra WJ Ha EAlg
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Cal Cyl Stab Stab.Laser Focus Bichar
open Stab.Laser.Ray (At BeamPer source swap)

def probe (l : Pose) (j : Next.Beam) : Ray := ⟨l.f ∘ j.φ, j.ρ⟩

structure Track (l : Pose) (j : Next.Beam) (g : Met) (P : ℝ) (h : V 4 → ℝ)
    (R lip : ℝ) (m : ℕ) : Prop where
  period : 0 < P
  height : ContDiff ℝ roof h
  metric : ContDiff ℝ roof g
  dial : ContDiff ℝ ∞ l.f
  per : Per P h
  echo : Per P g
  beam : BeamPer j P
  rim : 0 < lip
  order : roof < m
  sliced {x} : x ∈ belt h R → Sliced (g x)
  pitch {x} : x ∈ belt h R → j.ρ x < 2 → 0 < deriv l.f (j.φ x)
  jacket {x} : x ∈ belt h R → At j g m x
  high {x} : x ∈ belt h R → lip ≤ r x → 0 < h x
  rise {x} : x ∈ belt h R → h x ≤ 0 → Rising (Cone.ofSlice (g x)) x h
  radial {x} : x ∈ belt h R → lip ≤ r x → Rising (Cone.ofSlice (g x)) x r

abbrev FieldOp := Coeff SymIx

def modify (g : Met) (b : FieldOp) : FieldOp :=
  fun x => (Gear.symbol (g x), (b x).2)

lemma modified {g : Met} {b : FieldOp} {S : Set (V 4)}
    (match_a : ∀ x ∈ S, (b x).a = Gear.symbol (g x)) :
    EqOn (modify g b) b S :=
  fun _ hx => Prod.ext (match_a _ hx).symm rfl

variable {l : Pose} {j : Next.Beam} {g : Met} {P R lip : ℝ} {h : V 4 → ℝ} {m : ℕ}
  {x : V 4} {b : FieldOp}

lemma belt_of (hx : x ∈ layer h R) : x ∈ belt h R := ⟨hx.1.le, hx.2.le⟩

private lemma waves {G : Mat 4 4} (s : Sliced G) {ξ : V 4} (w : Wav G ξ)
    (L : LC SymIx ℝ) (e : L.a = Gear.symbol G) :
    (symb L.a ξ = 0 ∧ L.tc ξ ≠ 0) ∧
    ∃ t : ℝ, 0 < t ∧ L.vel ξ = t • -(G⁻¹ *ᵥ ξ) := by
  let c := (-(G⁻¹) 0 0)⁻¹
  have p : 0 < c := inv_pos.mpr (neg_pos.mpr s.inv_neg)
  have v : L.vec ξ = (2 * c) • -(G⁻¹ *ᵥ ξ) := by
    have a : L.a.IsSymm := e ▸ s.isSymm.inv.smul c
    rw [L.vec_eq a, e, Gear.symbol, Matrix.smul_mulVec, mul_smul, smul_neg, smul_neg, neg_smul]
  have tc : 0 < L.tc ξ := by
    rw [LC.tc, v]
    exact mul_pos (by positivity) (neg_pos.mpr w.neg)
  refine ⟨⟨?_, tc.ne'⟩, _, mul_pos (inv_pos.mpr tc) (show 0 < 2 * c by positivity),
    by rw [mul_smul, LC.vel, v]⟩
  have k : symb G⁻¹ ξ = bil G⁻¹ ξ ξ := by
    simp [symb, boxJet, bil, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  rw [e, Gear.symbol, symb_smul, k, w.null, mul_zero]

namespace Track
variable (k : Track l j g P h R lip m)
include k

lemma mod_cd (db : ContDiff ℝ roof b) (hx : x ∈ belt h R) :
    ContDiffAt ℝ roof (modify g b) x :=
  have s := k.sliced hx
  have inv := k.metric.contDiffAt.matrix_inv s.det_ne
  (((inv.matrix_elem 0 0).neg.inv (neg_pos.mpr s.inv_neg).ne').smul inv).prodMk db.snd.contDiffAt

lemma mod_per (pb : Per P b) : Per P (modify g b) := by
  intro x
  rw [modify, k.echo, pb]
  rfl

lemma one : (m : ℕ∞ω) ≠ 0 := by
  have h := k.order
  exact_mod_cast show m ≠ 0 by omega

local notation "φ" => Ray.φ (probe l j)

lemma cd (hx : x ∈ belt h R) : ContDiffAt ℝ m φ x :=
  ((k.dial.of_le cd_level).contDiffAt).comp x (k.jacket hx).cd_φ

lemma cd' (hx : x ∈ belt h R) : ContDiffAt ℝ roof φ x :=
  (k.cd hx).of_le (by exact_mod_cast k.order.le)

lemma per_φ : Per P φ := fun x => congrArg l.f (k.beam.per_φ x)

lemma per_grad : Per P (grad φ) := by
  intro x
  funext i
  simp only [grad, pd, ← fderiv_comp_add_right, funext k.per_φ]

lemma grad_eq (hx : x ∈ belt h R) :
    grad φ x = deriv l.f (j.φ x) • grad j.φ x := by
  change grad (fun x => l.f (j.φ x)) x = _
  rw [grad_comp ((k.dial.differentiable (by simp)) _) ((k.jacket hx).cd_φ.differentiableAt k.one)]
  funext i
  simp only [fderiv_eq_smul_deriv, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma optical (hx : x ∈ belt h R) (n : j.ρ x < 2) :
    Wav (g x) (grad φ x) := by
  rw [k.grad_eq hx]
  exact ((k.jacket hx).wav (n.trans (by norm_num))).smul (k.pitch hx n)

lemma nonstall {Q} (q : Q ≤ R) : Nonstall (layer h Q) (probe l j) := by
  have s : layer h Q ⊆ belt h R := fun _ hx => ⟨hx.1.le, hx.2.le.trans q⟩
  refine ⟨open_layer k.height.continuous, fun _ hx => k.cd' (s hx),
    fun _ hx => (k.jacket (s hx)).cd_ρ.continuousAt, fun x hx n e => (k.optical (s hx) n).ne ?_⟩
  funext i; simp [grad, pd, e]

lemma move (b : FieldOp) (hx : x ∈ belt h R) (n : j.ρ x < 2) :
    let v := (modify g b x).vel (grad φ x)
    0 < fderiv ℝ j.age x v ∧ fderiv ℝ j.ρ x v = 0 ∧
      ∀ f : V 4 → ℝ, Rising (Cone.ofSlice (g x)) x f → 0 < fderiv ℝ f x v := by
  obtain ⟨c, p, e⟩ := (waves (k.sliced hx) (k.optical hx n) (modify g b x) rfl).2
  have w := k.optical hx n
  dsimp only
  rw [e]
  refine ⟨?_, ?_, fun f u => ?_⟩

  · rw [map_smul, k.grad_eq hx, Matrix.mulVec_smul, ← smul_neg, map_smul]
    exact mul_pos p (mul_pos (k.pitch hx n) ((k.jacket hx).duration (n.trans (by norm_num))))
  · rw [map_smul, k.grad_eq hx, Matrix.mulVec_smul, ← smul_neg, map_smul,
      (k.jacket hx).invariant (n.trans (by norm_num)), smul_zero, smul_zero]
  · rw [map_smul]
    exact mul_pos p (u _ ((k.sliced hx).good.mono_iff.mp (w.mono (k.sliced hx)))
      (neg_ne_zero.mpr (fun e => w.neg.ne (congrFun e 0))))

theorem passage (db : ContDiff ℝ roof b) (pb : Per P b) {Q}
    (q : Q ∈ Ioo lip R) :
    Passage (probe l j) (modify g b) h P Q R := by
  have law {x} (hx : x ∈ lane h R j.ρ) :=
    (waves (k.sliced (belt_of hx.1)) (k.optical (belt_of hx.1) hx.2) (modify g b x) rfl).1
  refine ⟨q.2, ⟨lip, q.1, j.age, ?_⟩, fun _ => k.mod_cd db,
    fun _ hx => (k.jacket hx).cd_ρ.continuousAt, fun _ hx => (k.jacket (belt_of hx)).nonneg,
    fun _ => k.cd', k.per_φ, fun x _ => k.mod_per pb x, fun _ => law⟩
  refine ⟨k.period, ⟨k.rim, q.1.trans q.2⟩, fun _ hx => k.high (belt_of hx.1), k.per, k.beam.per_ρ,
    k.beam.per_age, ?_, by decide, k.height,
    fun _ hx => (k.jacket (belt_of hx)).cd_ρ.differentiableAt k.one, ?_,
    fun _ hx => (k.jacket (belt_of hx.1)).cd_age.differentiableAt k.one,
    fun _ hx => (k.move b (belt_of hx.1) hx.2).1, fun _ hx => (k.move b (belt_of hx.1) hx.2).2.1,
    fun _ hx low => (k.move b (belt_of hx.1) hx.2).2.2 _ (k.rise (belt_of hx.1) low),
    fun _ hx rim => (k.move b (belt_of hx.1) hx.2).2.2 _ (k.radial (belt_of hx.1) rim)⟩
  · intro x hx
    simp only [flight]
    rw [k.per_grad, k.mod_per pb]
  · intro x hx
    have t : x ∈ belt h R := belt_of hx.1
    have d := (k.mod_cd db t).prodMk ((k.cd t).grad (by exact_mod_cast k.order))
    have u := (LC.vel_cd (n := (roof : ℕ∞ω))
      (z := (modify g b x, grad φ x)) (law hx).2).comp x d
    exact u

end Track
open Wedge

variable [SiteCore] [SiteData] {env : Cal.Env} {s : Show env.θ} {M : Mold}

namespace Path
variable {d : Deployment} (c : Story env true s)
include c

lemma turf : env.θ.Valid := c.legit.farm.turf

lemma long : roof < env.θ.S / 10 ^ 15 := by
  have t := turf c
  unfold roof
  upar at t.tower

lemma cdg (ch) : ContDiff ℝ roof (back ch s.site.g) := by
  have n : roof ≤ env.θ.display := by
    have t := turf c
    unfold roof Turf.display Turf.xt
    upar at t.tower
  exact contDiff_back cd_level (fun _ hx =>
    ((c.display.contDiffAt hx).of_le (by exact_mod_cast n)).contDiffWithinAt) ch

lemma period : 0 < s.P := by rw [c.period]; exact c.posture.header.P_pos

lemma base : Cyl.Base s.site.g := c.posture.header.base

lemma per (ch) : Per s.P (back ch s.site.g) := by
  rw [c.period]
  exact c.posture.header.echo.back ch

section
omit c [SiteCore] [SiteData]

lemma window {v w : ℝ} (hw : 0 < w) (e : v ^ 2 ≤ 2 * w ^ 2) : |v| ≤ 5 * w := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow]
  exact e.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

lemma edge (hx : x ∈ belt East.H 0.195) : r x ∈ Icc 0.114 (cap true) := by
  refine ⟨?_, hx.2⟩
  by_contra! l
  have e := hx.1
  unfold East.H at e
  linarith only [e, pow_le_pow_left₀ (rad_nonneg (sp x) : 0 ≤ r x) l.le 2]

lemma rise {C : Cone 4} (p : 0 < r x) (e : Rising C x r) : Rising C x East.H := by
  have df : DifferentiableAt ℝ r x :=
    ((contDiffAt_rad (k := 1) (rad_pos_iff.mp p)).comp x contDiff_sp.contDiffAt).differentiableAt
      one_ne_zero
  exact (rising_comp df ((((hasDerivAt_pow 2 (r x)).sub_const (0.123 ^ 2)).mul_const
    1000).sub_const 1) (by positivity)).mpr e

end

lemma east (v : d.Valid env true s l) :
    Track l (swap d.j) s.site.e s.P East.H 0.195 0.193 (env.θ.S / 10 ^ 15) := by
  have j := v.safe.jacket
  have lb {x} (hx : x ∈ belt East.H 0.195) : 0.112 ≤ r x :=
    le_trans (by norm_num) (edge hx).1
  refine ⟨period c, East.cd.of_le cd_level, cdg c .e, v.pose.cd, East.per, per c .e,
    j.toBeamPer.east, by norm_num, long c, fun hx => (base c).sliced_e (lb hx), ?_,
    fun hx => j.east (edge hx),
    fun _ l => East.high (le_trans (by norm_num) l), ?_,
    fun hx rim => (base c).rad_e_rear ⟨le_trans (by norm_num) rim, hx.2.trans (by norm_num)⟩⟩
  · intro x hx n
    apply v.pitch
    apply window v.safe.full.width_pos
    refine (j.bounded (edge hx) (n.trans (by norm_num))).trans ?_
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left n.le (sq_nonneg _)
  · intro x hx lo
    have u : r x < 0.13 := lt_of_not_ge fun e => lo.not_gt (East.high e)
    exact rise (lt_of_lt_of_le (by norm_num) (lb hx))
      ((base c).rad_e ⟨lb hx, u.le.trans (by norm_num)⟩)

section
omit c [SiteCore] [SiteData]

lemma outside (b : M.Built s.ref) (hx : -1 ≤ M.f x) :
    0 < s.site.shell.sheet.gap x := by
  obtain ⟨_, p, e⟩ := b.margin
  by_contra! h
  exact hx.not_gt ((e x (h.trans p.le)).trans (by norm_num))

lemma high (n : Narrow M) (l : 0.112 ≤ r x) : 0 < M.f x := by
  by_contra! h
  exact l.not_gt (n (show x ∈ M.cap 2 from h.trans_lt (by norm_num)))

lemma temporal (b : M.Built s.ref) (hm : -1 ≤ M.f x) (lo : M.f x ≤ 0) :
    Rising (Cone.ofSlice (s.site.i x)) x M.f := by
  intro v h n
  rw [← grad_dot]
  exact b.cap_temporal x (abs_le.mpr ⟨le_trans (by norm_num) hm, lo.trans (by norm_num)⟩) v h n

lemma field (hx : r x ≤ 0.1335) : x ∈ (d.fleet s l).field :=
  hx.trans_lt (by norm_num : (0.1335 : ℝ) < 0.134)

lemma pitch (v : d.Valid env true s l) (hx : r x ≤ 0.1335) (n : d.j.ρ x < 2) :
    0 < deriv l.f (d.j.φ x) := by
  obtain ⟨_, e, t⟩ := v.safe.jacket.clear (field hx) (n.le.trans (by norm_num))
  apply v.pitch
  apply window v.safe.full.width_pos
  rw [t]
  rw [e, Laser.Ray.Fleet.size, div_lt_iff₀ (pow_pos v.safe.full.width_pos 2)] at n
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans n.le

end

variable [HeaderFace]

lemma west (v : d.Valid env true s l) (b : M.Built s.ref) (n : Narrow M) :
    Track l d.j s.site.i s.P M.f 0.1335 0.132 (env.θ.S / 10 ^ 15) := by
  have ub {x} (hx : x ∈ belt M.f 0.1335) : r x ≤ 0.14 := hx.2.trans (by norm_num)
  refine ⟨period c, b.smooth.of_le cd_level, cdg c .i, v.pose.cd, b.periodic, per c .i,
    v.safe.jacket.toBeamPer, by norm_num, long c, fun hx => (base c).sliced_i (ub hx),
    fun hx => pitch v hx.2, ?_, fun _ l => high n (le_trans (by norm_num) l),
    fun hx => temporal b hx.1,
    fun hx rim => (base c).rad_i ⟨le_trans (by norm_num) rim, ub hx⟩⟩
  intro x hx
  have p := outside b hx.1
  have t := c.posture.header
  apply v.safe.jacket.west (field hx.2)
  · apply v.safe.full.exterior_of
    intro e
    have h := (v.safe.tube (subset_closure e)).trans t.farm.rho_lt
    exact h.not_ge ((le_trans (by norm_num) (t.front.band _ _).1.le).trans
      (sub_pos.mp p).le)
  · intro e
    change sp x = _ at e
    apply p.ne'
    rw [← tx_sp x, e]
    exact t.setting.valid.gap_pt _ _

end Path

/-! ## Separation of narrow probes -/

omit [SiteCore] [SiteData]

variable {d d' : Deployment} {l' : Pose}

lemma shadow (v : d.Valid env true s l) (hx : r x ≤ 0.1335)
    {a} (ha : a ≤ 13) (n : d.j.ρ x < a) : x ∈ (d.fleet s l).tree a := by
  obtain ⟨⟨i, k, _, _, e⟩, h⟩ := (v.safe.jacket.lt (Path.field hx) ha).mp n
  obtain rfl : i = 0 := Subsingleton.elim ..
  rw [v.safe.full.echo_label e] at h
  exact e.tree h

theorem separate [Stage] [DeployAPI] (rdy : Rendered env true s)
    (b : M.Built s.ref) (v : d.Valid env true s l) (v' : d'.Valid env true s l')
    (p : Pose.Pair s.site.shell l l') (hit : l.SingleHit (cap true) s.site.shell l') :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Separate M d d' a := by
  let f := d.fleet s l
  have u : {x | M.f x < -1} ∈ 𝓝 l.e :=
    (isOpen_lt b.smooth.continuous continuous_const).mem_nhds
      (lt_of_not_ge (fun h => (Path.outside b h).not_ge v.pose.gap))
  obtain ⟨K, c⟩ := DeployAPI.pair rdy v v' p zero_lt_one u
  obtain ⟨w, cov, pw, sw⟩ := (c.covers.and (Ioo_mem_nhdsGT zero_lt_one)).exists

  have nw : w ≤ 13 := sw.le.trans (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT pw, DeployAPI.east rdy v v' hit] with a ha east
  refine ⟨ha.1, ha.2.trans sw, ?_, east⟩
  intro x hx hm l
  by_contra! l'
  have h : rad (sp x) ≤ 0.1335 := hx.trans (by norm_num)
  obtain ⟨i, hi⟩ := shadow v h nw (l.trans_lt ha.2)
  obtain ⟨j, hj⟩ := shadow v' h nw (l'.trans_lt ha.2)
  have hi' : x - f.step i ∈ K (i - j) := by
    apply interior_subset
    apply cov _ _ _ hi
    · rw [Laser.Ray.Fleet.step_sub, ← add_sub_assoc, sub_add_cancel]
      exact hj
    · simpa [sp_sub]
  have t : M.f (x - f.step i) < -1 := (c.single hit _ _ hi').2
  have e : f.step i = i • tx s.ref.P 0 := by
    rw [Laser.Ray.Fleet.step, ← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]; rfl
  rw [e, b.periodic.sub_zsmul_eq] at t
  exact t.not_ge hm

end

/-!
## Application and conclusion

See the end for the final argument. We track the probes with order initially
one billion; we need only modest accuracy at the endpoint.
-/

open _root_.Set _root_.Filter Topology Ultra WJ Ha EAlg
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Cal Stab Stab.Laser Focus Wedge

namespace Screen.Stock
variable [ClipAPI] [Wiring.API]
variable {w : Screen} (s : Stock w)
include s

lemma cd : ContDiff ℝ roof w.L := by
  have c := s.sound.base.snd
  simp only [Screen.base, Screen.input, ← Ground.uncurry_j2] at c
  exact ((ClipAPI.lin_cd _).of_le cd_level).comp c

omit [ClipAPI] [Wiring.API] in
lemma echoes : Per w.P w.L :=
  per_uncurry (s.per.lc _ s.base.2)

variable {K : Set (V 3)}

theorem passage {P : Pose} {j : Next.Beam} {g : Bichar.Met} {h : V 4 → ℝ}
    {R' lip R : ℝ} {m}
    (t : Track P j g w.P h R' lip m)
    (q : R ∈ Ioo lip R')
    (r : Ready w.γ K w.u) (mantle : ∀ z, sp z ∈ K → g z = Reduced.decode (w.u.uncurry z))
    (sub : layer h R ⊆ sp ⁻¹' K) :
    ∃ l R', Passage (probe P j) l h w.P R R' ∧ EqOn l w.L (layer h R) := by
  refine ⟨_, _, t.passage s.cd s.echoes q, modified ?_⟩
  intro z hz
  have b : clipValue w.γ (w.u.uncurry z) = _ := (ClipAPI.clips _).eq _ (r _ _ (sub hz))
  change Reduced.psym (clipValue w.γ (w.u.uncurry z)) = _
  rw [b, Reduced.psym_decode, mantle z (sub hz)]
  rfl

end Screen.Stock

abbrev west {θ} (s : Show θ) (u : HC State) (γ : ℕ) : Screen := ⟨s.P, s.scene, s.u, u, γ⟩
abbrev east {θ} (s : Show θ) (v : HC State) (γ : ℕ) : Screen := ⟨s.P, s.expansion, s.v, v, γ⟩

variable [SiteCore] [SiteData] [Cusp.Engine]

structure Trial (env : Cal.Env) (s : Show env.θ) (M : Mold) (u v : HC State) : Prop where
  deck : Decking env true s
  built : M.Built s.ref
  narrow : Narrow M
  actual : Actual s u v

variable {env : Cal.Env} {s : Show env.θ} {M : Mold} {u v : HC State} {γ : ℕ}

namespace Trial
variable (g : Trial env s M u v)
include g

lemma story : Story env true s := g.deck.duet.story

lemma w_live : s.Live ⊤ := g.deck.duet.play.toLive

lemma station : StudioE s.east s.xi s.cap s.v ⊤ s.P :=
  g.deck.duet.union.studio

lemma w_stock (γ) : (west s u γ).Stock where
  shape := show Shape _ s.scene by
    have h := g.w_live.studio.setup
    rw [g.w_live.shrink]
    exact h.shape.of_le le_top
  per := g.w_live.studio.periodic
  origin := g.actual.left
  field := Packed.lower g.actual.u_iso (by
    have h := g.w_live.valid
    unfold roof
    upar at h.tower)
  time := g.actual.exact.mono fun h _ ht => (h ht).u_per

lemma pitch : roof + 4 ≤ env.θ.pitch := by
  have h := g.w_live.valid
  unfold roof Turf.pitch Turf.sound Turf.cash
  upar at h.tower

lemma e_stock (γ) : (east s v γ).Stock where
  shape := (g.station.setup.shape _).of_le le_top
  per := g.station.setup.periodic.expand g.station.valid
  origin := g.actual.right
  field := Packed.lower g.actual.v_iso g.pitch
  time := g.actual.exact.mono fun h _ ht => (h ht).v_per

lemma pairing : Ev (OnCube axes (Pairing s.east s.xi s.cap u v)) :=
  g.actual.exact.mono fun h _ ht => (h ht).east

lemma readies [ClipAPI] : ∃ γ, Ready γ ki s.u ∧ Ready γ (ke s.cap) s.v :=
  ((ClipAPI.eventually_ready isCompact_ki (g.w_stock 0).base.1.continuous
      g.w_live.pos (g.w_stock 0).base.2 g.w_live.studio.good).and
    (ClipAPI.eventually_ready (isCompact_ke _) (g.e_stock 0).base.1.continuous
      g.w_live.pos (g.e_stock 0).base.2 g.station.good)).exists

lemma w_sensor : ∀ z ∈ s.setup.sensors, sp z ∈ ki := by
  intro z hz
  have h : r z < 0.120 := g.w_live.studio.setup.supp (Or.inl hz)
  exact h.le.trans (by norm_num)

lemma silent {x} (hx : x ∈ layer M.f 0.133) : x ∉ s.scene.senders := by
  rw [g.w_live.shrink, Setup.shrink_senders]
  exact fun h => (Path.outside g.built hx.1.le).not_gt (g.deck.cues.hem.laid.inside _ (Or.inr h))

section
variable [ClipAPI] [Wiring.API] (rdy : Ready γ ki s.u)
include rdy

lemma calm : West.Calm s γ M where
  built := g.built
  clear := ⟨g.deck.duet.play.toBasic, g.deck.cues.k⟩
  same _ hx := (g.story.mantle.i _ hx.2).symm
  ready := rdy
  orthodox := ClipAPI.match_ready rdy g.w_sensor
  field := (g.w_stock 0).base.1.continuous
  reg := (g.w_stock γ).cd
  silent _ := g.silent

lemma w_deck [HeaderFace] [MoldAPI] [Tracks] [Life.LifeAPI] {m l d}
    (dv : Deployment.Valid env true s l d)
    (hm : 1000 ≤ m) (top : m + 205 ≤ roof) :
    (west s u γ).Deck (probe l d.j) M.f 0.133 0.133 m where
  room := by norm_num
  sub := le_rfl
  ray := (g.w_stock γ).passage (Path.west g.story dv g.built g.narrow) (by constructor <;> norm_num)
    rdy g.story.mantle.i (fun _ hx => hx.2.le)
  send _ hx h := False.elim (g.silent hx h)
  sound := (g.w_stock γ).sound
  exact := (g.w_stock γ).exact isCompact_ki rdy g.w_sensor
    (g.actual.exact.mono fun h _ ht => (h ht).west) (fun _ hx => hx.2.le)
  stable := (g.calm rdy).stable (by omega) top
  listen ht _ _ _ _ _ := Screen.off (open_layer g.built.smooth.continuous)
    (fun _ hx => ⟨ki_cube hx.2.le, g.silent hx⟩) ht

end

variable {Q R : ℝ} {m k : ℕ}

lemma e_band {x} (hx : x ∈ s.expansion.sensors) : r x ∈ Ioo 0.138 0.184 :=
  g.station.setup.supp (Or.inl (by simpa [Run.expansion, Setup.expand_sensors] using hx))

lemma e_sensor : ∀ z ∈ s.expansion.setup.sensors, sp z ∈ ke s.cap :=
  fun _ hz => have h := g.e_band (Or.inl hz)
              ⟨le_trans (by norm_num) h.1.le, h.2.le.trans (by rw [g.story.cap]; norm_num)⟩

lemma e_high {x} (hx : x ∈ s.expansion.senders) : 0 ≤ East.H x := by
  rw [Run.expansion, Setup.expand_senders] at hx
  have l : 0.138 < r x := (g.station.setup.supp (Or.inr hx)).1
  exact (East.high (le_trans (by norm_num) l.le)).le

lemma sight (q : Q ∈ Ioo 0.184 0.195) (hk : k + 2 ≤ roof) :
    Screen.Sight s.expansion (layer East.H Q) k where
  shape := (g.e_stock 0).shape.of_le (by norm_cast; omega)
  sub := fun _ hx =>
    ⟨East.edge.mpr (lt_trans (by norm_num) (g.e_band hx).1), (g.e_band hx).2.trans q.1⟩
  small := fun _ hx => hx.2.trans (q.2.trans (by norm_num))

variable (rdy : Ready γ (ke s.cap) s.v)
include rdy

lemma past [PanelAPI] (q : Q ∈ Ioo 0.184 0.195) :
    Shop.Past (panelMet γ s.v) univ (fun _ => ball Q) := by
  apply PanelAPI.past_ball (lt_trans (by norm_num) q.1) (q.2.trans (by norm_num))
  · intro t x i
    simp only [panelMet, Ground.uncurry_tx]
    rw [g.deck.duet.union.per t trivial]
  have h {x : V 3} (hx : rad x ∈ ({Q} : Set ℝ)) :
      rad x ∈ Icc 0.182 s.cap := by
    rw [mem_singleton_iff.mp hx, g.story.cap]
    exact ⟨le_trans (by norm_num) q.1.le, q.2.le.trans (by norm_num)⟩
  have a {x} (hx : rad x ∈ ({Q} : Set ℝ)) : x ∈ ke s.cap :=
    ⟨le_trans (by norm_num) (h hx).1, (h hx).2⟩
  apply PanelAPI.efflux_panel (fun _ _ hx => rdy _ _ (a hx))
  constructor
  · intro z hz
    rw [met, ← g.story.mantle.e z (a hz)]
    exact (Path.base g.story).sliced_e (le_trans (by norm_num) (h hz).1)
  · intro z hz
    rw [one_smul]
    exact g.station.edge z (h hz)

variable [Ha.Entry] [PanelAPI]

lemma window (q : 0.184 < Q) (room : Q < R) (r : R < 0.195)
    (hk : k ∈ Icc 600000 roof) :
    East.Window γ s.cap s.P R Q s.expansion s.v k where
  room := room
  lower := le_trans (by norm_num) q.le
  upper := r.le.trans (by norm_num)
  sub := by rw [g.story.cap]; exact r.le.trans (by norm_num)
  past := g.past rdy ⟨q, room.trans r⟩
  listen _ hz := mem_ball.mpr ((torRad_le _).trans_lt ((g.e_band hz).2.trans q))
  high _ := g.e_high
  work := by
    have hi : 50 * roof ≤ 51 * env.θ.S := by
      have t := g.w_live.valid
      unfold roof
      upar at t.tower
    have s := g.deck.duet.union
    refine Entry.east hk.1 ((Nat.mul_le_mul_left _ hk.2).trans hi) ?_
      g.deck.duet.shielded.east.guard ?_ s.per s.period rdy (by constructor <;> norm_num)
    · exact { g.station with setup := g.station.setup.of_le le_top }
    · obtain ⟨_, a⟩ := s.iso
      exact ⟨_, Ground.Iso_of_le a (hk.2.trans (by have := g.pitch; omega))⟩

variable [ClipAPI] [Wiring.API] [Reactor.Aperture] [FadesAPI]

lemma e_deck {d l} (dv : Deployment.Valid env true s l d)
    (q : 0.193 < Q) (room : Q < R) (r : R < 0.195)
    (hm : 600000 ≤ m) (top : m + 207 ≤ roof) :
    (east s v γ).Deck ((probe l d.j).flip) East.H R Q m := by
  have z := g.e_stock γ
  have t := Path.east g.story dv
  have b : 0.184 < Q := lt_trans (by norm_num) q
  have sub : layer East.H R ⊆ sp ⁻¹' ke s.cap :=
    fun _ hx => ⟨(East.edge.mp hx.1).le,
      (hx.2.trans r).le.trans (by rw [g.story.cap]; norm_num)⟩
  refine ⟨r.le.trans (by norm_num), room.le, z.passage t ⟨q.trans room, r⟩ rdy g.story.mantle.e sub,
    fun _ _ => g.e_high, z.sound, z.exact (isCompact_ke _) rdy g.e_sensor ?_ sub,
    (g.window rdy b room r ⟨by omega, by omega⟩).stable, ?_⟩
  · exact g.pairing.mono fun h _ ht t _ hx => (h ht).solves t _ hx
  · intro f a k y hf ha hk aw test fit
    obtain ⟨lo, hi⟩ := hk
    have n : k + 2 ≤ roof := by omega
    exact Screen.Watch.response ⟨z.sound, z.cont, n, ha, hf, aw, t.nonstall (room.trans r).le,
      test.mono fun h => h.cd.of_le (by norm_cast; omega), fit.drop .rfl (by omega)⟩
      (g.sight ⟨b, room.trans r⟩ n) _
end Trial

variable {l l' : Pose} {d d' : Deployment} {a : ℝ}

section
omit [SiteCore] [SiteData] [Cusp.Engine]

variable {P : ℝ} {f : Hy State}

lemma seed_nil (h : error M f.uncurry) : Seed P M l d a f := by
  have e [UIdx] : signal l d 0 = 0 := by funext x i; simp [signal]
  exact ⟨0, .of_forall (fun _ => rfl), fun _ _ => .zero, .of_forall (fun _ _ _ => rfl), by
    simpa only [e, sub_zero]⟩

lemma signal_eq [UIdx] (A : Amp) : signal l d A = pulse (probe l d.j) A := by
  funext x i
  unfold signal
  rw [mul_assoc, mul_comm Complex.I, ← Complex.ofReal_mul]
  rfl

lemma seed_rep (h : Seed P M l d a f) (run : Nonstall (layer M.f 0.133) (probe l d.j))
    (cd : Ev (ContDiff ℝ roof f.uncurry)) :
    Represented (probe l d.j) P a (collar M.f 0.133) roof f.uncurry := by
  obtain ⟨A, per, j, mask, e⟩ := h
  simp only [signal_eq] at e
  have s : collar M.f 0.133 ⊆ stripe M := fun _ hx => ⟨hx.1.1, hx.2⟩
  refine ⟨A, per, mask.mono (fun m _ hx => m _ (s hx)),
    fun _ _ _ hx => j _ (hx.mono (fun h => s h)) _, ?_⟩
  intro x z _ hz
  refine ⟨?_, poly_gap (e z (hz.mono (fun h => s h)))⟩
  filter_upwards [cd, hz, (j z (hz.mono (fun h => s h)) roof).cd] with _ d hz c
  exact d.contDiffAt.sub ((readout (ι := SymIx)).contDiff.contDiffAt.comp z
    (modulate_cd (run.φ _ hz.1) c))
end

abbrev Layout := Finset ℕ → Pose × Deployment
def Layout.rays (p : Layout) (t : Finset ℕ) := probe (p t).1 (p t).2.j

abbrev need := 1000000
abbrev wide := 18 * need

structure TestPair (env : Cal.Env) (s : Show env.θ) (M : Mold)
    (u : HC State) (p : Layout) (a : ℝ) : Prop where
  valid (t) : Deployment.Valid env true s (p t).1 (p t).2
  seed (t) : Face t → Seed s.P M (p t).1 (p t).2 a (coef t u)
  sep : Separate M (p {0}).2 (p {1}).2 a

variable [ClipAPI] [Wiring.API] {p : Layout}

namespace Trial
variable (g : Trial env s M u v) (h : TestPair env s M u p a)
include g h

omit g [ClipAPI] [Wiring.API] [SiteCore] [SiteData] [Cusp.Engine] in
lemma thin : a < 2 := h.sep.small.trans (by norm_num)

section
variable [SolverAPI] [HeaderFace] [MoldAPI] [Tracks] [Life.LifeAPI]

/-- Propagate in I, then transfer the profiles to E. -/
lemma transfer (rdy : Ready γ ki s.u) (t) (ht : Face t) :
    Represented (p.rays t).flip s.P a Screen.duplex wide (coef t v).uncurry := by
  have z := g.w_stock γ
  have region : Screen.duplex ⊆ layer M.f 0.133 := fun _ hx =>
    ⟨lt_trans (by norm_num) (Path.high g.narrow (le_trans (by norm_num) hx.1.le)), hx.2⟩
  suffices k : Represented (p.rays t) s.P a (layer M.f 0.133) wide (coef t u).uncurry ∧
      (west s u γ).Away (layer M.f 0.133) t wide from
    z.cross ht (by decide) k.1 k.2 region g.pairing
  refine Screen.pair (ps := p.rays) (by decide) (by decide) (thin h)
    (fun t _ => g.w_deck rdy (h.valid t) (by decide) (by decide))
    (g.w_deck rdy (h.valid _) (by decide) (by decide)) ?_ ?_ t ht
  · exact fun _ hx => or_iff_not_imp_left.mpr (fun e => h.sep.west _ hx.2.le hx.1.le (not_lt.mp e))
  · intro t ht
    exact (seed_rep (h.seed t ht)
      ((Path.west g.story (h.valid t) g.built g.narrow).nonstall (by norm_num))
      (z.sound.cd ht)).drop .rfl (by decide)

/-- Propagate in E, shrinking radius a bit from single to mixed coefficients. -/
lemma transmit [Ha.Entry] [PanelAPI] [Reactor.Aperture] [FadesAPI]
    (hw : Ready γ ki s.u) (he : Ready γ (ke s.cap) s.v) :
    ∀ t, Face t → Represented (p.rays t).flip s.P a (layer East.H 0.194) need (coef t v).uncurry ∧
      (east s v γ).Away (layer East.H 0.194) t need := by
  refine Screen.pair (R := 0.1945) (Q := 0.1942) (ps := fun t => (p.rays t).flip)
    (by decide) (by decide) (thin h)
    (fun t _ => g.e_deck he (h.valid t) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide))
    (g.e_deck he (h.valid _) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide))
      ?_ ?_
  · intro x hx
    refine or_iff_not_imp_left.mpr (fun e => h.sep.east _ ⟨?_, ?_⟩ (not_lt.mp e))
    · exact le_trans (by norm_num) (East.edge.mp hx.1).le
    · exact hx.2.le.trans (by norm_num)
  · intro t ht
    refine (g.transfer h hw t ht).drop ?_ le_rfl
    intro x hx
    exact ⟨East.edge.mp hx.1.1, lt_of_not_ge (fun l =>
      hx.2.not_ge (East.high (le_trans (by norm_num) l)).le)⟩

end
end Trial

variable [SolverAPI] [HeaderFace] [MoldAPI] [Tracks] [Life.LifeAPI]
    [Ha.Entry] [PanelAPI] [Reactor.Aperture] [FadesAPI]

lemma receive (g : Trial env s M u v) (h : TestPair env s M u p a) :
    Small env s v := by
  obtain ⟨γ, hw, he⟩ := g.readies
  have k := g.transmit h hw he
  have n (t) : Nonstall (layer East.H 0.194) (p.rays t).flip :=
    (Path.east g.story (h.valid t)).nonstall (by norm_num)
  constructor
  · intro t ht nt x bx hx pin
    obtain ⟨C, _, b⟩ := bx
    obtain ⟨z, hn⟩ := exists_near_of_norm_le (x := x) (C := C) (by simpa using b)
    have w := (k t ⟨nt, ht⟩).1
    have j := w.off (n t).openS (fun _ hx => ((n t).ρ _ hx).continuousWithinAt) hn
      (hx.mono fun e => ⟨East.edge.mpr e.1, e.2⟩)
    apply Budget.bound_base.mp
    refine ((weaken (j ?_) (by decide)).bound).trans (gap_le (j := 2) (by decide))
    filter_upwards [hx, pin] with _ hx pin
    by_contra! l
    exact (h.valid t).safe.avoids ⟨le_trans (by norm_num) hx.1.le, hx.2.le.trans
      (show (0.194 : ℝ) ≤ 0.195 by norm_num)⟩ ((l.trans_lt h.sep.small).trans (by norm_num)) pin

  · intro t ht nt
    obtain ⟨w, l⟩ := k t ⟨nt, ht⟩
    have s := g.e_stock γ
    have e : (east _ _ γ).Watch _ _ _ _ 2 0 :=
      ⟨s.sound, s.cont, by decide, Trial.thin h, ⟨nt, ht⟩, l.mono .rfl (by decide), n t,
        .of_forall contDiff_const, ?_⟩
    · exact e.allocation (g.sight (by constructor <;> norm_num) (by decide))
    · change Represented _ _ _ _ _ ((coef t v).uncurry - 0)
      simp only [sub_zero]
      exact w.drop .rfl (by decide)

public theorem proof [Stage] [DeployAPI] [StoryAPI] [LatchAPI] : API where
  separate := separate
  small {env s M l l' d d' a u v} rdy b n dv dv' sep actual left right mix := by
    let p : Layout := fun t => if t = {1} then (l', d') else (l, d)
    apply receive (p := p) (a := a) (M := M) (u := u) ⟨rdy.bare.deck, b, n, actual⟩
    have p₀ : p {0} = (l, d) := ite_eq_right (by decide)
    have p₁ : p {1} = (l', d') := ite_eq_left rfl
    constructor
    · intro t
      unfold p
      split
      · exact dv'
      · exact dv
    · intro t ht
      rcases ht.cases with rfl | rfl | rfl
      · rw [p₀]; exact left
      · rw [p₁]; exact right
      · exact seed_nil mix
    · rw [p₀, p₁]; exact sep

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Waves.Extension.proof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension
