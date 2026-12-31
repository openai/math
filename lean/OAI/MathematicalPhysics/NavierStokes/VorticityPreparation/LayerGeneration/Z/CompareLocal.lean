module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Roadmap
import OAI.Analysis.NormEstimates.Absorption

/-!
# Deep comparison: freeze, race, absorb

At this stage we have:
* the two physical solutions in the deep portion,
* the spectral and real-variable jet estimates,
* a launch comparison. To use this we still need to freeze the viscous
  state until deep entry.

Now the local comparison trades the state discrepancy against the
far discrepancy. `Reflect` is a nonlocal estimate: going from state
through moment/BS integration. With this we can absorb.

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector

open Z.Part

@[expose] public def stage (l : Leg) (d : Rigging) (x : R3) :=
  l.setup d .T x (d.p.tierBudget 146000)

public structure Reflect (d : Rigging) (k : ℕ) : Prop where
  far {v e s s' ε} (h : Meet d k v e s s' ε)
      {Δ} (lo : ε ^ 8 ≤ Δ) (hi : Δ ≤ d.p.tierBudget 179000)
      (agree : ∀ t ∈ d.plan.deep, Reg.Match d v e t Δ)
      (x) (hx : x ∈ Reg.warm d) :
    (stage (compareLeg d) d x).FarDiff Δ
      (input d .T (compareLeg d) true 0 s v.toPool)
      (input d .T (compareLeg d) false 0 s' e.toPool)
      (hist d.p e.plot 0)
  moments {v e s s' ε} (h : Meet d k v e s s' ε)
      (agree : ∀ t ∈ d.plan.deep, Reg.Match d v e t (ε^8)) :
    DeepMoments d.plan ε v.viscous.base e.deep.ω ∧
    DeepMoments d.plan ε v.viscous.δ e.deep.tangent

/-- Bootstrap bound on graph states, on the final common interval. -/
def Close (d : Rigging) (v : Tape) (e : Rival) (Δ : ℝ) : Prop :=
  ∀ t ∈ d.plan.deep, Reg.Close d v.slowT e.plot t Δ

public lemma triangle4 {E : Type*} [SeminormedAddCommGroup E] {x y z w : E} {a b c}
    (h : ‖x - y‖ ≤ a) (i : ‖y - z‖ ≤ b) (j : ‖z - w‖ ≤ c) :
    ‖x - w‖ ≤ a + b + c := by
  have gap := dist_triangle4 x y z w
  simp only [dist_eq_norm] at gap
  exact gap.trans (add_le_add (add_le_add h i) j)

variable {d : Rigging} {k : ℕ} {v : Tape} {e : Rival} {s s' : Scan} {ε : ℝ}

namespace Meet

variable (h : Meet d k v e s s' ε)
include h

public section
lemma rate : d.p.Rs ^ (-1e-16:ℝ) ≤ ε ∧ ε ≤ d.p.mixed⁻¹ :=
  ⟨h.echo.min, h.echo.max⟩

lemma visc :
    Play d k .T (compareLeg d) (complete d.p k) 0 s v.toPool v.slowT :=
  playCompare h.ok h.scan h.late

lemma euler :
    Play d k .T (compareLeg d) (Phys.euler d.p k) 0 s' e.toPool e.plot :=
  playRival h.ok h.echo.input h.rival

end

lemma sub : d.plan.deep ⊆ (lateLeg d).I :=
  Icc_subset_Icc h.ok.b_s le_rfl

lemma agrees (reg : Reg.Rules d k) {Δ} (lo : ε ^ 8 ≤ Δ)
    (hi : Δ ≤ d.p.tierBudget 179000) (cl : Close d v e Δ) :
    ∀ t ∈ d.plan.deep, Reg.Match d v e t Δ :=
  fun _ ht => reg.moves h.late h.rival ht (h.sharp.reg _ (h.sub ht)) (h.sharp'.reg _ ht)
    ⟨by payfund [lo, h.rate], hi⟩ (cl _ ht)

end Meet

lemma cap (p : TierBudgets) : p.tierBudget 146000 ∈ capRange p :=
  ⟨le_rfl, by payfund []⟩

lemma Sharp.pairJet {g : Plot} {I z}
    (hh : Sharp d k 0 g I z) (hd : d.OK)
    {x} (hx : x ∈ T.hearth d 0.76)
    {l : Leg} (le : d.p.tierBudget 178000 ≤ l.M) {t} (ht : t ∈ I) :
    (stage l d x).PairJet (z t) (hist d.p g 0 t) := by
  have j (i : Eye) : DJetOn 4 (z t) (i.state d.p g 0 t) ((stage l d x).win 3) l.M :=
    (((hh.pair t ht i).subset (T.shift hd hx (by norm_num))).order
      (by unfold level; omega)).weaken le
  exact ⟨fun b => j (.side b), j .sec⟩

lemma both_gaps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : TierBudgets) (x : R3) (f g : Bool → R3 → E) (A B : ℝ) :
    Graph.Both p.factor (fun i => f i x - g i x) A B ↔
    (∀ i, ‖f i x - g i x‖ ≤ A) ∧ ‖step p f x - step p g x‖ ≤ B := by
  rw [step_apply, step_apply, ← step_sub]
  rfl

/-!
## Freezing the plate until deep entry

At comparison entry both states read the same message to within
a high power of comparison accuracy. For viscous data this uses
the pre-entry freezing estimate on a deep leg.
-/

lemma planar_gap {f g : R3 → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {x : R3} {A : ℝ}
    (hj : JetBoundAt 1 1 1 (fun X => (f - g) (put X (x 2))) (hor x) A) :
    ‖embed (letter f x) - embed (letter g x)‖ ≤ A + A + A := by
  let y := put (hor x) (x 2)
  have dx := putCLM.hasFDerivAt.comp (hor x)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (x 2) _))
  have der := (((hf y).hasFDerivAt.sub (hg y).hasFDerivAt).comp (hor x)
    (f := fun X => put X (x 2)) dx).fderiv
  have pd_gap (i : Fin 3) (hi : i ≠ 2) : ‖partialDeriv i f x - partialDeriv i g x‖ ≤ A := by
    have hz : (unitVec i : R3) 2 = 0 := by simp [hi.symm]
    have b : ‖fderiv ℝ (fun X => (f - g) (put X (x 2))) (hor x) (hor (unitVec i))‖ ≤ A := by
      pay [hj.nonneg, hj.fderiv_le zero_lt_one le_rfl,
        norm_hor_le (unitVec i), norm_unitVec (𝕜 := ℝ) i]
    erw [der] at b
    change ‖(fderiv ℝ f y - fderiv ℝ g y) (put (hor (unitVec i)) 0)‖ ≤ A at b
    rwa [← hz, put_hor, show y = x from put_hor _] at b
  rw [← map_sub, norm_embed]
  apply (norm_le_sum_coord _).trans
  rw [Fin.sum_univ_three]
  refine add_le_add (add_le_add (pd_gap 1 (by decide)) ?_) ?_
  · change ‖-partialDeriv 0 f x - -partialDeriv 0 g x‖ ≤ A
    rw [← neg_sub', norm_neg]
    exact pd_gap 0 (by decide)
  · have h := hj.norm_le
    rwa [put_hor] at h

lemma msg_tan {Λ} (h : Addresses d k Λ s) (x : R3) :
    msg Λ s.tan.f x = msg Λ (s.pt 1).f x - msg Λ (s.pt 0).f x := by
  simp [h.line]

lemma echo_gap (h : Meet d k v e s s' ε) (i : Eye) (x : R3) :
    ‖msg h.Λ (i.mail d.p s 0) x - msg h.Λ (i.mail d.p s' 0) x‖ ≤ ε^98 := by
  have a := viscAddresses h.scan
  have b := eulerAddresses h.echo.input
  have gap {u} (hu : |u| ≤ 1) : ‖msg h.Λ (s.pt u).f x - msg h.Λ (s'.pt u).f x‖ ≤ ε^99 :=
    (planar_gap ((smooth_profile (a _ hu).smooth).differentiable (by simp))
      ((smooth_profile (b _ hu).smooth).differentiable (by simp))
      (h.echo.launch _ hu _ _ trivial)).trans (by payfund [h.rate])
  cases i with
  | side c => exact (gap (h.visc.access.one c)).trans (by payfund [h.rate])
  | sec =>
    rw [Eye.mail, Eye.mail, msg_tan a, msg_tan b, sub_sub_sub_comm]
    exact (norm_sub_le ..).trans
      ((add_le_add (gap (by simp)) (gap (by simp))).trans (by payfund [h.rate]))

/-- Frozen up to the deep comparison. -/
def Aligned (d : Rigging) (v : Tape) (e : Rival) (ε : ℝ) : Prop :=
  ∀ x ∈ T.hearth d 0.76, ∀ i : Eye,
    ‖i.state d.p v.slowT 0 d.s x - i.state d.p e.plot 0 d.s x‖ ≤ ε^80

lemma align [AdmissionTheory] [Graph.Law] (k : ℕ) :
    AllReady fun d => ∀ {v e s s' ε}, Meet d k v e s s' ε → Aligned d v e ε := by
  obtain ⟨C, frozen⟩ := Graph.Law.frozen 2
  filter_upwards [spell k, AdmissionTheory.admitLeg k C] with p spell pass
  rintro d rfl hd v e s s' ε h x hx
  let l := freezeLeg d
  let st := stage l d x
  have price : st.M = d.p.Rs ^ (1e-7:ℝ) := rfl
  have ad := pass d rfl hd (playFreeze hd h.scan h.late)
    _ (T.sub (by norm_num) hx) _ (cap _)

  -- Target, including exactly what happens to it under secant.
  have addrs := viscAddresses h.scan
  let target b := msg h.Λ (s.pt (d.p.pair 0 b)).f
  have jet (i : Eye) :
      DJetOn 4 (allowance d.p) (msg h.Λ (i.mail d.p s 0)) (st.win 3) st.M := by
    have ok := addrs.mail (u := 0) (by norm_num) i
    have j := (spell h.pal ok.toBounds (soft_allowance d.p)).letter
    exact (((j.order (by unfold high; omega)).map embed).subset (subset_univ _)).weaken
      (by payfund [embed_le, price])
  have sec : step d.p target = msg h.Λ s.tan.f := addrs.step_msg 0
  have pair_tgt : st.PairJet (allowance d.p) target :=
    ⟨fun b => jet (.side b), show DJetOn _ _ (step d.p target) _ _ from
      sec.symm ▸ jet .sec⟩

  -- Actual jets and scale separation.
  have pair t (ht : t ∈ st.I) : st.PairJet (depth d t) (hist d.p v.slowT 0 t) :=
    h.sharp.pairJet hd hx (show _ ≤ st.M by payfund [price])
      ⟨ht.1, ht.2.trans hd.sf⟩
  have dep t (ht : t ∈ st.I) : st.M ^ 20 * depth d t ≤ allowance d.p := by
    payfund [hd.r_freeze ht, price]

  -- At checkpoint, match the target. Freeze until Euler launch.
  have init : st.Close 3 (hist d.p v.slowT 0 d.b) target (st.M^10)⁻¹ (st.M^10)⁻¹ := by
    intro y hy
    have hot := T.shift hd hx (b := 0.69) (by norm_num) hy
    refine (both_gaps d.p y _ _ _ _).mpr
      ⟨fun i => (h.cold (.side i) _ hot).trans (by payfund [price]), ?_⟩
    rw [sec]
    exact (h.cold .sec _ hot).trans (by payfund [price])
  have out := frozen ad.ok ad.good ad.actual pair pair_tgt dep
    (fun t _ _ _ _ j => undamped _ t _ j) init d.s ⟨hd.b_s, le_rfl⟩
    x (center_mem_box.mpr (by norm_num))
  obtain ⟨out₁, out₂⟩ := (both_gaps d.p x (hist d.p v.slowT 0 d.s) target st.M⁻¹ st.M⁻¹).mp out
  rw [sec] at out₂

  -- Both solutions match targets which themselves are close.
  intro i
  have near : ‖i.state d.p v.slowT 0 d.s x - msg h.Λ (i.mail d.p s 0) x‖ ≤ st.M⁻¹ :=
    match i with
    | .side b => out₁ b
    | .sec => out₂
  have other := h.cold' i x (T.sub (by norm_num) hx)
  rw [norm_sub_rev] at other
  exact (triangle4 near (echo_gap h i x) other).trans (by payfund [price, h.rate])

/-!
## Compare through the deep stretch; absorption

Temporary bootstrap `Close` with budget Δ for *tangent*
and Δ² for base ("old"). Then

    Close → Match → FarDiff       (Reg; Reflect)
    FarDiff → graph Close win     (local secant comparison)
    win → Close, Δ/2              (secant → tangent)

through the whole deep portion, so we get the winning accuracy.
-/

namespace Meet

variable (h : Meet d k v e s s' ε)
include h

lemma start : Close d v e (d.p.tierBudget 179000) := by
  intro t ht x hx
  have a := h.sharp.reg t (h.sub ht)
  have b := h.sharp'.reg t ht
  exact ⟨(norm_sub_le ..).trans (by payfund [(a.base x hx).norm_le, (b.base x hx).norm_le]),
    (norm_sub_le ..).trans (by payfund [(a.tan x hx).norm_le, (b.tan x hx).norm_le])⟩

lemma goal
    (improve : ∀ Δ, ε^8 ≤ Δ → Δ ≤ d.p.tierBudget 179000 → Close d v e Δ → Close d v e (Δ/2)) :
    Close d v e (ε^8) := by
  refine absorb_halving (by payfund [h.rate]) (by payfund [h.rate]) h.start
    fun r lo hi cl t ht x hx => ?_
  obtain ⟨a, b⟩ := improve r lo hi cl t ht x hx
  have pos : 0 ≤ r / 2 := by payfund [lo, h.rate]
  exact ⟨a.trans (by gcongr; exact le_max_right ..), b.trans (le_max_right ..)⟩

variable {Δ : ℝ} (lo : ε^8 ≤ Δ)
include lo

lemma runup (aligned : Aligned d v e ε) {x} (hx : x ∈ Reg.warm d) :
    let st := stage (compareLeg d) d x
    st.Close 3 (hist d.p v.slowT 0 d.s) (hist d.p e.plot 0 d.s)
      (Δ^2 / st.M^10) (Δ / st.M^10) := by
  intro st y hy
  have hot : y ∈ T.hearth d 0.76 :=
    T.shift h.ok (a := 0.80) hx (by norm_num) hy
  have fee : st.M = d.p.tierBudget 179500 := rfl
  exact (both_gaps d.p y _ _ _ _).mpr
    ⟨fun b => (aligned y hot (.side b)).trans (by payfund [h.rate, lo, fee]),
      (aligned y hot .sec).trans (by payfund [h.rate, lo, fee])⟩

lemma gain
    (win : ∀ t ∈ d.plan.deep, ∀ x ∈ Reg.warm d,
      let st := stage (compareLeg d) d x
      st.Close 2 (hist d.p v.slowT 0 t) (hist d.p e.plot 0 t)
        (Δ^2 / st.M) (Δ / st.M)) :
    Close d v e (Δ/2) := by
  intro t ht x hx
  have pair := (both_gaps d.p x (hist d.p v.slowT 0 t) (hist d.p e.plot 0 t)
    (Δ^2 / d.p.tierBudget 179500) (Δ / d.p.tierBudget 179500)).mp
      (win t ht x hx x (center_mem_box.mpr (by norm_num)))
  refine ⟨(pair.1 false).trans (by payfund [lo, h.rate]), ?_⟩
  have lit : x ∈ T.lit d := T.sub (show 0.1 ≤ 0.80 by norm_num) hx
  have av := (h.visc.access.error (h.visc.works.gs t ht) x lit).norm_le
  have be := (h.euler.access.error (h.euler.works.gs t ht) x lit).norm_le
  rw [Pi.sub_apply] at av be
  rw [norm_sub_rev] at av
  exact (triangle4 av pair.2 be).trans (by payfund [lo, h.rate])

end Meet

public lemma race_of_reflect [Graph.Law] [AdmissionTheory] [Reg.Theory]
    (reflect : ∀ k, AllReady fun d => Reflect d k) :
    ComparisonTheory where
  compare k := by
    obtain ⟨C, compare⟩ := Graph.Law.compare 2
    filter_upwards [reflect k, align k, AdmissionTheory.admitLeg k C, Reg.Theory.rules k]
      with p reflect align pass reg
    rintro d rfl hd v e s s' ε h
    have reg := reg d rfl hd
    have reflect := reflect d rfl hd
    suffices cl : Close d v e (ε^8) from
      ⟨cl d.f ⟨hd.sf, le_rfl⟩, reflect.moments h (h.agrees reg le_rfl (by payfund [h.rate]) cl)⟩
    refine h.goal fun Δ lo hi old => h.gain lo fun t ht x hx => ?_
    let st := stage (compareLeg d) d x
    have warm (r : ℝ) (le : r ≤ 0.80) : x ∈ T.hearth d r :=
      T.sub le hx
    have price : st.M = d.p.tierBudget 179500 := rfl
    have fee : d.p.tierBudget 178000 ≤ (compareLeg d).M := by dsimp [compareLeg]; payfund []
    have a := pass d rfl hd h.visc _ (warm _ (by norm_num)) _ (cap _)
    have b := pass d rfl hd h.euler _ (warm _ (by norm_num)) _ (cap _)
    refine compare (p := st) a.ok rfl a.good a.actual b.good b.actual
      (fun _ ht => h.sharp.pairJet hd (warm _ (by norm_num)) fee (h.sub ht))
      (fun _ ht => h.sharp'.pairJet hd (warm _ (by norm_num)) fee ht)
      ⟨?_, ?_⟩ (fun t ht => ?_) (fun t ht => ?_)
      (reflect.far h lo hi (h.agrees reg lo hi old) x hx)
      (h.runup lo (align d rfl hd h) hx) t ht
    · change Real.exp (-(d.p.tierBudget 146000) / 10) ≤ Δ
      payfund [lo, h.rate, d.p.bond_eq 146000]
    · payfund [hi, price]
    · change depth d t ≤ Δ ^ 2 / st.M ^ 20 * allowance d.p
      payfund [lo, h.rate, price, hd.r_deep ht]
    · change d.R t ^ (0.05:ℝ) * d.R t / d.p.V ≤ Δ ^ 2 / st.M ^ 20
      payfund [lo, h.rate, price, hd.r_deep ht]

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
