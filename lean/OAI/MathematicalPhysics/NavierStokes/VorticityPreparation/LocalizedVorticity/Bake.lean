module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tools
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.CableStatement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PaletteAlgebra
import OAI.Analysis.Calculus.JetBounds.HolderComposition

/-!
# Paying for tiles

`smelter` checks a tile by playing on a cable, getting the through
and routing guarantees even for the exact chamber. We uncut, which
also means we can handle arbitrarily many passengers using just the
two inks at a time.

`kiln` goes from these guarantees to a stamping, including the
strong jet estimates and holomorphic dependence that help us analyze
programs built from tiles (`palette`). Here, jump pricing boils down
to paying the reassembly error when delivering the outgoing packets;
it suffices to check each individual bus.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace VorticityPreparation.LocalizedVorticity

open Set Tile
open scoped FastVector Finance

/-! ## Loading single buses -/

section

variable {ι σ : Type}

namespace Board

variable {c : Caps} {B : Board ι} {p : ι → σ} {x y : ι → VF}

theorem select_congr (B : Board ι) (c : Caps) {b}
    (h : ∀ i, p i = b → x i = y i) :
    B.load c (select p b) x = B.load c (select p b) y := by
  apply tsum_congr
  intro i
  by_cases hi : p i = b
  · rw [h i hi]
  · simp [select, hi]

variable [Finite ι]

theorem load_buses [Fintype σ] (B : Board ι) (c : Caps) (p : ι → σ) (α : σ → ℂ) (x) :
    B.load c (α ∘ p) x = ∑ b, (α b) • B.load c (select p b) x := by
  let := Fintype.ofFinite ι
  classical
  simp_rw [load_eq, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (p i)]
  · simp [select, mul_smul]
  · intro b _ h
    simp [select, Ne.symm h]
  · simp

variable [c.Funds] {D : ℝ}

theorem Loose.sup_select (h : B.Loose c) (hx : B.Has x) (hd : 0 ≤ D)
    (hs : ∀ i, SupLe (x i) D) (p : ι → σ) (b : σ) :
    SupLe (B.load c (select p b) x) (c.V ^ 11 * D) := by
  rw [show c.V ^ 11 = c.V ^ 10 * c.V from pow_succ _ 10]
  exact h.sup_load hx hd hs (fun i => by finance [norm_select p b i, h.fee i]) (by finance)

end Board

end

/-! ## Smelter: uncut a cable -/

namespace Smelt

/-- Successful transit for an input and ink. -/
structure Transit (c : Caps) (S : MotionSchedule)
    (e : Env) (E : ℝ) (F g y : VF) (J : Track) : Prop where
  plays : Plays c.toRoom S e F
  near : ∀ t ∈ S.I, SupLe (run c.toRoom S e F t - J t) (c.j 8400)⁻¹
  through : ∀ t ∈ S.I, Through c.L (E ^ (-0.009 : ℝ)) (E ^ (-0.009 : ℝ) / c.V)
    (E ^ (-90 : ℝ) / c.V) (run c.toRoom S e F t)
  gain : Gain c.L e.ν (wind c.toRoom S e F) S.a S.b (c.u 30000)
  close : WellField c.L g → SupLe g (c.u 2000) →
    SupLe (probe c.toRoom S e F g S.b - y) (c.j 8500)⁻¹

variable {c : Caps} [c.Funds] {E R : ℝ} {badge : Set R3} {S : MotionSchedule} {e : Env}
variable {B : Budget} {F g y : VF}

theorem canister_ok {d : ℕ} (hd : d ≤ c.M) :
    let k := c.j 8550
    c.canister ≤ ⟨k, k, k, (k ^ d)⁻¹⟩ := by
  have bump : c.j 8550 ^ d ≤ c.j 8551 := by
    rw [← Real.rpow_natCast]
    exact c.pow_j_bump 8550 1 (by finance [hd])
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [Caps.canister]
  · finance
  · finance
  · finance
  · exact inv_anti₀ (pow_pos (by finance) _) (bump.trans (by finance))

variable [KernelTheory]
variable (hE : c.Allows E) (grade : Grade c S) (hb : B ≤ c.canister)
include hE grade hb

theorem of_tunnel {x z J}
    (h : Tunnel (c.cell E badge) S e R B (c.j 8550) F x z J)
    (xg : x true = g) (zy : z true = y) :
    Transit c S e E F g y J where
  plays := h.uncut.plays
  gain := h.uncut.gain.mono hb.2.2.1
  near t ht := (h.uncut.near t ht).mono (by finance)
  through := by
    have hL : 0 < c.L := by finance
    have cl : closure S.J = S.I := closure_Ico grade.lt.ne
    have u := h.uncut.plays.reg
    rw [← cl]
    refine Through.on_closure hL (by rw [cl]; exact u) ?_
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have jc := ((h.cut.reg hL).slice t ht').smooth.continuous
    apply ((h.cut.thru rfl t ht).perturb hL (u.slice t ht').smooth.continuous jc
      (h.uncut.near t ht')).mono
    · finance [hE]
    · finance [hE, c.kernel_fee]
    · finance [hE]
  close hw hs := by
    rw [← zy]
    apply (h.ride hw hs xg).1.mono
    unfold Tunnel.loss
    finance [h.uncut.gain.one_le, show B.gain ≤ c.u 30000 from hb.2.2.1,
      show B.err ≤ (c.j 8600)⁻¹ from hb.2.2.2]

end Smelt

/-! ## Smelter: validate all bus readings -/

namespace Smelt

variable {ι κ σ : Type}

variable [Finite ι] [Finite κ] {T : Tile ι κ σ} {c : Caps} [c.Funds]
variable {e : Env} {x : ι → VF} {a : σ → ℂ} {E : ℝ}

/-- Uncut is single-valued! Thus one transit shows the through and
gain conditions, then more transits can be used to read other
passengers — on that very run. -/
theorem of_transit [Chamber.ViscousTheory] [KernelTheory]
    (he : c.Calm T.score.I e)
    (r : T.Ready c) (hx : T.A.Has x) (hb : ∀ i, SupLe (x i) (c.u 1000))
    {M : Cable ι κ} :
    let w := T.inquiry x a
    let y := fun χ => (M.out e (w χ)).f
    (∀ χ : σ → ℂ, (∀ b, ‖χ b‖ ≤ 1) →
      (T.B.grow (1 / 2)).Has (y χ) ∧
      Transit c T.score e E (T.inp c x a)
        (T.A.load c (χ ∘ T.src) x) (T.B.load c (χ ∘ T.dst) (y χ)) (M.record e (w χ))) →
    T.Melted c e x a E M := by
  intro w y h
  have h0 := (h 0 (by simp)).2
  have sp (b) := h (spot b) (norm_select id b)
  -- For each bus take its own reading. Combined as z these
  -- packets are arrived at with very small errors.
  let z (j) := y (spot (T.dst j)) j
  have has : (T.B.grow (1 / 2)).Has z := fun j => (sp (T.dst j)).1 j
  have full : T.B.Has z :=
    fun j => (has j).mono (show _ * T.B.rad j ≤ _ by finance [r.outlet.rad j])
  have well (b) := r.inlet.loose.well hx (select T.src b)
  have close (b) :
      SupLe (T.test c e x a b T.score.b - T.B.load c (select T.dst b) z) (c.j 8500)⁻¹ := by
    rw [T.B.select_congr c (y := y (spot b)) (fun i hi => by dsimp [z]; rw [hi])]
    exact (sp b).2.close (well b)
      ((r.inlet.loose.sup_select hx (by finance) hb T.src b).mono (by finance))

  -- Read back by extraction, so errors remain small also
  -- w.r.t. the actual evaluated output payload.
  have s : Scene c T.score e (T.inp c x a) := ⟨r.grade, he, h0.plays⟩
  have l := r.outlet.loose
  have near (j) : SupLe (T.out c e x a j - z j) (c.j 8400)⁻¹ := by
    have ct : Continuous (T.test c e x a (T.dst j) T.score.b) :=
      (s.prefix.probe_well (well _) s.prefix.time).cont
    have nr := l.extract_near r.apart zero_lt_one (by norm_num) has ct (close (T.dst j)) j
    rw [show select T.dst (T.dst j) j = 1 by simp [select], one_smul] at nr
    rw [Tile.out]
    exact nr.mono (by finance [extractCost_le, l.fee j])

  refine ⟨⟨h0.plays, h0.through, h0.gain, fun b => ?_⟩, near, h0.near⟩
  have got : T.B.Has (T.out c e x a) := by
    rw [out_pull]
    exact (r.passenger s).has hx
  have nr := l.sup_select (got.sub full) (by finance) near T.dst b
  rw [l.load_sub got full] at nr
  exact ((close b).trans nr.symm).mono (by finance)

end Smelt

/-! ## Smelter kit -/

section

open Smelt

variable [Chamber.ViscousTheory] [KernelTheory]

public theorem Caps.smelter {c : Caps} [c.Funds]
    {d} (law : Track.UncutLaw d) (hd : d ≤ c.M) :
    c.Smelter where
  simple := by
    intro ι κ σ _ _ E badge T M e x a P R B D
      hE r he hx hb hm work cost valid
    apply of_transit (he.calm hE) r hx hb
    intro χ hχ
    obtain ⟨hw, has, ink⟩ := valid χ hχ
    have grade : Grade c M.score := hm ▸ r.grade
    rw [← hm] at he ⊢
    have size := grade.size (he.calm hE) (by finance [hd]) (by finance)
      (cost.trans (canister_ok hd))
    refine ⟨has, of_tunnel hE grade cost
      (work.tunnel law size ?_ grade.div hw ?_) ?_ ?_⟩
    · exact fun _ hn => he.allowed_nudge hE hn (by finance)
    · rw [Tile.inp, Board.load_eq]
      rfl
    · rw [Board.load_eq]
      rfl
    · simp only [Wire.mass, Board.load_eq, ink]
      rfl

end

/-! ## A safe firing: residual

Adding all single-bus deliveries, with their marks, recovers the
actual payload on exit up to a jump cost.
-/

namespace Tile

variable {ι κ σ : Type}

/-- One safe firing of a tile. -/
structure Round (T : Tile ι κ σ) (c : Caps) (e : Env) (x : ι → VF) (a : σ → ℂ) : Prop
    extends T.Ready c, T.Safe c e x a

variable {T : Tile ι κ σ} {c : Caps} [fund : c.Funds]

namespace Round

variable {e : Env} {x : ι → VF} {a : σ → ℂ} (h : T.Round c e x a)
include h

omit [c.Funds] in
theorem showcase : Show c T.score e (T.inp c x a) (c.u 30000) :=
  ⟨⟨h.grade, h.calm, h.fired.plays⟩, h.gentle, h.fired.through, h.fired.gain⟩

theorem exit : T.score.b ∈ T.score.I := h.showcase.prefix.time

variable [Finite ι]

theorem inlet_bus (b) : WellField c.L (T.A.load c (select T.src b) x) :=
  h.inlet.loose.well h.has _

theorem inlet_cost (b) : SupLe (T.A.load c (select T.src b) x) (c.u 12000) :=
  (h.inlet.loose.sup_select h.has (by finance) h.input T.src b).mono (by finance)

variable [Chamber.ViscousTheory] [KernelTheory]

theorem kept (b) :
    Caps.Heater.Kept c e.ν (T.velocity c e x a) (T.test c e x a b)
      T.score.I (c.u 31000) :=
  h.showcase.kept (h.inlet_bus b) fun t ht =>
    (h.showcase.probe_le h.showcase.gain (h.inlet_bus b) (h.inlet_cost b) t ht).mono (by finance)

theorem bus_well (b) : WellField c.L (T.test c e x a b T.score.b) :=
  h.showcase.prefix.probe_well (h.inlet_bus b) h.exit

theorem got : T.B.Has (T.out c e x a) := by
  rw [out_pull]
  exact (h.fired.passenger h.toReady h.calm).has h.has

theorem result_well [Finite κ] : WellField c.L (T.result c e x a) :=
  h.outlet.loose.well h.got _

theorem emit_eq [Fintype σ] (t) (ht : t ∈ T.score.I) :
    T.emit c e x a t = ∑ b, (a b) • T.test c e x a b t := by
  have ht' := h.showcase.prefix
  have eq : T.inp c x a = _ := T.A.load_buses c T.src a x
  refine (ht'.agree ht).trans ?_
  rw [← ht'.probe_weighted a (fun b _ => h.inlet_bus b) ht, ← eq]

theorem residual [Finite κ] [Finite σ] :
    SupLe (T.emit c e x a T.score.b - T.result c e x a) (c.j 8200)⁻¹ := by
  let := Fintype.ofFinite σ
  rw [h.emit_eq _ h.exit, result, T.B.load_buses, ← Finset.sum_sub_distrib]
  apply (SupLe.sum (C := fun _ => (c.j 8250)⁻¹) ?_).mono
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    finance [h.card]
  · intro b _
    rw [← smul_sub]
    exact ((h.fired.close b).smul _).mono (by finance [h.marks b])

/-! ## Visible ports

Heating the actual evolution gives inexpensive jets on exit. Since
reassembly agrees even across buses, we can extract these same jets
(up to a small price) even when passenger norms are terribly large,
as long as we ask on a visible lane. We use interpolation to
preserve this advantage despite the trims. Note that the allowed
ambient high price D can be arbitrarily large.
-/

omit h [Chamber.ViscousTheory] [KernelTheory] in
theorem improve {k : ℕ} (hk : k ≤ c.depth)
    (cost : holderInterpCost k ≤ c.V)
    {D fee : ℝ} (hd : 1 ≤ D)
    {f g : VF} {z : ℂ} (hz : ‖z‖ ≤ c.Q ^ (4 : ℝ))
    (hfee : c.Q ^ (-2 : ℝ) ≤ fee ∧ fee ≤ c.V)
    (hf : Silky k 0.9 (fee⁻¹ * c.tax k ^ (0.1 : ℝ) * D) f)
    (hg : Silky k 0.9 (c.u 32000 * D) g)
    (near : SupLe (f - z • g) (c.j 8100)⁻¹)
    (visible : c.V ^ (-1e20 : ℝ) ≤ ‖z‖ * fee) :
    Silky k 0.75 (c.tax k * D) g := by
  have uplift : Silky k 0.75 ((c.u 60000)⁻¹ * D) (f - z • g) :=
    Caps.silk_raise 60000 (by decide) hk cost (α := 0.9) (by norm_num) (by norm_num) hd
      ((hf.sub (hg.const_smul z)).weaken (by finance [hd, hfee, hz]))
      (near.mono (show _ ≤ (c.u 60001)⁻¹ by finance))
  have hf' := hf.softer (β := 0.75) (by norm_num) (by norm_num)
  have hn : z ≠ 0 := norm_pos_iff.mp (by finance [hfee, visible])
  have eq : z⁻¹ • (f - (f - z • g)) = g := by
    rw [sub_sub_cancel, inv_smul_smul₀ hn]
  rw [← eq]
  exact ((hf'.sub uplift).const_smul z⁻¹).weaken (by
    rw [norm_inv]; finance [visible, hfee, hd])

variable (heat : c.Heater) (sc : c.Scissors)
include heat sc

theorem receipt [Finite κ] [Finite σ]
    (cost : ∀ k ≤ c.depth, holderInterpCost k ≤ c.V) :
    T.Receipt c e x a where
  has := h.got
  residual := h.residual
  pace {k D} hk hd pace hx ha := by
    -- Pay somewhat extra for loading the input. We can afford to
    -- charge this price also on weather.
    let P := c.tax k ^ (0.1 : ℝ) * D
    have p : D ≤ P := by unfold P; finance [hd]
    have hp := h.showcase.warms heat hk (hd.trans p) (pace.weaken p)
    apply Pace.weaken (hp.through ?_) (by unfold P; finance [hd])
    rw [run_start]
    exact (h.inlet.loose.load_jets (α := a ∘ T.src) hk h.has (by finance [hd]) hx ha
      (by finance)).weaken (by unfold P; finance [hd])
  silky hk hd pace j visible := by
    have warm := h.showcase.warms heat hk hd pace
    have fee := h.outlet.fee j
    refine improve hk (cost _ hk) hd (h.marks (T.dst j)) fee
      (f := T.B.extract 2 (T.emit c e x a T.score.b) j) ?_ ?_ ?_ visible
    -- Extracted total, good price.
    · have endpt : Silky _ _ _ (T.emit c e x a T.score.b) := warm.endpt
      have high := h.outlet.silk_extract sc hk (K := 2) (by norm_num)
        (by constructor <;> norm_num) endpt j
      exact high.weaken (by finance [hd, fee])
    -- Port result, possibly expensive.
    · have high := h.outlet.silk_extract sc hk le_rfl (by constructor <;> norm_num)
        (warm.passenger (h.kept (T.dst j))) j
      rw [out]
      exact high.weaken (by finance [hd, fee])
    -- They agree (after applying the mark) up to jump-size error.
    · have ct : Continuous (T.emit c e x a T.score.b) := (h.showcase.plays.slice h.exit).cont
      have r := h.outlet.loose.extract_near_two h.apart h.got ct h.residual j
      exact r.mono (by finance [extractCost_le, fee])

/-! ## Palette replay

Put one jump, the residual, on exit from the tile. By heating
and packing its crude first derivative price easily fits.
-/

theorem coarse (j) :
    Jets 1 (c.u 32000) (T.out c e x a j) := by
  have jets := h.showcase.passenger heat (h.kept (T.dst j))
  have ex := h.outlet.jets_extract sc (le_trans (by decide) fund.min_depth)
    le_rfl jets j
  rw [out]
  exact ex.weaken (by finance [h.outlet.fee j])

variable [Finite κ] [Finite σ]

theorem stamped :
    Stamp c T.score (c.u 35000) e (T.inp c x a) (T.result c e x a)
      (T.emit c e x a) := by
  refine h.showcase.stamp heat (by finance) (by finance) h.result_well ?_ ?_
  · have hj := h.outlet.loose.load_jets (α := a ∘ T.dst)
      (le_trans (by decide : 1 ≤ 100) fund.min_depth)
      h.got (by finance) (h.coarse heat sc)
      (W := c.u 20000) (fun j => by
        rw [Function.comp_apply]; finance [h.marks (T.dst j), h.outlet.fee j]) (by finance)
    exact hj.weaken (by finance)
  · exact h.residual.mono (by unfold Caps.reserve; split <;> finance)

end Round

namespace Ready

open SDK

variable [Finite ι] [Chamber.ViscousTheory] [KernelTheory]

theorem test (r : T.Ready c) {m e} {x : ℂ → ι → VF} {a : ℂ → σ → ℂ}
    (he : TestEnv m T.score.I e) (hx : ∀ i, TestVF m (fun z => x z i))
    (ha : ∀ b, Test m (fun z => a z b))
    (safe : ∀ z ∈ disk, T.Safe c (e z) (x z) (a z)) :
    TestTape m T.score.I (fun z => T.emit c (e z) (x z) (a z)) ∧
      ∀ j, TestVF m (fun z => T.out c (e z) (x z) (a z) j) := by
  have h (z) (hz : z ∈ disk) : T.Round c (e z) (x z) (a z) := ⟨r, safe z hz⟩
  have has := fun z hz => (h z hz).has
  have tin : TestVF m (fun z => T.inp c (x z) (a z)) :=
    r.inlet.loose.test_load has (fun i => ha (T.src i)) hx
  obtain ⟨tem, probes⟩ := Scene.test (fun z hz => (h z hz).showcase.toScene)
    (fun z hz => (h z hz).showcase.size) he tin
  have tb (b) : TestTape m T.score.I (fun z => T.test c (e z) (x z) (a z) b) := by
    refine probes (fun z hz => (h z hz).inlet_bus b) (fun z hz => (h z hz).inlet_cost b)
      (r.inlet.loose.test_load has (fun i => Test.const ?_) hx)
    unfold select; split <;> rfl
  refine ⟨tem, fun j => ?_⟩
  simp only [out]
  have ht : T.score.b ∈ T.score.I := ⟨r.grade.lt.le, le_rfl⟩
  exact r.outlet.loose.test_extract zero_lt_one
    (fun z hz => ((h z hz).bus_well (T.dst j)).cont)
    (fun z hz => ((h z hz).kept (T.dst j)).size _ ht)
    (tb (T.dst j) _ ht) j

theorem works [Finite κ] [Finite σ]
    (r : T.Ready c) (heat : c.Heater) (sc : c.Scissors)
    {d} {dom : Env → (ι → VF) → ℂ → Prop}
    (safe : ∀ e x s, dom e x s → T.Safe c e x (Palette.mark d s)) :
    Palette.Works c T.score T.A T.B (d ∘ T.src) (d ∘ T.dst)
      dom (c.u 35000) (T.palette c d) := by
  have h (e x s) (ok : dom e x s) : T.Round c e x (Palette.mark d s) :=
    ⟨r, safe e x s ok⟩
  refine ⟨r.grade.lt.le, by finance, fun ok => (h _ _ _ ok).got,
    fun ok => (h _ _ _ ok).stamped heat sc, ?_⟩
  intro _ _ _ _ ok he hx hs
  exact r.test he hx (Palette.test_mark hs) (fun z hz => safe _ _ _ (ok z hz))

end Ready

end Tile

/-! ## Kiln kit -/

namespace Caps

public theorem kiln [Chamber.ViscousTheory] [KernelTheory] {c : Caps} [c.Funds]
    (heat : c.Heater) (sc : c.Scissors)
    (cost : ∀ n ≤ c.depth, holderInterpCost n ≤ c.V) :
    c.Kiln where
  receipt r s := Round.receipt ⟨r, s⟩ heat sc cost
  tests r := r.test
  palette r := r.works heat sc

end Caps

end VorticityPreparation.LocalizedVorticity

end OAI.MathematicalPhysics.NavierStokes
