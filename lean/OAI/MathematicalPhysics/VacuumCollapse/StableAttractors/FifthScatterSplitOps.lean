module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra

/-!
# Split coordinate algebra

* Reading the two helicities is bounded on profiles; mounting them
  back gives a right inverse which may charge an extra size loss.
  Both act on rapid profiles of any cap, and on plotted families.
* We give closure properties for the shifted split cost test on
  profiles and harmonic traces. Most are straightforward by
  linearity of the maps. In converting to or from an unsplit
  estimate we keep the small loss for the lift.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Price

open Fifth
open Ep (K SplitGood)

variable [Epoch]

namespace Fifth.Socket

variable [Cur] (s : Socket) (f : Profile) (a : X 3 → Amp)

theorem read_star : s.read (star f) = fun y => Amp.mirror (s.read f y) :=
  funext fun y => (s.splitter y).read_star (f y)

theorem pos_star : s.pos (star f) = star (s.neg f) :=
  congrArg (channel .pos) (s.read_star f)

theorem neg_star : s.neg (star f) = star (s.pos f) :=
  congrArg (channel .neg) (s.read_star f)

theorem mount_mirror : s.mount (fun y => Amp.mirror (a y)) = star (s.mount a) :=
  funext fun y => (s.splitter y).mount_mirror (a y)

theorem read_mount : s.read (s.mount a) = a :=
  funext fun y => (s.splitter y).read_mount (a y)

theorem pos_mount : s.pos (s.mount a) = fun y => a y .pos :=
  congrArg (channel .pos) (s.read_mount a)

theorem neg_mount : s.neg (s.mount a) = fun y => a y .neg :=
  congrArg (channel .neg) (s.read_mount a)

theorem debris_eq : s.debris f = f - s.mount (s.read f) := rfl

theorem debris_add : s.debris f + s.mount (s.read f) = f := by
  rw [debris_eq, sub_add_cancel]

theorem debris_mount : s.debris (s.mount a) = 0 := by
  rw [debris_eq, read_mount, sub_self]

theorem debris_star : s.debris (star f) = star (s.debris f) := by
  rw [debris_eq, debris_eq, star_sub, read_star, mount_mirror]

theorem read_debris : s.read (s.debris f) = 0 := by
  rw [debris_eq, map_sub, read_mount, sub_self]

end Fifth.Socket

theorem Fifth.Socket.read_negl [SplitGood] {v : ℋ Profile} (s : ℋ Socket)
    {y : ℋ (X 3)} (h : K.Negl (v y)) : K.Negl (s.read v y) :=
  fun b => (((SplitGood.read s).bd.all_val y).clm_apply (h b)).mono (zero_add _).le

variable {a c c' δ δ' d : ℝ} {m : PlotKind}

namespace Scale

/-! ## Split multipliers (uniform in socket) -/

section
omit [Epoch]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : ℋ (X 3 → E)} {L : ℋ (X 3 → E →L[ℂ] F)}

private theorem Pays.run (hf : K.Pays c f)
    (hl : (View.all K (X 3)).Band 0 0 a L) (hc : c' ≤ c-a) :
    K.Pays c' (fun y => L y (f y)) :=
  fun y => ((hl.bd.all_val y).clm_apply (hf y)).mono (by price)

private theorem Rapid.run (hf : K.Rapid d c f)
    (hl : (View.all K (X 3)).Band 0 0 a L) (hc : c' ≤ c-a) :
    K.Rapid d c' (fun y => L y (f y)) := by
  have hw : (View.all K (X 3)).Band 0 d a L := by
    simpa [View.Band] using hl.widen (le_max_right d 0)
  apply Rapid.of_decay
  intro n
  have hd : (K.decayView (X 3) n).SubMul (View.all K _) (K.decayView (X 3) n) :=
    View.SubMul.left (d := K.decayView (X 3) n)
  exact (hw.bilin (hf.decay n) (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ) hd).grow (by price)

private theorem Plots.run {u : ℋ (ℝ → X 3 → E)} (hu : K.Plots m u)
    (hl : (View.all K (X 3)).Band 0 0 a L) :
    K.Plots m (fun t y => L y (u t y)) :=
  fun y => (hu y).clm
    (((hl.map (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ)).bd.all_val y).modt)

end

variable [SplitGood]

section

variable {f g : ℋ Profile}

theorem Pays.read (hf : K.Pays c f) (s : ℋ Socket) :
    K.Pays c (s.read f) :=
  hf.run (SplitGood.read s) (sub_zero _).ge

theorem Rapid.read (hf : K.Rapid d c f) (s : ℋ Socket) :
    K.Rapid d c (s.read f) :=
  hf.run (SplitGood.read s) (sub_zero _).ge

theorem Plots.read {u : ℋ (ℝ → Profile)} (hu : K.Plots m u) (s : ℋ Socket) :
    K.Plots m (fun t => s.read (u t)) :=
  hu.run (SplitGood.read s)

theorem Vanish.read (hf : K.Vanish f) (s : ℋ Socket) :
    K.Vanish (s.read f) :=
  fun y => Socket.read_negl s (hf y)

theorem Similar.read (h : K.Similar f g) (s : ℋ Socket) :
    K.Similar (s.read f) (s.read g) :=
  (h.vanish.read s).congr (Ev.all (map_sub ..))

theorem Pays.pos (hf : K.Pays c f) (s : ℋ Socket) :
    K.Pays c (s.pos f) :=
  (hf.read s).clm (ContinuousLinearMap.proj Hel.pos)

theorem Rapid.pos (hf : K.Rapid d c f) (s : ℋ Socket) :
    K.Rapid d c (s.pos f) :=
  (hf.read s).clm (ContinuousLinearMap.proj Hel.pos)

theorem Plots.pos {u : ℋ (ℝ → Profile)} (hu : K.Plots m u) (s : ℋ Socket) :
    K.Plots m (fun t => s.pos (u t)) :=
  (hu.read s).clm (ContinuousLinearMap.proj Hel.pos)

theorem Vanish.pos (hf : K.Vanish f) (s : ℋ Socket) :
    K.Vanish (s.pos f) :=
  .of_pays fun b => (hf.pays b).pos s

theorem Similar.pos (h : K.Similar f g) (s : ℋ Socket) :
    K.Similar (s.pos f) (s.pos g) :=
  (h.vanish.pos s).congr (Ev.all (map_sub ..))

theorem Pays.negRead (hf : K.Pays c f) (s : ℋ Socket) :
    K.Pays c (s.neg f) :=
  (hf.read s).clm (ContinuousLinearMap.proj Hel.neg)

theorem Rapid.negRead (hf : K.Rapid d c f) (s : ℋ Socket) :
    K.Rapid d c (s.neg f) :=
  (hf.read s).clm (ContinuousLinearMap.proj Hel.neg)

theorem Plots.negRead {u : ℋ (ℝ → Profile)} (hu : K.Plots m u) (s : ℋ Socket) :
    K.Plots m (fun t => s.neg (u t)) :=
  (hu.read s).clm (ContinuousLinearMap.proj Hel.neg)

theorem Vanish.negRead (hf : K.Vanish f) (s : ℋ Socket) :
    K.Vanish (s.neg f) :=
  .of_pays fun b => (hf.pays b).negRead s

theorem Similar.negRead (h : K.Similar f g) (s : ℋ Socket) :
    K.Similar (s.neg f) (s.neg g) :=
  (h.vanish.negRead s).congr (Ev.all (map_sub ..))

end

section

variable {f g : ℋ (X 3 → Amp)}

theorem Pays.mount (hf : K.Pays c f) (s : ℋ Socket) :
    K.Pays (c - 0.000001) (s.mount f) :=
  hf.run (SplitGood.mount s) le_rfl

theorem Rapid.mount (hf : K.Rapid d c f) (s : ℋ Socket) :
    K.Rapid d (c - 0.000001) (s.mount f) :=
  hf.run (SplitGood.mount s) le_rfl

theorem Plots.mount {u : ℋ (ℝ → (X 3 → Amp))} (hu : K.Plots m u) (s : ℋ Socket) :
    K.Plots m (fun t => s.mount (u t)) :=
  hu.run (SplitGood.mount s)

theorem Vanish.mount (hf : K.Vanish f) (s : ℋ Socket) :
    K.Vanish (s.mount f) :=
  .of_pays fun b => ((hf.pays (b + 0.000001)).mount s).mono (by price)

theorem Similar.mount (h : K.Similar f g) (s : ℋ Socket) :
    K.Similar (s.mount f) (s.mount g) :=
  (h.vanish.mount s).congr (Ev.all (map_sub ..))

end

section

variable {f g : ℋ Profile}

theorem Pays.debris (hf : K.Pays c f) (s : ℋ Socket) :
    K.Pays (c - 0.000001) (s.debris f) :=
  (hf.mono (by price)).sub ((hf.read s).mount s)

theorem Rapid.debris (hf : K.Rapid d c f) (s : ℋ Socket) :
    K.Rapid d (c - 0.000001) (s.debris f) :=
  (hf.mono le_rfl (by price)).sub ((hf.read s).mount s)

theorem Plots.debris {u : ℋ (ℝ → Profile)} (hu : K.Plots m u) (s : ℋ Socket) :
    K.Plots m (fun t => s.debris (u t)) :=
  hu.sub ((hu.read s).mount s)

theorem Vanish.debris (hf : K.Vanish f) (s : ℋ Socket) :
    K.Vanish (s.debris f) :=
  .of_pays fun b => ((hf.pays (b + 0.000001)).debris s).mono (by price)

theorem Similar.debris (h : K.Similar f g) (s : ℋ Socket) :
    K.Similar (s.debris f) (s.debris g) :=
  (h.vanish.debris s).congr (Ev.all (map_sub ..))

end

end Scale

namespace Fifth
open scoped Sat.Tactic

variable {s s' : ℋ Socket}
variable {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ]
variable {r : ℋ 𝕜} {I : Type*} {S : ℋ (Finset I)}

/-! ## Profile split estimates -/

namespace Split

variable {f g : ℋ Profile}

private theorem spec :
    Split s δ c f ↔
      K.Pays c (s.pos f) ∧ K.Pays (c+δ) (s.neg f) ∧ K.Pays (c+δ+0.01) (s.debris f) :=
  ⟨fun h => ⟨h.pos, h.neg, h.debris⟩, fun ⟨p, n, d⟩ => ⟨p, n, d⟩⟩

theorem mono (hf : Split s δ c f) (hc : c' ≤ c) (hδ : c' + δ' ≤ c + δ) :
    Split s δ' c' f :=
  ⟨hf.pos.mono hc, hf.neg.mono hδ, hf.debris.mono (add_le_add_left hδ _)⟩

theorem mono_cost (hf : Split s δ c f) (hc : c' ≤ c) :
    Split s δ c' f := hf.mono hc (add_le_add_left hc _)

theorem close (h : ∀ b < c, Split s δ b f) : Split s δ c f :=
  ⟨.close fun b hb => (h b hb).pos,
   .close fun b hb => ((h (b - δ) (by price)).neg).mono (by price),
   .close fun b hb => ((h (b - δ - 0.01) (by price)).debris).mono (by price)⟩

theorem congr (hf : Split s δ c f) (h : Ev (f = g)) :
    Split s δ c g :=
  ⟨hf.pos.congr (by evt [h]; rw [h]),
   hf.neg.congr (by evt [h]; rw [h]),
   hf.debris.congr (by evt [h]; rw [h])⟩

theorem congr_socket (hf : Split s δ c f) (h : Ev (s = s')) :
    Split s' δ c f :=
  ⟨hf.pos.congr (by evt [h]; rw [h]),
   hf.neg.congr (by evt [h]; rw [h]),
   hf.debris.congr (by evt [h]; rw [h])⟩

theorem zero : Split s δ c 0 := by
  simp only [spec, map_zero]
  exact ⟨.zero, .zero, .zero⟩

theorem add (hf : Split s δ c f) (hg : Split s δ c g) :
    Split s δ c (f + g) := by
  simp only [spec, map_add]
  exact ⟨.add hf.pos hg.pos, .add hf.neg hg.neg, .add hf.debris hg.debris⟩

theorem sub (hf : Split s δ c f) (hg : Split s δ c g) :
    Split s δ c (f - g) := by
  simp only [spec, map_sub]
  exact ⟨.sub hf.pos hg.pos, .sub hf.neg hg.neg, .sub hf.debris hg.debris⟩

theorem neg' (hf : Split s δ c f) : Split s δ c (-f) :=
  (zero.sub hf).congr (Ev.all (zero_sub _))

theorem smul (hf : Split s δ c f) (hr : K.Bd a r) :
    Split s δ (c - a) (r • f) := by
  simp only [spec, LinearMap.map_smul_of_tower]
  exact ⟨hf.pos.smul hr, (hf.neg.smul hr).mono (by price), (hf.debris.smul hr).mono (by price)⟩

theorem smul_zero (hf : Split s δ c f) (hr : K.Bd 0 r) :
    Split s δ c (r • f) :=
  (hf.smul hr).mono_cost (sub_zero _).ge

theorem sum (S : Finset I) {u : ℋ (I → Profile)} (h : ∀ i ∈ S, Split s δ c (u i)) :
    Split s δ c (∑ i ∈ S, u i) := by
  simp only [spec, map_sum]
  exact ⟨.sum S fun i hi => (h i hi).pos,
    .sum S fun i hi => (h i hi).neg,
    .sum S fun i hi => (h i hi).debris⟩

theorem hsum {u : ℋ (I → Profile)} (hs : K.Bd a (S.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ S) → Split s δ c (u i)) :
    Split s δ (c - a) (∑ i ∈ S, u i) := by
  simp only [spec, map_sum]
  exact ⟨.hsum hs (fun i hi => (h i hi).pos),
    (Scale.Pays.hsum (u := fun i => s.neg (u i)) hs (fun i hi => (h i hi).neg)).mono (by price),
    (Scale.Pays.hsum (u := fun i => s.debris (u i)) hs (fun i hi => (h i hi).debris)).mono
      (by price)⟩

theorem hsum_zero {u : ℋ (I → Profile)} (hs : K.Bd 0 (S.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ S) → Split s δ c (u i)) :
    Split s δ c (∑ i ∈ S, u i) :=
  (hsum hs h).mono_cost (sub_zero _).ge

theorem pcoeff {u : ℋ (ℝ → Profile)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Split s δ c (u t)) (j : ℋ ℤ) :
    Split s δ c (K.pcoeff m u j) := by
  simp only [spec, Scale.pcoeff, map_sum, LinearMap.map_smul_of_tower]
  exact ⟨Scale.Pays.pcoeff (u := fun t => s.pos (u t)) (fun t ht => (h t ht).pos) j,
    Scale.Pays.pcoeff (u := fun t => s.neg (u t)) (fun t ht => (h t ht).neg) j,
    Scale.Pays.pcoeff (u := fun t => s.debris (u t)) (fun t ht => (h t ht).debris) j⟩

theorem read (hf : Split s δ c f) (hδ : 0 ≤ δ) :
    K.Pays c (s.read f) := by
  intro y
  refine .pi fun h => ?_
  cases h
  · exact hf.pos y
  · exact (hf.neg y).mono (by price)

theorem mount {u : ℋ (X 3 → Amp)} (hp : K.Pays c (fun y => u y .pos))
    (hn : K.Pays (c + δ) (fun y => u y .neg)) :
    Split s δ c (s.mount u) := by
  simp only [spec, Socket.pos_mount, Socket.neg_mount, Socket.debris_mount]
  exact ⟨hp, hn, .zero⟩

variable [SplitGood]

theorem of_pays (hf : K.Pays a f) (hc : c ≤ a) (hδ : c + δ + 0.010001 ≤ a) :
    Split s δ c f :=
  ⟨(hf.pos s).mono hc, (hf.negRead s).mono (by price), (hf.debris s).mono (by price)⟩

theorem of_vanish (hf : K.Vanish f) : Split s δ c f :=
  ⟨(hf.pos s).pays _, (hf.negRead s).pays _, (hf.debris s).pays _⟩

theorem of_similar (hf : Split s δ c f) (h : K.Similar f g) :
    Split s δ c g :=
  (hf.sub (of_vanish h.vanish)).congr (Ev.all (sub_sub_cancel ..))

theorem pays (hf : Split s δ c f) (hδ : 0 ≤ δ) : K.Pays (c - 0.000001) f :=
  ((hf.debris.mono (by price)).add ((hf.read hδ).mount s)).congr (Ev.all (s.debris_add f))

end Split

attribute [local sat_rule] Scale.sat_pays

@[local sat_rule]
theorem sat_split_joint (δ c : ℝ) :
    Sat (fun p : ℋ (Socket × Profile) => Split p.1 δ c p.2) := by
  sati

/-! ## HTrace split estimates -/

namespace SplitTrace

variable {f g : ℋ HTrace}

private theorem spec :
    SplitTrace s δ c f ↔ Split s δ c (f 1) ∧ Split s δ c (star (f (-1))) ∧
      ∀ n : ℋ ℤ, Ev (n ≠ 1 ∧ n ≠ -1) → K.Pays (c+δ+0.05) (f n) :=
  ⟨fun h => ⟨h.plus, h.minus, h.high⟩, fun ⟨p, m, h⟩ => ⟨p, m, h⟩⟩

theorem mono (hf : SplitTrace s δ c f) (hc : c' ≤ c) (hδ : c' + δ' ≤ c + δ) :
    SplitTrace s δ' c' f :=
  ⟨hf.plus.mono hc hδ, hf.minus.mono hc hδ, fun n hn => (hf.high n hn).mono (add_le_add_left hδ _)⟩

theorem mono_cost (hf : SplitTrace s δ c f) (hc : c' ≤ c) :
    SplitTrace s δ c' f := hf.mono hc (add_le_add_left hc _)

theorem close (h : ∀ b < c, SplitTrace s δ b f) : SplitTrace s δ c f :=
  ⟨.close fun b hb => (h b hb).plus,
   .close fun b hb => (h b hb).minus,
   fun n hn => .close fun b hb => ((h (b - δ - 0.05) (by price)).high n hn).mono (by price)⟩

theorem congr (hf : SplitTrace s δ c f) (h : Ev (f = g)) :
    SplitTrace s δ c g :=
  ⟨hf.plus.congr (by evt [h]; rw [h]),
   hf.minus.congr (by evt [h]; rw [h]),
   fun n hn => (hf.high n hn).congr (by evt [h]; rw [h])⟩

theorem congr_socket (hf : SplitTrace s δ c f) (h : Ev (s = s')) :
    SplitTrace s' δ c f :=
  ⟨hf.plus.congr_socket h, hf.minus.congr_socket h, hf.high⟩

theorem zero : SplitTrace s δ c 0 := by
  simp only [spec, Pi.zero_apply, star_zero]
  exact ⟨.zero, .zero, fun n hn => .zero⟩

theorem add (hf : SplitTrace s δ c f) (hg : SplitTrace s δ c g) :
    SplitTrace s δ c (f + g) := by
  simp only [spec, Pi.add_apply, star_add]
  exact ⟨.add hf.plus hg.plus,
    .add hf.minus hg.minus,
    fun n hn => .add (hf.high n hn) (hg.high n hn)⟩

theorem sub (hf : SplitTrace s δ c f) (hg : SplitTrace s δ c g) :
    SplitTrace s δ c (f - g) := by
  simp only [spec, Pi.sub_apply, star_sub]
  exact ⟨.sub hf.plus hg.plus,
    .sub hf.minus hg.minus,
    fun n hn => .sub (hf.high n hn) (hg.high n hn)⟩

theorem neg' (hf : SplitTrace s δ c f) : SplitTrace s δ c (-f) :=
  (zero.sub hf).congr (Ev.all (zero_sub _))

theorem smul (hf : SplitTrace s δ c f) (hr : K.Bd a r) :
    SplitTrace s δ (c - a) (r • f) := by
  refine ⟨hf.plus.smul hr, ?_, fun n hn => ((hf.high n hn).smul hr).mono (by price)⟩
  have z : K.Bd a (star (r • (1 : ℂ))) :=
    ((hr.smul (K.const_bd (1 : ℂ))).mono (add_zero _).le).mono_left (by evt []; simp)
  apply (hf.minus.smul z).congr
  evt []; rw [← star_smul, smul_assoc, one_smul]; rfl

theorem hsum {u : ℋ (I → HTrace)} (hs : K.Bd a (S.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ S) → SplitTrace s δ c (u i)) :
    SplitTrace s δ (c - a) (∑ i ∈ S, u i) := by
  simp only [spec, Finset.sum_apply, star_sum]
  exact ⟨.hsum hs (fun i hi => (h i hi).plus),
    .hsum hs (fun i hi => (h i hi).minus),
    fun n hn => (Scale.Pays.hsum (u := fun i => u i n) hs
      (fun i hi => (h i hi).high n hn)).mono (by price)⟩

theorem pcoeff {u : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → SplitTrace s δ c (u t)) (j : ℋ ℤ) :
    SplitTrace s δ c (K.pcoeff m u j) := by
  simp only [spec, Scale.pcoeff, Finset.sum_apply, Pi.smul_apply, star_sum, star_smul, star_trivial]
  exact ⟨Split.pcoeff (u := fun t => u t 1) (fun t ht => (h t ht).plus) j,
    Split.pcoeff (u := fun t => star (u t (-1))) (fun t ht => (h t ht).minus) j,
    fun n hn => Scale.Pays.pcoeff (u := fun t => u t n) (fun t ht => (h t ht).high n hn) j⟩

theorem flip (hf : SplitTrace s δ c f) :
    SplitTrace s δ c f.flip :=
  ⟨hf.minus, hf.plus.congr (by evt []; simp [HTrace.flip]),
   fun n hn => (hf.high (-n) (hn.mono (by intros; omega))).star⟩

variable [SplitGood]

theorem of_pays (hf : K.TrPays a f) (hc : c ≤ a) (hδ : c + δ + 0.05 ≤ a) :
    SplitTrace s δ c f :=
  ⟨.of_pays (hf _) hc (by price), .of_pays (hf _).star hc (by price), fun n _ => (hf n).mono hδ⟩

theorem of_vanish (hf : K.TrVanish f) : SplitTrace s δ c f :=
  ⟨.of_vanish (hf _), .of_vanish (hf _).star, fun n _ => (hf n).pays _⟩

theorem pays (hf : SplitTrace s δ c f) (hδ : 0 ≤ δ) : K.TrPays (c - 0.000001) f := by
  intro n
  by_cases h : Ev (n = 1)
  · exact (hf.plus.pays hδ).congr (by evt [h]; rw [h])
  by_cases h' : Ev (n = -1)
  · exact (hf.minus.pays hδ).star.congr (by evt [h']; rw [h', star_star])
  exact (hf.high n (Ev.and_iff.mpr ⟨Ev.not_iff.mpr h, Ev.not_iff.mpr h'⟩)).mono (by price)

end SplitTrace

theorem sat_splitTrace_joint (δ c : ℝ) :
    Sat (fun p : ℋ (Socket × HTrace) => SplitTrace p.1 δ c p.2) := by
  sati

end Fifth

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
