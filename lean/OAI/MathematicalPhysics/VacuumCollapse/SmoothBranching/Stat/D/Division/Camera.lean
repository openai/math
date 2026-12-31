module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.Joint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.AngularStandard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DProduction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickBill

/-!
# Cylinder division and short observations

Proves `AngularStandardAPI` (`Camera.cylinder`), completing the global
bilinear division argument in V.D1.5. Also provides the aggregate short-wave
response for the cubic analysis in V.D6.

1. Reassemble the principal response in a chart (`Terrain.reel` and `shine`).
   This uses simultaneous control of frequency deformations; includes
   stability and local tone tests.
2. The fixed-divider prescription and locality (`Camera.divider`).
   Also proves sharpness and proximity for the global face.
3. Transfer the prices.
4. Upgrade response through jets and complete the forecast.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Render Micro EAlg Matrix Angular Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
# Part 1. The principal response after reassembling scales

In `Terrain.reel` we still record the response to *complex* waves without
taking real parts or symmetrizing. The response matrices are, in fact, real
(on valid data). We prove the sharp simultaneous deformation estimates
and stability to negligible changes here, all at the chart level.
-/

section

open scoped ComplexConjugate
open Setting (P)

namespace Terrain

def tandem (M L : Osc) : Matrix (SymIx × SymIx) (SymIx × SymIx) ℂ :=
  of fun i j => M i.1 j.1 * L i.2 j.2

theorem tandem_dyad (M L : Osc) (u v : Ten ℂ) :
    tandem M L *ᵥ Splice.dyad u v = Splice.dyad (M *ᵥ u) (L *ᵥ v) := by
  funext i
  simp only [tandem, mulVec, dotProduct, Splice.dyad_apply, Fintype.sum_prod_type, of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

open Stage (Grid)

def turnover : Grid →ₗ[ℝ] Grid where
  toFun M := of (fun i j => M i j.swap)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem turnover_dyad (G : Grid) (u v : Ten ℂ) :
    turnover G *ᵥ Splice.dyad u v = G *ᵥ Splice.dyad v u := by
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Splice.dyad_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    congrArg (G i (j, k) * ·) (mul_comm ..)

/-- The angular aperture (as in Splice.aperture), written without ultra parameters. -/
def iris (N : ℝ) := N ^ (-0.00001 : ℝ)

def lit (t : Terrain) (N p q r : ℝ) (σ τ : Bool) (y ξ η : V 4) : Grid :=
  (t.bandPair p q r σ τ).response τ (iris N) y ξ η *
    tandem (t.sound p σ (y, ξ)) (t.sound q τ (y, η))

def scene (t : Terrain) (N p q r : ℝ) (y ξ η : V 4) : Grid :=
  p^2 • ∑ σ, ∑ τ, t.lit N p q r σ τ y ξ η

/-- Response to two tones at one triple of frequency scales with prescribed sorting. -/
def clip (t : Terrain) (N p q r : ℝ) (y ξ η : V 4) : Grid :=
  if kept p q then t.scene N p q r y ξ η else turnover (t.scene N q p r y η ξ)

section
variable {t : Terrain} {N p q r : ℝ} {y ξ η : V 4}

theorem scene_zero (h : P (p⁻¹ • ξ) = 0 ∨ P (q⁻¹ • η) = 0 ∨ P (r⁻¹ • (ξ+η)) = 0) :
    t.scene N p q r y ξ η = 0 := by
  unfold scene
  rw [Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_, smul_zero]
  unfold lit sound
  rcases h with h|h|h
  · rw [t.res_zero (z := (y, ξ)) p σ h, transpose_zero]
    simp [tandem]
    exact Matrix.mul_zero _
  · rw [t.res_zero (z := (y, η)) q τ h, transpose_zero]
    simp [tandem]
    exact Matrix.mul_zero _
  · rw [Stage.response_zero (s := t.bandPair p q r σ τ) (ξ := ξ) (η := η) h, Matrix.zero_mul]

theorem clip_zero (h : P (p⁻¹ • ξ) = 0 ∨ P (q⁻¹ • η) = 0 ∨ P (r⁻¹ • (ξ+η)) = 0) :
    t.clip N p q r y ξ η = 0 := by
  unfold clip
  split
  · exact scene_zero h
  · rw [scene_zero, map_zero]
    rw [add_comm η]
    tauto

theorem scene_pearl (h : ∀ σ τ ρ, Stage.Regular σ τ ρ (t.bandPair p q r σ τ)) :
    Pearl (t.scene N p q r y ξ η) := by
  have son c σ z : Pearl (t.sound c σ z) := by
    suffices Pearl (t.res c σ z) from fun i j => this j i
    rw [res, paint_eq]; exact .smul (.cm _) _
  have lit' σ τ : Pearl (t.lit N p q r σ τ y ξ η) := by
    rw [lit]
    refine Pearl.mul (Stage.Regular.response (h σ τ) _ _ _ _) (fun i j => ?_)
    simp only [tandem, of_apply, map_mul, son ..]
  simp only [scene, Fintype.sum_bool]
  exact .smul (.add (.add (lit' _ _) (lit' _ _)) (.add (lit' _ _) (lit' _ _))) _

end

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [Freq] {b : Budget} {x : Hy X} {p q r : Hy ℝ}
variable {t t' : Hy Terrain} {y ξ η : Hy (X → V 4)}
local notation "N" => Freq.N

theorem Region.pearl (h : Region subpow t)
    (hp : Tight p) (hq : Tight q) (hr : Tight r) :
    Ev (∀ y ξ η, Pearl (t.clip N p q r y ξ η)) := by
  have reg {p q : Hy ℝ} (a : Tight p) (d : Tight q) (e : Ev (q ≤ p)) :
      Ev (∀ σ τ ρ, Stage.Regular σ τ ρ (t.bandPair p q r σ τ)) :=
    eventually_all.mpr fun σ => eventually_all.mpr fun τ => eventually_all.mpr
      (h.band_sound le_rfl a.high d.high hr.high e σ τ).regular
  obtain ⟨_|_, c, o⟩ := kept_split p q
  · exact (c.and (reg hq hp o)).mono fun z _ _ _ => by
      simp only [clip, z.1, Bool.false_eq_true, ↓reduceIte]
      exact fun i j => scene_pearl z.2 i j.swap
  exact (c.and (reg hp hq o)).mono fun z _ _ _ => by rw [clip, ite_eq_left z.1]; exact scene_pearl z.2

def premium (p q r : ℝ) := max p q ^ 2 / (r * gain p q r)

section
variable [ModalAPI] [FiniteDimensional ℝ X]

theorem Region.scene (h : Region b t) (hb : b ≤ subpow)
    (hp : Tight p) (hq : Tight q) (hr : Tight r) (o : Ev (q ≤ p))
    (hy : Var b 1 y x) (a : Course b p q r x ξ η) :
    AllJetAt b (premium p q r) (fun z => t.scene N p q r (y z) (ξ z) (η z)) x := by
  have son (c : Hy ℝ) (σ) {u : Hy (X → V 4)} (v : Var b c u x) :
      Jt b (fun z => t.sound c σ (y z, u z)) x := by
    simpa only [Terrain.res, Terrain.sound, Ink.paint] using! trJ ((((Dry.R σ).lm cm).coat h.mid hy v).jet)
  have lit' (σ τ) : AllJetAt b ((min q r)⁻¹/r)
      (fun z => t.lit N p q r σ τ (y z) (ξ z) (η z)) x := by
    have f := (h.band_sound hb hp.high hq.high hr.high o σ τ).response ⟨hp, hq, hr⟩ hy a
    have g : Jt b (fun z => tandem (t.sound p σ (y z, ξ z)) (t.sound q τ (y z, η z))) x :=
      .pi fun i => .pi fun j => by
        simpa only [tandem, of_apply, mul_one] using
          (((son p σ a.u).apply i.1).apply j.1).mul (((son q τ a.v).apply i.2).apply j.2)
    simpa only [lit, mul_one, Splice.aperture, iris, Stage.gain, Stage.wage, one_div] using! mulJet f g
  simp only [Terrain.scene, Fintype.sum_bool]
  exact (((((lit' _ _).add (lit' _ _)).add ((lit' _ _).add (lit' _ _))).const_smul
    (Budget.Bound.refl (fun [UIdx] => p^2)))).mono
    (by dgrow [hp.pos, hq.pos, hr.pos] unfolding [premium, gain])

theorem Region.clip (h : Region b t) (hb : b ≤ subpow)
    (hp : Tight p) (hq : Tight q) (hr : Tight r)
    (hy : Var b 1 y x) (a : Course b p q r x ξ η) :
    AllJetAt b (premium p q r) (fun z => t.clip N p q r (y z) (ξ z) (η z)) x := by
  have s : Course b q p r x η ξ := by
    constructor
    · exact a.v
    · exact a.u
    · simpa only [add_comm] using a.w
    · rcases a.turn with ⟨j, k, l⟩|⟨m, j, k, l⟩
      · exact .inl ⟨k, j, by simpa only [add_comm] using l⟩
      · exact .inr ⟨m, k, j, by simpa only [add_comm] using l⟩
  obtain ⟨_|_, c, o⟩ := kept_split p q
  · exact ((lmJ turnover (h.scene hb hq hp hr o hy s)).mono
      (by dgrow [hp.pos, hq.pos, hr.pos] unfolding [premium, gain])).congr
      (c.mono fun j => .of_forall fun _ => by simp [Terrain.clip, j])
  exact (h.scene hb hp hq hr o hy a).congr (c.mono fun j => .of_forall fun _ => by
    simp [Terrain.clip, j])

end

theorem Near.clip (d : Near t t') (h : Region subpow t)
    (hp : Tight p) (hq : Tight q) (hr : Tight r) (y ξ η : Hy (V 4)) :
    MatchUp (t.clip N p q r y ξ η) (t'.clip N p q r y ξ η) := by
  have s (c : Hy ℝ) (σ) (u : Hy (V 4)) :
      MatchUp (t.sound c σ (y, u)) (t'.sound c σ (y, u)) :=
    MatchUp.tr ⟨((h.res σ c).good _ _).val.mono subpow_le_poly, d.res σ h c _⟩
  have scene' {p q : Hy ℝ} (P : Tight p) (Q : Tight q) (o : Ev (q ≤ p)) (ξ η : Hy (V 4)) :
      MatchUp (t.scene N p q r y ξ η) (t'.scene N p q r y ξ η) := by
    refine .smul (.refl ?_) (.sum fun σ => .sum fun τ => .mm ?_ ?_)
    · simp only [Real.norm_eq_abs]; fgrow [P.high.tame]
    · exact Stage.Aligned.response
        (h.band_sound le_rfl P.high Q.high hr.high o σ τ)
        (d.aligned h σ P.high τ Q.high hr.high o) d rfl _ _ _ _
    · exact .pi fun i => .pi fun j =>
        (((s p σ ξ).apply i.1).apply j.1).mul (((s q τ η).apply i.2).apply j.2)
  obtain ⟨_|_, c, o⟩ := kept_split p q
  · apply ((scene' hq hp o η ξ).linear turnover).congr <;>
      exact c.mono fun j => by simp [Terrain.clip, j]
  apply (scene' hp hq o ξ η).congr <;> exact c.mono fun j => by simp [Terrain.clip, j]

attribute [irreducible] clip

/-- Triple of dyadic indices: output, first input, second input. -/
abbrev Index := ℕ × ℕ × ℕ

def frames (R : ℝ) : Finset Index :=
  Divider.upper R ×ˢ (cuts R R ×ˢ cuts R R)

def image (t : Terrain) (R : ℝ) (i : Index) :=
  t.clip R (dyFreq i.2.1) (dyFreq i.2.2) (dyFreq i.1)

/-- Unprojected complex matrix response to two tones. -/
def reel (t : Terrain) (R : ℝ) (y ξ η : V 4) : Grid :=
  ∑ i ∈ frames R, t.image R i y ξ η

theorem upper_count : ↑(Divider.upper N).card ≲ₛ 1 :=
  blocks_subset_card (.of_forall fun h => (Finset.mem_filter.mp h).1)

theorem upper_tight {i : Hy ℕ} (hi : Ev (i ∈ Divider.upper N)) : Tight (dyFreq i) := by
  have h := hi.mono fun e => (Finset.mem_filter.mp e).2
  constructor <;> dgrow [h.mono And.left, h.mono And.right, freq_hints] unfolding [knee, gap]

theorem frames_count : ↑(frames N).card ≲ₛ 1 := by
  simp only [frames, Finset.card_product, Nat.cast_mul]
  fgrow [upper_count, count Freq.N]

theorem frames_tight {i : Hy Index} (hi : Ev (i ∈ frames N)) :
    Tight (dyFreq i.2.1) ∧ Tight (dyFreq i.2.2) ∧ Tight (dyFreq i.1) := by
  simp only [frames, Finset.mem_product] at hi
  exact ⟨cut_tight (hi.mono fun a => a.2.1), cut_tight (hi.mono fun a => a.2.2),
    upper_tight (hi.mono And.left)⟩

theorem Region.reel_pearl (h : Region subpow t) : Ev (∀ y ξ η, Pearl (t.reel N y ξ η)) := by
  have a : Ev (∀ i ∈ frames N, ∀ y ξ η, Pearl (t.image N i y ξ η)) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    obtain ⟨hp, hq, hr⟩ := frames_tight hi
    exact h.pearl hp hq hr
  refine a.mono fun k y ξ η m n => ?_
  simp only [reel, Matrix.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => k i hi _ _ _ _ _

theorem Near.reel (d : Near t t') (h : Region subpow t) (y ξ η : Hy (V 4)) :
    MatchUp (t.reel N y ξ η) (t'.reel N y ξ η) := by
  refine .hsum (frames_count.mono subpow_le_poly) fun i hi => ?_
  obtain ⟨hp, hq, hr⟩ := frames_tight hi
  exact d.clip h hp hq hr _ _ _

omit [Freq] in
theorem fine_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Hy Type} [Testable J] {s : Family (Finset J)} {A : Hy ℝ}
    {f : Family (J → X → E)} (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → AllJetAt b A (f j) x) :
    AllJetAt b A (fun y => ∑ j ∈ s, f j y) x := by
  have k := hsum_jet (w := fun _ => A) h
  simp only [Finset.sum_const, nsmul_eq_mul] at k
  exact (k.mono (by ugrow [hs])).congr (.of_forall (.of_forall (fun _ =>
    (Finset.sum_apply ..).symm)))

/-- Enough for losses from summing N-adjacent scales. -/
def tax : Hy ℝ := N ^ (0.0000001 : ℝ)

theorem premium_tax (hp : Tight p) (hq : Tight q) (hr : Tight r) :
    premium p q r ≲ₛ tax := by
  dgrow [freq_hints, hp.pos, hp.lower, hp.upper, hq.pos, hq.lower, hq.upper, hr.pos, hr.lower]
    unfolding [premium, gain, tax]

omit [Freq] in
theorem pair_var (v : Var b 1 ξ x) (w : Var b 1 η x) :
    Var b 1 (fun z => ξ z + η z) x :=
  (v.center.add w.center).congr (.of_forall (.of_forall fun _ => add_sub_add_comm ..))

section
variable [ModalAPI]

theorem Region.reel_tax [FiniteDimensional ℝ X] (h : Region subpow t) (hy : Var subpow 1 y x)
    (v : Var subpow 1 ξ x) (w : Var subpow 1 η x) :
    AllJetAt subpow tax (fun z => t.reel N (y z) (ξ z) (η z)) x := by
  refine fine_sum frames_count fun i hi => ?_
  obtain ⟨hp, hq, hr⟩ := frames_tight hi
  refine (h.clip le_rfl hp hq hr hy ?_).mono (premium_tax hp hq hr)
  have s := pair_var v w
  refine ⟨v.mono ?_, w.mono ?_, s.mono ?_, .inl ⟨v.mono ?_, w.mono ?_, s.mono ?_⟩⟩ <;>
    dgrow [freq_hints, hp.lower, hq.lower, hr.lower] unfolding [Splice.aperture]

abbrev Position := V 4 × V 4 × V 4

theorem Region.reel_jet (h : Region subpow t) (z : Hy Position) :
    AllJetAt subpow tax (fun w : Position => t.reel N w.1 w.2.1 w.2.2) z :=
  h.reel_tax Var.id.fst Var.id.snd.fst Var.id.snd.snd

end

section
omit [Freq]

/-! For the sharp jet estimate, we sum only the frames where
all three frequencies are in range, a bounded number (no
subpower loss). Other terms are zero even through jets;
see scene_zero. -/

def edge (u : V 4) (i : ℕ) : Prop := ‖(dyFreq i)⁻¹ • u‖ ∈ Set.Icc (1/4) 2

theorem edge_spread {u : V 4} {i j : ℕ} (a : edge u i) (b : edge u j) : j ≤ i+3 := by
  have q := a.2
  have v := b.1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (dyFreq_pos _).le),
    inv_mul_le_iff₀ (dyFreq_pos _)] at q
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (dyFreq_pos _).le),
    le_inv_mul_iff₀ (dyFreq_pos _)] at v
  apply (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).le_iff_le.mp
  rw [pow_add]
  change dyFreq j ≤ dyFreq i * _
  linarith

open Classical in
def row (s : Finset ℕ) (u : V 4) := s.filter (edge u)

open Classical in
theorem row_card (s : Finset ℕ) (u : V 4) : (row s u).card ≤ 4 := by
  by_cases h : (row s u).Nonempty
  · let i := (row s u).min' h
    have a := (Finset.mem_filter.mp ((row s u).min'_mem h)).2
    have inc : row s u ⊆ Finset.Icc i (i+3) := fun j hj => Finset.mem_Icc.mpr
      ⟨Finset.min'_le _ _ hj, edge_spread a (Finset.mem_filter.mp hj).2⟩
    have := Finset.card_le_card inc
    rwa [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left] at this
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

def window (R : ℝ) (u v : V 4) :=
  row (Divider.upper R) (u+v) ×ˢ (row (cuts R R) u ×ˢ row (cuts R R) v)

theorem window_mem {R : ℝ} {u v : V 4} {i : Index} :
    i ∈ window R u v ↔ i ∈ frames R ∧ edge u i.2.1 ∧ edge v i.2.2 ∧ edge (u+v) i.1 := by
  simp only [window, row, frames, Finset.mem_product, Finset.mem_filter]
  tauto

theorem window_count (R : Hy ℝ) (u v : Hy (V 4)) : ↑(window R u v).card ≲[b] 1 := by
  have h : Ev (0 ≤ ((window R u v).card:ℝ)) := .of_forall (by intros; positivity)
  have k : Ev (((window R u v).card:ℝ) ≤ 4*(4*4)) := .of_forall fun [_] => by
    simp only [window, Finset.card_product]
    exact_mod_cast Nat.mul_le_mul (row_card ..) (Nat.mul_le_mul (row_card ..) (row_card ..))
  ugrow [h, k]

omit [NormedSpace ℝ X]
theorem edge_germ {u : X → V 4} {z : X} (h : ContinuousAt u z) (i : ℕ) :
    ∀ᶠ w in 𝓝 z, P ((dyFreq i)⁻¹ • u w) ≠ 0 → edge (u z) i := by
  have c : ContinuousAt (fun w => ‖(dyFreq i)⁻¹ • u w‖) z := by
    simp only [norm_smul]
    exact continuousAt_const.mul h.norm
  exact (germ c).mono fun _ hw hp => hw (Setting.P_support hp)
where
  germ {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} {z : Y} (c : ContinuousAt f z) :
      ∀ᶠ w in 𝓝 z, f w ∈ Set.Icc (1/4) 2 → f z ∈ Set.Icc (1/4) 2 := by
    by_cases a : f z ∈ Set.Icc (1/4) 2
    · exact .of_forall fun _ _ => a
    exact (c.eventually (isClosed_Icc.isOpen_compl.eventually_mem a)).mono fun _ b h => (b h).elim

theorem reel_window (t : Terrain) (R : ℝ) (y : X → V 4) {u v : X → V 4} {z : X}
    (hu : ContinuousAt u z) (hv : ContinuousAt v z) :
    ∀ᶠ w in 𝓝 z, t.reel R (y w) (u w) (v w) =
      ∑ i ∈ window R (u z) (v z), t.image R i (y w) (u w) (v w) := by
  have h : ∀ᶠ w in 𝓝 z, ∀ i ∈ frames R, i ∉ window R (u z) (v z) →
      t.image R i (y w) (u w) (v w) = 0 := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    filter_upwards [edge_germ hu i.2.1, edge_germ hv i.2.2, edge_germ (hu.add hv) i.1]
      with w hu hv hs hn
    apply clip_zero
    by_contra! a
    exact hn (window_mem.mpr ⟨hi, hu a.1, hv a.2.1, hs a.2.2⟩)
  exact h.mono fun _ k => (Finset.sum_subset (fun _ i => (window_mem.mp i).1) k).symm

theorem edge_cost {u : Hy (V 4)} {i : Hy ℕ} (h : Ev (edge u i)) :
    ‖u‖ ≐[b] dyFreq i := by
  simp only [edge, norm_smul, norm_inv, Real.norm_eq_abs, Set.mem_Icc] at h
  have p : Ev (0 < dyFreq i) := .of_forall (dyFreq_pos i)
  have e : Ev (|(dyFreq i)| = dyFreq i) := p.mono fun a => abs_of_pos a
  ugrow [p, e, h.mono And.left, h.mono And.right]

end

theorem Region.reel_sharp [ModalAPI] [FiniteDimensional ℝ X]
    (h : Region b t) (hb : b ≤ subpow) (hy : Var b 1 y x)
    (a : Course b ‖ξ x‖ ‖η x‖ ‖ξ x + η x‖ x ξ η) :
    AllJetAt b (Mass.Face.loss (ξ x) (η x)) (fun z => t.reel N (y z) (ξ z) (η z)) x := by
  refine (fine_sum (f := fun i z => t.image N i (y z) (ξ z) (η z))
    (window_count N (ξ x) (η x)) ?_).congr ((a.u.cont.and a.v.cont).mono
    fun c => reel_window _ _ _ c.1 c.2)
  intro i hi
  simp only [window_mem] at hi
  obtain ⟨hp, hq, hr⟩ := frames_tight (hi.mono And.left)
  have ep := edge_cost (b := b) (hi.mono fun e => e.2.1)
  have eq := edge_cost (b := b) (hi.mono fun e => e.2.2.1)
  have er := edge_cost (b := b) (hi.mono fun e => e.2.2.2)
  refine (h.clip hb hp hq hr hy ?_).mono ?_
  · refine ⟨a.u.mono ep.1, a.v.mono eq.1, a.w.mono er.1, ?_⟩
    rcases a.turn with ⟨i', j, k⟩|s
    · exact .inl ⟨i'.mono (.mul .rfl ep.1), j.mono (.mul .rfl eq.1), k.mono (.mul .rfl er.1)⟩
    · exact .inr s
  · have nn (u : Hy (V 4)) : Ev (0 ≤ ‖u‖) := .of_forall (norm_nonneg _)
    dgrow [ep, eq, er, hp.pos, hq.pos, hr.pos, nn (ξ x), nn (η x), nn (ξ x + η x)]
      unfolding [Mass.Face.loss, premium, gain]

end Terrain

/-! ## Playing the reel

We use tracks centered in the chart. Cues are caught on slices, with
the same L² price as the inputs; this is crucial for the angular omission.
-/

section
variable [Freq]
variable {I J : Hy Type}
local notation "N" => Freq.N

structure Trial (y : Hy (V 4)) (t : Family (Tape 4 I))
    (f : Hy PortField) (v : Family (I → Ten ℂ)) (R : Hy ℝ) : Prop where
  low : Low (N ^ 10) f
  sliced : Slice subpow f Splice.small
  run : Runs t
  tracks : Tracks t (fun d => f (y+d)) v 1 R

variable {y : Hy (V 4)}
variable {u : Family (Tape 4 I)} {v : Family (I → Ten ℂ)}
variable {w : Family (Tape 4 J)} {z : Family (J → Ten ℂ)}
variable {f g : Hy PortField}
variable {t : Hy Terrain} {p q r R : Hy ℝ}

namespace Terrain

local notation "D" => capFreq

variable [PacketAPI] [HardAPI] [Testable I]

namespace Region

variable [SymbolAPI] [ExchangeAPI]
variable (h : Region subpow t) (hR : Allowance R) (hf : Trial y u f v R)
include h hR hf

theorem signal (hp : Tight p) (σ : Bool) :
    Splice.Signal y u (t.catchWave D p σ f) (fun i => t.sound p σ (y, u.k i) *ᵥ v i) R := by
  refine ⟨hf.run, ?_, ⟨p, hp.cap, (Plays.packet ⟨h, hp.high, hf.low⟩ σ).low⟩, fun s => ?_⟩
  · simpa only [catchWave, mul_one] using
      hf.tracks.action .one hf.low hf.run hR (h.sound σ) hp.high.scale hp.fast .one
  have tm : Tame Splice.small := by dgrow [Freq.tame, freq_hints] unfolding [Splice.small]
  let a := Tariff.basic subpow Unit
  have e : a.sliced.Field (fun _ => f) Splice.small :=
    a.sliced_field.mpr ⟨tm, hf.sliced.pay (by dgrow [tm])⟩
  have b := a.sliced_valid.act_left (fun _ => hf.low) e hp.high .one (h.sound σ)
  simp only [one_mul] at b
  have c := (a.sliced_field.mp b).2 s
  exact (Tariff.cost_basic.mp c).2 ()

variable [Testable J] [Testable (fun [UIdx] => I × J)] [ModalAPI]
variable (hg : Trial y w g z R) (le : R ≲ₛ 1)
include hg le

theorem scene_test (hp : Tight p) (hq : Tight q) (hr : Tight r) (o : Ev (q ≤ p)) :
    Tracks (u.join w) (fun d => t.beat D p q r f g (y+d))
      (fun i => t.scene N p q r y (u.k i.1) (w.k i.2) *ᵥ Splice.dyad (v i.1) (z i.2))
      tax (Splice.residual R) := by
  have k (σ τ) := (h.band_sound le_rfl hp.high hq.high hr.high o σ τ).forecast
    ⟨hp, hq, hr⟩ (Plays.packet ⟨h, hp.high, hf.low⟩ σ).low (Plays.packet ⟨h, hq.high, hg.low⟩ τ).low
    (h.signal hR hf hp σ) (h.signal hR hg hq τ) hR le
  simp only [beat_eq, Terrain.scene, lit, Fintype.sum_bool, smul_mulVec, add_mulVec,
    ← mulVec_mulVec, tandem_dyad]
  simp only [Stage.wage, Stage.gain] at k
  refine (((((k true true).add (k true false)).add ((k false true).add (k false false))).money
    (p^2))).mono (.trans ?_ (premium_tax hp hq hr)) .rfl
  dgrow [hp.pos, hq.pos, hr.pos] unfolding [premium, gain]

end Region
end Terrain

theorem Tracks.swap {b : Family (J × I → Ten ℂ)} {A : Hy ℝ}
    (h : Tracks (w.join u) f b A R) :
    Tracks (u.join w) f (fun i => b i.swap) A R := by
  constructor
  · unfold Funds
    refine .trans ?_ h.funds.bound
    simp only [Tape.join, Finset.sum_product, Prod.swap_prod_mk]
    conv => lhs; intro; rw [Finset.sum_comm]
  · intro d hd
    refine (h.hit d hd).trans (.of_eq (.of_forall ?_))
    intro
    simp only [Tape.play_apply, Tape.phase, Tape.join, Finset.sum_product, Prod.swap_prod_mk]
    rw [Finset.sum_comm]; simp only [add_comm]

namespace Terrain

variable [PacketAPI] [HardAPI] [SymbolAPI] [ExchangeAPI] [ModalAPI]
variable [Testable I] [Testable J] [Testable (fun [UIdx] => I × J)] [Testable (fun [UIdx] => J × I)]
variable (h : Region subpow t) (hR : Allowance R)
variable (hf : Trial y u f v R) (hg : Trial y w g z R) (le : R ≲ₛ 1)

include h hR hf hg le in
theorem Region.clip_test (hp : Tight p) (hq : Tight q) (hr : Tight r) :
    Tracks (u.join w) (fun d => t.cell capFreq p q r f g (y+d))
      (fun i => t.clip N p q r y (u.k i.1) (w.k i.2) *ᵥ Splice.dyad (v i.1) (z i.2))
      tax (Splice.residual R) := by
  obtain ⟨_|_, c, o⟩ := kept_split p q
  · apply (h.scene_test hR hg hf le hq hp hr o).swap.congr
    · exact c.mono fun a => by rw [cell, a]; rfl
    · exact c.mono fun a => funext fun _ => by simp [Terrain.clip, a, turnover_dyad]
  apply (h.scene_test hR hf hg le hp hq hr o).congr
  · exact c.mono fun a => by rw [cell, a]; rfl
  · exact c.mono fun a => funext fun _ => by simp [Terrain.clip, a]

def full (t : Terrain) (C : ℝ) (f g : PortField) : PortField :=
  ∑ k ∈ Divider.upper C, t.piece C C C (dyFreq k) f g

include h hR hf hg le in
theorem Region.reel_test :
    Tracks (u.join w) (fun d => t.full N f g (y+d))
      (fun i => t.reel N y (u.k i.1) (w.k i.2) *ᵥ Splice.dyad (v i.1) (z i.2))
      tax (Splice.residual R) := by
  have k (i : Hy Index) (hi : Ev (i ∈ frames N)) :=
    h.clip_test hR hf hg le (frames_tight hi).1 (frames_tight hi).2.1 (frames_tight hi).2.2
  apply (Tracks.hsum
    (f := fun i : Index => fun d => t.cell capFreq (dyFreq i.2.1) (dyFreq i.2.2) (dyFreq i.1) f g (y+d))
    (a := fun i j => t.image N i y (u.k j.1) (w.k j.2) *ᵥ Splice.dyad (v j.1) (z j.2))
    frames_count k).congr
  · exact .of_forall (funext fun _ => by
      simp only [full, piece_eq, frames, Finset.sum_product, Finset.sum_apply, capFreq])
  · exact .of_forall (funext fun _ => by simp only [reel, image, Finset.sum_apply, sum_mulVec])

end Terrain

/-! ## Real projection

As the actual signals are real but the supplied Fourier model need not
have exact conjugation symmetry, also apply the forecast to the conjugated
model. Averaging now gives a real-even symbol.
-/

omit [Freq] in
theorem Tape.play_reverse {I : Type} (u : Tape 4 I) (d : V 4) (v : I → Ten ℂ) :
    u.reverse.play d (star v) = star (u.play d v) := by
  simp [Tape.play_apply, Tape.phase, Tape.reverse, conj_cis]

theorem Tracks.reverse {A : Hy ℝ} (h : Tracks u f v A R) :
    Tracks u.reverse (star f) (star v) A R := by
  constructor
  · simp only [Funds, Tape.reverse, Pi.star_apply, norm_star]; exact h.funds
  · intro d hd
    simpa only [Match, Tape.play_reverse, Pi.star_apply, ← star_sub, norm_star] using h.hit d hd

theorem Trial.reverse (h : Trial y u f v R) (e : Ev (star f = f)) :
    Trial y u.reverse f (star v) R :=
  ⟨h.low, h.sliced, h.run.reverse, h.tracks.reverse.congr
    (e.mono fun k => funext fun _ => congrFun k _) (.of_forall rfl)⟩

omit [Freq] in
theorem Pearl.dyad {G : Stage.Grid} (h : Pearl G) (x y : Ten ℂ) :
    star (G *ᵥ Splice.dyad (star x) (star y)) = G *ᵥ Splice.dyad x y := by
  funext i
  unfold Pearl at h
  simp [mulVec, dotProduct, Splice.dyad_apply, h]

namespace Terrain

/-- Real-even response. -/
def shine (t : Terrain) (C : ℝ) (y ξ η : V 4) : Stage.Grid :=
  (2:ℝ)⁻¹ • (t.reel C y ξ η + t.reel C y (-ξ) (-η))

/-- Aggregate of high-frequency primitives in a chart. -/
def roll (t : Terrain) (C : ℝ) (f g : Tensor) : Tensor :=
  ∑ k ∈ Divider.upper C, pencil C t C C (dyFreq k) f g

omit [Freq] in
theorem roll_eq (t : Terrain) (C : ℝ) (f g : Tensor) :
    let F := t.full C (injectField ℂ f) (injectField ℂ g)
    injectField ℂ (t.roll C f g) = (2:ℝ)⁻¹ • (F + star F) := by
  have h : t.roll C f g = realPart (t.full C (injectField ℂ f) (injectField ℂ g)) := by
    rw [roll, full, map_sum]; rfl
  dsimp only; rw [h, re_sum]
  rw [← Complex.coe_smul (2:ℝ)⁻¹, Complex.ofReal_inv, Complex.ofReal_ofNat]

omit [Freq] in
theorem reverse_join {I J : Type} (u : Tape 4 I) (w : Tape 4 J) :
    (u.reverse.join w.reverse).reverse = u.join w := by
  simp only [Tape.reverse, Tape.join, ← neg_add, neg_neg]

theorem Region.shine_pearl (h : Region subpow t) :
    Ev (∀ y ξ η, Pearl (t.shine N y ξ η)) :=
  h.reel_pearl.mono fun a _ _ _ => .smul (.add (a _ _ _) (a _ _ _)) _

omit [Freq] in
theorem inject_self (f : Tensor) : star (injectField ℂ f) = injectField ℂ f :=
  funext fun _ => funext fun _ => Complex.conj_ofReal _

theorem Region.test [PacketAPI] [HardAPI] [SymbolAPI] [ExchangeAPI] [ModalAPI]
    [Testable I] [Testable J] [Testable (fun [UIdx] => I × J)] [Testable (fun [UIdx] => J × I)]
    {a b : Hy Tensor}
    (h : Region subpow t) (hR : Allowance R) (le : R ≲ₛ 1)
    (hf : Trial y u (injectField ℂ a) v R) (hg : Trial y w (injectField ℂ b) z R) :
    Tracks (u.join w) (fun d => injectField ℂ (t.roll N a b) (y+d))
      (fun i => t.shine N y (u.k i.1) (w.k i.2) *ᵥ Splice.dyad (v i.1) (z i.2))
      tax (Splice.residual R) := by
  have fwd := h.reel_test hR hf hg le
  have rev := (h.reel_test hR (hf.reverse (.of_forall (inject_self a)))
    (hg.reverse (.of_forall (inject_self b))) le).reverse
  simp only [reverse_join] at rev
  apply (((fwd.add rev).money (2:ℝ)⁻¹).mono (by fgrow []) .rfl).congr
  · exact .of_forall (funext fun d => by rw [roll_eq]; rfl)
  · refine h.reel_pearl.mono fun e => funext fun i => ?_
    simp only [Tape.reverse, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
      (e _ _ _).dyad, shine, smul_mulVec, add_mulVec]

end Terrain
end

/-! ## Returning to physical frequency units -/

open Mass Mass.Face

variable {b : Budget} {k l : Hy (Params → V 4)} {F : Hy (Params → ℝ)}
variable {y : Hy (Params → V 4)}

theorem loss_rescale (s : ℝ) (h : s ≠ 0) (u v : V 4) :
    loss (s • u) (s • v) = loss u v := by
  simp only [loss, ← smul_add, norm_smul]
  rw [← mul_max_of_nonneg _ _ (norm_nonneg _), ← mul_min_of_nonneg _ _ (norm_nonneg _),
    ← mul_min_of_nonneg _ _ (norm_nonneg _), mul_pow, mul_mul_mul_comm _ ‖u+v‖, ← sq]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

def mot : Mat 3 3 →ₗ[ℝ] V 3 →L[ℝ] V 3 :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap

theorem Motion.Drives.add_sp {S : Motion b Params 0}
    (a : S.Drives (fun z => sp (k z))) (d : S.Drives (fun z => sp (l z))) :
    S.Drives (fun z => sp (k z + l z)) :=
  (a.and d).mono fun ⟨f, g⟩ => (f.and g).mono fun _ ⟨i, j⟩ => by
    dsimp only at i j ⊢; rw [sp_add, sp_add, map_add, i, j]

variable [Freq]

theorem Course.scaled (h : Joint b k l)
    (hf : AllJetAt b ‖F 0‖ F 0) (hn : Ev (F 0 ≠ 0)) :
    Course b ‖F 0 • k 0‖ ‖F 0 • l 0‖ ‖F 0 • k 0 + F 0 • l 0‖
      0 (fun z => F z • k z) (fun z => F z • l z) := by
  simp only [← smul_add, norm_smul]
  refine ⟨.of_jet (hf.smul h.jet_left), .of_jet (hf.smul h.jet_right),
    .of_jet (by simpa only [← smul_add] using hf.smul h.jet_sum), Or.inr ?_⟩
  obtain ⟨S, j, c, k', l'⟩ := h.spatial
  let M : Motion b Params 0 := {
    map := fun z => (F 0)⁻¹ • F z • mot (S z)
    jet := ((hf.smul (lmJ mot j)).const_smul .rfl).mono
      (by simp only [Real.norm_eq_abs]; ugrow [])
    center := (hn.and c).mono fun ⟨i, e⟩ v => by
      rw [inv_smul_smul₀ i, e]; exact one_mulVec v
  }
  have mv {k : Hy (Params → V 4)} (a : Ev (∀ z, sp (k z) = S z *ᵥ sp (k 0))) :
      M.Drives (fun z => sp (F z • k z)) := by
    refine (hn.and a).mono fun ⟨i, e⟩ => .of_forall fun z => ?_
    dsimp only [M]
    rw [sp_smul, sp_smul, map_smul, _root_.smul_apply,
      smul_inv_smul₀ i, _root_.smul_apply, e z]
    rfl
  exact ⟨M, mv k', mv l', (mv k').add_sp (mv l')⟩

namespace Terrain

variable {t t' : Hy Terrain} [ModalAPI]
local notation "N" => Freq.N

theorem Region.shine_sharp (h : Region b t) (hb : b ≤ subpow)
    (hy : Var b 1 y 0) (a : Joint b k l)
    (hf : AllJetAt b ‖F 0‖ F 0) (hn : Ev (F 0 ≠ 0)) :
    AllJetAt b (loss (k 0) (l 0)) (fun z =>
      t.shine N (y z) (F z • k z) (F z • l z)) 0 := by
  have r {F : Hy (Params → ℝ)} (f : AllJetAt b ‖F 0‖ F 0) (n : Ev (F 0 ≠ 0)) :
      AllJetAt b (loss (k 0) (l 0)) (fun z =>
        t.reel N (y z) (F z • k z) (F z • l z)) 0 :=
    (h.reel_sharp hb hy (Course.scaled a f n)).mono (by
      ugrow [n.mono (fun i => loss_rescale _ i (k 0) (l 0))])
  have s := r (F := fun z => -F z) (by simpa only [norm_neg] using hf.neg) (hn.mono (neg_ne_zero.mpr ·))
  simp only [neg_smul] at s
  exact (((r hf hn).add s).const_smul (.const (2:ℝ)⁻¹)).mono (by ugrow [])

theorem Region.shine_jet (h : Region subpow t) (z : Hy Position) :
    AllJetAt subpow tax (fun w : Position => t.shine N w.1 w.2.1 w.2.2) z := by
  have m (k : Hy (Position → V 4)) (a : Var subpow 1 k z) :
      Var subpow 1 (fun w => -k w) z := a.clm (-ContinuousLinearMap.id ℝ _)
  exact (((h.reel_jet z).add (h.reel_tax Var.id.fst (m _ Var.id.snd.fst)
    (m _ Var.id.snd.snd))).const_smul (.const (2:ℝ)⁻¹)).mono (by fgrow [])

theorem Near.shine (d : Near t t') (h : Region subpow t)
    {z z' : Hy Position} (m : MatchUp z z') :
    MatchUp (t.shine N z.1 z.2.1 z.2.2) (t'.shine N z'.1 z'.2.1 z'.2.2) := by
  refine MatchUp.trans (m.image (g := fun p => t.shine N p.1 p.2.1 p.2.2)
    (fun w _ => ((h.shine_jet w).mono_budget subpow_le_poly).mono
      (by dgrow [freq_hints, Freq.tame] unfolding [tax]))) ?_
  exact .smul (.refl (.const _)) (.add (d.reel h _ _ _) (d.reel h _ _ _))

omit [Freq] [ModalAPI] in
theorem shine_neg (t : Terrain) (C : ℝ) (y ξ η : V 4) :
    t.shine C y (-ξ) (-η) = t.shine C y ξ η := by
  simp only [shine, neg_neg]; rw [add_comm]

attribute [irreducible] shine roll

end Terrain

omit [Freq]

abbrev PairTable := SymIx → SymIx → Ten ℝ

def extract : Stage.Grid →ₗ[ℝ] PairTable where
  toFun G i j a := (G a (i, j)).re
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; simp

theorem Pearl.run {G : Stage.Grid} (h : Pearl G) (x y : Ten ℂ) :
    (∑ i, ∑ j, (x i * y j) • injectVec ℂ (extract G i j)) = G *ᵥ Splice.dyad x y := by
  rw [Stage.mul_vec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Splice.dyad_apply]
  refine congrArg (_ • ·) (funext fun a => ?_)
  exact Complex.conj_eq_iff_re.mp (h a _)

end

/-!
# Part 2. From local to cylinder: definition, locality and geometry

This assembles both the solution piece and the response symbol using
exactly the cylinder LP spots. Data are truncated even at the outermost
mask; the definition is exactly local to a wide annulus.
-/

section

open Cyl

namespace Camera

def band : Set (V 4) := rad ⁻¹' Set.Ioo (1 / 100) (1 / 4)

theorem band_open : IsOpen band := isOpen_Ioo.preimage continuous_rad

theorem band_spot : spotBand ⊆ band := by
  intro x hx
  obtain ⟨a, b⟩ := mem_spotBand.mp hx
  exact ⟨by linarith, by linarith⟩

structure Lens where
  val : V 4 → ℝ
  mask : Cyl.Mask val
  sub : tsupport val ⊆ band

theorem build {K : Set (V 4)} (hc : IsCompact K) (h : K ⊆ band) :
    ∃ u : Lens, ∀ᶠ x in 𝓝ˢ K, u.val x = 1 := by
  obtain ⟨η, hd, hc', hs, he, -⟩ := tile_cutoff hc band_open h
  refine ⟨⟨η, ⟨hd, _, hc', ?_, subset_tsupport η⟩, hs⟩, he⟩
  intro x hx
  have ⟨a, b⟩ := hs hx
  refine ⟨?_, (norm_le_rad _).trans_lt b⟩
  rintro rfl
  norm_num at a

def first : Lens := (build isCompact_spotBand band_spot).choose
theorem plateau : ∀ᶠ x in 𝓝ˢ spotBand, first.val x = 1 :=
  (build isCompact_spotBand band_spot).choose_spec

theorem scan : Nest spotIn first.val := fun _ hx =>
  nhds_le_nhdsSet (closure_minimal support_spotIn isCompact_spotBand.isClosed hx) plateau

theorem write : Nest spotOut first.val := fun _ hx =>
  nhds_le_nhdsSet (closure_minimal support_spotOut isCompact_spotBand.isClosed hx) plateau

def Lens.next (u : Lens) := (build u.mask.annular.compact u.sub).choose

theorem Lens.nest (u : Lens) : Nest u.val u.next.val :=
  fun _ hx => nhds_le_nhdsSet hx (build u.mask.annular.compact u.sub).choose_spec

def last := first.next.next
theorem seq : Nest first.val last.val := first.nest.trans first.next.nest
theorem final : Nest spotOut last.val := write.trans seq

open Classical in
def pad (f : Form) : Form :=
  { f with val := fun y => if y ∈ band then f.val y else 0 }

/-- Terrain in a shell. The padding on the form, not just nesting of masks,
ensures exact locality in the background row. -/
def frame (d : Core) (j : ℤ) : Terrain :=
  ⟨pad ((Film.shell j last.val).form d), spotIn, first.val, first.next.val⟩

section

variable {x : V 4} {j : ℤ}

theorem visible (hj : spotOut (dy (-j) x) ≠ 0) {y : V 4} (hy : y ∈ band) :
    dy j y ∈ Divider.vicinity x := by
  have h := band_spot (support_spotOut hj)
  rw [← dy_dy_neg j x]
  unfold Divider.vicinity
  simp only [Set.mem_ofPred]
  obtain ⟨a, b⟩ := h
  obtain ⟨c, d⟩ := hy
  rw [rad_dy, rad_dy j y]
  constructor <;>
    rw [mul_left_comm (1000000:ℝ)] <;>
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem frame_congr {d d' : Core} (hj : spotOut (dy (-j) x) ≠ 0)
    (hd : Set.EqOn d.row d'.row (Divider.vicinity x)) :
    frame d j = frame d' j := by
  simp only [frame, pad, Film.form]
  congr 2
  funext y
  split
  · exact Prod.ext (hd (visible hj ‹_›)) rfl
  · rfl

theorem frame_scroll (d : Core) (k : ℤ) :
    frame (scroll k d) j = frame d (j+k) := by
  simp only [frame, Film.shell_form_scroll]

theorem look_congr {f f' : Tensor} (hj : spotOut (dy (-j) x) ≠ 0)
    (hf : Set.EqOn f f' (Divider.vicinity x)) :
    look j first.val f = look j first.val f' := by
  funext y
  rw [look_apply, look_apply]
  by_cases h : first.val (wrap y) = 0
  · rw [h, zero_smul, zero_smul]
  · rw [hf (visible hj (first.sub (subset_tsupport _ h)))]

def picture (R : ℝ) (d : Core) (p q r : ℝ) (f g : Tensor) (j : ℤ) : Tensor :=
  pencil R (frame d j) p q r (look j first.val f) (look j first.val g)

/-- Frequency conversion factor from normalized physical to shell coordinates. -/
def focal (R : ℝ) (y : V 4) := R / rad y

def slide (R : ℝ) (d : Core) (k l : V 4) (j : ℤ) (y : V 4) : PairTable :=
  extract ((frame d j).shine R y (focal R y • k) (focal R y • l))

/-- Global division prescription; R is the parameter (later specialized to N). -/
def divider (R : ℝ) : Divider where
  b d p q r := by
    refine LinearMap.mk₂ ℝ (fun f g => patchSum spotOut (picture R d p q r f g)) ?_ ?_ ?_ ?_
    all_goals
      intros
      first | rw [← map_add] | rw [← map_smul]
      apply congrArg
      funext
      simp [picture]
  face d x k l := patchSum spotOut (slide R d k l) x

theorem b_apply (R : ℝ) (d : Core) (p q r : ℝ) (f g : Tensor) :
    (divider R).b d p q r f g = patchSum spotOut (picture R d p q r f g) := rfl

theorem face_apply (R : ℝ) (d : Core) (x k l : V 4) :
    (divider R).face d x k l = patchSum spotOut (slide R d k l) x := rfl

attribute [irreducible] divider

theorem splice_congr {E : Type} [AddCommMonoid E] [Module ℝ E]
    {u v : ℤ → V 4 → E} (h : ∀ j, spotOut (dy (-j) x) ≠ 0 → u j = v j) :
    patchSum spotOut u x = patchSum spotOut v x := by
  simp only [patchSum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j ((mem_patchAt mask_spotOut.annular).mp hj)]

theorem operational (R : ℝ) : (divider R).Operational where
  b_scroll d p q r f g j := by
    rw [b_apply, b_apply]
    change patchSum _ (picture _ _ _ _ _ (recenter j f) (recenter j g)) = recenter j _
    rw [recenter_patchSum mask_spotOut.annular]
    apply congrArg
    funext i
    simp only [picture, frame_scroll, look_recenter]
  face_scroll d j := by
    funext x k l
    change _ = (divider R).face d (dy j x) k l
    rw [face_apply, face_apply, ← recenter_apply j (patchSum _ _),
      recenter_patchSum mask_spotOut.annular]
    exact splice_congr fun i _ => by funext y; rw [slide, slide, frame_scroll]
  b_congr p q r _ _ _ _ _ hd hf hg := by
    rw [b_apply, b_apply]
    exact splice_congr fun i hi => by
      rw [picture, picture, frame_congr hi hd, look_congr hi hf, look_congr hi hg]
  face_congr hd := by
    funext k l
    rw [face_apply, face_apply]
    exact splice_congr fun i hi => by funext y; rw [slide, slide, frame_congr hi hd]
  face_zero d := by
    funext k l
    rw [face_apply, patchSum_at_zero mask_spotOut.annular]
    rfl

/-! ## Terrain facts -/

def full (d : Core) (j : ℤ) : Form := (Film.shell j last.val).form d

theorem show_setting (d : Core) (h : x ∈ band) :
    (frame d j).form.val x = (full d j).val x := ite_eq_left h

theorem pass_wrap {E : Type} [AddCommMonoid E] [Module ℝ E]
    (p : Setting → E) (d : Core) {η : V 4 → ℝ} (h : tsupport η ⊆ band) :
    ((frame d j).form.withCut η).wrap p = ((full d j).withCut η).wrap p := by
  funext y
  simp only [Form.wrap_apply, Form.withCut]
  by_cases e : η (wrap y) = 0
  · rw [e, zero_smul, zero_smul]
  rw [show_setting d (h (subset_tsupport η e))]

theorem pass_lhs (d : Core) (u : Tensor) :
    (frame d j).form.lhs u = (full d j).lhs u := by
  have he : (frame d j).form.coeffL = (full d j).coeffL := by
    simp only [Form.coeffL_eq]
    exact pass_wrap _ _ last.sub
  funext y; rw [Form.lhs_apply, Form.lhs_apply, he]

theorem pass_quad (d : Core) (u v : Tensor) :
    (frame d j).inner.quadOp u v = ((Film.shell j spotIn).form d).quadOp u v := by
  have he : (frame d j).inner.coeffQ = ((Film.shell j spotIn).form d).coeffQ := by
    simp only [Form.coeffQ_eq]
    exact pass_wrap _ d (scan.subset.trans first.sub)
  funext y; rw [Form.quadOp_apply, Form.quadOp_apply, he]

section

variable [Freq] [Later] {d d' : Hy Core} (i : Hy ℤ) (hd : Background d)
include hd

theorem full_good : Form.Good (full d i) := Film.shell_form_good i last.mask hd

theorem frame_good : Terrain.Good (frame d i) where
  form := {
    screen := (full_good i hd).screen
    halo hy := ((full_good i hd).halo hy).congr (hy.mono fun h => (show_setting _ (last.sub h)).symm)
    valid := (full_good i hd).valid.mono fun h y hy => by
      rw [show_setting _ (last.sub hy)]
      exact h _ hy
    jet hz := ((full_good i hd).jet hz).congr (hz.mono fun h =>
      ((stretch _).continuous.continuousAt.eventually (band_open.eventually_mem (last.sub h))).mono
        fun _ hx => show_setting _ hx)
  }
  s₀ := (Film.shell_good i mask_spotIn).screen
  s₁ := (Film.shell_good i first.mask).screen
  s₂ := (Film.shell_good i first.next.mask).screen
  n₀ := Ev.of_forall scan
  n₁ := Ev.of_forall first.nest
  n₂ := Ev.of_forall first.next.nest

theorem region {b : Budget} (h : sharp ≤ b) : Terrain.Region b (frame d i) :=
  ⟨frame_good i hd, h, by change 1 ≐[b] 1; dgrow []⟩

theorem near (hd' : Background d') (hn : Nudge d d') :
    Terrain.Near (frame d i) (frame d' i) := by
  have f : Form.Near (full d i) (full d' i) := hn.form_near hd hd' _
  have e : Form.Near (frame d i).form (frame d' i).form := by
    refine ⟨f.rate, f.cut, fun {y} hy => ?_⟩
    have he := hy.mono fun h => congrArg₂ dist
      (show_setting (j := i) d (last.sub h)) (show_setting (j := i) d' (last.sub h))
    dgrow [he, f.tiny hy]
  exact ⟨e, e.withCut (Ev.of_forall fun h => (scan.trans seq).subset h),
    e.withCut (Ev.of_forall fun h => seq.subset h),
    e.withCut (Ev.of_forall fun h => first.next.nest.subset h)⟩

end

/-! ## Visible spots at a point -/

theorem visible_finite (x : V 4) : {i : ℤ | dy (-i) x ∈ spotBand}.Finite := by
  by_cases h : x = 0
  · exact Set.finite_empty.subset fun i hi => (hi.1 (by rw [h, dy_of_zero])).elim
  obtain ⟨t, ht⟩ := tile_overlaps (isCompact_singleton (x := x)) (Ne.symm h)
    isCompact_spotBand (fun h => h.1 rfl)
  exact t.finite_toSet.subset fun _ hi => ht _ x rfl hi

def booths (x : V 4) := (visible_finite x).toFinset

theorem booths_mem : j ∈ booths x ↔ dy (-j) x ∈ spotBand := Set.Finite.mem_toFinset _

theorem booths_card : ∃ n, ∀ x, (booths x).card ≤ n := by
  have hz : (0 : V 4) ∉ spotBand := fun h => h.1 rfl
  obtain ⟨t, ht⟩ := tile_overlaps isCompact_spotBand hz isCompact_spotBand hz
  refine ⟨t.card, fun x => ?_⟩
  rcases (booths x).eq_empty_or_nonempty with e|⟨j, hj⟩
  · simp [e]
  exact Finset.card_le_card_of_injOn (· - j)
    (fun i hi => ht _ _ (booths_mem.mp hj) (by
      rw [← dy_add, show -(i-j)+ -j = -i by omega]; exact booths_mem.mp hi))
    (fun _ _ _ _ h => sub_left_injective h)

theorem booths_visible (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ j, spotOut (dy (-j) y) ≠ 0 → j ∈ booths x := by
  obtain ⟨K, hn, hc, hz⟩ := tile_nhds hx
  obtain ⟨t, ht⟩ := mask_spotOut.annular.overlaps hc hz
  have e : ∀ᶠ y in 𝓝 x, ∀ i ∈ t, dy (-i) y ∈ spotBand → i ∈ booths x := by
    refine (eventually_all_finset t).mpr fun i _ => ?_
    by_cases h : dy (-i) x ∈ spotBand
    · exact .of_forall fun _ _ => booths_mem.mpr h
    exact ((tile_continuous_dy _).continuousAt.eventually
      (isCompact_spotBand.isClosed.isOpen_compl.eventually_mem h)).mono fun _ a b => (a b).elim
  exact (e.and (eventually_mem_set.mpr hn)).mono fun y ⟨f, hy⟩ i hi =>
    f i (ht i y hy hi) (support_spotOut hi)

end

open Mass.Face
local notation "N" => Freq.N
variable {x y : Hy (V 4)} {b : Budget}

theorem booths_bound (x : Hy (V 4)) : ↑(booths x).card ≲[b] 1 := by
  obtain ⟨n, h⟩ := booths_card
  have z : Ev ((booths x).card ≤ (n : ℝ)) := Ev.of_forall (by exact_mod_cast h x)
  have a : Ev (0 ≤ ((booths x).card:ℝ)) := .of_forall fun [_] => by positivity
  ugrow [a, z]

theorem booth {j : Hy ℤ} (hi : Ev (j ∈ booths x)) :
    Ev (dy (-j) x ∈ spotBand) := hi.mono fun h => booths_mem.mp h

theorem compar (hy : Ev (y ∈ spotBand)) :
    Ev (0 < rad y) ∧ rad y ≐[b] 1 := by
  have t := hy.mono fun h => (mem_spotBand.mp h).1
  have z := hy.mono fun h => (mem_spotBand.mp h).2
  ugrow [t, z]

theorem glare (hy : Ev (y ∈ spotBand)) : AllJetAt b 1 spotOut y :=
  .of_compact isCompact_spotBand (fun _ _ => mask_spotOut.smooth.contDiffAt) hy

variable [Freq]

theorem focus (hy : Ev (y ∈ spotBand)) :
    Ev (focal N y ≠ 0) ∧ focal N y ≐[b] N := by
  unfold focal
  ugrow [compar (b := b) hy, freq_hints.1]

theorem focal_jet (hy : Ev (y ∈ spotBand)) :
    AllJetAt b ‖focal N y‖ (focal N) y := by
  have h : AllJetAt b 1 (fun z => (rad z)⁻¹) y :=
    .of_compact isCompact_spotBand
      (fun _ hz => (contDiffAt_rad hz.1).inv (rad_pos_iff.mpr hz.1).ne') hy
  simp only [focal, div_eq_mul_inv, Real.norm_eq_abs]
  exact (h.const_smul .rfl).mono (by ugrow [compar (b := b) hy])

/-! ## The global face -/

omit [Freq] in
theorem face_visible (R : ℝ) (d : Core) {x : V 4} (hx : x ≠ 0) :
    ∀ᶠ w in 𝓝 x, ∀ k l,
      (divider R).face d w k l =
        ∑ j ∈ booths x, spotOut (dy (-j) w) • slide R d k l j (dy (-j) w) :=
  (booths_visible hx).mono fun w h k l => by
    rw [face_apply, patchSum_eq mask_spotOut.annular _ h]
    simp only [patch_apply]

variable [Later] [ModalAPI]
variable {d d' : Hy Core} (hd : Background d)
include hd

theorem shine_cd (n : ℕ) :
    Ev (∀ j z, ContDiffAt ℝ n
      (fun w : Terrain.Position => extract ((frame d j).shine N w.1 w.2.1 w.2.2)) z) :=
  ev_forall.mpr fun j => ev_forall.mpr fun z => (lmJ extract ((region j hd sharp_le).shine_jet z) n).cd

theorem regular (z : Hy Terrain.Position) (hz : Ev (z.1 ≠ 0)) (n : ℕ) :
    Ev (ContDiffAt ℝ n (fun w : Terrain.Position => (divider N).face d w.1 w.2.1 w.2.2) z) := by
  filter_upwards [hz, shine_cd hd n] with i hx e
  have h := (continuous_fst.continuousAt (x := z)).eventually (face_visible N d hx)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (h.mono fun w hw => hw w.2.1 w.2.2)
  refine ContDiffAt.sum fun j hj => ?_
  let Y (w : Terrain.Position) := dy (-j) w.1
  have p : ContDiffAt ℝ n Y z := ((contDiff_dy _).comp contDiff_fst).contDiffAt
  have ne : Y z ≠ 0 := (booths_mem.mp hj).1
  have q : ContDiffAt ℝ n (fun w => focal N (Y w)) z :=
    contDiffAt_const.div ((contDiffAt_rad ne).comp z p) (rad_eq_zero.not.mpr ne)
  exact (((mask_spotOut.smooth.of_le (by exact_mod_cast le_top)).contDiffAt).comp z p).smul
    ((e j _).comp z (p.prodMk ((q.smul contDiffAt_id.snd.fst).prodMk (q.smul contDiffAt_id.snd.snd))))

theorem sharp_face {f k l : Hy (Params → V 4)} (a : sharp ≤ b) (c : b ≤ subpow)
    (hz : Ev (f 0 ≠ 0)) (hf : AllJetAt b (rad (f 0)) f 0) (h : Joint b k l) :
    AllJetAt b (loss (k 0) (l 0)) (fun z => (divider N).face d (f z) (k z) (l z)) 0 := by
  refine AllJetAt.congr ?_ ((hz.and (hf 0).cd).mono fun ⟨i, u⟩ =>
    (u.continuousAt.eventually (face_visible N d i)).mono fun z e => e (k z) (l z))
  refine Terrain.fine_sum (booths_bound _) fun j hj => ?_
  have r := booth hj
  have p : AllJetAt b 1 (fun z => dy (-j) (f z)) 0 :=
    (hf.const_smul .rfl).mono (by
      have v := (compar (b := b) r).2
      simp only [rad_dy] at v
      ugrow [v])
  exact ((p.comp_left (glare r)).smul (lmJ extract
    ((region j hd a).shine_sharp c (.of_jet p) h
      (p.comp_left (focal_jet r)) (focus (b := b) r).1))).mono (by ugrow [])

omit [Later] [ModalAPI] hd in
theorem collect {E : Type} [NormedAddCommGroup E] {v : Hy E} {A : Hy ℝ} {u : Hy (ℤ → E)}
    (e : Ev (v = ∑ j ∈ booths x, u j)) (h : ∀ j : Hy ℤ, Ev (j ∈ booths x) → ‖u j‖ ≲ₛ A) :
    ‖v‖ ≲ₛ A := by
  dgrow [booths_bound (b := subpow) x, GRel.norm_hsum_const h, e.mono (congrArg norm)]

theorem slide_norm (k l y : Hy (V 4)) (j : Hy ℤ) :
    ‖slide N d k l j y‖ ≲ₛ Terrain.tax :=
  (lmJ extract ((region j hd sharp_le).shine_jet (y, focal N y • k, focal N y • l))).val

theorem crude (k l : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    ‖(divider N).face d x k l‖ ≲ₛ Terrain.tax := by
  refine collect (hx.mono fun h => (face_visible N d h).self_of_nhds k l) fun j hj => ?_
  simp only [norm_smul]
  dgrow [slide_norm hd k l (dy (-j) x) j, (glare (b := subpow) (booth hj)).val]

theorem smooth : Mass.Face.Smooth ((divider N).face d) where
  even := by
    refine Ev.of_forall fun x k l => ?_
    rw [face_apply, face_apply]
    refine splice_congr fun j _ => ?_
    funext z
    rw [slide, slide, smul_neg, smul_neg, Terrain.shine_neg]
  reg {x k l} h _ _ := regular hd (x, k, l) h
  crude h _ _ := (crude hd _ _ h).trans (by dgrow [freq_hints] unfolding [Terrain.tax])
  sharp_jet a c z _ _ _ := sharp_face hd a c z

theorem face_near (hd' : Background d') (hn : Nudge d d') :
    Mass.Face.Near ((divider N).face d) ((divider N).face d') := by
  intro x k l k' l' hx hk hl ek el
  have mk : MatchUp k k' := ⟨hk.1.mono subpow_le_poly, by simpa [dist_eq_norm]⟩
  have ml : MatchUp l l' := ⟨hl.1.mono subpow_le_poly, by simpa [dist_eq_norm]⟩
  apply MatchUp.sub_tiny
  refine MatchUp.congr ?_ (hx.mono fun h => ((face_visible N d h).self_of_nhds k l).symm)
    (hx.mono fun h => ((face_visible N d' h).self_of_nhds k' l').symm)
  refine .hsum (booths_bound x) fun j hj => ?_
  have t := booth hj
  have F : ‖focal N (dy (-j) x)‖ ≲[poly] 1 := by
    dgrow [focus (b := poly) t, Freq.tame]
  have Y : ‖dy (-j) x‖ ≲[poly] 1 := by
    have e : Ev (‖dy (-j) x‖ ≤ rad (dy (-j) x)) := Ev.of_forall (norm_le_rad _)
    dgrow [compar (b := poly) t, e]
  exact .smul (.refl (glare t).val)
    (((near j hd hd' hn).shine (region j hd sharp_le)
      (.prod (.refl Y) (.prod (.smul (.refl F) mk) (.smul (.refl F) ml)))).linear extract)

end Camera
end

/-!
# Part 3. Cylinder division estimates

Laboratory (torus) estimates return through the spots. The commutator
with analysis or synthesis loses just one derivative; see
`Camera.commission` for paying this price on synthesis.
-/

section

open Cyl

variable [Freq] {I J K : Hy Type} {p q r A B C : Hy ℝ}

section

/-- A vacuous weak price, to also cover inputs that aren't approximate waves. -/
def free (I : Hy Type) : Rate I where
  Cost _ A := Tame A

theorem free_valid : (free I).Valid where
  tame := id
  congr h _ := h
  tiny h _ := h
  mono _ h _ := h
  smul h g _ := g.mul h
  add h _ := h
  sum h _ _ := h
  act_left _ h _ g _ := g.mul h

theorem free_real : (free I).IsReal := fun _ h => h

variable {m : Rate I} {n : Rate J} {s : Rate K} {l : Family (K → I)} {u : Family (K → J)}

def twice (hm : m.Valid) : Two I := ⟨m, m, hm, hm, fun h => h⟩
def once (hm : m.Valid) : Two I := ⟨m, _, hm, free_valid, fun h => hm.tame h⟩

theorem free_pairs (hm : m.Valid) (hn : n.Valid) (hc : Tame C) :
    Rate.Pairs p q r m n (free K) l u C :=
  ⟨hc, fun d a b _ _ => ((hc.mul d).mul (hm.tame a)).mul (hn.tame b)⟩

local notation "N" => Freq.N

theorem income [Later] [PacketAPI] [HardAPI] [VertexAPI] [LPAPI] [SymbolAPI]
    [ModalAPI] [ExchangeAPI] [Testable I] [Testable J] [Testable K]
    {t : Hy Terrain} {v : Tariff subpow K}
    {f : Family (I → Tensor)} {g : Family (J → Tensor)}
    (land : Terrain.Good t) (hp : Strong p) (hq : Strong q) (hr : Scale r)
    (pairs : Rate.Pairs p q r m n v.sliced l u C) (hm : m.Valid) (hn : n.Valid) (hv : v.IsReal)
    (hf : Priced m p f A) (hg : Priced n q g B) :
    Prices r (min p (min q r)) (C*A*B*max p q^2) (Heard v.sliced r)
      (m.Field (fun i => injectField ℂ (t.form.lhs (f i))) (A*p))
      (n.Field (fun j => injectField ℂ (t.form.lhs (g j))) (B*q))
      (fun k => tLP r (t.inner.quadOp (f (l k)) (g (u k))))
      (fun k => pencil N t p q r (f (l k)) (g (u k)))
      (fun k => tLP r (t.inner.quadOp (f (l k)) (g (u k))) -
        t.form.lhs (pencil N t p q r (f (l k)) (g (u k)))) where
  raw := heard_raw land hp hq hr pairs v.sliced_valid hf hg hm hn
  cost h := by
    have mix : Mix p q r (once hm) (once hn) (once v.sliced_valid) l u C :=
      ⟨pairs, free_pairs free_valid hn pairs.tame, free_pairs hm free_valid pairs.tame⟩
    exact (local_good land hp hq h mix hv.sliced_real free_real hf hg
      ((hm.field_tame hf.field).mul hp.high.tame)
      ((hn.field_tame hg.field).mul hq.high.tame)).cost.heard
  error h a b := by
    have mix : Mix p q r (twice hm) (twice hn) (twice v.sliced_valid) l u C := ⟨pairs, pairs, pairs⟩
    exact (local_good land hp hq h mix hv.sliced_real hv.sliced_real hf hg a b).error.heard

end

theorem Heard.bill {t : Tariff subpow I} {f : Family (I → Tensor)}
    (h : Heard t.sliced p f A) (hp : Scale p) :
    t.Bill True p (fun i => injectField ℂ (f i)) A :=
  ⟨hp, (t.sliced_field.mp h.field).1, fun i => (h.bundle i).map forward, (t.sliced_field.mp h.field).2⟩

namespace Camera

omit [Freq] in
theorem shell_cut (j : ℤ) (η μ : V 4 → ℝ) :
    (Film.shell j η).withCut μ = Film.shell j μ := rfl

omit [Freq] in
theorem source (d : Core) (r : ℝ) {f g : Tensor} (hf : IsCd 2 f) (hg : IsCd 2 g) :
    cLP r (quadOp d f g) = patchSum spotOut fun j =>
      tLP r ((frame d j).inner.quadOp (look j first.val f) (look j first.val g)) := by
  rw [cLP_def]
  apply congrArg
  funext j
  rw [pass_quad]
  have e := (Film.shell_regular j mask_spotIn).quadOp_pull d scan hf hg
  simpa only [shell_cut, Film.shell_pull, spot] using congrArg (tLP r) e.symm

variable {d : Hy Core} [Testable I]
variable {t : Tariff subpow I}

omit [Freq] in
private theorem at_labels {E : Type} {f g : Family (I → E)}
    (h : ∀ i : Family I, Ev (f i = g i)) : Ev (f = g) :=
  (show Ev (∀ i, f i = g i) from Testable.ev_all h).mono fun h => funext h

omit [Testable I] in
/-- Real bill as complex. -/
theorem mixed {f : Family (I → Tensor)} :
    t.RBill True p f A ↔ t.CBill True p (fun i => injectField ℂ (f i)) A :=
  ⟨Tariff.RBill.cbill, Tariff.RBill.of_cbill⟩

section

variable [Later] [PacketAPI] [BridgeAPI] {u : Family (ℤ → I → Tensor)}

omit [PacketAPI] in
theorem bank (hp : Scale p) (h : ∀ j : Hy ℤ, Heard t.sliced p (u j) A) :
    t.RBill True p (fun i => patchSum spotOut (fun j => u j i)) A :=
  mixed.mpr ((Tariff.CBill.patchSum mask_spotOut (fun j => (h j).bill hp)).congr
    (Ev.of_forall (funext fun _ => patchSum_map _ _ (injectVec ℂ))))

omit [Freq] [Later] [PacketAPI] [BridgeAPI] in
theorem inj_spot (f : ℤ → Tensor) :
    injectField ℂ (patchSum spotOut f) = patchSum spotOut (fun j => injectField ℂ (f j)) :=
  (patchSum_map _ _ (injectVec ℂ)).symm

def tick (d : Core) (j : ℤ) (w : PortField) : PortField := fun x =>
  (full d j).lhs (fun y => wrapFun spotOut y • w y) x -
  wrapFun spotOut x • (full d j).lhs w x

theorem commission [SliceFeeAPI] (hd : Background d)
    (hp : Scale p) (h : ∀ j : Hy ℤ, Heard t.sliced p (u j) A) :
    t.RBill True p (fun i =>
      lhs d (patchSum spotOut (fun j => u j i)) -
      patchSum spotOut (fun j => (frame d j).form.lhs (u j i))) (p*A) := by
  have b (j : Hy ℤ) : t.Bill True p (fun i => tick d j (injectField ℂ (u j i))) (p*A) :=
    ((h j).bill hp).formLhs_times (full_good j hd)
      (Film.shell_good j mask_spotOut).screen.stamp
  refine mixed.mpr ((Tariff.CBill.patchSum last.mask
    (f := fun j i => tick d j (injectField ℂ (u j i))) b).congr (at_labels fun i => ?_))
  have z : Ev (∀ j,
      lhs d (patch j spotOut (injectField ℂ (u j i))) -
        patch j spotOut ((full d j).lhs (injectField ℂ (u j i))) =
      patch j last.val (tick d j (injectField ℂ (u j i)))) := by
    refine ev_forall.mpr fun j => ?_
    have g := (((h j).bill hp).low i).reg
    filter_upwards [g.per, g.cd 2] with _ a c
    have e := (Film.shell_regular j last.mask).lhs_push_sub d final
      (mask_spotOut.smooth.of_le (by decide)) a c
    simp only [shell_cut, Film.shell_push] at e
    exact e
  refine z.mono fun g => ?_
  simp only [map_sub, injectField_lhs, inj_spot, pass_lhs, Form.injectField_lhs]
  exact (lhs_patchSum_sub mask_spotOut.annular last.mask.annular g).symm

end

/-! ## Transfer of input costs, including wave costs -/

variable [Later] [BridgeAPI]

theorem read (hp : Strong p) {f : Hy Tensor} (hf : CBundle True p f) (j : Hy ℤ) :
    Packet p (look j first.val f) :=
  (hf.look hp.scale first.mask j).packet trivial hp.high

/-- Real bill plus an optional uniform peak bound. Thus we can cover
both general tariff inputs and deterministic stamp inputs. -/
structure Cash (t : Tariff subpow I) (a : Prop) (p : Hy ℝ)
    (f : Family (I → Tensor)) (A : Hy ℝ) : Prop where
  bill : t.RBill True p f A
  stamp : a → ∀ i : Family I, CStamp True p (f i) A

variable [ExchangeAPI] {f : Family (I → Tensor)} {a : Prop}

namespace Cash

omit [Later] [BridgeAPI] in
theorem torus {v : Family (I → PortField)}
    (hp : Strong p) (h : t.Bill True p v A)
    (s : a → ∀ i : Family I, Stamp True p (v i) A) :
    (t.slicedPeak a).Field v A :=
  (ExchangeAPI.slicedPeak_field (fun i => (h.low i).mono hp.high.upper)).mpr
    ⟨h.tame, h.cost, fun ha i => (s ha i).sup⟩

theorem price (h : Cash t a p f A) (hp : Strong p) (j : Hy ℤ) :
    Priced (t.slicedPeak a) p (fun i => look j first.val (f i)) A where
  packet i := read hp (h.bill.bundle i) j
  field := (t.slicedPeak_valid a).field_congr
    (torus hp ((mixed.mp h.bill).look first.mask j)
      (fun ha i => ((h.stamp ha i).map forward).look first.mask j))
    (Ev.of_forall (funext fun i => look_map j _ (f i) (injectVec ℂ)))

variable [PacketAPI] [SliceFeeAPI]

theorem wave (h : Cash t a p f A) (w : Cash t a p (fun i => lhs d (f i)) (A*p))
    (hp : Strong p) (hd : Background d) (j : Hy ℤ) :
    (t.slicedPeak a).Field (fun i =>
      injectField ℂ ((frame d j).form.lhs (look j first.val (f i)))) (A*p) := by
  have b := Film.shell_good j last.mask
  have g := Film.shell_form_good j last.mask hd
  have c := (Film.shell_good j first.mask).screen
  have n : Ev (Nest first.val (Film.shell j last.val).cut) := Ev.of_forall seq
  have ch := torus (a := a) hp ((mixed.mp h.bill).lhs_pull b
      (Ev.of_forall (Film.shell_level _ _)) g c n)
    (fun ha i => ((h.stamp ha i).map forward).lhs_pull b g c n)
  simp only [shell_cut, Film.shell_pull] at ch
  rw [show (fun [UIdx] => p*A) = (fun [UIdx] => A*p) from funext fun _ => mul_comm ..] at ch
  refine (t.slicedPeak_valid a).field_congr
    ((t.slicedPeak_valid a).field_add ch (price w hp j).field) ?_
  refine Ev.of_forall (funext fun i => ?_)
  have s (v : Tensor) : injectField ℂ (look j first.val v) = look j first.val (injectField ℂ v) :=
    (look_map j _ v (injectVec ℂ)).symm
  rw [Pi.add_apply, s, injectField_lhs, pass_lhs, Form.injectField_lhs, s]
  exact sub_add_cancel _ _

end Cash

/-! ## Cylinder prices -/

local notation "N" => Freq.N

section

variable [PacketAPI] [SliceFeeAPI] [VertexAPI] [SymbolAPI]
  [HardAPI] [LPAPI] [ModalAPI]
variable [Testable J] [Testable K]
variable {u : Tariff subpow J} {v : Tariff subpow K}
  {l : Family (K → I)} {m : Family (K → J)}
  {g : Family (J → Tensor)} {b : Prop}

/-- Global prices, before specializing the peak conditions. -/
theorem width
    (hd : Background d) (hp : Strong p) (hq : Strong q) (hr : Scale r)
    (hv : v.IsReal) (mix : Tariff.PeakPairs a b p q r t u v l m C)
    (hf : Cash t a p f A) (hg : Cash u b q g B) :
    Prices r (min p (min q r)) (C*A*B*max p q^2) (v.RBill True r)
      (Cash t a p (fun i => lhs d (f i)) (A*p))
      (Cash u b q (fun j => lhs d (g j)) (B*q))
      (fun k => cLP r (quadOp d (f (l k)) (g (m k))))
      (fun k => (divider N).b d p q r (f (l k)) (g (m k)))
      (fun k => cLP r (quadOp d (f (l k)) (g (m k))) -
        lhs d ((divider N).b d p q r (f (l k)) (g (m k)))) := by
  simp only [b_apply]
  let cell (j : Hy ℤ) := income (frame_good j hd) hp hq hr mix.sliced
    (t.slicedPeak_valid _) (u.slicedPeak_valid _) hv (hf.price hp j) (hg.price hq j)
  have reg (k : Family K) :=
    ((hf.bill.low (l k)).reg.cd (.of_forall one_ne_zero) 2).and
      ((hg.bill.low (m k)).reg.cd (.of_forall one_ne_zero) 2)
  let S : Family (ℤ → K → Tensor) := fun j k =>
    tLP r ((frame d j).inner.quadOp (look j first.val (f (l k))) (look j first.val (g (m k))))
  let P : Family (ℤ → K → Tensor) := fun j k => picture N d p q r (f (l k)) (g (m k)) j
  constructor
  · exact (bank (u := S) hr (fun j => (cell j).raw)).congr (at_labels fun k =>
      (reg k).mono fun ⟨c, e⟩ => (source d r c e).symm)
  · exact fun h => bank (u := P) hr (fun j => (cell j).cost h)
  · intro h w z
    have c := bank (u := fun j k => S j k - (frame d j).form.lhs (P j k)) hr
      (fun j => (cell j).error h (hf.wave w hp hd j) (hg.wave z hq hd j))
    refine (c.sub ((commission (u := P) hd hr (fun j => (cell j).cost h)).adjust
      (by dgrow [hr.pos]))).congr (at_labels fun k => (reg k).mono fun ⟨a, b⟩ => ?_)
    rw [Pi.sub_apply, source d r a b]
    change patchSum spotOut ((fun j => S j k) - (fun j => (frame d j).form.lhs (P j k))) - _ = _
    rw [map_sub, sub_sub_sub_cancel_right]

end

section
omit [Later] [BridgeAPI] [ExchangeAPI]

variable {W W' U U' : Prop}

theorem awaken {X : Type*} {price : X → Hy ℝ → Prop} {x y z : X}
    (h : Prices p q A price W U x y z) (f : W' → W) (g : U' → U) :
    Prices p q A price W' U' x y z :=
  ⟨h.raw, h.cost, fun i a b => h.error i (f a) (g b)⟩

omit [Testable I] in
theorem bill (h : t.RBill True p f A) : Cash t False p f A := ⟨h, fun x => x.elim⟩

variable [PacketAPI] {s : Hy Tensor}

abbrev OnePrice (a : Prop) (p : Hy ℝ) (s : Hy Tensor) (A : Hy ℝ) :=
  Cash (Tariff.basic subpow Unit) a p (fun _ => s) A

theorem peak (h : CStamp True p s A) : OnePrice True p s A :=
  ⟨.of_slip h.scale h.tame (fun _ => h.slip), fun _ _ => h⟩

theorem slip (h : CSlip True p s A) : OnePrice False p s A :=
  bill (.of_slip h.scale h.tame (fun _ => h))

end

variable [PacketAPI] [SliceFeeAPI] [VertexAPI] [SymbolAPI]
  [HardAPI] [LPAPI] [ModalAPI]

theorem single {x y : Hy Tensor} {b : Prop}
    (hd : Background d) (hp : Strong p) (hq : Strong q) (hr : Scale r)
    (hx : OnePrice a p x A) (hy : OnePrice b q y B) (w : a ∨ b) :
    Prices r (min p (min q r)) (A*B*max p q^2) (CSlip True r)
      (OnePrice a p (lhs d x) (A*p)) (OnePrice b q (lhs d y) (B*q))
      (cLP r (quadOp d x y)) ((divider N).b d p q r x y)
      (cLP r (quadOp d x y) - lhs d ((divider N).b d p q r x y)) := by
  have h := width hd hp hq hr Tariff.isReal_basic (Tariff.peakPairs_basic w id id) hx hy
  simp only [one_mul] at h
  exact ⟨h.raw.slip (), fun i => (h.cost i).slip (), fun i j k => (h.error i j k).slip ()⟩

/-- The remaining obligation concerns the short-wave comparison. -/
theorem adequate
    (approx : ∀ {d : Hy Core}, Background d → Mass.Face.Approximates ((divider N).face d)
      (fun f g => (divider N).agg N d f g)) :
    Divider.Good (divider N) where
  exact := Ev.of_forall (operational _).toExact
  bundle hd hp hq hr hf hg := by
    simp only [b_apply]
    refine .patchSum mask_spotOut hr.scale fun j => ?_
    have h := (frame_good j hd).pencil hp hq hr (read hp hf j) (read hq hg j)
    exact ⟨h.low, fun _ _ => h⟩
  fuzz hd hd' n hp hq hr hf hg hf' hg' e u := by
    simp only [b_apply]
    exact .patchSum mask_spotOut fun j =>
      (near j hd hd' n).pencil (frame_good j hd) hp hq hr (read hp hf j) (read hq hg j)
        (frame_good j hd') (read hp hf' j) (read hq hg' j) (e.look first.mask j) (u.look first.mask j)
  tiny hd hp hq hr hf hg e := by
    simp only [b_apply]
    refine Fuzz.trans (Fuzz.patchSum mask_spotOut (g := 0) ?_)
      (.of_eq (Ev.of_forall (map_zero _)))
    exact fun j => (frame_good j hd).pencil_tiny hp hq hr (read hp hf j) (read hq hg j) e
  prices hd hp hq hr _ _ hv h hf hg :=
    awaken (width hd hp hq hr hv h.peakPairs (bill hf) (bill hg)) bill bill
  left hd hp hq hr hf hg :=
    awaken (single hd hp hq hr (peak hf) (slip hg) (.inl trivial)) peak slip
  right hd hp hq hr hf hg :=
    awaken (single hd hp hq hr (slip hf) (peak hg) (.inr trivial)) slip peak
  smooth h := smooth h
  near h := face_near h
  approximates h := approx h

end Camera
end

/-!
# Part 4. The cylinder short-wave forecast and conclusion

Input models provide local trials on every spot seeing the base point.
This gives the output value model at short shifts. We upgrade to the
frozen-radius jets by local interpolation, then reassemble.
-/

section

open Cyl Mass
namespace Camera

local notation "N" => Freq.N

/-! The normalization in a seeing spot:

* View the field in the spot on the torus via a mask equal to
  one in a neighborhood (where we will do short observations).
* Also multiply the input by N. Thus tape amplitudes are just
  those in the train, and frequencies scale by the focal factor.
* Trial tracks need only the short observation estimate for
  values, obtained from the zeroth-order slot in the given
  train model. This includes the case of large error: we can
  reduce to error at most one since N times the field is itself
  bounded in the spot by Bernstein from its slice cost.
* So the output is N² times the aggregate on this spot,
  before multiplying by the writing mask.
-/

def tape (u : Train) (R : ℝ) (y : V 4) : Tape 4 u.ι :=
  ⟨u.s, fun i => focal R y • (u.tone i).k⟩

def voice (u : Train) (i : u.ι) := (u.tone i).amp

def base : Jets ℂ →L[ℂ] Ten ℂ :=
  .pi fun i => .proj (.val, i)

theorem play (u : Train) (R : ℝ) (y z : V 4) :
    (tape u R y).play z (voice u) =
    base (u.sum (Tone.atShift (focal R y • z))) := by
  simp only [Tape.play_apply, Tape.phase, tape, voice, Train.sum, Tone.atShift, map_sum, map_smul,
    smul_dotProduct, dotProduct_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  change _ = ((u.tone i).jet).part .val
  rw [Tone.jet, Jets.part_plane]
  exact (one_smul ℂ _).symm

def viewed (R : ℝ) (j : ℤ) (f : Tensor) : Tensor := R • look j first.val f

theorem launch (R : ℝ) (hR : R ≠ 0) (j : ℤ) (f : Tensor) {y z : V 4}
    (hy : rad y ≠ 0) (h : first.val (y+z) = 1) :
    base (injectVec ℂ (R • jetS R f (Mass.shift R (dy j y) (focal R y • z)))) =
      injectVec ℂ (viewed R j f (y+z)) := by
  have s := first.mask.region (subset_tsupport _ (ne_zero_of_eq_one h))
  have eq : Mass.shift R (dy j y) (focal R y • z) = dy j (y+z) := by
    rw [Mass.shift, rad_dy, focal, ←mul_smul,
      show 2^j * rad y / R * (R / rad y) = 2^j from by field_simp]
    exact (smul_add ..).symm
  have e : dy j (y+z) ≠ 0 := smul_ne_zero (by positivity) s.1
  rw [eq, jetS, jPhys_pos _ e]
  change injectVec ℂ ((R • Jets.scale R⁻¹ _).part .val) = _
  rw [Jets.part_smul, Jets.part_scale, jham_val, show DiffSlot.val.order = 0 from rfl,
    pow_zero, one_smul, viewed, Pi.smul_apply, look_apply]
  rw [wrap_eq (s.2.trans (by norm_num)), h, one_smul]

variable [Freq] {E : Hy ℝ} {u v : Hy Train}
variable {x y z : Hy (V 4)}

def scale (E : Hy ℝ) : Hy ℝ := min E 1 + N ^ (-0.9 : ℝ)

theorem permit (he : Ev (0 ≤ E)) : Allowance (scale E) ∧ scale E ≲ₛ 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dgrow [he, freq_hints, Freq.tame] unfolding [scale]

theorem start (hy : Ev (y ∈ spotBand)) (h : closeBy z) :
    Mass.Short (focal N y • z) ∧ Ev (first.val (y+z) = 1) := by
  unfold closeBy at h
  constructor
  · simp only [Mass.Short, norm_smul]
    dgrow [focus (b := subpow) hy, h, freq_hints]
  · have y' : Halo 0 spotBand y := .of_isCompact isCompact_spotBand hy
    exact (y'.perturb_norm (y := y+z) (by
      simp only [add_sub_cancel_left, Budget.level_zero]
      dgrow [h, freq_hints])).ev (fun _ w => nhds_le_nhdsSet w plateau)

theorem pitch (hu : Train.Hard u) (hy : Ev (y ∈ spotBand)) (i : Family u.ι) (hi : Ev (i ∈ u.s)) :
    ‖(tape u N y).k i‖ ≲ₛ N := by
  simp only [tape, norm_smul]
  dgrow [focus (b := subpow) hy, hu.freq i hi]

attribute [local instance] Train.inhabitedIndex
variable {j : Hy ℤ} {f g : Hy Tensor}

section
variable [Later] [PacketAPI] [BridgeAPI]

theorem rate (hf : Input f) (j : Hy ℤ) : Slip True N (viewed N j f) Splice.small :=
  have h : CSlip True N f (N ^ (-2.5 : ℝ)) :=
    ⟨Strong.N.scale, by dgrow [Freq.tame, freq_hints], hf.bundle, hf.slice⟩
  ((h.look first.mask j).rsmul .rfl Freq.tame).adjust (by dgrow [freq_hints] unfolding [Splice.small])

theorem material (he : Ev (0 ≤ E)) (hf : Input f) (hu : Train.Hard u)
    (hy : Ev (y ∈ spotBand)) (h : Train.Models u (dy j y) f E) :
    Trial y (tape u N y) (injectField ℂ (viewed N j f)) (voice u) (scale E) := by
  have funds : Funds (tape u N y).s (voice u) 1 := hu.size
  have w : Slip True N (injectField ℂ (viewed N j f)) Splice.small :=
    (rate hf j).map forward
  refine ⟨w.low.mono Strong.N.high.upper, w.slice,
    fun i hi => (pitch hu hy i hi).trans (by dgrow [freq_hints]), funds, fun z hz => ?_⟩
  obtain ⟨a, b⟩ := start hy hz
  by_cases c : Ev (E ≤ 1)
  · simp only [play]
    refine .trans (.of_eq (((compar (b := subpow) hy).1.and (b.and freq_hints.1)).mono
      fun ⟨i, t, n⟩ => (launch _ n.ne' j f i.ne' t).symm))
      ((Match.call (L := base) (h _ a) (.const _)).mono ?_)
    dgrow [he, c, freq_hints] unfolding [scale]
  · refine .trans (Match.zero.mpr ((w.stamp.sup _).trans ?_))
      (.symm (Match.zero.mpr ((funds.play (t := tape u N y) z).trans ?_)))
    all_goals try norm_num
    all_goals dgrow [freq_hints, c] unfolding [Splice.small, scale]

end

/-! ## Jet reader -/

section
omit [Freq]

def probe (R : ℝ) (y : V 4) : PortField →ₗ[ℝ] Jets ℂ where
  toFun w := (jham (rad y) w 0).scale R⁻¹
  map_add' _ _ := by rw [jham_add, Jets.scale_add]
  map_smul' _ _ := by rw [jham_smul, Jets.scale_smul]; rfl

theorem wave_probe {R : ℝ} {y : V 4} (hr : R ≠ 0) (hy : rad y ≠ 0)
    (k : V 4) (a : Ten ℂ) :
    probe R y (fun z => cis ((focal R y • k) ⬝ᵥ z) • a) =
      Jets.plane (Complex.I • injectVec ℂ k) a := by
  have h : ContDiff ℝ 2 (fun z => cis ((focal R y • k) ⬝ᵥ z) • a) :=
    (contDiff_cis_dot _).smul contDiff_const
  refine Jets.ext fun d => ?_
  simp only [probe, LinearMap.coe_mk, AddHom.coe_mk, Jets.part_scale, jham_eq _ h.contDiffAt,
    Jets.part_plane]
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ
  change _ • _ • pds d.list (fun z => L (cis ((focal R y • k) ⬝ᵥ z))) 0 = _
  rw [pds_clm_comp L (contDiff_cis_dot _).contDiffAt, pds_cis_dot, dotProduct_zero, cis_zero, mul_one]
  change _ • _ • (_:ℂ) • a = _
  rw [←mul_smul, ←Complex.coe_smul (_*_:ℝ), ←mul_smul]
  refine congrArg (· • a) ?_
  have r : (R : ℂ) ≠ 0 := by exact_mod_cast hr
  have b : (rad y : ℂ) ≠ 0 := by exact_mod_cast hy
  cases d <;> simp [DiffSlot.list, DiffSlot.monom, DiffSlot.order, diffWord_cons, focal, injectVec_apply] <;>
    field_simp

end

variable {A : Hy ℝ}

theorem probe_bound {f : Hy PortField} (hy : Ev (y ∈ spotBand)) (h : NiceAt subpow N A f 0) :
    ‖probe N y f‖ ≲ₛ A := by
  suffices AllJetAt subpow A (fun _ : ℝ => probe N y f) 0 from this.val
  refine .pi fun ⟨d, i⟩ => AllJetAt.apply (p := fun _ => (probe N y f).part d) (.const ?_) i
  have n : Ev (N ≠ 0) := freq_hints.1.mono (·.ne')
  have e : Ev (‖(probe N y f).part d‖ =
      ‖N⁻¹‖^d.order * (‖rad y‖^d.order * ‖pds d.list f 0‖)) :=
    (h.cd n 2).mono fun c => by
      simp only [probe, LinearMap.coe_mk, AddHom.coe_mk, Jets.part_scale, jham_eq _ c, norm_smul, norm_pow]
  have b : ‖pds d.list f 0‖ ≲ₛ A * N^d.order := (h.pds n d.list).val
  simp only [←norm_pow, inv_pow] at e
  have r := (compar (b := subpow) hy).2.1.pow d.order
  simp only [one_pow] at r
  dgrow [e, b, r]

theorem note {k : Hy (V 4)} (hk : ‖k‖ ≲ₛ N) :
    Nice subpow N 1 (fun z => cis (k ⬝ᵥ z)) := by
  intro y
  simp only [NiceAt, dotProduct_add, cis_add, dotProduct_smul, ←smul_dotProduct]
  have a : AllJetAt subpow 1 (fun _ : V 4 => N⁻¹ • k) 0 :=
    .const (by simp only [norm_smul]; dgrow [hk])
  have e : AllJetAt subpow 1 (fun z : V 4 => z) 0 := .id (by simp; dgrow [])
  have p : AllJetAt subpow 1 (fun z => (N⁻¹ • k) ⬝ᵥ z) 0 :=
    .sum fun i _ => ((a.apply i).mul (e.apply i)).mono (by dgrow [])
  have q := p.comp_left (g := cis) (.of_compact (isCompact_singleton (x := 0))
    (fun _ _ => contDiff_cis.contDiffAt) (.of_forall (by simp)))
  have c : AllJetAt subpow 1 (fun _ : V 4 => cis (k ⬝ᵥ y)) 0 := .const (by simp; dgrow [])
  exact (c.mul q).mono (by dgrow [])

variable {I : Hy Type} {t : Family (Tape 4 I)} {a : Family (I → Ten ℂ)}

theorem notes [Testable I] (h : Funds t.s a A)
    (k : ∀ i : Family I, Ev (i ∈ t.s) → ‖t.k i‖ ≲ₛ N) :
    Nice subpow N A (fun z => t.play z a) := by
  refine ((Nice.hsum (f := fun i z => t.phase a z i) (w := fun i => ‖a i‖) (s := t.s) ?_).mono
    (by simpa using h.bound)).congr (.of_forall (funext fun _ => by rw [Finset.sum_apply, Tape.play_apply]))
  exact fun i hi =>
    ((note (k i hi)).bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
      (Nice.const (v := a i) .rfl)).mono (by dgrow [])

variable [PacketAPI] [Later]

def target (E : Hy ℝ) : Hy ℝ :=
  N ^ (-0.000001 / 4 : ℝ) + N ^ (0.002 : ℝ) * E

/-- Upgrade short observation of an output to a jet estimate.
`w` is a local chart output before multiplication by `spotOut`.
Its Low hypothesis gives the a priori smoothness bounds needed
for local interpolation; the model has the necessary smoothness
precisely because all its frequencies are O(N) (subpower losses)
and the amplitude sum is bounded. We can freeze `spotOut` itself
in computing the modeled jet, since on short observations replacing
it by its value at the base point gives acceptable error. -/
theorem record [Testable I] {w : Hy PortField}
    (he : Ev (0 ≤ E)) (hy : Ev (y ∈ spotBand))
    (h : Tracks t (fun z => w (y+z)) a Terrain.tax (Splice.residual (scale E)))
    (k : ∀ i : Family I, Ev (i ∈ t.s) → ‖t.k i‖ ≲ₛ N) (hw : Low N w) :
    Match (probe N y (fun z => spotOut (y+z) • w (y+z)))
      (spotOut y • probe N y (fun z => t.play z a)) (target E) := by
  obtain ⟨c, tc, w'⟩ := hw.speed Strong.N.scale
  have s : Nice subpow 1 1 (spotOut (n := 4)) := (Film.shell_good 0 mask_spotOut).screen.nice
  have e : Ev ((1:ℝ) ≠ 0) := .of_forall one_ne_zero
  have g := (((s.mono_freq e (q := N) (by dgrow [freq_hints])).smul w').comp_add_left y).speed
    (by dgrow [tc])
  have l := ((Nice.const (s.val y)).smul (notes h.funds k)).speed
    (by dgrow [freq_hints, Freq.tame] unfolding [Terrain.tax])
  obtain ⟨d, td, n⟩ := g.sub l
  simp only [Match, ← map_smul, ← map_sub]
  refine probe_bound hy (interpolate_niceAt (freq_hints.1.mono (·.ne'))
    (by dgrow [he, freq_hints, Freq.tame, td] unfolding [target]) (fun z _ => n z) ?_)
  intro z hz
  simp only [Pi.sub_apply, Pi.smul_apply]
  refine Match.bound (Match.trans (y := spotOut (y+z) • t.play z a) ?_ ?_)
  · simp only [Match, ← smul_sub, norm_smul]
    simp only [sub_zero] at hz
    exact ((s.val _).mul (h.hit z (by unfold closeBy; dgrow [hz, freq_hints])).bound).trans
      (by dgrow [freq_hints, he] unfolding
        [target, Splice.residual, Splice.noise, Splice.spread, scale, Terrain.tax])
  · simp only [Match, ← sub_smul, norm_smul]
    have b := (nice_match s e (y+z) y).bound
    simp only [sub_zero, add_sub_cancel_left] at hz b
    exact (b.mul (h.funds.play z)).trans
      (by dgrow [hz, freq_hints, he] unfolding [target, Terrain.tax])

/-! ## Exact assembly identities -/

section
omit [Freq] [Later] [PacketAPI]

/-- A shell output, after aggregation and normalization. -/
def negative (R : ℝ) (d : Core) (f g : Tensor) (j : ℤ) : Tensor :=
  (frame d j).roll R (viewed R j f) (viewed R j g)

theorem transfer (R : ℝ) (d : Core) (f g : Tensor) :
    R^2 • (divider R).agg R d f g = patchSum spotOut (negative R d f g) := by
  simp only [Divider.agg_apply, b_apply, ← map_sum, ← map_smul]
  apply congrArg
  funext j
  simp only [Pi.smul_apply, Finset.sum_apply, picture, negative, Terrain.roll, viewed, map_smul,
    LinearMap.smul_apply, sq, mul_smul, Finset.smul_sum]

def readout (R : ℝ) (x : V 4) : Tensor →ₗ[ℝ] Jets ℂ where
  toFun f := injectVec ℂ (jetS R f x)
  map_add' _ _ := by rw [jetS, jetS, jetS, jPhys_add, Jets.scale_add, map_add]
  map_smul' _ _ := by rw [jetS, jetS, jPhys_smul, Jets.scale_smul, map_smul]; rfl

/-- Contribution of one spot to the actual jet. -/
def snapshot (R : ℝ) (d : Core) (f g : Tensor) (j : ℤ) (y : V 4) : Jets ℂ :=
  probe R y (fun z => spotOut (y+z) • injectField ℂ (negative R d f g j) (y+z))

theorem screen (R : ℝ) (d : Core) (f g : Tensor) {x : V 4} (hx : x ≠ 0) :
    injectVec ℂ (R^2 • jetS R ((divider R).agg R d f g) x) =
      ∑ i ∈ booths x, snapshot R d f g i (dy (-i) x) := by
  rw [map_smul]
  change R^2 • readout R x _ = _
  rw [← map_smul, transfer]
  let w := negative R d f g
  have e : patchSum spotOut w =ᶠ[𝓝 x] ∑ i ∈ booths x, patch i spotOut (w i) :=
    (booths_visible hx).mono (fun _ h => by
      rw [patchSum_eq mask_spotOut.annular _ h, Finset.sum_apply])
  have eq : readout R x (patchSum spotOut w) =
      readout R x (∑ i ∈ booths x, patch i spotOut (w i)) := by
    simp only [readout, LinearMap.coe_mk, AddHom.coe_mk, jetS, jPhys_congr e]
  rw [eq, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  let y := dy (-i) x
  let v : Tensor := spotOut (n := 4) • w i
  simp only [readout, snapshot, probe, LinearMap.coe_mk, AddHom.coe_mk, jetS]
  have p : jPhys (patch i spotOut (w i)) x = jPhys v y := by
    rw [patch_eq]
    exact jPhys_dilate v (r := 2^(-i)) (by positivity) x
  rw [p, jPhys_pos _ (booths_mem.mp hi).1, injectVec_scale]
  have q : (fun z => spotOut (y+z) • injectField ℂ (w i) (y+z)) =
      fun z => injectVec ℂ (v (z+y)) :=
    funext fun z => by rw [add_comm]; exact (map_smul (injectVec ℂ) _ (w i _)).symm
  rw [q, jham_injectVec, jham_translate, zero_add]

def spectrogram (u v : Train) : (V 4 → V 4 → PairTable) →ₗ[ℝ] Jets ℂ where
  toFun r :=
    u.sum fun s => v.sum fun t => (Face.run (fun _ => r) 0 s t).jet
  map_add' _ _ := by
    simp only [Train.sum, Tone.jet, Face.run, Pi.add_apply, map_add, smul_add,
      Finset.sum_add_distrib, Jets.plane_add]
  map_smul' c _ := by
    simp only [Train.sum, Tone.jet, Face.run, Pi.smul_apply, map_smul, smul_comm (_:ℂ) c,
      ← Finset.smul_sum, Jets.plane_smul, RingHom.id_apply]

/-- Proposed contribution of one spot to the modeled jet. -/
def layer (R : ℝ) (d : Core) (u v : Train) (j : ℤ) (y : V 4) :=
  spotOut y • spectrogram u v (fun k l => slide R d k l j y)

theorem show_face (R : ℝ) (d : Core) (u v : Train) {x : V 4} (hx : x ≠ 0) :
    u.sum (fun s => v.sum (fun t => (((divider R).face d).run x s t).jet)) =
      ∑ j ∈ booths x, layer R d u v j (dy (-j) x) := by
  have p : (divider R).face d x = ∑ j ∈ booths x, spotOut (dy (-j) x) •
      (fun k l => slide R d k l j (dy (-j) x)) := by
    funext k l
    simp only [Finset.sum_apply]
    exact (face_visible R d hx).self_of_nhds _ _
  change spectrogram u v ((divider R).face d x) = _
  rw [p, map_sum]
  simp only [map_smul, layer]

def showTape (R : ℝ) (u v : Train) (y : V 4) :=
  (tape u R y).join (tape v R y)

def sound (R : ℝ) (d : Core) (u v : Train) (j : ℤ) (y : V 4) (i : u.ι × v.ι) :=
  (frame d j).shine R y ((tape u R y).k i.1) ((tape v R y).k i.2) *ᵥ
    Splice.dyad (voice u i.1) (voice v i.2)

theorem matching {R : ℝ} (hr : R ≠ 0) (d : Core) (u v : Train) (j : ℤ)
    {y : V 4} (hy : rad y ≠ 0) (h : ∀ ξ η, Pearl ((frame d j).shine R y ξ η)) :
    spotOut y • probe R y (fun z => (showTape R u v y).play z (sound R d u v j y)) =
      layer R d u v j y := by
  have q (a : u.ι × v.ι → Ten ℂ) :
      (fun z => (showTape R u v y).play z a) =
        ∑ i ∈ u.s ×ˢ v.s, fun z => (showTape R u v y).phase a z i :=
    funext fun _ => by rw [Tape.play_apply, Finset.sum_apply]; rfl
  rw [layer, q, map_sum, Finset.sum_product]
  simp only [Tape.phase, showTape, Tape.join, tape, ←smul_add, wave_probe hr hy, sound, voice,
    spectrogram, LinearMap.coe_mk, AddHom.coe_mk, Train.sum, Tone.jet, Face.run, slide, (h _ _).run]

end

/-! ## Proof of forecast -/

variable [HardAPI] [ModalAPI] [BridgeAPI]
variable {d : Hy Core} (hd : Background d) (hf : Input f) (hg : Input g)
include hd hf hg

theorem speed : Low N (negative N d f g j) := by
  simp only [negative, Terrain.roll]
  refine Low.hsum (Terrain.upper_count.mono subpow_le_poly) fun i hi => ?_
  have r := (Terrain.upper_tight hi).high
  have a := (rate hf j).bundle.packet trivial Strong.N.high
  have b := (rate hg j).bundle.packet trivial Strong.N.high
  have t := frame_good j hd
  have w := t.pencil Strong.N Strong.N r a b
  by_cases h : dyFreq i ≲ₛ N
  · exact w.low.mono h
  have z := t.pencil_tiny Strong.N Strong.N r a b (by dgrow [h])
  exact Low.zero.fuzz w.reg z.symm

variable [SymbolAPI] [ExchangeAPI]

/-- Per-spot estimate. Plays the local reel on the two trials, then
upgrades through jets. The reality (Pearl) ensures that modeled
amplitudes are exactly those of the extracted real table. -/
theorem display
    (he : Ev (0 ≤ E)) (hy : Ev (y ∈ spotBand))
    (hu : Train.Hard u) (hv : Train.Hard v)
    (h : Train.Models u (dy j y) f E) (k : Train.Models v (dy j y) g E) :
    Match (snapshot N d f g j y) (layer N d u v j y) (target E) := by
  have p := region j hd sharp_le
  have t := p.test (permit he).1 (permit he).2
    (material he hf hu hy h) (material he hg hv hy k)
  refine Match.trans (record (w := injectField ℂ (negative N d f g j))
    (t := showTape N u v y) (a := sound N d u v j y)
    he hy t ?_ ((speed hd hf hg).map forward)) (.of_eq ?_)
  · intro i hi
    exact Pay.add (pitch hu hy i.1 (hi.mono fun c => (Finset.mem_product.mp c).1))
      (pitch hv hy i.2 (hi.mono fun c => (Finset.mem_product.mp c).2))
  filter_upwards [freq_hints.1, (compar (b := subpow) hy).1, p.shine_pearl] with _ r s pearl
  exact matching r.ne' _ _ _ _ s.ne' (pearl _)

omit hf hg

theorem forecast : Face.Approximates ((divider N).face d)
    (fun f g => (divider N).agg N d f g) := by
  intro x hx f g hf hg u v hu hv E he h k
  refine collect (x := x) (u := fun j =>
    snapshot N d f g j (dy (-j) x) - layer N d u v j (dy (-j) x))
    (hx.mono fun c => by rw [Finset.sum_sub_distrib, screen N d f g c, show_face N d u v c])
    (fun j hj => (display hd hf hg he (booth hj) hu hv ?_ ?_).bound)
  · simpa only [dy_dy_neg] using h
  · simpa only [dy_dy_neg] using k

omit [Freq] [Later] hd in
public theorem cylinder [VertexAPI] [SliceFeeAPI] [LPAPI] : AngularStandardAPI where
  divide := ⟨divider, operational, adequate (fun h => forecast h)⟩

end Camera

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Division.Camera.cylinder

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division
