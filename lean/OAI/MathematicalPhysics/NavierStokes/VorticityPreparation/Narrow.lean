module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Memory.Light
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Geometry
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Screen
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quads.Palette

/-!
# A σ-K submonoid for the actual spectrum

We shrink from the light monoid to a countable union of "compact"
pieces (KSets), exploiting that we can cover actual needed spectra by
projections of NI nonzero loci. Then we find a grid count avoiding all the nonzero
frequencies of this monoid. See `narrow`, `grid` and `Good.sparse`.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic

open Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

namespace SigmaK

variable {S : Set X}

variable [Scale] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

private theorem punct_compact (hs : KSet S) {f : X → Y} (hf : NearlyInternalOn f S) :
    SigmaK {x ∈ S | f x ≠ 0} := by
  obtain ⟨N, ni, nonneg, norm⟩ := exists_norm_form (Y := Y)
  have e (y : Y) : 0 < N y ↔ y ≠ 0 := by
    rw [lt_iff_le_and_ne, and_iff_right (nonneg y), ne_comm,
      ← norm_ne_zero_iff, norm, norm_ne_zero_iff]
  obtain ⟨r, -, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : 𝓡)
  choose K h lo hi using fun n => hs.superlevel (ni.after hf) (r n)
  refine ⟨K, h, subset_antisymm ?_ (iUnion_subset ?_)⟩
  · rintro x ⟨hx, ne⟩
    obtain ⟨n, lt⟩ := (zero.eventually (gt_mem_nhds ((e _).mpr ne))).exists
    exact mem_iUnion.mpr ⟨n, lo n ⟨hx, lt⟩⟩
  · intro n x hx
    obtain ⟨mem, le⟩ := hi n hx
    exact ⟨mem, (e _).mp ((pos n).trans_le le)⟩

/-- The nonzero locus of an NI function is still σ-K, by superlevel sets. -/
theorem punct (hs : SigmaK S) {f : X → Y} (hf : NearlyInternalOn f S) :
    SigmaK {x ∈ S | f x ≠ 0} := by
  obtain ⟨K, g, rfl⟩ := hs
  change SigmaK ((⋃ n, K n) ∩ _)
  erw [iUnion_inter]
  exact SigmaK.many (fun n => punct_compact (g n) (hf.mono (subset_iUnion K n)))

theorem integers : SigmaK (cInt : Set 𝓡) := by
  apply SigmaK.vector
  refine ⟨fun _ => Set.range ((↑) : ℤ → ℝ), ?_⟩
  ext x
  constructor
  · rintro ⟨k, r⟩
    exact ⟨_, holds_of_all (fun i => ⟨k i, rfl⟩), r⟩
  · rintro ⟨u, hu, r⟩
    obtain ⟨k, hk⟩ := holds_exists.mp hu
    exact ⟨k, r.congr (hk.mono (fun _ => Eq.symm))⟩

open scoped Pointwise

theorem closure {T : Set 𝓡} (h : SigmaK T) :
    SigmaK (AddSubmonoid.closure T : Set 𝓡) := by
  suffices e : (AddSubmonoid.closure T : Set 𝓡) = ⋃ n : ℕ, n • T by
    rw [e]
    apply SigmaK.many
    intro n
    induction n with
    | zero =>
      rw [zero_smul]
      exact SigmaK.compact kSet_singleton
    | succ n ih =>
      rw [succ_nsmul, ← image2_add, ← image_uncurry_prod]
      exact (ih.prod h).image (.add (.fst .id) (.snd .id))
  ext x
  rw [mem_iUnion, SetLike.mem_coe]
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact ⟨1, by rwa [one_smul]⟩
    | zero => exact ⟨0, by rw [zero_smul]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, by rw [add_smul]; exact add_mem_add hm hn⟩
  · rintro ⟨n, hn⟩
    exact AddSubmonoid.closure_nsmul_le (AddSubmonoid.subset_closure hn)

end SigmaK
end VorticityPreparation.Asymptotic

namespace VorticityPreparation.LaunchDepth.Memory

open Set Analysis.AsymptoticField Asymptotic.Wind Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- A family of promises that hold as soon as the chosen spectrum
contains some σ-K set of light frequencies. -/
def Narrow (s : Single) (P : AddSubmonoid 𝓡 → Prop) : Prop :=
  ∃ S : Set 𝓡, SigmaK S ∧ S ⊆ light s ∧
    ∀ U : AddSubmonoid 𝓡, S ⊆ U → P U

namespace Narrow
variable {s : Single} {P Q : AddSubmonoid 𝓡 → Prop}

theorem mp (h : Narrow s P) (f : ∀ U, P U → Q U) : Narrow s Q := by
  obtain ⟨S, a, b, d⟩ := h
  exact ⟨S, a, b, fun U h => f U (d U h)⟩

theorem and (h : Narrow s P) (g : Narrow s Q) : Narrow s (fun U => P U ∧ Q U) := by
  obtain ⟨S, a, b, d⟩ := h
  obtain ⟨T, x, y, e⟩ := g
  exact ⟨S ∪ T, a.union x, union_subset b y, fun U h =>
    ⟨d U (union_subset_iff.mp h).1, e U (union_subset_iff.mp h).2⟩⟩

theorem many {ι : Type} [Countable ι] {P : AddSubmonoid 𝓡 → ι → Prop}
    (h : ∀ i, Narrow s (fun U => P U i)) : Narrow s (fun U => ∀ i, P U i) := by
  choose S a b d using h
  exact ⟨_, SigmaK.many a, iUnion_subset b,
    fun U h i => d i U ((subset_iUnion S i).trans h)⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

/-- Shrink the light monoid needed for any NI family over a σ-K domain. -/
theorem hearing {S : Set X} (hs : SigmaK S) {f : X → 𝓡 → 𝓡}
    (hf : NearlyInternalOn (uncurry f) (S ×ˢ univ))
    (h : ∀ x ∈ S, ChordBandR (light s) (f x)) :
    Narrow s (fun U => ∀ x ∈ S, ChordBandR U (f x)) := by
  let coeff (q : X × 𝓡) := pcf 1 (fun z => algebraMap 𝓡 𝓒 (f q.1 z)) q.2
  let D := S ×ˢ (cInt : Set 𝓡)
  have hn : NearlyInternalOn coeff D := NearlyInternalOn.pcf
    ((hf.comp ((NearlyInternalOn.id.fst.fst).prod NearlyInternalOn.id.snd)
      (fun _ h => ⟨h.1.1, trivial⟩)).ofReal)
    NearlyInternalOn.id.snd
  refine ⟨Prod.snd '' {q ∈ D | coeff q ≠ 0},
    (Asymptotic.SigmaK.punct (hs.prod Asymptotic.SigmaK.integers) hn).image (.snd .id), ?_, ?_⟩
  · rintro _ ⟨q, ⟨⟨hx, hk⟩, ne⟩, rfl⟩
    exact (h _ hx).has ⟨hk, ne⟩
  · intro U g x hx
    exact ChordBand.of_has (h _ hx).ni (h _ hx).periodic
      (fun {k} a => g ⟨(x, k), ⟨⟨hx, a.int⟩, a.ne⟩, rfl⟩)

theorem choose (h : Narrow s P) :
    ∃ U : AddSubmonoid 𝓡, SigmaK (U : Set 𝓡) ∧ U ≤ light s ∧ P U := by
  obtain ⟨S, a, b, d⟩ := h
  exact ⟨AddSubmonoid.closure S, Asymptotic.SigmaK.closure a, AddSubmonoid.closure_le.mpr b,
    d _ AddSubmonoid.subset_closure⟩

end Narrow

/-! ## σ-K parameter spaces -/

/-- A level-array: NI sequence indexed by internal naturals.
Model these by the internal sequences in the definition of NI. -/
@[ext] structure Reel where
  tape : Hyper ℕ → 𝓡
  ni : NearlyInternal tape

instance : Model Reel (fun _ => ℕ → ℝ) where
  rel F p := ∀ u, Represents (fun i => F i (u i)) (p.tape (Hyper.mk u))
  sound' := by
    intro _ p q rp rq
    ext t
    obtain ⟨u, (rfl : Hyper.mk _ = _)⟩ := exists_represents t
    exact (rp u).eq (rq u)
  exists' p := by
    obtain ⟨F, h⟩ := p.ni
    exact ⟨F, fun u => h trivial rfl⟩

theorem reel_ni : NearlyInternal (uncurry Reel.tape) := by
  refine ⟨fun _ q => q.1 q.2, ?_⟩
  rintro u ⟨p, t⟩ _ ⟨h, (rfl : Hyper.mk _ = t)⟩
  exact h _

theorem sigma_reel : SigmaK (univ : Set Reel) := by
  -- Exhaust by arrays with a fixed polynomial budget (on representatives).
  let box (n : ℕ) i := {f : ℕ → ℝ | ∀ t, ‖f t‖ < scalePower n i}
  refine ⟨fun n => shadow (box n), fun n => ⟨_, ?_, rfl⟩, ?_⟩
  · intro F h
    have get (t : Hyper ℕ) : ∃ x : 𝓡, ∀ u, Hyper.mk u = t → Represents (fun i => F i (u i)) x := by
      obtain ⟨v, (rfl : Hyper.mk _ = _)⟩ := exists_represents t
      have : PolyGrowth (fun i => F i (v i)) :=
        polyGrowth_iff_le_scalePower.mpr ⟨n, h.mono (fun _ hi => (hi _).le)⟩
      obtain ⟨x : 𝓡, rx⟩ := (poly_iff_represents (X := 𝓡)).mp this
      exact ⟨x, fun u r => rx.congr ((Hyper.mk_eq.mp r.symm).mono (fun _ => congrArg _))⟩
    choose f g using get
    exact ⟨⟨f, F, fun _ _ _ r => g _ _ r⟩, fun u => g _ u rfl⟩
  · rw [eq_comm, eq_univ_iff_forall]
    intro p
    obtain ⟨F, r⟩ := exists_represents p
    obtain ⟨t, _, top⟩ := Hyper.kSet_univ.exists_max_norm univ_nonempty p.ni
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p.tape t‖
    refine mem_iUnion.mpr ⟨n, F, ?_, r⟩
    change Ev i, ∀ t, _
    nonstandard
    exact fun u => (r u).eventually_lt <| ((top _ trivial).trans_lt hn).trans
      ((lt_add_one _).trans_le (Real.add_one_le_exp _))

/-! ## Organizing the output families

Apply `Narrow.hearing` to each. Parameter spaces are bundled to prove the
requisite NI. Several families share common parameters: `Base` contains
the twist parameters, visit and a transverse point y.
-/

section
open MovingDomain

private abbrev Base := ((Hyper ℕ × Reel × 𝓡) × Mask) × ((Hyper ℕ × Hyper ℕ) × AsymptoticVector2)

private def domain (M : Memory) : Set Base :=
  let levels := {a | M.s.fits a}
  ((levels ×ˢ univ ×ˢ univ) ×ˢ univ) ×ˢ ((univ ×ˢ levels) ×ˢ univ)

private theorem base (M : Memory) : SigmaK (domain M) :=
  .prod (.prod (.prod (Asymptotic.SigmaK.fits _) (.prod sigma_reel .ambient))
    (.compact Hyper.kSet_univ))
    (.prod (.prod (.compact Hyper.kSet_univ) (Asymptotic.SigmaK.fits _)) .ambient)

namespace Base

private def μ (b : Base) := b.1.2
private def y (b : Base) := b.2.2
private def v (b : Base) : Visit := ⟨b.1.1.1, b.1.1.2.1.tape, b.1.1.2.2⟩
private def run (b : Base) (M : Memory) (z : 𝓡) : Visit :=
  b.v.turn (M.s.ripple b.2.1.1 b.2.1.2 z)

end Base

variable {M : Memory}

private theorem lineup {b : Base} (h : b ∈ domain M) :
    M.Lineup (radio (light M.s)) ⊤ (fun _ => b.μ) (b.run M) b.v.depth :=
  lineup_light (M := M) b.μ (v := b.v) h.1.1.1 b.1.1.2.1.ni _ h.2.1.2

private theorem family {I : Type} {I₀} [Model I I₀] {S : Set I}
    {b : I → Base} {z : I → 𝓡} (hb : NearlyInternalOn b S) (hz : NearlyInternalOn z S)
    (g : MapsTo b S (domain M)) : Visit.Family (fun i => (b i).run M (z i)) S where
  depth := hb.fst.fst.fst
  time := hb.fst.fst.snd.snd
  angle := by
    have proj : MapsTo Prod.fst (S ×ˢ (univ : Set (Hyper ℕ))) S := fun _ h => h.1
    have b' := hb.comp NearlyInternalOn.id.fst proj
    exact (reel_ni.after (b'.fst.fst.snd.fst.prod NearlyInternalOn.id.snd)).add
      (M.s.niOn_ripple b'.snd.fst.fst b'.snd.fst.snd (fun _ h => (g h.1).2.1.2)
        (hz.comp NearlyInternalOn.id.fst proj) NearlyInternalOn.id.snd)

private def panel (M : Memory) (room : Bool) (b : Base) (z) :=
  M.frame b.μ (b.run M z) room b.y

variable (hM : M.Good)
include hM

private theorem panel_ni (room) :
    NearlyInternalOn (uncurry (panel M room)) (domain M ×ˢ univ) :=
  hM.frame_ni NearlyInternalOn.id.fst.fst.snd
    (family NearlyInternalOn.id.fst NearlyInternalOn.id.snd (fun _ h => h.1)) (fun _ h => h.1.1.1.1)
    room NearlyInternalOn.id.fst.snd.snd

private theorem panels : Narrow M.s (fun U => ∀ room k l, ∀ b ∈ domain M,
    ChordBandR U (fun z => panel M room b z k l)) := by
  refine .many (fun room => .many (fun k => .many (fun l => ?_)))
  exact Narrow.hearing (base M) ((panel_ni hM _).entry _ _)
    (fun b h => ((lineup h).ride.tags hM).frame room b.y k l)

private theorem places : Narrow M.s (fun U => ∀ room k, ∀ b ∈ domain M,
    ChordBandR U (fun z => M.position b.μ (b.run M z) room b.y k)) := by
  refine .many (fun room => .many (fun k => ?_))
  refine Narrow.hearing (base M) ?_
    (fun b h => ((lineup h).ride.tags hM).pos room b.y k)
  have v := family (S := domain M ×ˢ univ) NearlyInternalOn.id.fst
    NearlyInternalOn.id.snd (fun _ h => h.1)
  have mark := mark_ni hM NearlyInternalOn.id.fst.fst.snd v
    (fun _ h => h.1.1.1.1) NearlyInternalOn.id.fst.snd.snd
  exact ((hM.backdrop.ni room).after (v.time.prod (NearlyInternalOn.mk3 mark (angle_ni v)))).apply k

/- For stress atoms, joint NI using nonzero frozen data tuples. -/
private def pins := {w ∈ (univ : Set (AsymptoticVector3 × 𝓡)) | w ≠ 0}

private theorem pegs : Narrow M.s (fun U => ∀ room, ∀ p ∈ domain M ×ˢ pins,
    ChordBandR U (fun z => Plummer.rad p.2.2 (panel M room p.1 z *ᵥ p.2.1))) := by
  apply Narrow.many
  intro room
  refine Narrow.hearing ((base M).prod (Asymptotic.SigmaK.punct SigmaK.ambient .id)) ?_ ?_
  · let S := (domain M ×ˢ pins) ×ˢ (univ : Set 𝓡)
    have proj : NearlyInternalOn (fun p => (p.1.1, p.2)) S :=
      NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd
    have hf := (panel_ni hM room).comp proj (fun _ h => ⟨h.1.1, trivial⟩)
    simp only [uncurry] at hf
    exact rad_ni hf NearlyInternalOn.id.fst.snd.fst NearlyInternalOn.id.fst.snd.snd
      (fun _ _ => axes_det hM ..) (fun _ h => h.1.2.2)
  · exact fun p h => ((lineup h.1).ride.tags hM).den room p.1.y _ _

private abbrev Deck := Base × Lens × Reel × AsymptoticVector2 × 𝓡

/-- Enlarged product domain for lens parameters. -/
private def teeth (M : Memory) : Set Lens :=
  {j | M.s.fits j} ×ˢ Icc 0 1 ×ˢ {1, M.P.U⁻¹, M.P.R⁻¹}

private def booth (M : Memory) (bro : Bool) : Set Deck :=
  domain M ×ˢ teeth M ×ˢ univ ×ˢ univ ×ˢ Icc (-M.P.span bro) (M.P.span bro)

omit hM in
private theorem booth_ok (M : Memory) (bro : Bool) : SigmaK (booth M bro) := by
  refine (base M).prod (.prod (.prod (Asymptotic.SigmaK.fits _) (.prod (.compact kSet_Icc) ?_))
    (.prod sigma_reel (.prod .ambient (.compact kSet_Icc))))
  simp only [← singleton_union]
  exact .compact (kSet_singleton.union (kSet_singleton.union kSet_singleton))

omit hM in
private theorem tooth {j} (h : j ∈ teeth M) : Lens.Fits (0, j.r, j.d) M.P false 0 :=
  ⟨le_rfl, h.2.1.1, h.2.1.2, fun lt => (lt_irrefl _ lt).elim, h.2.2, by simp⟩

private def scan (M : Memory) (bro obs src : Bool) (q : Deck) (z) :=
  M.kernel q.1.μ (q.1.run M z) bro obs src q.2.1 q.2.2.1.tape
    q.1.y q.2.2.2.1 q.2.2.2.2

private theorem scan_ni (bro obs src) :
    NearlyInternalOn (uncurry (scan M bro obs src)) (booth M bro ×ˢ univ) := by
  unfold uncurry scan
  refine hM.kernel_ni NearlyInternalOn.id.fst.fst.fst.snd
    (family NearlyInternalOn.id.fst.fst NearlyInternalOn.id.snd (fun _ h => h.1.1))
      (fun _ h => h.1.1.1.1.1)
    bro obs src NearlyInternalOn.id.fst.snd.fst
    (fun _ h => ⟨h.1.2.1.1, ((tooth h.1.2.1).d_pos hM.profile).ne'⟩)
    (reel_ni.after (NearlyInternalOn.id.fst.fst.snd.snd.fst.prod NearlyInternalOn.id.snd))
    NearlyInternalOn.id.fst.fst.snd.snd NearlyInternalOn.id.fst.snd.snd.snd.fst
      NearlyInternalOn.id.fst.snd.snd.snd.snd

private theorem scans : Narrow M.s (fun U => ∀ bro obs src k l, ∀ q ∈ booth M bro,
    ChordBandR U (fun z => scan M bro obs src q z k l)) := by
  refine .many (fun bro => .many (fun obs => .many (fun src =>
    .many (fun k => .many (fun l => ?_)))))
  refine Narrow.hearing (booth_ok M bro) ((scan_ni hM bro obs src).entry k l) ?_
  intro q h
  have hr := tooth h.2.1
  exact (lineup h.1).kernel_fit hM bro obs src (j := q.2.1) h.2.1.1
    hr.r_le (hr.d_norm hM.profile) q.2.2.1.ni
      (span_le hM (abs_le.mpr h.2.2.2.2)) q.1.y q.2.2.2.1 k l

private theorem samples : Narrow M.s (fun U =>
    ∀ μ, ∀ v : Visit, M.s.fits v.depth → NearlyInternal v.angle → ∀ l r, M.s.fits r →
      let f := fun z => v.turn (M.s.ripple l r z)
      M.Samples (radio U) (fun _ => μ) f) := by
  refine ((panels hM).and ((pegs hM).and ((places hM).and (scans hM)))).mp ?_
  rintro U ⟨panel, peg, place, scan⟩ μ v fit ni l r fr
  let b (y) : Base := (((v.depth, ⟨v.angle, ni⟩, v.time), μ), (l, r), y)
  have hb (y) : b y ∈ domain M := ⟨⟨⟨fit, trivial, trivial⟩, trivial⟩, ⟨trivial, fr⟩, trivial⟩
  refine {
    frame := fun room y k i => panel room k i (b y) (hb y)
    pos := fun room y k => place room k (b y) (hb y)
    den := ?_
    kernel := ?_
  }
  · intro room y w d
    by_cases e : (w, d) = 0
    · simp_rw [show w = 0 from congrArg Prod.fst e, Matrix.mulVec_zero]
      exact (radio U).const _
    exact peg room (b y, w, d) ⟨hb y, trivial, e⟩
  intro bro obs src j hf φ hp y h τ ht k i
  have hj := hf 0
  exact scan bro obs src k i (b y, j, ⟨φ, hp⟩, h, τ)
    ⟨hb y, ⟨fit.mono hj.le, ⟨hj.nonneg, hj.le_one⟩, hj.d_mem⟩,
      trivial, trivial, abs_le.mp ht⟩

theorem narrow : Narrow M.s (fun U => M.Sparse (radio U)) := by
  let phase j z := 2 * cpi * (M.s.len j * z)
  have hn : NearlyInternalOn (uncurry phase) ({j | M.s.fits j} ×ˢ univ) :=
    (NearlyInternalOn.const _).mul
      ((M.s.ni_len.comp NearlyInternalOn.id.fst (fun _ h => h.1)).mul NearlyInternalOn.id.snd)
  have cos := Narrow.hearing (s := M.s)
    (Asymptotic.SigmaK.fits M.s) (f := fun j z => ccos (phase j z))
    hn.ccos (fun _ h => trig_light h regular_ccos ccos_periodic cjet_ccos)
  have sin := Narrow.hearing (s := M.s)
    (Asymptotic.SigmaK.fits M.s) (f := fun j z => csin (phase j z))
    hn.csin (fun _ h => trig_light h regular_csin csin_periodic cjet_csin)
  refine ((samples hM).and (cos.and sin)).mp ?_
  rintro _ ⟨a, b, c⟩
  exact ⟨fun μ _ f n l _ g => a μ _ f n l _ g, fun h => b _ h, fun h => c _ h⟩

end

/-!
## A single subpower grid

Two saturation arguments. First, following the divisor-palette
method, avoid **all nonzero** light frequencies with a grid count of any
strictly positive budget. Then saturate to budget zero on the σ-K
spectrum.
-/

open Asymptotic.Hyper
open scoped Pointwise

private theorem cast_represents {n : Hyper ℕ} (pn : n.Poly) {w} (r : Hyper.mk w = n) :
    Represents (fun i => (w i : ℝ)) n.colNat := by
  subst n
  exact Hyper.projectsTo_mk.mp pn.moderate.represents

private theorem digit_length {s : Single} {t} (fit : s.fits t) :
    Represents (fun i => ((s.m.seq i ^ t.seq i : ℕ) : ℝ)) (s.len t) := by
  apply cast_represents fit.poly
  change (Hyper.mk s.m.seq).ipow (Hyper.mk t.seq) = _
  rw [Hyper.mk_seq, Hyper.mk_seq]

private theorem palette_ok {s : Single} {t} (fit : s.fits t) {a : ℝ} (ha : 0 ≤ a) :
    Quads.Sparse a (Quads.palette s.m.seq t.seq a) := by
  apply Quads.sparse_palette _ ha
  refine ⟨?_, ?_⟩
  · change Hyper.std 2 ≤ Hyper.mk s.m.seq
    rw [Hyper.mk_seq]
    exact s.m_big 2
  · simpa using (digit_length fit).poly

private abbrev Palette := RepresentativeSequence (Finset ℤ)
private abbrev Plan := List (ℕ × ℚ)

private def tint (s : Single) (j : ℕ → Hyper ℕ) (l : Plan) : Palette :=
  (l.map (fun p => Quads.palette s.m.seq (j p.1).seq p.2)).sum

variable {s : Single}

/-- Decomposition of a frequency (witness for `Paid`) gives containment
in one of countably many palettes with the same budget. -/
private theorem realize {j : ℕ → Hyper ℕ} (fit : ∀ n, s.fits (j n))
    (cover : {t | s.fits t} = ⋃ n, Iic (j n))
    {k q} (h : Paid s q k) :
    ∃ l, Quads.Sparse q (tint s j l) ∧ ∃ v, RepInt v k ∧ (Ev i, v i ∈ tint s j l i) := by
  induction h with
  | @digit t ft x int q pos band =>
    obtain ⟨u, ru⟩ := mem_cInt_iff.mp int
    obtain ⟨n, hn⟩ := mem_iUnion.mp (cover.subset ft)
    refine ⟨[(n, q)], ?_⟩
    simp only [tint, List.map_cons, List.map_nil, List.sum_singleton]
    let d i : ℤ := (s.m.seq i ^ t.seq i : ℕ)
    have rd : RepInt d (s.len t) := by
      simp only [d, RepInt, Int.cast_natCast]
      exact digit_length ft
    refine ⟨palette_ok (fit n) (by exact_mod_cast pos.le), _, rd.mul ru, ?_⟩
    have bd := ru.eventually_lt band
    have le : Ev i, t.seq i ≤ (j n).seq i := by
      change Hyper.mk t.seq ≤ Hyper.mk (j n).seq
      rwa [Hyper.mk_seq, Hyper.mk_seq]
    internal i
    rw [Pi.mul_apply, mul_comm]
    refine Quads.mem_palette (Finset.mem_Icc.mpr ?_) le
    rw [Real.norm_eq_abs] at bd
    exact_mod_cast abs_le.mp (bd.le.trans (Quads.le_cut _ _))
  | add _ _ ih jh =>
    obtain ⟨l, hl, u, ru, hu⟩ := ih
    obtain ⟨m, hm, v, rv, hv⟩ := jh
    refine ⟨l ++ m, ?_⟩
    have e : tint s j (l ++ m) = tint s j l + tint s j m := by simp [tint]
    rw [e, Rat.cast_add]
    refine ⟨hl.add hm, _, ru.add rv, ?_⟩
    internal i
    exact Finset.add_mem_add hu hv

private def Avoids (p : RepresentativeSequence ℕ) (S : Set 𝓡) : Prop :=
  ∀ k ∈ S, ∀ v, RepInt v k → Ev i, (p i : ℤ) ∣ v i → v i = 0

private theorem approx_grid (s : Single) {b : ℝ} (hb : 0 < b) :
    ∃ p : RepresentativeSequence ℕ, (Ev i, 0 < p i) ∧
      (fun i => (p i : ℝ)) ≼ scalePower b ∧ Avoids p (light s) := by
  obtain ⟨q, ha, hq⟩ := exists_rat_btwn hb
  have pos : 0 < q := by exact_mod_cast ha
  obtain ⟨j, fit, cover⟩ := s.covers_fits
  let cheap := {l : Plan // Quads.Sparse q (tint s j l)}
  obtain ⟨p, hp, gp, av⟩ := Quads.avoid_all (fun l : cheap => l.property) hq hb.le
  refine ⟨p, hp, gp, fun k hk v rv => ?_⟩
  obtain ⟨l, hl, u, ru, hu⟩ := realize fit cover (hk q pos)
  have hav := av ⟨l, hl⟩
  have e := (rv.eq_iff ru).mp rfl
  internal i [hu, hav, e]
  rw [e]
  exact fun d => of_not_not (fun h => hav _ hu h d)

private theorem avoids_compact {S : Set 𝓡} (h : KSet S) (ints : S ⊆ cInt) :
    NInternal (fun p => Avoids p S) := by
  obtain ⟨A, all, rfl⟩ := h
  let round (x : ℝ) := ⌊x + 1 / 2⌋
  refine ⟨fun i n => ∀ x ∈ A i, (n : ℤ) ∣ round x → round x = 0, fun p => ?_⟩
  constructor
  · intro av
    nonstandard
    intro u hu
    obtain ⟨k, r⟩ := all _ hu
    have hk : k ∈ shadow A := ⟨u, hu, r⟩
    have ha := av k hk _ (repInt_round r (ints hk))
    intro d
    internal i [ha, d]
    exact ha d
  · intro h k hk v rv
    obtain ⟨u, hu, r⟩ := hk
    have e := (rv.eq_iff (repInt_round r rv.mem)).mp rfl
    internal i
    rw [e]
    exact h _ hu

private theorem tiny_grid {S : Set 𝓡} (h : SigmaK S)
    (low : S ⊆ light s) :
    ∃ p, Avoids p S ∧ 1 ≤ Hyper.mk p ∧ (Hyper.mk p).Small := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨b, anti, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have pool : ∃ p : RepresentativeSequence ℕ, ∀ n, Avoids p (A n) ∧ (Ev i, 0 < p i) ∧
      (fun i => (p i : ℝ)) ≼ scalePower (b n) := by
    apply saturation
    · intro n
      refine (avoids_compact (hA n) (fun _ hk =>
        light_int (low (subset_iUnion A n hk)))).closed.and ?_
      ns_closed
    · intro n
      obtain ⟨p, hp, growth, av⟩ := approx_grid s (pos n)
      exact ⟨p, fun j le =>
        ⟨fun k hk => av k (low (subset_iUnion A j hk)),
          hp, growth.mono_scalePower (anti.antitone le)⟩⟩
  obtain ⟨p, hp⟩ := pool
  refine ⟨p, ?_, (hp 0).2.1, Hyper.slow_mk.mpr ?_⟩
  · intro k hk
    obtain ⟨n, hn⟩ := mem_iUnion.mp hk
    exact (hp n).1 k hn
  · rw [← scalePower_zero, growth_iff_le_scalePower]
    intro ε hε
    obtain ⟨n, hn⟩ := (zero.eventually (gt_mem_nhds hε)).exists
    exact growth_iff_le_scalePower.mp (hp n).2.2 ε hn

theorem grid {U : AddSubmonoid 𝓡} (h : SigmaK (U : Set 𝓡)) (low : U ≤ light s) :
    ∃ p : Hyper ℕ, p.Big ∧ p.Small ∧ Notch (radio U) p := by
  obtain ⟨p, av, pos, small⟩ := tiny_grid h low
  let q := Hyper.mk p * s.m
  have bq : q.Big := s.m_big.mono (le_mul_of_one_le_left s.m_big.pos.le pos)
  have sq : q.Small := small.mul s.m_small
  refine ⟨q, bq, sq, notch (fun k hk _ div => ?_)⟩
  obtain ⟨w, rw⟩ := mem_cInt_iff.mp div
  let v (i : ℕ) : ℤ := (p i * s.m.seq i : ℕ)
  have rv : RepInt v q.colNat := by
    simp only [RepInt, v, Int.cast_natCast]
    refine cast_represents sq.poly ?_
    change Hyper.mk p * Hyper.mk s.m.seq = q
    rw [Hyper.mk_seq]
  have ne := norm_pos_iff.mp (zero_lt_one.trans_le (sq.poly.one_le_norm_colNat bq.pos))
  have rm := rv.mul rw
  rw [mul_div_cancel₀ _ ne] at rm
  have ha := av k hk _ rm
  apply (rm.eq_iff RepInt.zero).mpr
  internal i
  apply ha
  simp [v, mul_assoc]

/-- The sparse law of `Defs`, with a non-aliasing subpower grid
(grid-invariants constant). -/
theorem Good.sparse {M : Memory} (hM : M.Good) :
    ∃ (sh : Shade 𝓡) (p : Hyper ℕ), p.Big ∧ p.Small ∧ Notch sh p ∧ M.Sparse sh := by
  obtain ⟨U, σ, h, s⟩ := (narrow hM).choose
  obtain ⟨_, b, v, n⟩ := grid σ h
  exact ⟨_, _, b, v, n, s⟩

end VorticityPreparation.LaunchDepth.Memory

end

end OAI.MathematicalPhysics.NavierStokes
