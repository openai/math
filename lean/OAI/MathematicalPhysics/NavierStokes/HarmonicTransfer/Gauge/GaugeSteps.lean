module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.SolutionsFromReducedData
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.Read.RecoveringActualEquations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.LayerPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Cylinder mechanics for the focusing and emitting stages

Finishes the verification of `Mechanics` (see also `Read/`). Here we
check properties like analytic dependence, regularity and periodicity
for the actual solutions, without using their differential equations.

## Analytic dependence and overlap agreement
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Gauge.Read

open Analysis.AsymptoticField Set ThroughLayer FiberEquations ExteriorPotential
open ContinuationToEmission
open scoped FastPack FastEnds
variable [Scale]

section

variable {s s' : Segment} {c : State s.tile} {c' : State s'.tile} {a a'} {times : Set 𝓡}

lemma height_small (v : c.Valid a) (b i) : ‖height s c b i‖ < 1 :=
  (strip_norm_le ..).trans_lt ((small v).trans_lt height_lt)

lemma height_eq (v : c.Valid a) (v' : c'.Valid a') (b i) (x x' : Lane)
    (h : trim s c.Y b i x = trim s' c'.Y b i x') :
    height s c b i x = height s' c' b i x' := by
  refine Cub.sq_inj ((TrigonometricField.norm_apply_le ..).trans_lt (height_small v ..))
    ((TrigonometricField.norm_apply_le ..).trans_lt (height_small v' ..)) ?_
  have e := congrArg (fun f => f b i x) (square v)
  have e' := congrArg (fun f => f b i x') (square v')
  simpa [h] using e.trans (Eq.trans (by simp [h]) e'.symm)

private lemma sync_trim {f : Volume s} {g : Volume s'}
    (h : ∀ b i, TrigonometricField.Sync times (f b i) (g b i)) :
    lanesSync s times s' (trim s f) (trim s' g) := by
  intro b i x hx hx' ht
  rw [trim_apply s _ b i hx, trim_apply s' _ b i hx']
  exact h b i _ ((plainQ_maps s).mapsTo hx) ((plainQ_maps s').mapsTo hx') ht

variable [Vacuum]

theorem sync [SliceAPI] {q : Side → TracePair s.tile} {q' : Side → TracePair s'.tile}
    (ht : IsOpen times) (v : c.Valid a) (v' : c'.Valid a') (h : State.Sync times c c')
    (ha : Base.Sync times a a') (hq : ∀ e, Packet.Sync times (q e).pot (q' e).pot) :
    StorySync s s' times (story s c a q) (story s' c' a' q') := by
  have t (j) := sync_trim (h.layer j)
  have p (e) : TrigonometricField.Sync times (rim s c a q e).p (rim s' c' a' q' e).p :=
    sync_play (h.wall.raw ha v.wall v'.wall ht e (hq e))
  constructor
  · exact Story.CellVar.all.mpr ⟨
      ⟨⟨fun b i => (t .u b i).sub (TrigonometricField.Sync.one.smul U), t .v, t .w⟩, t .m,
      fun b i x hx hx' hy => height_eq v v' b i x x (t .Y b i x hx hx' hy),
      fun b i => ((p .inner).liftF b i).add
        (sync_trim (TrigonometricField.Sync.mountF (h.g v v' ht)) b i)⟩,
      ⟨t .wx, t .wa⟩, t .wq, t .k⟩
  rintro (⟨e⟩ | ⟨e⟩) <;> rw [Story.base, Story.base, story_rim, story_rim]
  · have k := (Packet.Sync.ofNat 2).mul (h.wall.y ha e)
    have f := sync_play k
    rw [← rim_sq v q, ← rim_sq v' q'] at f
    intro x hx hx' hy
    exact Cub.sq_inj ((TrigonometricField.norm_apply_le ..).trans_lt
      ((rim_small v ..).trans_lt rim_lt))
      ((TrigonometricField.norm_apply_le ..).trans_lt ((rim_small v' ..).trans_lt rim_lt)) (by
        simpa using f x hx hx' hy)
  · exact p e

end

section

variable (s : Segment) {c : 𝓡 → State s.tile} {a : 𝓡 → Base s.tile}
  {q : 𝓡 → Side → TracePair s.tile}

private lemma disc_trim {f} (h : Disc f) : Disc (fun z => trim s (f z)) :=
  Disc.pi₂ fun b i => (h.apply₂ b i).cmap _

private lemma disc_height {R : Type} [NormedCommRing R]
    [NormedAlgebra 𝓒 R] [NormedAlgebra 𝓡 R]
    [NormOneClass R] [CompleteSpace R] [IsUltrametricDist R]
    {f : 𝓡 → R} (h : Disc f) (small : ∀ z, ‖z‖ < 1 → ‖2 * f z - 1‖ < 1) :
    Disc (fun z => Cub.sqrt (2 * f z) - 1) :=
  (Cub.disc_sqrt ((Disc.const 2).mul h) small).sub (.const 1)

theorem disc [Vacuum] [Global]
    (v : ∀ z, ‖z‖ < 1 → (c z).Valid (a z)) (h : Disc c) (ha : Disc a)
    (hq : ∀ e, Disc (fun z => (q z e).pot)) :
    Disc (fun z => story s (c z) (a z) (q z)) := by
  have F : Family (fun z => (c z).wall) a := ⟨h.fst, ha, fun z hz => (v z hz).wall⟩
  have rim (e) : Disc (fun z => rim s (c z) (a z) (q z) e) :=
    ((disc_height (F.y e) (fun z hz =>
      (two_y (v z hz) e).trans_lt rim_lt)).cmap (play s)).prodMk
      ((F.raw e (hq e)).cmap (play s))
  have layer : LayerDisc c := .of_field h.snd fun b i z hz =>
    ((v z hz).layer b i).trans_lt height_lt
  have t (j) : Disc (fun z => trim s ((c z).field j)) := disc_trim s (h.snd.apply j)
  have p : Disc (fun z => pressure s (c z) (a z) (q z)) :=
    ((rim .inner).snd.cmap (page s).lift).add (disc_trim s (layer.g.cmap mountF))
  have r : Disc (fun z => height s (c z)) :=
    disc_height (t .Y) (fun z hz => (two_Y (v z hz)).trans_lt height_lt)
  have u := ((t .u).sub (.const (U • 1))).prodMk ((t .v).prodMk (t .w))
  have f := u.prodMk ((t .m).prodMk (r.prodMk p))
  have w := ((t .wx).prodMk (t .wa)).prodMk ((t .wq).prodMk (t .k))
  exact (f.prodMk w).prodMk ((rim .inner).prodMk (rim .outer))

end

/-!
## Regularity
-/

variable {s : Segment} {c : State s.tile} {a : Base s.tile}

/-!
### Pressure increment

Check the conditions through the operations in `c.g`.
A grade is an estimate, together with reality and invariance
under a full turn. We count costs in powers of an ample unit; a
bounded number of additions and products, with a cost for each
derivative, keeps us within the required very coarse bound.
-/

private abbrev fee : ℝ := ‖ns 0.01‖

private structure Grade (f : StripFld s.tile) (n : ℕ) : Prop where
  size : ‖f‖ ≤ fee ^ n
  real : star f = f
  per : f.Periodic ((((0, 2 * cpi), 0), 0), 0)

namespace Grade

variable {f g : StripFld s.tile} {n m : ℕ}

private lemma mono (h : Grade f n) (le : n ≤ m) : Grade f m :=
  ⟨h.size.trans (pow_le_pow_right₀ (by tfast) le), h.real, h.per⟩

private lemma add (h : Grade f n) (k : Grade g m) : Grade (f + g) (max n m) where
  size := um_add (h.mono (le_max_left ..)).size (k.mono (le_max_right ..)).size
  real := by rw [star_add, h.real, k.real]
  per := h.per.add k.per

private lemma neg (h : Grade f n) : Grade (-f) n :=
  ⟨(norm_neg _).trans_le h.size, by rw [star_neg, h.real], h.per.neg⟩

private lemma sub (h : Grade f n) (k : Grade g m) : Grade (f - g) (max n m) :=
  sub_eq_add_neg f g ▸ h.add k.neg

private lemma mul (h : Grade f n) (k : Grade g m) : Grade (f * g) (n + m) where
  size := (norm_mul_le_of_le h.size k.size).trans_eq (pow_add ..).symm
  real := by rw [star_mul', h.real, k.real]
  per := h.per.mul k.per

private lemma square (h : Grade f n) : Grade (f ^ 2) (n + n) := sq f ▸ h.mul h

private lemma inv (h : Grade f n) (hb : ‖f - 1‖ < 1) : Grade (Ring.inverse f) 0 where
  size := (norm_inverse_le hb).trans_eq (pow_zero _).symm
  real := by rw [← Ring.inverse_star, h.real]
  per := by
    intro x hx hx'
    rw [TrigonometricField.inverse_apply (near_unit hb),
      TrigonometricField.inverse_apply (near_unit hb), h.per hx hx']

private lemma cap {v : QSite} (hv : ‖v‖ ≤ fee⁻¹) :
    v ∈ s.tile.physS.qSlab.cap := by
  simp only [Prod.norm_def, max_le_iff] at hv
  have a : fee⁻¹ ≤ ‖physK‖⁻¹ := by tfast
  exact ⟨⟨⟨⟨⟨hv.1.1.1.1.1.trans a, hv.1.1.1.1.2.trans a⟩, hv.1.1.1.2.trans a⟩,
    hv.1.1.2.trans a⟩, hv.1.2.trans (by tfast : _ ≤ Real.exp (-1e26))⟩,
    hv.2.trans (by tfast : _ ≤ ‖ns (-0.002)‖)⟩

private lemma pd (h : Grade f n) {v : QSite} (hv : ‖v‖ ≤ 1) :
    Grade (TrigonometricField.pd v f) (1 + n) where
  real := by rw [← TrigonometricField.pd_star, h.real]
  per := h.per.pd _
  size := by
    rw [pow_add, pow_one]
    refine (TrigonometricField.pd_bound_of_cap _ (cpowN_pos _).ne' (cap ?_) _).trans
      (mul_le_mul_of_nonneg_left h.size (norm_nonneg _))
    rw [norm_smul, norm_inv]
    exact mul_le_of_le_one_right (by positivity) hv

private lemma dx (h : Grade f n) : Grade (TrigonometricField.dz f) (1 + n) :=
  h.pd (by simp [Frame.ez, Prod.norm_def])

private lemma da (h : Grade f n) : Grade (Motion.da f) (1 + n) :=
  h.pd (by simp [Prod.norm_def])

private lemma dq (h : Grade f n) : Grade (Motion.dq f) (1 + n) :=
  h.pd (by simp [Prod.norm_def])

private lemma dt (h : Grade f n) : Grade (TrigonometricField.dt f) (1 + n) :=
  h.pd (by simp [Frame.et, Prod.norm_def])

private lemma layer (v : c.Valid a) (b i) (t : ∀ j, Grade (c.field j b i) 1) :
    Grade (c.g b i) 20 := by
  have D {f n} (h : Grade f n) : Grade ((c.motion b i).D f) (1 + (1 + n)) :=
    (((h.dt.add ((t .u).mul h.dx)).add ((t .v).mul h.da)).add ((t .w).mul h.dq)).mono (by omega)
  have L {f n} (h : Grade f n) : Grade (along (c.thread b i) f) (1 + (1 + n)) :=
    ((((t .wx).mul h.dx).add ((t .wa).mul h.da)).add ((t .wq).mul h.dq)).mono (by omega)
  have x := D (t .Y)
  have two : Grade (2 * c.Y b i) 1 := by
    rw [two_mul]; exact (t .Y).add (t .Y)
  have y := two.inv ((v.layer b i).trans_lt height_lt)
  have rr := (((D x).mul y).sub (x.mul y).square).sub (t .v).square
  have k := t .k
  have r := (L (t .Y)).mul y
  have f := (t .weight).mul (((L (k.mul r)).add (k.mul r.square)).sub (k.mul (t .wa).square))
  exact ((t .m).mul (rr.sub f)).neg.mono (by decide)

end Grade

private lemma field (ok : c.LayerOK) (j b i) :
    Grade (c.field j b i) 1 where
  real := ok.real ..
  size := (ok.size ..).trans (by tfast)
  per := ok.turns j b i

/-! ### Story -/

private abbrev Blessed (f : TrigonometricField s.flimsy.qSlab) :=
  star f = f ∧ ‖f‖ ≤ scalePowerNorm 1 ∧ f.Periodic (((0, 2 * cpi), 0), 0)

private lemma grade_trim {f : Volume s} {b i}
    (k : Grade (f b i) 20) : Blessed (trim s f b i) :=
  ⟨(TrigonometricField.pull_star _ _).symm.trans (congrArg _ k.real),
    (TrigonometricField.norm_pull_le ..).trans (k.size.trans (by tfast)),
    k.per.pull _ (by intros; exact map_add plainQ _ _)⟩

namespace Blessed

variable {f g : TrigonometricField s.flimsy.qSlab}

private lemma add (h : Blessed f) (k : Blessed g) : Blessed (f + g) :=
  ⟨by rw [star_add, h.1, k.1], um_add h.2.1 k.2.1, h.2.2.add k.2.2⟩

private lemma boost (h : Blessed f) : Blessed (f - U • 1) := by
  rw [sub_eq_add_neg]
  refine h.add ⟨by simp, ?_, fun _ _ _ => rfl⟩
  rw [norm_neg, norm_smul, norm_one, mul_one]
  tfast

private lemma mount {v : s.Bulk} (h : ∀ b i, Blessed (v b i)) (b i) :
    Blessed (mountF v b i) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : star v = v := funext fun _ => funext fun _ => (h ..).1
    change star (mountF v) b i = _
    rw [← mountF_star, e]
  · exact TrigonometricField.norm_le fun x hx => point_mountF v hx.1.1
      (fun _ _ _ _ _ _ => (TrigonometricField.norm_apply_le ..).trans (h ..).2.1) b i hx.1.2 hx.2
  · rintro ⟨⟨x, y⟩, q⟩ hx hx'
    let δ : Face := (0, 2 * cpi)
    have g : OverCell.EqF (x + δ) x v v := by
      intro d j z hz a ha
      have eq := (h d j).2.2 (x := ((x, z), a)) ⟨⟨hx.1.1, hz⟩, ha⟩
      simp only [Prod.mk_add_mk, add_zero] at eq
      exact eq ⟨⟨hx'.1.1, hz⟩, ha⟩
    simp only [Prod.mk_add_mk, add_zero]
    exact g.mountF hx'.1.1 hx.1.1 b i y hx.1.2 q hx.2

end Blessed

private abbrev Nice (f : s.Ground) :=
  star f = f ∧ ‖f‖ ≤ scalePowerNorm 1 ∧ TrigonometricField.Trig Face.ea f

private lemma lift {f} (h : Nice (s := s) f) (b i) :
    Blessed ((page s).lift f b i) := by
  change Blessed (liftF f b i)
  rw [liftF_apply]
  refine ⟨?_, (TrigonometricField.norm_pull_le .fst _).trans
    ((TrigonometricField.norm_pull_le .fst _).trans h.2.1), ?_⟩
  · unfold TrigonometricField.fst
    rw [← TrigonometricField.pull_star, ← TrigonometricField.pull_star, h.1]
  · refine (TrigonometricField.Periodic.fst (TrigonometricField.Periodic.fst ?_ _) _)
    exact h.2.2.turn (by simp [Face.ea])

private lemma trig (f : Sheet s.tile) : TrigonometricField.Trig Face.ea (play s f) :=
  (Deck.play_trig (v := plain Face.ea) s.tile.deckS rfl rfl rfl f).pull (plain_maps s)
    (by intros; rw [map_add, map_smul])

private lemma real_height {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X} {f : TrigonometricField a}
    (hf : ‖f‖ < 1) (h : star ((1 + f) ^ 2) = (1 + f) ^ 2) :
    star f = f := by
  rw [star_pow, star_add, star_one] at h
  exact Cub.sq_inj ((norm_star _).trans_lt hf) hf h

variable {q : Side → TracePair s.tile} [Vacuum]

private lemma rimH (v : c.Valid a) (ask : Ask s c.wall a) (e) : Nice (rim s c a q e).h := by
  have lt := (rim_small v q e).trans_lt rim_lt
  refine ⟨real_height lt ?_, lt.le.trans (by tfast), trig _⟩
  rw [rim_sq v, ← play_star, two_mul, star_add, (ask.y e).real]

private lemma rimP (ask : Ask s c.wall a) (e) (r : star (q e).pot = (q e).pot)
    (b : ‖(q e).pot‖ ≤ cost 10) : Nice (rim s c a q e).p := by
  let f := (q e).pot + c.wall.rise a e
  have real : star f = f := by rw [star_add, r, (ask.rise e).real]
  have size : ‖f‖ ≤ cost 10 :=
    um_add b ((ask.rise e).bound.trans (by tfast))
  have k := ask.bern e
  change Nice (play s (-(Packet.dt f + U • Packet.dz f) + c.wall.bern a e))
  refine ⟨?_, (norm_play ..).trans ?_, trig _⟩
  · rw [← play_star, star_add, k.real, star_neg, star_add, star_smul, star_trivial U,
      ← Packet.pd_star, ← Packet.pd_star, real]
  · refine um_add ?_ (k.bound.trans (by tfast))
    rw [norm_neg]
    refine um_add ?_ ?_
    · exact (Packet.dt_bound f).trans
        ((mul_le_mul_of_nonneg_left size (norm_nonneg _)).trans (by tfast))
    · rw [norm_smul]
      have t := (Packet.dz_bound f).trans (mul_le_mul_of_nonneg_left size (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans (by tfast)

theorem regular (v : c.Valid a) (ok : c.LayerOK) (ask : Ask s c.wall a)
    (r : ∀ e, star (q e).pot = (q e).pot) (size : ∀ e, ‖(q e).pot‖ ≤ cost 10) :
    Regular s (story s c a q) := by
  have t (j b i) : Blessed (trim s (c.field j) b i) :=
    grade_trim ((field ok j b i).mono (by decide))
  have p (e) := rimP ask e (r e) (size e)
  refine ⟨fun b i => (t .u b i).boost, t .v, t .w, t .m, ?_, ?_, t .wx, t .wa, t .wq, t .k, ?_, ?_⟩
  · intro b i
    change Blessed (height s c b i)
    have k : Blessed (trim s c.Y b i) := t .Y b i
    have lt := height_small v b i
    refine ⟨real_height lt ?_, lt.le.trans (by tfast), fun _ hx hx' =>
      height_eq v v b i _ _ (k.2.2 hx hx')⟩
    have e := congrFun (congrFun (square v) b) i
    rw [two_mul] at e
    simp only [Pi.pow_apply, Pi.add_apply, Pi.one_apply] at e
    rw [e, star_add, k.1]
  · intro b i
    change Blessed (pressure s c a q b i)
    rw [pressure, trim_mount]
    exact (lift (p .inner) b i).add (Blessed.mount (fun d j => grade_trim
      (Grade.layer v d j (fun _ => field ok _ d j))) b i)
  · intro e; rw [story_rim]; exact rimH v ask e
  · intro e; rw [story_rim]; exact p e

/-!
## Estimating the played displacement

Retain jets of the packet estimate through play and square root.
Far out we can use low-label rates: high labels vanish there.
-/

open Filter Topology

section
omit [Vacuum]

private theorem playjet {p : Sheet s.tile} {x : Face} (hx : x ∈ s.flimsy.dom)
    {P Q} (hp : MapsTo Prod.fst P Q) (hθ : ∀ v ∈ P, ‖v.2‖ ≤ 1)
    (h : ∀ i, JetBound Q (p i) x.1 ‖p‖) :
    JetBound P (play s p) x ‖p‖ := by
  have j : JetBound (plain '' P) (s.tile.deckS.play p) (plain x) ‖p‖ := by
    refine s.tile.deckS.playJet (x := plain x) (D' := Q) ?_ ?_ ?_ ⟨hx, trivial⟩ h
    · rintro _ ⟨v, hv, rfl⟩; exact hp hv
    · rintro _ ⟨v, hv, rfl⟩; exact hθ v hv
    · rintro _ ⟨v, hv, rfl⟩; change ‖(0 : 𝓡)‖ ≤ 1; simp
  refine (j.comp_linear plain (mapsTo_image ..)).congr ?_
  filter_upwards [s.flimsy.isOpen.mem_nhds hx] with y hy
  exact TrigonometricField.pull_apply (plain_maps s) _ hy

private theorem cap (p : Sheet s.tile) (x) (hx : x ∈ s.skin.dom) :
    JetBound s.skin.cap (play s p) x ‖p‖ :=
  playjet hx (Q := s.slab.cap) (fun _ h => h.1)
    (fun v h => (show ‖v.2‖ ≤ ‖K‖⁻¹ from h.2).trans (by tfast))
    (fun _ => (TrigonometricField.jet _ hx.1).mono (Pack.norm_apply_le ..))

private theorem off {p : Sheet s.tile} {A} (h : Sig s p A)
    (x) (hx : x ∈ s.skin.dom) (hz : scalePowerNorm 0.09 ≤ ‖x.1.2‖) :
    JetBound (offDirs s x) (play s p) x ‖p‖ := by
  refine playjet hx (Q := s.directions x.1) (fun _ h => h.1) (fun _ h => h.2) ?_
  intro i
  by_cases hi : Label.low i
  · exact (Segment.jet (h.time hi) (h.space hi) hx.1).mono (Pack.norm_apply_le ..)
  · exact ((JetBound.const 0).mono (norm_zero.trans_le (norm_nonneg _))).congr
      (h.high_germ hi hx.1 hz)

end

lemma rim_jet (v : c.Valid a) (h : Ask s c.wall a)
    (q) (e) (x) (hx : x ∈ s.skin.dom) :
    JetBound s.skin.cap (rim s c a q e).h x (Real.exp (-0.30)) ∧
    (scalePowerNorm 0.09 ≤ ‖x.1.2‖ → JetBound (offDirs s x)
      (rim s c a q e).h x (Real.exp (-0.30))) := by
  refine ⟨(cap _ x hx).mono (rad_sub_one v e), fun hz => ?_⟩
  have m := (Real.exp_pos (-0.30)).le
  have y := (h.y e).toSig
  have j := (off (by rw [two_mul]; exact (y.add y).sub Sig.one) x hx hz).mono (two_y v e)
  refine Cub.sqrt_induction (P := fun g => JetBound (offDirs s x) (play s g) x _)
    ((two_y v e).trans_lt rim_lt) ?_ ?_ fun g k => ?_
  · exact (IsTest.jet (show x ∈ s.flimsy.dom from hx) _ m).closed.preimage (play s).continuous
  · rw [map_zero]
    exact (JetBound.const 0).mono (norm_zero.trans_le m)
  · rw [Cub.half, ← Algebra.smul_def, map_smul, map_sub, play_mul]
    exact ((JetBound.const (2⁻¹ : 𝓒)).mul (j.sub (k.mul k))).mono (by
      rw [norm_inv, norm_ofNat_col, inv_one, one_mul]
      exact max_le le_rfl (mul_le_of_le_one_left m rim_lt.le))

end HarmonicTransfer.Gauge.Read

open NavierStokes Analysis.AsymptoticField

namespace HarmonicTransfer.Gauge

public theorem mechanicsStep [FiberEquations.PagesTheory] :
    WStep (ExteriorPotential.Global ExteriorPotential.SliceAPI) (: Mechanics) := by
  filter_upwards with p
  intros
  exact {
    surface_Z := Read.surface_Z
    small := Read.small
    rad_sq := Read.rad_sq
    forward := fun bg => Read.forward bg
    converse := fun bg kn => Read.converse bg kn
    regular := Read.regular
    sync := Read.sync
    disc := fun s => Read.disc s
    rim_jet := Read.rim_jet
  }

end HarmonicTransfer.Gauge

end

end OAI.MathematicalPhysics.NavierStokes
