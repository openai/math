module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Processor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Moves
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismEval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismVision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.PRSControlTables

/-!
# Rebasing the seam, and assembly for launch procedures

This file implements the history comparisons and mounting of the
seam through rebase, including transfer of the sensor control. Taking
the two stages for granted, the only geometric data we assume in
addition to `Inherits` are in `Link`.

For the analysis of aligned histories we take the *difference*
of constraints; by alignment this is a difference of **wave-free**
constraints on the common exterior. We trim the arguments of
the fiber map accordingly (in particular, there is no need to
compare phases). This gives both a negligible jet estimate on
the differences, by layers with a negligible weight, and an
exact rule for the gauge correction.

Online supplies the geometric and cost prerequisites of the history
procedures. This includes checking that there is room at sensor readings,
and that the gauge fiber analysis sees a level-one reference geometry even
when the carrier gradient is merely of sub-power size.

We provide `ProcessorAPI` and `RestoreAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg Filter Optic Stab.Laser Stab.Laser.GlobalK Ultra WJ
open Render (rj1)
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Fiber.Quick

sb_fix_matrix

local notation "X4" => V 4

open Fiber

section
open House.Brick

/-! ## Muffling -/

variable {w a : Theater} {n : ℕ}

attribute [mk_iff soft_iff] Soft

lemma plateau_near (w : Theater) (n : ℕ) (v : Hy Film) :
    Plateau fun u : Hy Film => EchoNear w n u v := by
  simp only [EchoNear, soft_iff]
  refine Plateau.and ((plateau_charge w (w.scale.a ^ evenUp n)).pull
    (fun u : Film => u.j - v.j)) (Plateau.all ?_)
  refine Plateau.ev_imp (fun z : Film × X4 => z.2 ∈ Range w) ?_
  exact Plateau.sub_bound w.scale
    (fun z : Film × X4 => ‖(tone w.site z.1 - tone w.site v) z.2‖)
    (fun _ => w.scale.a ^ evenUp n)

lemma range_here {x : Hy X4} (hx : Ev (x ∈ Range w)) : Here w x := by
  filter_upwards [hx, w.scale.a_pos] with _ hx hp
  rcases hx with ⟨b, y, _, e, h⟩
  rw [e]
  exact h _ (Metric.mem_closedBall_self hp.le)

lemma priced {A : Hy ℝ} (w : Theater) (x : Hy X4) :
    A * w.site.weight Ask.run.z x ≲[w.scale.sub] A := by
  refine Budget.Bound.of_ev_eq ?_
  filter_upwards [unit_run.one w x] with _ e using by rw [e, mul_one]

lemma even_j {f : Hy (Duo Film)} (h : ShiftFilm w .run n f)
    (hz : Ev ((f false).j 0 = 0)) :
    Charge w (w.scale.a ^ evenUp n) (f false).j :=
  let g := fun x hx => (h.slow.j false x hx).mono (priced ..)
  Charge.of_cj (all_cd hz g) g

abbrev Record (w : Theater) (u : Hist Film) : Prop :=
  Spool w .run 0 (twice u)

def stillShot (s : Site) (n : ℕ) (u : ℝ → Film) (ℓ : ℝ) : RollCmd :=
  coeff s Ask.run.cue n 0 u ℓ

lemma ch_twice (u : ℝ → Film) (i : Bool) : ch (twice u) i = u := rfl

namespace Record

variable {u v : Hist Film}

lemma lower [Bank.API] (hu : Record w u) (hv : Record w v)
    (h : Shift w .run n (twice (u-v))) :
    Ev (∀ k, k < n → ∀ ℓ,
      Same w.site (stillShot w.site k u ℓ) (stillShot w.site k v ℓ)) := by
  filter_upwards [hu.access, hu.loaded_ch false, hv.loaded_ch false, offset h false]
    with _ a hu hv h k hk
  exact coeff_same a.toClear _ Loaded.zero hu hv h hk

lemma puncture_shift {f : Hist (Duo Film)} (h : Shift w .run n (@f)) :
    Ev (∀ b, (f b false).j 0 = 0) := by
  induction h with
  | zero => exact .of_forall fun _ => rfl
  | mono _ _ r =>
    filter_upwards [r.j.puncture] with _ h b
    simp only [Pi.smul_apply, map_smul, h, smul_zero]
  | add _ _ i j =>
    filter_upwards [i, j] with _ i j b
    simp only [Pi.add_apply, map_add, i, j, add_zero]
  | congr _ e i => exact (e.and i).mono fun ⟨e, i⟩ => by simpa only [← e]

lemma near [Bank.API] [EvalAPI] (hu : Record w u) (hv : Record w v)
    (h : Shift w .run n (twice (u-v))) :
    EchoNear w n (u w.scale.a) (v w.scale.a) := by
  constructor
  · exact even_j (h.eval hu.open_ext) ((puncture_shift h).mono fun h => h _)
  · have t : Cost w (w.scale.a ^ evenUp n)
        (tone w.site (u w.scale.a) - tone w.site (v w.scale.a)) := by
      refine ((hu.evenRem false n).sub (hv.evenRem false n)).congr hu.toBooth ?_
      filter_upwards [hu.lower hv h] with _ e _ hx
      simp only [Pi.sub_apply, ch_twice]
      rw [meanPreview_congr e _ hx, sub_sub_sub_cancel_right]
      rfl
    exact fun _ hx => (t _ (range_here hx)).value

end Record

/-! ## Dry difference -/

section

variable {s t : Site} {x : X4} {u v : Film}

/-- Reduced input; no wave or phase. -/
def dry (s : Site) (u : Film) (x : X4) : Stack :=
  (Fiber.flat (base s x), 0, slow 0 (rj1 u.g x) 0 (u.β x))

def monoShot (s : Site) (u : Film) (x : X4) : X4 :=
  effect false (dry s u x)

lemma dry_reel (s : Site) (p : ℝ) (z : X4 × ℝ) (hv : u.v =ᶠ[𝓝 z] 0) :
    reel s p u z = monoShot s u z.1 := by
  have e : (fun y => u.v (y, z.2)) =ᶠ[𝓝 z.1] 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hv
  have d : dTheta u.v z = 0 := by rw [dTheta, hv.fderiv_eq, fderiv_zero]; rfl
  rw [reel, monoShot, dry, effect, front, rj1_congr e, rj1_zero, d, ← slow]
  simp only [constraint, jet_slow]
  rfl

lemma cell_germ (h : s.g =ᶠ[𝓝 x] t.g) : s.mint.cell =ᶠ[𝓝 x] t.mint.cell :=
  h.mono fun y e => congrArg (Bank.init (Bank.braid y)) e

lemma monoShot_congr (hg : s.g =ᶠ[𝓝 x] t.g) (hd : s.T x = t.T x)
    (hu : u.g =ᶠ[𝓝 x] v.g) (hb : u.β x = v.β x) :
    monoShot s u x = monoShot t v x := by
  simp only [monoShot, dry, Fiber.flat, base, rj1_congr (cell_germ hg), rj1_congr hu, hb,
    show s.mint.d x = t.mint.d x from hd]

lemma monoShot_add (s : Site) (hu : u.g =ᶠ[𝓝 x] v.g)
    {d : X4} (hb : u.β x = v.β x + d) :
    monoShot s u x = monoShot s v x + d := by
  simp only [monoShot, dry, effect, constraint, jet_slow, rj1_congr hu]
  simp only [slow, hb, add_assoc]

lemma reel_congr (p θ : ℝ) (hg : s.g =ᶠ[𝓝 x] t.g) (hd : s.T x = t.T x)
    (hc : s.carrier =ᶠ[𝓝 x] t.carrier)
    (h : ∀ᶠ y in 𝓝 x, u.g y = v.g y ∧ u.β y = v.β y ∧ u.p y = v.p y ∧
      ∀ t, u.v (y, t) = v.v (y, t)) :
    reel s p u (x, θ) = reel t p v (x, θ) := by
  have e := front_match (u := u) (v := v) p 1 0 (by norm_num)
    (h.mono fun _ ⟨a, b, c, d⟩ => by simpa only [one_smul, add_zero] using And.intro a ⟨c, b, d⟩) θ
  simp only [one_smul, add_zero] at e
  simp only [reel, base, e, rj1_congr (cell_germ hg), rj1_congr hc,
    show s.mint.d x = t.mint.d x from hd]

end

def Sync (s t : Site) (u v : ℝ → Film) : Prop :=
  ∀ x ∈ s.exterior, ∀ θ b,
    reel s (b^4) (u b) (x, θ) - reel t (b^4) (v b) (x, θ) =
      monoShot s (u b) x - monoShot t (v b) x

lemma Align.sync {u v : Hist Film} (h : Align w a u v) :
    Ev (Sync w.site a.site u v) := by
  filter_upwards [h.split] with _ p x hx θ b
  rcases p x hx with q|m
  · rw [dry_reel, dry_reel]
    · exact (continuousAt_fst.eventually q).mono fun _ h => (h b _).1
    · exact (continuousAt_fst.eventually q).mono fun _ h => (h b _).2
  · have g := m.mono fun _ h => h.1
    have d := m.self_of_nhds.2.1
    have f := m.mono fun _ h => h.2.2.2 b
    rw [reel_congr _ _ g d (m.mono fun _ h => h.2.2.1) f,
      monoShot_congr g d (f.mono fun _ h => h.1) f.self_of_nhds.2.1, sub_self, sub_self]

/-! ## Exact correction -/

def splice (s t : Site) (n : ℕ) (u v : ℝ → Film) (ℓ : ℝ) : Cmd :=
  -crop (xMean (stillShot s n u ℓ - stillShot t n v ℓ))

section

variable {s t : Site} {u v : ℝ → Film} {x : X4}

lemma splice_eq (ℓ : ℝ) :
    splice s t n u v ℓ =
      seed s Ask.run.cue n 0 (twice u) ℓ false - seed t Ask.run.cue n 0 (twice v) ℓ false := by
  funext y
  simp only [splice, map_sub, Pi.neg_apply, Pi.sub_apply, crop, smul_sub, seed,
    ch_twice, stillShot, meanFrame, neg_sub', neg_sub_neg]

lemma splice_off (hx : x ∉ sides) (ℓ : ℝ) : splice s t n u v ℓ x = 0 := by
  rw [splice, Pi.neg_apply, crop, mask_zero hx, zero_smul, neg_zero]

lemma splice_odd
    (hu : Steady s Ask.run.cue n 0 u) (hv : Steady t Ask.run.cue n 0 v)
    (hs : sides ⊆ s.exterior) (ht : sides ⊆ t.exterior)
    (hn : Odd n) : splice s t n u v = 0 := by
  funext ℓ x
  by_cases hx : x ∈ sides
  · simp only [splice_eq, seed, ch_twice, Pi.sub_apply, Pi.neg_apply, crop,
      hu.odd hn ℓ (hs hx), hv.odd hn ℓ (ht hx), sub_self, Pi.zero_apply]
  · exact splice_off hx _

namespace Sync

variable (h : Sync s t u v)
include h

lemma frame (hx : x ∈ s.exterior) (θ : ℝ) (n : ℕ) (ℓ : ℝ) :
    stillShot s n u ℓ (x, θ) - stillShot t n v ℓ (x, θ) =
      cf n (fun b => monoShot s (u b) x - monoShot t (v b) x) ℓ := by
  rw [← funext (h x hx θ), cf_sub]
  rfl

lemma splice_apply (hx : x ∈ s.exterior) (θ : ℝ) (n : ℕ) (ℓ : ℝ) :
    splice s t n u v ℓ x =
      -(mask x • (stillShot s n u ℓ (x, θ) - stillShot t n v ℓ (x, θ))) := by
  rw [splice, Pi.neg_apply, crop, h.frame hx θ, xMean_const (fun θ => h.frame hx θ n ℓ)]

lemma poly {d e : ℕ}
    (hu : Fits s Ask.run.cue n 0 (twice u) d) (hv : Fits t Ask.run.cue n 0 (twice v) e)
    (hs : sides ⊆ s.exterior) (ht : sides ⊆ t.exterior) :
    P1 (max d e) (splice s t n u v) := by
  refine P1.pi fun x => ?_
  by_cases hx : x ∈ sides
  · simp only [h.splice_apply (hs hx) 0 n]
    exact ((((hu false x (hs hx) 0).mono (le_max_left d e)).sub
      ((hv false x (ht hx) 0).mono (le_max_right d e))).const_smul _).neg
  · exact P1.zero.congr fun _ => (splice_off hx _).symm

lemma matched (hs : sides ⊆ s.exterior)
    (e : ∀ᶠ y in 𝓝 x, s.g y = t.g y ∧ s.T y = t.T y ∧
      ∀ b, (u b).g y = (v b).g y ∧ (u b).β y = (v b).β y) (ℓ : ℝ) :
    splice s t n u v ℓ x = 0 := by
  by_cases hx : x ∈ sides
  · have g := e.mono fun _ h => h.1
    have d := e.self_of_nhds.2.1
    have m (b : ℝ) := monoShot_congr g d (e.mono fun _ h => (h.2.2 b).1)
      (e.self_of_nhds.2.2 b).2
    simp only [h.splice_apply (hs hx) 0 n, h.frame (hs hx), m, sub_self, cf_zero,
      smul_zero, neg_zero]
  · exact splice_off hx ℓ

lemma update {d : ℕ} {u' : ℝ → Film} (h' : Sync s t u' v)
    (p : P1 d (splice s t n u v))
    (hg : ∀ b, (u' b).g =ᶠ[𝓝 x] (u b).g)
    (hb : ∀ b, (u' b).β x = (u b).β x + b ^ n • splice s t n u v (Real.log b) x)
    (hx : x ∈ s.exterior) (hm : mask x = 1) (ℓ θ : ℝ) :
    stillShot s n u' ℓ (x, θ) = stillShot t n v ℓ (x, θ) := by
  rw [← sub_eq_zero, h'.frame hx]
  simp only [monoShot_add _ (hg _) (hb _), add_sub_right_comm, cf_add,
    cf_monomial n (p.apply x)]
  rw [← h.frame hx θ, h.splice_apply hx θ, hm, one_smul, add_neg_cancel]

end Sync

end

/-! ## Layer estimates -/

noncomputable def trim : Front →L[ℝ] Front where
  toFun z := slow 0 z.1.2.1 0 z.2.2.2
  map_add' x y := by simp only [slow, Prod.mk_add_mk, add_zero]; rfl
  map_smul' t x := by rw [scale_slow, smul_zero, smul_zero]; rfl
  cont := by unfold slow; fun_prop

lemma gentle_flat {B : Budget} {d : Hy Fiber.Base} (h : Gentle B d) :
    Gentle B (Fiber.flat d) :=
  ⟨h.le, bpair (bfst h.norm) (bpair (bfst (bsnd h.norm)) (.const _)), h.ref⟩

variable {x : Hy X4} {u v : Hist Film}

lemma Record.dry {σ : Scale} (h : Record w u) (hs : σ.sub = w.scale.sub) (hx : Here w x) :
    Sprout σ x (fun y => (Fiber.flat (base w.site y), 0))
      (fun b z => dry w.site (u b) z.1) := by
  refine (Stem.of_static ?_).prodMk ((Stem.of_layers Layers.zero).prodMk (Stem.of_layers ?_))
  · rw [hs]
    exact (h.cj hx).fst.prodMk ((h.cj hx).snd.fst.prodMk JAt.zero)
  · refine ((h.rolls_feed hs unit_run h.active hx false).clm trim).congr ?_
    filter_upwards [h.nbhd hx, h.loaded_ch false] with _ hx p
    filter_upwards [(blow x).eventually hx] with y hy θ b
    exact congrArg trim (p.sharp (z := (_, θ)) hy b).feed_eq

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fleck_cd {f : Hy (X4 → E)} (h : Fleck w f) : Ev (IsCd ∞ f) :=
  all_cd (h.1.mono And.right) fun _ hx => h.2 _ hx 0

lemma fleck_charge {f : Hy (X4 → E)} (h : Fleck w f) (k : ℕ) : Charge w (w.scale.a ^ k) f :=
  Charge.of_cj (fleck_cd h) fun _ hx => h.2 _ hx k

variable {f : Hist (X4 → E)}

lemma rolls_tail (h : Tail w n (@f)) (k : ℕ) (L : X4 → (X4 → E) →ₗ[ℝ] F)
    (hl : ∀ g : Hy (X4 → E), Fleck w g → CJ w.scale.sub (w.scale.a ^ k) (fun y => L y g) x) :
    Rolls w.scale x (w.scale.a ^ k) 0 (fun b z => L z.1 (f b)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Layers.zero
  | @mon m _ _ _ _ hp g hf =>
    simp only [map_smul]
    refine (Layers.monomial hp ⟨0, ?_⟩ (hl _ hf).fast).mono (Nat.zero_le m)
    filter_upwards with _
    exact .of_forall fun y => .const (L (rad x • y) g)
  | add _ _ i j =>
    simp only [Pi.add_apply, map_add]
    exact i.add j
  | congr _ e i =>
    exact i.change (e.mono fun e => .of_forall fun _ _ _ => by simp only [e])

lemma rolls_jet (h : Tail w n f) (hx : Ev (x ≠ 0)) (k : ℕ) :
    Rolls w.scale x (w.scale.a ^ k) 0 (fun b z => xJet z.1 (f b)) := by
  refine rolls_tail h _ _ fun _ hg => cj_xJet (hg.2 _ hx k) hx ?_
  filter_upwards [hx, fleck_cd hg] with _ hx hg
  exact (eventually_ne_nhds hx).mono fun _ hy => (hg.contDiffAt hy).differentiableAt (by decide)

lemma rolls_field (h : Tail w n f) (hx : Ev (x ≠ 0)) (k : ℕ) :
    Rolls w.scale x (w.scale.a ^ k) 0 (fun b z => f b z.1) :=
  rolls_tail h k (fun y => LinearMap.proj y) fun _ hg => hg.2 _ hx k

end

/-! ## Aligned records -/

structure Link (w a : Theater) (side : Bool) : Prop where
  edge : Stage w
  left : Stage a
  inherits : w.Inherits a side
  ext : Ev (w.site.exterior ⊆ a.site.exterior)
  range : Ev (∀ b, w.box.footprint b ⊆ Range a)
  tiles : Ev (∀ x ∈ w.site.tiles, x ∉ sides)
  base {x : Hy X4} : Here w x → ∀ k : ℕ, CJ w.scale.sub (w.scale.a ^ k)
    (fun y => Fiber.flat (Fiber.base w.site y) - Fiber.flat (Fiber.base a.site y)) x

structure Aligned (w a : Theater) (side : Bool) (u v : Hist Film) : Prop
    extends Link w a side where
  current : Record w u
  old : Record a v
  align : Align w a u v

variable {side : Bool}

lemma Link.here (h : Link w a side) (hx : Here w x) : Here a x :=
  (h.ext.and hx).mono fun ⟨e, hx⟩ => e hx

namespace Aligned

variable (h : Aligned w a side u v)
include h

lemma jet (hx : Here w x) (k : ℕ) :
    Rolls w.scale x (w.scale.a ^ k) 0
      (fun b z => rj1 (u b).g z.1 - rj1 (v b).g z.1) := by
  refine (rolls_jet h.align.g (h.edge.nz hx) k).change ?_
  filter_upwards [h.edge.nbhd hx, h.ext, h.current.loaded_ch false,
    h.old.loaded_ch false] with _ hx e f g
  rw [ch_twice] at f g
  filter_upwards [hx] with y hy θ b
  rw [map_sub, xJet_eq (f.sharp (z := (y, θ)) hy b).g, xJet_eq (g.sharp (z := (y, θ)) (e hy) b).g]

lemma layer (hx : Here w x) (k : ℕ) :
    Rolls w.scale x (w.scale.a ^ k) 0
      (fun b z => dry w.site (u b) z.1 - dry a.site (v b) z.1) := by
  simp only [dry, slow, Prod.mk_sub_mk, sub_self]
  exact (Layers.static (h.base hx k)).prodMk (Layers.zero.prodMk
    ((Layers.zero.prodMk ((h.jet hx k).prodMk Layers.zero)).prodMk
      (Layers.zero.prodMk (Layers.zero.prodMk (rolls_field h.align.β (h.edge.nz hx) k)))))

variable [Bank.API]

lemma rolls (hx : Here w x) (k : ℕ) :
    Rolls w.scale x (w.scale.a ^ k) 0
      (fun b z => reel w.site (b^4) (u b) z - reel a.site (b^4) (v b) z) := by
  refine ((h.current.dry rfl hx).comp_sub (h.old.dry h.inherits.sub (h.here hx))
    ?_ (Spool.halo ?_ false) (h.layer hx k)).congr ?_
  · simp only [rad_smul_dir, Prod.mk_sub_mk, sub_self]
    refine bpair ?_ ?_
    · simpa only [norm_sub_rev, pow_one] using (h.base hx 1).value
    · simp only [norm_zero]; exact .zero
  · simpa only [rad_smul_dir] using gentle_flat (h.edge.gentle hx)
  · filter_upwards [h.edge.nbhd hx, h.align.sync] with _ hx e
    filter_upwards [(blow x).eventually hx] with _ hy θ b using (e _ hy θ b).symm

lemma shot (n : ℕ) (ℓ : ℝ) (k : ℕ) :
    FastCost w (w.scale.a ^ k)
      (stillShot w.site n u ℓ - stillShot a.site n v ℓ) := by
  intro x hx θ
  have j := ((h.rolls hx k).flake n).sj (.const ℓ) θ
  simp only [cf_sub] at j
  exact j

lemma poly (n : ℕ) : ∃ d, Ev (P1 d (splice w.site a.site n u v)) := by
  obtain ⟨d, hd⟩ := h.current.fits n
  obtain ⟨e, he⟩ := h.old.fits n
  refine ⟨max d e, ?_⟩
  filter_upwards [h.align.sync, hd, he, h.edge.sides, h.left.sides] with _ s hd he hw ha
  exact s.poly hd he hw ha

lemma odd (hn : Odd n) : Ev (splice w.site a.site n u v = 0) := by
  filter_upwards [h.current.steady false n, h.old.steady false n,
    h.edge.sides, h.left.sides] with _ cu ol w a
  exact splice_odd cu ol w a hn

lemma fleck (n : ℕ) (ℓ : ℝ) : Fleck w (splice w.site a.site n u v ℓ) := by
  constructor
  · filter_upwards [run_echo (h.current.seed_wide h.edge run n ℓ) false,
      run_echo (h.old.seed_wide h.left run n ℓ) false,
      h.inherits.ticks] with _ f g d
    constructor
    · rw [splice_eq]
      exact (f.prodMk (g.of_dvd d)).post (fun z => z.1 - z.2)
    · rw [splice, Pi.neg_apply, crop_zero, neg_zero]
  · exact fun _ hx k => (((h.shot n ℓ k).xMean h.edge.toBooth).crop h.edge.sides hx).neg

end Aligned

/-! ## Evaluation with two close frequencies -/

lemma halo_sub {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {σ : Scale} {c : Hy E} {y : Hy D} {u : Hy (E → F)} {f g : Hy (D → E)} {A : Hy ℝ}
    (hu : LayerHalo σ c 1 u)
    (hf : SmoothJetAt σ.sub 1 f y) (hg : SmoothJetAt σ.sub 1 g y)
    (hn : ‖f y - c‖ ≲[σ.sub] σ.a) (hm : ‖g y - c‖ ≲[σ.sub] σ.a)
    (h : SmoothJetAt σ.sub A (fun z => f z - g z) y) :
    SmoothJetAt σ.sub A (fun z => u (f z) - u (g z)) y where
  jet := by
    simpa only [one_mul] using h.jet.comp_sub hf.jet hg.jet
      (fun _ hz => (hu _ (prox_segment hn hm hz)).jet)
  sm_if := ((hf.comp_left (hu _ hn)).sub (hg.comp_left (hu _ hm))).sm_if

lemma sharp_sub {f g : Film} {z : X4 × ℝ} (hf : Sharp f z) (hg : Sharp g z) :
    Sharp (f - g) z :=
  ⟨hf.g.sub hg.g, hf.p.sub hg.p, hf.v.sub hg.v⟩

namespace Link

variable (h : Link w a side)
include h

lemma power (k : ℕ) :
    a.scale.a ^ k ≲[w.scale.sub] w.scale.a ^ k :=
  (Budget.of_bound _ h.inherits.a_comparable.2).pow k

lemma near : a.scale.a - w.scale.a ≺[a.scale.poly] 1 := by
  rw [← h.inherits.poly]
  refine Budget.Bound.trans_strict ?_ h.inherits.a_near
  simpa only [neg_sub] using
    (Budget.Bound.refl (b := w.scale.poly) (w.scale.a - a.scale.a)).neg

lemma gap (k : ℕ) :
    a.scale.a ^ 4 - w.scale.a ^ 4 ≲[w.scale.sub] w.scale.a ^ k := by
  have e : Ev (a.scale.a ^ 4 - w.scale.a ^ 4 =
      (w.scale.K - a.scale.K) * a.scale.a ^ 4 * w.scale.a ^ 4) := by
    filter_upwards [a.scale.a_pow, w.scale.a_pow, a.scale.K_pos, w.scale.K_pos]
      with _ ea ew ha hw
    rw [ea, ew]
    field_simp
  have pa := ((h.power 4).trans (pow_one_bound w _)).mono w.scale.sub_le
  have pw := (pow_one_bound w 4).mono w.scale.sub_le
  have g : a.scale.a ^ 4 - w.scale.a ^ 4 ≺[w.scale.poly] w.scale.a ^ k := by
    have c : w.scale.K - a.scale.K ≺[w.scale.poly] 1 := h.inherits.close
    refine Budget.Bound.trans_strict (.of_ev_eq e) (Budget.StrictBound.trans_bound (y := 1) ?_ ?_)
    · simpa only [mul_one] using
        (c.mul_bound pa (.of_forall one_ne_zero)).mul_bound pw (.of_forall one_ne_zero)
    · simpa only [one_pow] using w.scale.a_poly.2.pow k
  exact (g.antitone w.scale.sub_le).bound

variable [EvalAPI] (hv : Record a v)
include hv

lemma feed (hx : Here a x) (k : ℕ) (θ : Hy ℝ) :
    CJfast a.scale.sub (a.scale.a ^ k)
      (fun z => Fiber.feed z (v a.scale.a - v w.scale.a)) x θ := by
  have f := hv.active.eval_subst h.near k hv.open_ext
  have p := (priced a x).trans (pow_bound a.scale (show k ≤ evenUp k by unfold evenUp; omega))
  refine cj_feed (hv.nz hx) ((f.slow.g false _ hx).mono p) ((f.slow.p false _ hx).mono p)
    ((f.wave false _ _ hx).mono (priced ..)) ((f.slow.β false _ (hv.nz hx)).mono p) ?_
  filter_upwards [hv.nbhd hx, hv.loaded_ch false] with _ hx g
  exact (continuousAt_fst.eventually hx).mono fun _ hz => sharp_sub (g.sharp hz _) (g.sharp hz _)

lemma mount_gap (hx : Here a x) (k : ℕ) (θ : Hy ℝ) :
    CJfast w.scale.sub (w.scale.a ^ k)
      (fun z => mount a.site false (a.scale.a ^ 4) 0 (v a.scale.a) z -
        mount a.site false (w.scale.a ^ 4) 0 (v w.scale.a) z) x θ := by
  have d : CJfast w.scale.sub (w.scale.a ^ k)
      (fun _ => load (a.scale.a ^ 4) - load (w.scale.a ^ 4)) x θ := by
    simp only [load, Prod.mk_sub_mk, sub_self]
    refine ((JAt.const ?_).prodMk JAt.zero).prodMk JAt.zero
    exact (Budget.of_bound _ (abs_same _).1).trans (h.gap k)
  have f := h.feed hv hx k θ
  rw [← h.inherits.sub] at f
  simp only [mount, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero,
    Prod.mk_sub_mk, sub_self, add_sub_add_comm, ← map_sub]
  exact JAt.zero.prodMk (d.prodMk (d.add (f.mono (h.power k))))

lemma reel_gap [Bank.API] (hx : Here a x) (k : ℕ) (θ : Hy ℝ) :
    CJfast w.scale.sub (w.scale.a ^ k)
      (reel a.site (a.scale.a ^ 4) (v a.scale.a) -
        reel a.site (w.scale.a ^ 4) (v w.scale.a)) x θ := by
  have aa := hv.stem rfl hx false
  have aw := hv.stem h.inherits.sub hx false
  have aj := aa.eval θ
  have an := aa.near θ
  rw [← h.inherits.sub] at aj an
  refine (halo_sub (Spool.halo ?_ false) aj (aw.eval θ)
    (an.trans (Budget.of_bound _ h.inherits.a_comparable.2)) (aw.near θ)
    (h.mount_gap hv hx k θ)).congr ?_
  · simpa only [rad_smul_dir, h.inherits.sub] using hv.gentle hx
  · filter_upwards [hv.formula false, hv.nbhd hx] with _ f hx
    filter_upwards [continuousAt_fst.eventually ((blow x).eventually hx)] with z hz
    exact congrArg₂ (· - ·) (f _ hz _) (f _ hz _)

lemma j_price (k : ℕ) : Charge a (a.scale.a ^ evenUp k)
    ((v a.scale.a).j - (v w.scale.a).j) := by
  refine even_j (hv.active.eval_subst h.near k hv.open_ext) ?_
  filter_upwards [Record.puncture_shift hv.active] with _ hz
  rw [Pi.sub_apply, map_sub, Pi.sub_apply, hz, hz, sub_self]

omit hv [EvalAPI] in
lemma charge (k : ℕ) {f : Hy Fabric} (p : Charge a (a.scale.a ^ k) f) :
    Charge w (w.scale.a ^ k) f :=
  fun j => by
    have t := p j
    rw [← h.inherits.sub] at t
    exact t.trans (h.power k)

end Link

/-! ## Sensor transfer -/

namespace Aligned

variable (h : Aligned w a side u v) [EvalAPI]
include h

lemma tape (p : Muffled a n (v a.scale.a)) :
    Charge w (w.scale.a ^ evenUp n) (u w.scale.a).j :=
  ((fleck_charge h.align.j.eval (evenUp n)).add
    (h.charge _ (Charge.sub p.tape (h.j_price h.old n)))).congr
      (.of_forall (by intro; rw [sub_sub_cancel, sub_add_cancel]))

variable [Bank.API]

lemma film (k : ℕ) :
    FastCost w (w.scale.a ^ k)
      (movie w .run 0 (twice u) false - movie a .run 0 (twice v) false) := by
  intro x hx θ
  have j := (h.rolls hx k).eval θ
  simp only [pow_zero, mul_one] at j
  refine (j.sub (h.reel_gap h.old (h.here hx) k θ)).congr ?_
  filter_upwards [a.scale.a_pow, w.scale.a_pow] with _ ea ew
  filter_upwards with _
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right, ea, ew]
  rfl

lemma mean (k : ℕ) : Cost w (w.scale.a ^ k)
    (tone w.site (u w.scale.a) - tone a.site (v a.scale.a)) := by
  refine ((h.film k).xMean h.edge.toBooth).congr h.edge.toBooth ?_
  filter_upwards [(h.current.movie_cost false).smooth h.edge.toBooth,
    (h.old.movie_cost false).smooth h.left.toBooth, h.ext] with _ f g e x hx
  rw [map_sub, Pi.sub_apply, f.mean hx, g.mean (e hx)]
  rfl

lemma sensor [Sense] (p : Muffled a n (v a.scale.a)) :
    Sensor w .run n 0 (fun _ => u w.scale.a) := by
  suffices q : Charge w (w.scale.a ^ evenUp n) (w.box.act (tone w.site (u w.scale.a))) from
    fun _ => (h.tape p).sub q
  refine Sense.priceFoot h.edge.ticks h.edge.std h.edge.playing w.level_le_sub
    ((h.current.movie_cost false).still.foot h.edge.toBooth) fun b x hx => ?_
  have px := p.mean x ((h.range.and hx).mono fun ⟨r, hx⟩ => r _ hx)
  rw [← h.inherits.sub] at px
  have ex : Here w x := (h.edge.access.and hx).mono fun ⟨a, hx⟩ => a.footprint _ hx
  exact bshift (h.mean _ x ex).value (px.trans (h.power _))

end Aligned

/-! ## Assembling the seam -/

def TraceGood (s : Site) (n : ℕ) (u : ℝ → Film) : Prop :=
  ∀ ℓ x, x ∈ Ask.run.cue.brim →
    rj1 (still (stillShot s n u ℓ)) x = 0 ∧ ∀ θ, stillShot s n u ℓ (x, θ) = 0

lemma good {k : ℕ} (ok : OK w .run n n 0 (twice u)) (hk : k < n) :
    Ev (TraceGood w.site k u) :=
  ((ok.slow false _ hk).and (ok.full false _ hk)).mono fun ⟨m, f⟩ ℓ x hx => ⟨m ℓ x hx, f ℓ x hx⟩

lemma TraceGood.transfer {s t : Site} {u v : ℝ → Film} (h : TraceGood t n v)
    (e : ∀ ℓ x, x ∈ Ask.run.cue.brim → ∀ᶠ y in 𝓝 x, ∀ θ,
      stillShot s n u ℓ (y, θ) = stillShot t n v ℓ (y, θ)) :
    TraceGood s n u := by
  intro ℓ x hx
  have f := e ℓ x hx
  obtain ⟨m, g⟩ := h ℓ x hx
  exact ⟨(rj1_congr (f.mono fun _ a => congrArg circleMean (funext a))).trans m,
    fun θ => (f.self_of_nhds θ).trans (g θ)⟩

def Touch (n : ℕ) (u' u : ℝ → Film) (d : ℝ → Cmd) : Prop :=
  ∀ x ∈ Ask.run.cue.brim, ∀ᶠ y in 𝓝 x, ∀ b,
    (u' b).g y = (u b).g y ∧ (u' b).β y = (u b).β y + b^n • d (Real.log b) y

namespace Aligned

variable [Bank.API] {u' : Hist Film}
  (h : Aligned w a side u v) (h' : Aligned w a side u' v)
include h h'

lemma top
    (e : Ev (Touch n u' u (splice w.site a.site n u v)))
    (ok : OK a .run (n+1) (n+1) 0 (twice v)) :
    Ev (TraceGood w.site n u') := by
  obtain ⟨d, p⟩ := h.poly n
  filter_upwards [h.align.sync, h'.align.sync, h.edge.access, p, e,
    good ok (Nat.lt_succ_self n)] with _ s s' a p e g
  refine g.transfer fun ℓ x hx => ?_
  filter_upwards [eventually_eventually_nhds.mpr (e x hx), mask_brim hx,
    a.open_ext.eventually_mem (a.brim _ hx)] with y e m hy
  exact s.update s' p (fun b => e.mono fun _ e => (e b).1)
    (fun b => (e.self_of_nhds b).2) hy m ℓ

lemma finish [EvalAPI] [Sense] {y : Hist Film}
    (e : Ev (Touch n u' u (splice w.site a.site n u v)))
    (ok : OK a .run (n+1) (n+1) 0 (twice v))
    (p : Muffled a (n+1) (v a.scale.a))
    (hy : Record w y)
    (prev : OK w .run n n 0 (twice y))
    (shift : Shift w .run n (twice (u'-y))) :
    OK w .run (n+1) (n+1) 0 (twice u') := by
  suffices g : ∀ k, k < n+1 → Ev (TraceGood w.site k u') from
    ⟨fun _ k hk => (g k hk).mono fun g ℓ x hx => (g ℓ x hx).1,
     fun _ k hk => (g k hk).mono fun g ℓ x hx => (g ℓ x hx).2, h'.sensor p⟩
  intro k hk
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk
  · exact h.top h' e ok
  filter_upwards [good prev hk, h'.current.lower hy shift, h.edge.access] with _ g q a
  exact g.transfer fun ℓ _ hx =>
    (a.open_ext.eventually_mem (a.brim _ hx)).mono fun y hy θ => q k hk ℓ (y, θ) hy

end Aligned

lemma restore [Bank.API] [EvalAPI] [Sense]
    (stage : ∀ {w : Theater}, w.Online → Stage w)
    (shelter : ∀ {w : Theater}, w.Online → Ev (Sheltered w.settle))
    (link : ∀ {w a : Theater} {side : Bool},
      w.Online → a.Online → w.Inherits a side → Link w a side) :
    RestoreAPI where
  plateau := plateau_near
  near hw _ hu hv :=
    Record.near ((stage hw).form unit_run hu) ((stage hw).form unit_run hv)
  tile hw _ := (stage hw).tile (shelter hw)
  adjust {w a side _ _ n v u} hw ha s _ hv hu g := by
    have L := link hw ha s
    have h : Aligned w a side u v :=
      ⟨L, L.edge.form unit_run hu, L.left.form unit_run hv, g⟩
    obtain ⟨d, p⟩ := h.poly n
    refine ⟨d, splice w.site a.site n u v, p, h.fleck n, h.odd,
      L.tiles.mono (fun f x hx => splice_off (f x hx)),
      (g.sync.and L.edge.sides).mono (fun ⟨s, i⟩ _ => s.matched i), ?_⟩
    exact fun _ hu' g' e ok p _ hy =>
      h.finish ⟨L, L.edge.form unit_run hu', h.old, g'⟩ e ok p (L.edge.form unit_run hy)

end

section
open scoped Ultra.Grow
variable {w v : Theater} {x : Hy X4}

/-! ## Room -/

lemma sides_inside (hw : w.Online) : Ev (sides ⊆ w.site.exterior) := by
  filter_upwards [hw.sensor, hw.cert.playing] with _ f p x hx
  obtain ⟨y, _, rfl⟩ := hx false
  have ⟨g, h⟩ := sides_rad hx
  exact f _ _ ⟨by linarith only [p.small, g], h.trans (by norm_num)⟩

lemma tiled (hw : w.Online) : Ev (∀ x ∈ w.site.tiles, x ∉ sides) := by
  filter_upwards [hw.clear, hw.cert.playing] with _ f p
  rintro _ ⟨i, hi, y, hy, rfl⟩ hx
  linarith only [(sides_rad hx).1, f i hi y hy, p.small]

lemma shelter (hw : w.Online) : Ev (Sheltered w.settle) := by
  filter_upwards [hw.clear, hw.climate.rig.good, hw.cert.two_le_p] with _ clear g hp
  rintro _ ⟨i, hi, y, hy, rfl⟩
  apply (isOpenMap_putAt _).nhds_le
  have c : Continuous (fun z : X4 => i.age (z 0)) := (continuous_apply _).sub continuous_const
  have r := (continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds (clear i hi y hy))
  rw [mem_map]
  filter_upwards [r, c.continuousAt.eventually (isOpen_Ioo.mem_nhds (g.tile_slot hi hy))]
    with z hz h
  exact i.tube (lt_of_lt_of_le (by decide) hp)
    ⟨(by norm_num : (0.01 : ℝ) ≤ 0.11).trans h.1.le,
      h.2.le.trans (sub_le_sub_left (by norm_num) _)⟩ hz.le

public lemma room (hw : w.Online) (hv : Ev (w.site.exterior ⊆ v.site.exterior)) :
    Ev (∀ b, w.box.footprint b ⊆ Range v) := by
  have p : Ev (0 < w.box.δ) := hw.cert.playing.mono fun p => p.pos
  have q : Ev (v.scale.a ≤ w.box.δ / 4) := by
    have a : v.scale.a ≺[Budget.level 1] 1 := v.scale.a_sub.antitone v.level_le_sub
    ugrow [a, p, (hw.cert.std.map fun B => B.δ⁻¹).level_bound]
  filter_upwards [hw.sensor, hw.cert.playing, q, hv] with _ e p q i
  rintro b _ ⟨y, ⟨l, u⟩, rfl⟩
  refine ⟨b, y, u.trans (by norm_num), rfl, fun z hz => i (e b z ?_)⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have d : |rad (sp z) - rad (sp y)| ≤ 2 * (w.box.δ / 4) := by
    refine (abs_rad_sub_rad_le _ _).trans ?_
    rw [← sp_sub]
    exact (rad_le _).trans (mul_le_mul (by norm_num [Real.sqrt_le_iff])
      ((norm_sp_le _).trans (hz.trans q))
      (norm_nonneg _) (by norm_num))
  exact ⟨by linarith only [l, (abs_le.mp d).1], by linarith only [p.small, u, (abs_le.mp d).2]⟩

lemma foot (hw : w.Online) :
    Ev (∀ b, w.box.footprint b ⊆ w.site.exterior) := by
  filter_upwards [room (v := w) hw (.of_forall (fun h => h)), w.scale.a_pos] with _ f p b x hx
  obtain ⟨c, y, _, rfl, h⟩ := f b hx
  exact h _ (Metric.mem_closedBall_self p.le)

/-! ## Ordinary geometry -/

section

variable [Bank.API] {s : Site}

lemma back_det (hd : s.mint.Domain) (x : X4) (hx : x ≠ 0) :
    (s.mint.back 0 x).det ≠ 0 := by
  obtain ⟨b, y, hy : rad (sp y) ≤ 0.125, rfl⟩ := zone_cover hx
  have h : s.mint.Here b y := ⟨hd, hy.trans (by norm_num)⟩
  exact h.laws.back_det h.laws.sound

lemma back_echo (he : s.mint.Echo s.ticks) : Echo s.ticks (s.mint.back 0) := by
  intro x
  obtain rfl | hx := eq_or_ne x 0
  · rw [dy, smul_zero]
  have hz : dy s.ticks x ≠ 0 := by exact smul_ne_zero (by positivity) hx
  rw [Bank.Mint.back, puncture_eq _ hx, puncture_eq _ hz,
    he.echoes.cell x, Bank.charge_echo _ x]
  rfl

lemma clear (hd : s.mint.Domain) (hs : s.Sighted) : Clear s where
  open_ext := hs.open_exterior
  nz hx := hs.exterior_X hx
  det hx := (hd.cart _ (hs.exterior_X hx)).det_ne
  cell hx := (hd.cell_isCd.contDiffAt (hs.exterior_X hx)).differentiableAt (by decide)

lemma base_echo (he : s.mint.Echo s.ticks) (hs : s.Sighted)
    (x : X4) (hx : x ∈ s.exterior) : base s (dy s.ticks x) = base s x := by
  have ec : (fun y => s.carrier (dy s.ticks y)) =ᶠ[𝓝 x] s.carrier := by
    filter_upwards [hs.open_exterior.mem_nhds hx] with y hy
    simpa only [one_mul] using hs.carrier_echo (k := 1) hy
  rw [base, base, he.d_echo x, dy, ← rj1_rescale (by positivity), ← rj1_rescale (by positivity)]
  have f := congrArg Prod.snd (rj1_congr ec)
  exact Prod.ext (rj1_congr (.of_forall he.echoes.cell)) (Prod.ext rfl f)

end

/-! ## Background costs -/

local notation "lv" => Budget.level 1

lemma all_cj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Budget} {f : Hy (X4 → E)} (h : House.CdAll B f)
    (s : Ev (IsCd ∞ f)) (hx : Ev (x ≠ 0)) : CJ B 1 f x :=
  (cj_iff hx).mpr ⟨(s.and hx).mono fun ⟨s, hx⟩ => s.contDiffAt hx,
    fun k => (h k).tiny_cnorm hx⟩

variable [Bank.SafeAPI]

lemma safe (hw : w.Online) : Bank.Safe w.site.mint w.site.ticks :=
  Bank.SafeAPI.safe hw.cert.toRawOK

lemma back_cj (hw : w.Online) (hx : Ev (x ≠ 0)) :
    CJ w.scale.sub 1 (w.site.mint.back 0) x := by
  have b := (safe hw).paid (u := 0) w.level_le_sub
    (fun _ => (Tiny.cdn _).zero) (fun _ => by simp only [Pi.zero_apply, norm_zero]; ugrow [])
  exact all_cj b.back (b.back_cd (.of_forall IsCd.zero)) hx

variable [Bank.API]

lemma cell_cd (hw : w.Online) : Ev (IsCd ∞ w.site.mint.cell) :=
  (safe hw).domain.mono fun d => d.cell_isCd

variable [House.WeatherAPI]

lemma level (hw : w.Online) (hx : Ev (x ≠ 0)) :
    CJ lv 1 (fun y => Fiber.flat (base w.site y)) x :=
  ((all_cj (safe hw).cell (cell_cd hw) hx).rj1 hx).prodMk
    ((all_cj hw.cert.report.d hw.cert.cd_d hx).prodMk JAt.zero)

lemma reference (hw : w.Online) (hx : Ev (x ≠ 0)) :
    ∃ d : Hy Fiber.Base, NearStd 1 d (Fiber.flat (base w.site x)) ∧ Ev ((mat d.1.1.1).det ≠ 0) := by
  obtain ⟨z, hz, hs⟩ := hw.cert.report.base.cart hx
  obtain ⟨d, hd⟩ := NearStd.of_bounded (level hw hx).value
  exact ⟨_, ((hz.prod hd.fst.fst.snd).prod hd.fst.snd).prod hd.snd, hs.mono fun h => h.det_ne⟩

variable [SightAPI]

public lemma stage (hw : w.Online) : Stage w := by
  have nz : ∀ {x : Hy X4}, Here w x → Ev (x ≠ 0) :=
    fun {_} hx => (hw.sighted.and hx).mono fun ⟨s, hx⟩ => s.exterior_X hx
  have jet : ∀ {x : Hy X4}, Here w x → CJ w.scale.sub 1 (base w.site) x := by
    intro x hx
    have b := (level hw (nz hx)).mono_budget w.level_le_sub
    exact b.fst.prodMk (b.snd.fst.prodMk ((hw.carrier_cj hx).rj1 (nz hx)).snd)
  exact {
    echo := ((safe hw).echo.and hw.sighted).mono fun ⟨e, s⟩ _ hx =>
      ⟨s.dy_tick.mpr hx, base_echo e s _ hx⟩
    access := by
      filter_upwards [(safe hw).domain, hw.sighted, sides_inside hw, foot hw,
        hw.cert.playing] with _ d s b f p
      exact ⟨clear d s, fun c => (brim_subset c).trans b, f, p⟩
    ticks := hw.cert.p_std
    std := hw.cert.std
    cj := jet
    gentle hx := ⟨w.level_le_sub, (jet hx).value, reference hw (nz hx)⟩
    media := hw.cert.media
    reserve := hw.reserve_tube
    backJet := back_cj hw
    backDet := (safe hw).domain.mono back_det
    backEcho := (safe hw).echo.mono back_echo
    sides := sides_inside hw
    lit := fun _ _ hx => hw.carrier_lo
      ((hw.sighted.and hx).mono fun ⟨s, hx⟩ => s.beam_aperture (by norm_num) hx)
  }

variable {side : Bool}

lemma link [Way.API] (hw : w.Online) (hv : v.Online)
    (h : w.Inherits v side) : Link w v side where
  edge := stage hw
  left := stage hv
  inherits := h
  ext := h.exterior hw hv
  range := room hw (h.exterior hw hv)
  tiles := tiled hw
  base {x} hx k := by
    have ne := (stage hw).nz hx
    have d := (Charge.negl h.tilt k).cj ((hw.cert.cd_d.and hv.cert.cd_d).mono
      fun ⟨f, g⟩ => f.sub g) ne
    have b := (safe hv).fade (m' := w.site.mint)
      (w.level_le_sub.trans w.scale.sub_le) h.base h.tilt
    have s := (cell_cd hw).and (cell_cd hv)
    have j := ((Charge.negl b.cell k).cj (s.mono fun ⟨f, g⟩ => f.sub g) ne).rj1 ne
    simp only [Fiber.flat, base, Prod.mk_sub_mk, sub_self]
    refine (CJ.change (g := fun y => rj1 w.site.mint.cell y - rj1 v.site.mint.cell y) j ?_).prodMk
      (d.prodMk (show CJ w.scale.sub (w.scale.a ^ k) (fun _ => (0 : X4)) x from JAt.zero))
    filter_upwards [ne, s] with _ hx p
    filter_upwards [eventually_ne_nhds hx] with y hy
    have f := (p.1.contDiffAt hy).differentiableAt (by decide)
    have g := (p.2.contDiffAt hy).differentiableAt (by decide)
    rw [← xJet_eq f, ← xJet_eq g, ← xJet_eq (f.sub g), map_sub]

end

/-! ## Assembly -/

variable {w : Theater} {r : Ask} {Γ : Hy WaveFn} {bg : Hist Film} {x : Hist (Duo Film)}

lemma Spool.moves [Bank.API] [House.Brick.Sense] (h : Spool w r bg x)
    (g : Form w r Γ bg x) :
    Moves w r bg x where
  degree_std := h.degree_std
  stepA hn he ok hd p hp _ t := (h.step (by omega) (fun j => p j) hp).A he ok hd t
  odd _ := h.odd
  stepB hn ok hd q hq t := (h.waveStep hn (fun j => q j) hq).B ok hd t
  two := h.two g
  stepC hn ok q hq z := (h.waveStep hn (fun j => q j) hq).C ok z
  rate := h.rate

public lemma pass {d : Hy Games.Gain} (h : Proper w r d) (hr : ¬r.pin) :
    Pass r := by
  refine ⟨?_, hr⟩
  cases r with
  | run => exact unit_run
  | reply j => exact ((h.valid j rfl).ctrl hr).mono fun t => t.1

variable [Bank.API] [House.Brick.Sense]

lemma Spool.plays (h : Spool w r bg x) (hw : Stage w) (hr : Pass r) :
    Play player w r bg x where
  rise _ _ := h.rise hw hr
  cast _ ok ℓ := ⟨h.wave hw.lit hr.off _ ℓ, h.ticketB hw.lit ok ℓ⟩

variable [House.WeatherAPI] [Bank.SafeAPI] [SightAPI]

public lemma makeProcessor : ProcessorAPI where
  plays := ⟨_, fun h hr f =>
    let a := stage h.online
    let p := pass h hr
    (a.form p.twist f).plays a p⟩
  moves h hr f := ((stage h.online).form (pass h hr).twist f).moves f
  zero _ := ok_zero _
  start hw _ := (stage hw).start
  mix hw _ _ _ _ _ hn hg xr xz xf yr yf oj h _ hp _ f :=
    (stage hw).mix hn hg xr xz xf yr yf oj h hp f
  plateau := plateau_rate

public lemma makeRestore [Way.API] [EvalAPI] : RestoreAPI :=
  restore stage shelter link

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Rim.makeProcessor
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Rim.makeRestore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim
