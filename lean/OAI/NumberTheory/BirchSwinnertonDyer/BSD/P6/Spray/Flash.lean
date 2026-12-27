module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drum.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.KummerBetti

/-!
# The arithmetic moments

We work at finite coefficients. For each shard we take a cup on
the veil: a Kummer class times the packet of vertical brackets.
Its trace gives the arithmetic moment. We verify that it is signed,
Tate Galois, and has the required geometric incarnation by the
bracket loop readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

open Sing Drum Scint

namespace Drum

variable {K : Type} [Field K] {B : Vista K} {W V : QP K}
variable {A : Type} [CommRing A] {n : ℕ} (f : Fin n → Scint B W A)

lemma deg_beat (h : ∀ i, (f i).deg = 1) : (beat f).deg = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [beat_succ, deg_mul, h, ih _ (fun i => h i.succ), add_comm]

lemma tw_beat (τ : GalAbs K →* A) (h : ∀ i, (f i).tw = τ) :
    (beat f).tw = τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [beat_succ, tw_mul, h, ih _ (fun i => h i.succ), pow_succ']

lemma pull_beat (g : V ⟶ W) :
    (beat f).pull g = beat (fun i => (f i).pull g) :=
  beat_map f _ (pull_one g) (pull_mul g)

lemma betti_beat : (beat f).betti = bRows (fun i => (f i).betti) := by
  induction n with
  | zero => rw [beat_zero, betti_one, bRows_zero]
  | succ n ih => rw [beat_succ, betti_mul, ih, bRows_succ]

lemma pull_beat_sign (g : W ⟶ W) (σ : Signed n) (h : ∀ i, (f i).deg = 1)
    (e : ∀ i, (f i).pull g = iscale (σ.sgn i) (f (σ.perm i))) :
    (beat f).pull g = iscale (σ.sign) (beat f) := by
  simp_rw [pull_beat,e]
  refine beat_turn (fun u => iscale u) (fun _ => iscale_one _) ?_ ?_ σ f ?_
  · intro a b x; rw [iscale_iscale]; rfl
  · intro a b x y; rw [iscale_mul, mul_iscale, iscale_iscale]; rfl
  · intro i j
    change _ = iscale (-1) _
    simpa only [h, one_mul, Scint.sign, pow_one] using koszul (f i) (f j)

end Drum

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {d₀ : Smoother s}

namespace Shard

variable (r : Shard d₀)
variable (B : Vista ℚ) (j t : ℕ) (i : Fin t)

/-- Arithmetic bracket. -/
def glint : Scint B (r.veil j t) (ZMod (p.val ^ j)) :=
  engrave (r.chip B j i) (r.tap_cover j t) (r.tap_surjective _ _ _)
    _ lc_cycTw (r.chip_respects B j i)

lemma etch_glint : (r.glint B j t i).Etch (r.chip B j i) :=
  engrave_spec ..

@[simp] lemma deg_glint : (r.glint B j t i).deg = 1 := rfl
@[simp] lemma tw_glint : (r.glint B j t i).tw = cycTw ℚ (p.val ^ j) := rfl

lemma swish_glint (σ : Signed t) :
    (r.glint B j t i).pull (r.swish j σ) =
      iscale (σ.sgn i) (r.glint B j t (σ.perm i)) := by
  have h := (r.etch_glint B j t i).pull (r.swishLift B j σ)
  have h' : ((r.glint B j t i).pull (r.swish j σ)).Etch
      (((σ.sgn i : ℤ) : ZMod (p.val ^ j)) • r.chip B j (σ.perm i)) := by
    rw [← chip_swish]; exact h
  exact h'.eq ((r.etch_glint B j t _).smul _) rfl

lemma betti_glint :
    r.LoopRead j t B.emb i (r.glint B j t i).betti := by
  apply loopRead_of_chip
  intro γ hγ q hq e hc cc
  let π : Path (γ 0) (γ 1) := ⟨⟨γ,hγ⟩,rfl,rfl⟩
  let π' := π.map ((r.tap j t).hom.continuous_app B.emb)
  rw [bEval_path hc cc (π'.cast rfl e) hq]
  exact (r.etch_glint B j t i).betti_loop (.mk π) rfl e.symm

lemma deg_betti_glint : (Betti _ _).Deg 1 (r.glint B j t i).betti :=
  (r.glint B j t i).deg_betti

/-- Arithmetic packet of vertical brackets. -/
def strike := beat (r.glint B j t)

@[simp] lemma deg_strike : (r.strike B j t).deg = t :=
  deg_beat _ (r.deg_glint B j t)

@[simp] lemma tw_strike : (r.strike B j t).tw = (cycTw ℚ (p.val ^ j)) ^ t :=
  tw_beat _ _ (r.tw_glint B j t)

lemma betti_strike : (r.strike B j t).betti = bRows (fun i => (r.glint B j t i).betti) :=
  betti_beat _

lemma swish_strike (σ : Signed t) :
    (r.strike B j t).pull (r.swish j σ) = iscale σ.sign (r.strike B j t) :=
  pull_beat_sign _ _ σ (r.deg_glint B j t) (fun _ => r.swish_glint B j t _ σ)

/-- Single arithmetic moment: use the ordered bracket packet,
trace it from the veil with its Kummer weight. -/
def moment : Scint B (vine (s.D 0) t) (ZMod (p.val ^ j)) :=
  (kum B (p.val ^ j) (r.velvet j t) * r.strike B j t).tr (r.drape_cover j t)

@[simp] lemma deg_moment : (r.moment B j t).deg = t+1 := by
  rw [moment, deg_tr, deg_mul, deg_kum, deg_strike, add_comm]

@[simp] lemma tw_moment : (r.moment B j t).tw = (cycTw ℚ (p.val ^ j)) ^ (t+1) := by
  rw [moment, tw_tr, tw_mul, tw_kum, tw_strike, pow_succ']

lemma moment_film : r.Film j t B.emb (r.moment B j t).betti := by
  refine ⟨_,r.deg_betti_glint B j t,r.betti_glint B j t,?_⟩
  rw [moment, betti_tr, betti_mul, betti_kum_int, betti_strike]
  rfl

/-- Signed equivariance of the **arithmetic** moment. -/
lemma moment_signed (σ : Signed t) :
    (r.moment B j t).pull ((family _ _).turn σ) = iscale σ.sign (r.moment B j t) := by
  rw [moment, pull_tr (r.swish_pb j σ), pull_mul,
    pull_kum, swish_velvet, swish_strike, mul_iscale, tr_iscale]

end Shard

namespace Kite

variable (k : Kite g) (B : Vista ℚ) (j t : ℕ)

/-- Once both sectors are on the common cover, the vertical
factor in the moment pair. -/
def weft : Scint B (vine (s.D j) t) (ZMod (p.val ^ j)) :=
  (k.left.strike B j t).pull (k.left.mask j t) *
    (k.right.strike B j t).pull (k.right.mask j t)

lemma twill_weft : s.Twill j t B.emb (k.weft B j t).betti := by
  rw [weft,betti_mul,betti_pull,betti_pull,Shard.betti_strike,Shard.betti_strike]
  exact k.twill_cup _ _ (k.left.deg_betti_glint B j t) (k.right.deg_betti_glint B j t)
    (k.left.betti_glint B j t) (k.right.betti_glint B j t)

private lemma cross {W : QP ℚ} {A : Type} [CommRing A] (a b c d : Scint B W A)
    (db : b.deg = t) (dc : c.deg = 1) :
    (a*b)*(c*d) = iscale ((-1)^t) ((a*c)*(b*d)) := by
  rw [mul_assoc, ← mul_assoc b, koszul b c, db, dc, mul_one, Scint.sign,
    iscale_mul, mul_iscale, mul_assoc c, ← mul_assoc]

open Shard

/-- Cup of arithmetic moments: again Fubini on a Cartesian product,
now also interchanging the factors. -/
lemma moment_pair :
    k.left.moment B j t * k.right.moment B j t =
      iscale ((-1)^t) (((k.couple B j j).pull (foot _ t) * k.weft B j t).tr
        (down_cover (s.base j) t)) := by
  rw [moment, moment, tr_mul_tr (k.veil_pb j t), pull_mul, pull_mul, pull_kum,
    mask_velvet, pull_kum, mask_velvet,
    cross B t _ _ _ _ (by simp) (by simp), tr_iscale, couple, pull_mul,
    pull_kum, pull_kum]
  rfl

variable {E : EC ℚ} (φ : Pose s E)

/-- Finite-level paired comparison: distinguish two traces of
the same edge—one for the arithmetic moment pair, the other for
the twisted zeta element. They agree up to the precise sign,
after push to the elliptic curve. -/
theorem paired_comparison :
    ∃ x y,
      (k.left.moment B j t * k.right.moment B j t).Sends x ∧
      (k.rise B t j).Sends y ∧
      ∀ σ, (φ.feedsHigh t B.emb).pour _ (x σ) =
        (-1:ℤ)^(t*(t+1)/2+t) • (φ.feedsLow 0 B.emb).pour _ (y σ) := by
  rw [k.moment_pair, k.rise_eq]
  obtain ⟨e,he⟩ := (k.couple B j j).sends_vine (by simp)
  let c := s.halo B (s.pitch (le_refl j) t)
  have hc := (s.ink_halo B (s.pitch (le_refl j) t)).betti_at
  refine ⟨_,_,(((he.pull (foot _ t)).mul _).tr _).iscale _, (he.mul c).tr _, ?_⟩
  intro σ
  rw [map_zsmul, pow_add, mul_comm _ ((-1:ℤ)^t), mul_smul]
  congr 1
  exact (k.twill_weft B j t).pour φ _ c.deg_betti hc _

end Kite

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
