module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Parcel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Crossing
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Linear

/-!
# First-order coverage by a sector size squeeze

First obtain linearity of masked rank at two pin slots and the needed local
comparisons on short seams. Main step `Beacon.single`: if E thick on the tile,
a slightly smaller narrow test seam uses up all the rank budget except a
uniformly controlled error. Let relative slack go to zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

set_option autoImplicit false

open Local Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {T : Finset ℕ} {x y : ℕ}
variable {d : Paint K} {C : Set (Paint K)}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
variable (g : Gleam p (S.spools.warp p) (tack K))
variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)
variable {m : ℕ} {I J : Gap p}
open Cell Real ENV
local notation "ζ" => Light.spike p
local notation "ℓ" => Real.log p
local notation "q" => freq ℓ

section Charge

variable {a b : ℝ}

lemma head_swaps (ha : 0 ≤ a) (hb : 0 ≤ b) :
    headcount g x y d ha hb I J = headcount g y x d hb ha J I := by
  have claim {B C : Set (Paint K)} (e : B = C)
      (u v w z) :
      S.E.rk ((duo (g.clock 1) (C := B) (d := d) x y u v).mask I J) =
      S.E.rk ((duo (g.clock 1) (C := C) (d := d) y x w z).mask J I) := by
    subst C
    exact congrArg S.E.rk ((duo (g.clock 1) x y u v).comm _ _)
  exact claim (Set.pair_comm ..) _ _ _ _

namespace Forum

variable (w : Forum S)
include w

private lemma track (hc : Stem x T C) (f : Float S T d) : JS.Track (F 1) (τ x) C d where
  reg := hc.reg (w.weave _)
  pos := (w.weave _).loom.pos
  finite _ _ ht := w.fin (hc.full_timer ht) _ _
  van _ _ ht := (w.weave 1).upper (hc.full_timer ht) (f.sub (.timer hc.mem)) _ (by decide)

lemma head_lin (ne : x ≠ y) (f : Float S {x, y} d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    headcount g x y d ha hb I J = a * headcount g x y d zero_le_one hb I J :=
  (w.track (p := p) (Stem.leaf_one (.second ne hb)) f).pair_linear ((g.clock 1).speed x)
    ((g.clock 1).comm x y) (JS.overhang_mem hb (by simp)) ha I.zone J.zone

lemma charge (ne : x ≠ y) (f : Float S {x, y} d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    headcount g x y d ha hb I J = a * b * attendance g x y d I J := by
  rw [w.head_lin g ne f, head_swaps, w.head_lin g ne.symm f.flip, head_swaps, mul_assoc]
  rfl

end Forum

end Charge

section Stitch

variable {b : ℝ}

variable {g}
variable {l h : ℝ} {E : Seam K}
variable (fit : (g.venue x y E).Fit l h b)
local notation "joint₀" => joint (m := m) (d := d) g x y (fit.seenR m d)

lemma joint_trial {i : ℤ} (A : Aligned l h I J i) :
    ∃ T : Trial p (b / I.slow), ∀ m d,
      let D := joint (m := m) (d := d) g x y (fit.seenR m d)
      ∃ act, T.Pass I J i D.x D.y act := by
  obtain ⟨D⟩ := fit.testable _ _ _ A
  exact ⟨D.toTrial, fun m d => ⟨_, (D.capPass (fit.overCap m d)).map (DC.End.cyclesRing _ 0)⟩⟩

lemma joint_gap (gap : ∀ k, ¬ Could l h I J k) :
    (joint₀).mask I J = 0 := by
  have e := congrArg (DC.End.cyclesRing _ 0) (fit.gap m d I J gap)
  rw [map_mul, map_zero] at e
  exact e

lemma cinch {k j : ℤ} (f : Fits I J (j - k) l h)
    (low : b / I.slow < (p : ℝ) ^ k) :
    (joint₀).Cinch I J (Light.spike p k) (Light.spike p j) := by
  obtain ⟨T, t⟩ := joint_trial fit (f.aligned J)
  obtain ⟨act, pa⟩ := t m d
  intro v hv
  have e := (joint₀).cleaned (j := j) (I := I) (J := J) (T.clean low) act
    (fun a => by rw [pa.x, pa.one]; rfl)
    (fun a => by rw [pa.y, pa.one]; rfl) hv
  rw [← Module.End.mul_apply, Duo.mask_idem, (joint₀).fitted f (fun _ => joint_gap fit)] at e
  exact e

open ENV

lemma joint_cross {i : ℤ} (A : Aligned l h I J i) (k : ℤ) (c : ℝ) :
    ∃ n : ℕ, ∀ m d,
      let D := joint (m := m) (d := d) g x y (fit.seenR m d)
      ∀ v, D.mask I J v ∈ D.hole (Light.spike p k) (Light.spike p (k + i)) →
      p ^ n • D.mask I J v ∈ D.hole (Light.spike p k) (leg p 0 c) := by
  obtain ⟨T, t⟩ := joint_trial fit A
  obtain ⟨n, hn⟩ := Duo.crossing (I := I) (J := J) T.sound k i c
  refine ⟨n, fun m d => ?_⟩
  obtain ⟨act, pa⟩ := t m d
  exact hn _ act (fun a => by rw [pa.x, pa.one]; rfl) (fun a => by rw [pa.y, pa.one]; rfl)

end Stitch

section Squeeze

lemma lp (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma clears_spike (I : Gap p) (k : ℤ) : Clears 1 (q k I.lo) (ζ k) I where
  ne := (fast_spike p k).ne
  fits v hv := by
    rw [Nat.cast_one, one_mul, tv_spike, freq_eq_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (speed_mem hv).2 (by positivity)

lemma thin_lt {ρ} (t : Thin ρ I J) (k : ℤ) :
    ρ * q k I.lo < (p : ℝ) ^ k * I.slow := by
  have e : q k I.hi = _ := freq_eq_pow k I.hi
  exact (t.height k).trans_eq e

lemma thin_rate {ρ} (t : Thin ρ I J) (k : ℤ) :
    ∀ v ∈ I.zone, ρ * q k I.lo ≤ v.h * tv (Light.red (ζ k) v) := by
  intro v hv
  rw [tv_spike, mul_comm v.h]
  exact (thin_lt t k).le.trans (mul_le_mul_of_nonneg_left (speed_mem hv).1.le (by positivity))

structure Beacon : Prop where
  vic : g.Vicinal
  hall : Forum S

structure Bearing (S : Stage K) (x y : ℕ) (d : Paint K) : Prop where
  ne : x ≠ y
  free : Float S {x, y} d
  skirt : Skirts {x} d

namespace Beacon

variable {g} (w : Beacon g) (b : Bearing S x y d)

local notation "L₀" => attendance g x y d

include w b

/-- Pack a slightly smaller seam. This gives slack nonnegativity and,
if a target seam is thick on the tile, an upper bound for `tip`. -/
lemma thin_gain (m : ℕ) (k j : ℤ) {ρ} (t : Thin ρ I J) :
    let u := q k I.lo
    let v := q j J.lo
    let gain := (m : ℝ) * (ρ * u) * ((ρ ^ 4 * v * J.width) / ℓ) * L₀ I (full (lp p))
    let price := (m : ℝ) * u * v * L₀ I J
    gain ≤ price ∧
    ∀ {E : Seam K}, 0 ≤ E → Thick E 1 k j I J →
      ∀ {e} (le : e ≤ d), e ≤ d - seam x y E →
        gain + tip g plan le (ζ k) (ζ j) m I J ≤ price := by
  intro u v gain price
  have up : 0 < u := exp_pos _
  have vp : 0 < v := exp_pos _
  obtain ⟨P, l, h, z, hz, low, sash, fit, mass⟩ := pack K k j t
  let c : Paint K := seam x y P
  let a := (ρ ^ 4 * v * J.width) / ℓ
  have ap : 0 < a :=
    div_pos (mul_pos (mul_pos (pow_pos t.rpos _) vp) J.width_pos) (lp p)
  have eq : P.flip.mass = a * ℓ :=
    mass.trans (div_mul_cancel₀ _ (lp p).ne').symm
  have leaf : Leaf {x} y c (a * ℓ) :=
    eq ▸ Leaf.seam_one b.ne sash.nonneg sash.compact
  have near := w.vic.fit b.ne sash hz
  have pay (n) : Pay (F n) (τ x) (τ y) c := (w.hall.weave n).pay leaf (near.xy n)
  have hi : S.E.rk (mic g plan d (ζ k) (ζ j) m I J) ≤ price := by
    refine (w.hall.upper g plan b.ne b.free (fast_spike p k) (fast_spike p j)
      up.le vp.le (clears_spike I k) (clears_spike J j)).trans ?_
    rw [w.hall.charge g b.ne b.free]
    exact le_of_eq (by dsimp only [price]; ring)
  have lo : gain ≤ S.E.rk (flash g x {c} d (ζ k) m I) := by
    refine le_trans ?_ (w.hall.lower g b.ne b.free b.skirt leaf (pay 1)
      (mul_pos t.rpos up).le ap.le (lp p) (fast_spike p k) (thin_rate t k))
    rw [w.hall.charge g b.ne b.free]
    exact le_of_eq (by dsimp only [gain, a]; ring)
  have key {e} (le : e ≤ d) (sub : e ≤ d - c) :
      gain + tip g plan le (ζ k) (ζ j) m I J ≤ price :=
    (add_le_add_left lo _).trans ((w.hall.parcel g plan b.ne b.free
      (fast_spike p k) (fast_spike p j) leaf (pay m)
      (cinch near fit ((div_lt_iff₀ I.slow_pos).mpr (low.trans (thin_lt t k)))) le sub).trans hi)
  refine ⟨(le_add_of_nonneg_right ?_).trans (key (sub_le_self d leaf.nonneg) le_rfl), ?_⟩
  · exact S.E.rk_nonneg _
  · intro E nn th e le sub
    exact key le (sub.trans (sub_le_sub_left (seam_mono x y
      (th.le nn sash (low.trans_le (mul_le_of_le_one_left up.le t.rlt.le)).le fit)) _))

lemma linear : L₀ I J = (J.width / ℓ) * L₀ I (full (lp p)) := by
  apply (w.hall.bi g b.ne).linear
  intro ρ I J t
  have z := (w.thin_gain (List.Perm.refl _) b 1 0 0 t).1
  rw [Nat.cast_one, one_mul, one_mul] at z
  refine le_of_mul_le_mul_left ?_
    (show 0 < q 0 I.lo * q 0 J.lo from mul_pos (exp_pos _) (exp_pos _))
  exact le_trans (le_of_eq (by ring)) z

omit w b in
private lemma max_q (i : Gap p) (k : ℤ) : q k i.lo ≤ (p : ℝ) ^ k := by
  rw [freq_eq_pow]
  exact mul_le_of_le_one_right (by positivity) i.fast_le_one

lemma squeezed (E : Seam K) (nn : 0 ≤ E) {k j : ℤ} (th : Thick E 1 k j I J)
    {e} (le : e ≤ d) (sub : e ≤ d - seam x y E) :
    tip g plan le (ζ k) (ζ j) m I J ≤ 0 := by
  apply (w.hall.sub_tip g plan b.ne b.free (fast_spike p k) (fast_spike p j) le).slack
    (w.hall.bi g (d := d) b.ne) (lp p) I J ((m : ℝ) * p ^ k * p ^ j)
  intro ρ I' J' t i₁ i₂
  exact amount_le ⟨t.rpos, t.rlt⟩ (S.E.rk_nonneg _) (w.linear b)
    (by positivity) (exp_pos _).le (exp_pos _).le (max_q I' k) (max_q J' j)
    ((w.thin_gain plan b m k j t).2 nn (th.mono i₁ i₂) le sub)

local notation:max "Γ" v:arg => DC.Hom.cycles v 0

lemma single {E : Seam K} (nn : 0 ≤ E) {k j : ℤ} (th : Thick E 1 k j I J)
    {e} (le : e ≤ d) (sub : e ≤ d - seam x y E) (v) :
    (score (g.clock m) plan d).mask I J (Γ ((F m).capUp L ∅ le) v) ∈
      (score (g.clock m) plan d).hole (ζ k) (ζ j) :=
  w.hall.zero_tip g plan b.ne b.free (fast_spike p k) (fast_spike p j) le
    (w.squeezed plan b E nn th le sub) _

end Beacon

end Squeeze

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
