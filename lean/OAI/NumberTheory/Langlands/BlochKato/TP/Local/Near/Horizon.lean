module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Stereo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Cascade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom.Cross

/-!
# The horizontal matching theorem

Lift stereo reconstruction to all levels and rationally; combine with
joint coverage (`across`) so matching can be checked on the seam.
`Beacon.detect`, `Beacon.horizontal`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

set_option autoImplicit false

open Local Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {x y : ℕ}
variable {d : Paint K} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "X" => S.spools.warp p
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
variable (g : Gleam p (S.spools.warp p) (tack K)) {r s : Light p}
variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)
variable {m : ℕ}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0
local notation:max "bill" x:arg y:arg t:arg => (seam x y t : Paint K)
local notation:max "Δ" f:arg => LiftChain.Hom.cycles f 0

section Concord

local notation:max "⌜" x "⌝₀" => Δ (Warp.slotCap («X» := X) [τ x] ∅ 0)
local notation:max "♪" d:arg => score (g.clock m) plan d

open Function

def alto (d r s) :=
  (rest g plan d r s).comp (Δ ((X).capMap (fun _ => plan.entry d)))

def tenor (d r s) :=
  (rest g plan d r s).comp (Δ ((X).capMap (fun _ => plan.flip.entry d)))

local notation "A" => alto g plan
local notation "B" => tenor g plan

private lemma alto_f (d r s m v) :
    (A d r s).f m v = (rest g plan d r s).f m (enter plan d v) := rfl

private lemma tenor_f (d r s m v) :
    (B d r s).f m v = (rest g plan d r s).f m (enter plan.flip d v) := rfl

lemma alto_zero (v) :
    (A d r s).f m v = 0 ↔ enter plan d v ∈ (♪d).hole r s := by
  rw [alto_f, rest_zero]

lemma coincide (u v) :
    (A d r s).f m u = (B d r s).f m v ↔ Blend (g.clock m) plan d r s u v := by
  rw [alto_f, tenor_f, ← sub_eq_zero, ← map_sub, rest_zero]
  rfl

lemma alto_clip (d r s m v) : (A d r s).f m ((aria g x ∅ d r).f m v) = 0 := by
  rw [alto_zero, aria_f, enter_link]
  exact Duo.hole_left _ _

lemma tenor_clip (d r s m v) : (B d r s).f m ((aria g y ∅ d s).f m v) = 0 := by
  rw [tenor_f, rest_zero, aria_f, enter_right]
  exact Duo.hole_right _ _

lemma sing (r s m v) :
    (A 0 r s).f m (⌜x⌝₀.f m v) = (B 0 r s).f m (⌜y⌝₀.f m v) := by
  rw [alto_f, tenor_f]
  apply congrArg
  exact (enter_tune («F» := (F m)) (d := 0) plan v).trans (enter_tune plan.flip v).symm

namespace Beacon
variable {g} (w : Beacon g)
include w

lemma high_mono (ne : x ≠ y)
    (f : Float S {x} d)
    (rf : Light.Fast r t) (sn : ∀ v, Light.red s v ≠ 0)
    {o} (ret : Return (g.clock 1) plan d o s)
    (u) (h : enter plan d u ∈ (♪d).hole r s) :
    u ∈ voice (g.clock m) x ∅ d r := by
  have ax := Stem.nil (K := K) x
  have flat := (w.hall.unary (p := p) ax f).flat
  have c := w.hall.couple g plan ne (f.mono (by simp)) rf sn
  refine ((aria g x ∅ d r).exact_of_one (A d r s)
    (alto_clip g plan _ _ _) flat flat c.flat.budget
    (w.hall.aria_mono g ax rf.ne _) ?_ m u).mp ((alto_zero ..).mpr h)
  intro v
  rw [alto_zero, aria_f]
  exact ⟨ret.mono, fun mem => enter_voice _ plan mem⟩

lemma detect_one {o} (ret : Return (g.clock 1) plan 0 o s)
    (v) (h : ⌜y⌝₀.f 1 v ∈ LinearMap.range ((aria g y ∅ 0 s).f 1)) :
    v = 0 :=
  ret.tune (w.tuning_inj x) h

lemma detect_Q {o} (ret : Return (g.clock 1) plan 0 o s)
    (sn : ∀ v, Light.red s v ≠ 0)
    (v) (h : ⌜y⌝₀.L p v ∈ LinearMap.range ((aria g y ∅ 0 s).L p)) :
    v = 0 := by
  have flat := (w.hall.unary (p := p) (Stem.nil y) w.hall.zero).flat
  exact ⌜y⌝₀.mono_gap _ w.hall.nominal.flat flat flat
    (w.hall.aria_mono g (Stem.nil y) sn) (w.detect_one plan ret) _ h

lemma reunion (ne : x ≠ y) (rf : Light.Fast r t) (sn : ∀ v, Light.red s v ≠ 0)
    (ret : Return (g.clock 1) plan 0 (Float S ∅ 0) s)
    (back : Return (g.clock 1) plan.flip 0 (Float S ∅ 0) r)
    (u v) (together : (A 0 r s).L p u = (B 0 r s).L p v) :
    ∃ t, u - ⌜x⌝₀.L p t ∈ LinearMap.range ((aria g x ∅ 0 r).L p) ∧
      v - ⌜y⌝₀.L p t ∈ LinearMap.range ((aria g y ∅ 0 s).L p) := by
  have flat i := (w.hall.unary (p := p) (Stem.nil i) w.hall.zero).flat
  have c := w.hall.couple g plan ne w.hall.zero rf sn
  refine ⌜x⌝₀.horizontal ⌜y⌝₀ _ _ _ _ w.hall.nominal.flat (flat x) (flat y) c.flat.budget
    (w.hall.aria_mono g (Stem.nil x) rf.ne _)
    (w.hall.aria_mono g (Stem.nil y) sn _)
    (w.detect_one plan.flip back)
    (alto_clip g plan _ _ _) (tenor_clip g plan _ _ _) (sing g plan _ _) ?_ u v together
  exact fun _ _ h => ret.harmony back w.hall.zero ((coincide g plan _ _).mp h)

end Beacon

end Concord

section Horizon

variable {a b : ℝ}

open ENV Filter

lemma threshold {P : ℝ → Prop} (h : ∀ᶠ a in atTop, P a) :
    ∃ A, 0 < A ∧ ∀ a ≥ A, 0 < a ∧ P a := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and h)
  exact ⟨A, (hA A le_rfl).1, hA⟩

lemma wide {a ρ : ℝ} (pa : 0 < a) (r : 1 < ρ) : a ≤ ρ * a :=
  le_mul_of_one_le_left pa.le r.le

namespace Beacon
variable {g} (w : Beacon g)
include w

lemma detect : Aglow.Detect S g := by
  intro y ρ r _
  obtain ⟨x, xy⟩ := exists_gt y
  have pxy : Plan (τ x) (τ y) [τ x, τ y] := List.Perm.refl _
  obtain ⟨A, pos, high⟩ := threshold (w.loud_zero pxy xy.ne.symm r)
  refine ⟨A, pos, ?_⟩
  intro a b Ha hb
  obtain ⟨pa, ret⟩ := high a Ha
  exact w.detect_Q pxy (ret hb) (fast_leg p ((wide pa r).trans hb)).ne

variable {E : Seam K} {n : ℕ} {A B : ℝ}
local notation "D" => bill x y E
local notation "f" => leg p a b ^ n
local notation "k" => leg p A B ^ n

lemma base : Bearing S x y 0 ↔ x ≠ y :=
  ⟨fun h => h.ne, fun h => ⟨h, w.hall.zero, .zero⟩⟩

lemma across (ne : x ≠ y) (pos : 0 < n) (e : Slice E)
    (ab : Span p a b) (AB : Span p A B) (th : Aglow.Thick E (2 * n - 1) a b A B)
    (hy : ∀ m, (F m).CapSeen (τ y) [τ x] {D} 0)
    (i : ∀ m, (F m).CapTo [τ y] ∅ 0 [τ x] {D} 0)
    (u v)
    (h : (Δ ((X).capRes _ (Set.empty_subset _) _)).L p u -
          (Δ ((X).capMap i)).L p v ∈
      LinearMap.range ((Δ (g.capOne x {D} 0 f)).L p) ⊔
      LinearMap.range ((Δ (g.capAct y hy k)).L p)) :
    (alto g plan 0 f k).L p u = (tenor g plan 0 f k).L p v := by
  have th' : Aglow.Thick E ((2 * n - 1 : ℕ) : ℝ) a b A B := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    exact th
  refine Tower.Hom.L_match _ _ _ _ _ _ ?_ u v h
  intro m u' v' hi
  rw [coincide, Blend]
  have j := w.edge plan (d := 0) (m := m) ne e
  rw [← w.hoop plan (w.base.mpr ne) (by omega) (by omega)
    e ab AB th' (hy m) j, map_sub]
  rw [show Γ j.map (enter plan 0 u') =
    Γ ((F m).capRes _ (Set.empty_subset _) _) u' from pass _ _ _,
    show Γ j.map (enter plan.flip 0 v') = Γ (i m).map v' from pass _ _ _]
  exact hi

lemma horizontal : Aglow.Horizontal S g := by
  intro x y ne ρ r _
  have pxy : Plan (τ x) (τ y) [τ x, τ y] := List.Perm.refl _
  obtain ⟨M, pos, high⟩ := threshold
    ((w.loud_zero pxy ne r).and (w.loud_zero pxy.flip ne.symm r))
  refine ⟨M, pos, ?_⟩
  intro a b A B Ha h sh HA h' sh' n pn E nn cp th hy i u v hyp
  obtain ⟨pa, _, rx⟩ := high a Ha
  obtain ⟨pA, ry, _⟩ := high A HA
  have ab : Span p a b := ⟨pa, (wide pa r).trans h, sh⟩
  have AB : Span p A B := ⟨pA, (wide pA r).trans h', sh'⟩
  exact w.reunion pxy ne ((fast_leg p ab.le).pow n) ((fast_leg p AB.le).pow n).ne
    ((ry h').dvd (dvd_pow_self _ pn.ne')) ((rx h).dvd (dvd_pow_self _ pn.ne')) _ _
    (w.across pxy ne pn ⟨nn, cp⟩ ab AB th hy i u v hyp)

end Beacon

end Horizon

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
