module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Market

/-!
# Depth transport

Shift fees at the old-root leaf, plus travel via the two-pin chord.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

open Real (exp)
open Filter
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

variable {i : ℕ} {lo L H : ℝ}

/-- Height and support constraints on one leaf. -/
structure Reach (X : Test) (i : ℕ) (lo L H : ℝ) : Prop where
  length : 0 ≤ L
  bound : ∀ t, X.win i t ≤ H
  range : ∀ t, 0 < X.win i t → t ∈ Set.Icc lo (lo+L)

lemma Reach.nonneg (p : Reach X i lo L H) : 0 ≤ H :=
  ((X.win i).nonneg 0).trans (p.bound 0)

omit [MeasurableSpace K] [BorelSpace K] in
lemma Reach.edge (p : Reach X i lo L H) (z : TimeGroup K) :
    X.edge K i z ≤ H ∧ (0 < X.edge K i z → z.1.toAdd ∈ Set.Icc lo (lo+L)) := by
  rw [Test.edge, Seam.tint_apply]
  split
  · exact ⟨p.bound _,p.range _⟩
  · exact ⟨p.nonneg,by simp⟩

/-- Buy depth u across the edge, at price t in old-root units (the
color change fee will be additional). -/
lemma lift_gain (ch : (S.F M).Chord) (l : X ≤ Y) (ne : X.root ≠ Y.root)
    (p : Reach X Y.root lo L H)
    (v : VPlace) {η t u : ℝ} (n : 0 < η) (s : η < 1) (hu : 0 ≤ u)
    (ht : (L + 3 * (v.period + 1)) / η^2 * H ≤ t)
    (ht' : exp (-lo) * u / (1-η)^2 ≤ t) :
    (J.port M X).Gain (tack K Y.root (t • Pin.base v) - tack K X.root (u • Pin.base v)) :=
  (J.port M X).earn (l.1.1 Y.rooted) X.rooted (X.branch K (turn_leaf l ne))
    (smul_nonneg hu (Pin.base_nonneg _))
    (ch ne.symm (X.bud K Y.root).1 p.length
      (fun z => (p.edge z).2) (fun z => (p.edge z).1) v n s hu ht ht')

variable {R : ℝ}

lemma sink_gain (ch : (S.F M).Chord) (l : X ≤ Y) (ne : X.root ≠ Y.root)
    (p : Reach X Y.root (-R) (2*R) H)
    (v : VPlace) {t u : ℝ} (ht : 0 ≤ t)
    (hu : (2*R + 3 * (v.period + 1)) / (1/2)^2 * (exp R * H) ≤ u)
    (hu' : exp R * t / (1-1/2)^2 ≤ u) :
    (J.port M X).Gain (tack K Y.root ((-t) • Pin.base v) -
                        tack K X.root ((-u) • Pin.base v)) := by
  rw [neg_smul,neg_smul,map_neg,map_neg,neg_sub_neg]
  let e := turn (X.edge K Y.root)
  have w (z) (h : 0 < e z) : z.1.toAdd ∈ Set.Icc (-R) (-R+2*R) := by
    rw [show e = _ from Seam.turn_eq_flip _,Seam.flip_apply] at h
    obtain ⟨a,b⟩ := (p.edge z⁻¹).2 (pos_of_mul_pos_right h (Real.exp_pos _).le)
    change -R ≤ -z.1.toAdd at a
    change -z.1.toAdd ≤ _ at b
    constructor <;> linarith
  have b z : e z ≤ exp R * H := by
    rcases le_or_gt (e z) 0 with h|h
    · exact h.trans (mul_nonneg (Real.exp_pos _).le p.nonneg)
    rw [show e = _ from Seam.turn_eq_flip _,Seam.flip_apply]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le.mp (w z h).1)) (p.edge z⁻¹).1
      ((X.bud K Y.root).1 _) (Real.exp_pos _).le
  refine (J.port M X).earn X.rooted (l.1.1 Y.rooted)
    (a := seam X.root Y.root e) ?_ (smul_nonneg ht (Pin.base_nonneg _)) ?_
  · rw [show e = turn _ from rfl,seam_turn]; exact X.branch K (turn_leaf l ne)
  exact ch ne (Seam.flip_nonneg.mpr (X.bud K Y.root).1)
    p.length w b v (η:=1/2) (by norm_num) (by norm_num) ht hu (by simpa using hu')


/-- A uniform bound across the root change. -/
def Route (a : Dye M) (B) (v) (R d source target : ℝ) :=
  ∀ {X Y} (l : X ≤ Y), X.root ≠ Y.root → (X.win Y.root).Short B →
    (∀ t, X.win Y.root t ≤ R) → (∀ t, 0 < X.win Y.root t → |t-d| ≤ R) →
    (J.fil M Y).tail v source ≤
      ((J.fil M X).tail v target).comap ((J.album.switch a l).loc v)

variable (m : J.Market) (basic : J.album.Basic) (ch : (S.F M).Chord)
    {a : Dye M} (ha : a.Action) {B : ℝ} (h : 0 < B) (v : VPlace) (n : 0 ≤ R)
include m basic ch ha h n

theorem route_forward (s : ℝ) : ∃ u, J.Route a B v R 0 s u := by
  obtain ⟨b,w⟩ := m.wind ha h
  let t := max (R * b v - s) 0
  let u := max ((2*R + 3 * (v.period + 1)) / (1/2)^2 * (exp R * R)) (exp R * t / (1-1/2)^2)
  refine ⟨-u, ?_⟩
  intro X Y l ne sh bd sp
  have p : Reach X Y.root (-R) (2*R) R :=
    ⟨by positivity, bd, fun x hx => by
      obtain ⟨_,_⟩ := abs_le.mp (sp x hx)
      constructor <;> linarith⟩
  have d : -t + R * b v ≤ s := by linarith [show R * b v - s ≤ t from le_max_left ..]
  exact ((J.fil M Y).anti v d).trans (w.tail m.dapper basic ha l ne sh bd v
    (J.sink_gain ch l ne p v (le_max_right ..) (le_max_left ..) (le_max_right ..)))

private theorem route_pos :
    ∃ c, ∀ d t, ∀ u : ℝ, 0 ≤ u →
      1 ≤ t → exp (-(d-R)) * u / (1-1/2)^2 ≤ t → ∀ r, r ≤ u →
      J.Route a B v R d (c + t) r := by
  obtain ⟨b,w⟩ := m.wind ha h
  let C := (2*R + 3 * (v.period + 1)) / (1/2)^2 * R
  have cp : 0 ≤ C := by have := v.period_nonneg; unfold C; positivity
  refine ⟨C + R * b v, ?_⟩
  intro d t u hu ht up r le X Y l ne sh bd sp
  have p : Reach X Y.root (d-R) (2*R) R :=
    ⟨by positivity, bd, fun x hx => by
      obtain ⟨_,_⟩ := abs_le.mp (sp x hx)
      constructor <;> linarith⟩
  rw [add_right_comm]
  exact (w.tail m.dapper basic ha l ne sh bd v
    (J.lift_gain ch l ne p v (η:=1/2) (by norm_num) (by norm_num) hu
      (le_add_of_nonneg_right (by linarith)) (up.trans (le_add_of_nonneg_left cp)))).trans
      (Submodule.comap_mono ((J.fil M X).anti v le))

theorem route_back (r) : ∃ s, J.Route a B v R 0 s r :=
  let ⟨_,f⟩ := J.route_pos m basic ch ha h v n
  ⟨_, f 0 _ (max r 0) (le_max_right ..) (le_max_left ..) (le_max_right ..) r (le_max_left ..)⟩


theorem route_lift : ∃ s, ∀ r, ∀ᶠ d in atTop, J.Route a B v R d s r := by
  obtain ⟨c,f⟩ := J.route_pos m basic ch ha h v n
  refine ⟨c+1, fun r => ?_⟩
  let u := max r 0
  filter_upwards [eventually_ge_atTop (4 * u + R)] with d hd
  refine f d 1 u (le_max_right ..) le_rfl ?_ r (le_max_left ..)
  rw [Real.exp_neg, mul_div_assoc, ← div_eq_inv_mul]
  rw [div_le_iff₀ (Real.exp_pos _)]
  rw [show u / (1 - 1/2)^2 = 4*u by ring]
  linarith [Real.add_one_le_exp (d-R)]

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
