module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Load
import OAI.NumberTheory.Langlands.BlochKato.SR.Crown.Seeds

/-!
# Passing pressure capital to the sky

Interface at the anchor-level grove: two gauges, reserve bounds, draw
cost comparison for plus via axis assay (using temperatures), shear,
grade with leakage. We build sky wealth from these using tightness.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S}

@[expose] public section
namespace Arena
variable (A : Arena T)

def arrears (l : ℕ) : ℝ :=
  ∑ o, ∑ j ∈ Finset.Ico l (A.s.K + 1),
    stakeW A.s.C j * A.leak o (A.g.o T.nil) (5 * j)

def Smooth : Prop :=
  ∀ o j, j ≤ A.s.K → DifferentiableAt ℝ (A.J o (A.g.o T.nil)) (5 * j)

/-- Pressure funds at an anchor. C uniform in anchors is a shear
allowance. -/
structure Stock (F : Funds (A.g.X T.bed)) (C : ℝ) : Prop
    extends F.Bounds (mass n m) where
  center : F.G (A.g.o _) = 0
  nil o : F.usual o (A.g.o _) 0 = 0
  cap o : |F.plus o (A.g.o _) 0| ≤ C
  shear o x r :
    F.usual o (A.g.split (T.bedJoin o) x 0) r - C ≤
      F.plus o (A.g.split (T.bedJoin o) x r) r
  draw o x y r s (a : ℝ) (ha : 0 < a) :
    ((A.axis o (A.row o a) x - A.axis o (A.row o a) y) + a*(s-r)
        - T.d * (F.plus o x r - F.plus o y s))^2 ≤
      (dist x y ^ 2 + (r-s)^2) * ((a-T.d)^2 + a^2)
  grade : A.Smooth → ∀ l, l ≤ A.s.K + 1 →
    F.Grade (A.g.d T.bed) (mass n m) T.ζ A.s.C l (A.arrears l)

end Arena
end

namespace Sky

variable {Y : Sky T}

lemma arrears (h : Y.Tight) (ε) (he : 0 < ε) :
    ∃ l : ℕ, ∀ᶠ p in Y.U.f, (Y.A p).arrears l ≤ ε := by
  obtain ⟨l,hl⟩ := h.tail _ (half_pos he)
  use l
  filter_upwards [hl] with p hp
  rw [Arena.arrears, Fintype.sum_bool]
  exact (add_le_add (hp true) (hp false)).trans_eq (add_halves _)

section
variable (Y)
abbrev Finances := ∀ p, Funds ((Y.A p).g.X T.bed)

def save (f : Y.Finances) : Funds (Y.g.X T.bed) where
  G x := limUnder Y.U.f fun p => (f p).G (Y.Z.rep _ x p)
  usual o x r := limUnder Y.U.f fun p => (f p).usual o (Y.Z.rep _ x p) r
  plus o x r := limUnder Y.U.f fun p => (f p).plus o (Y.Z.rep _ x p) r

end


lemma keeps (st : Y.Stable) {g : ∀ p, (Y.A p).g.X T.bed → ℝ} {C M}
    (h : ∀ p, |g p ((Y.A p).g.o T.bed)| ≤ C)
    (lip : ∀ p x y, g p y - g p x ≤ M * dist x y)
    {x} {u} (hx : Y.Z.Sees u x) :
    Tendsto (fun p => g p (u p)) Y.U.f
      (𝓝 (limUnder Y.U.f fun p => g p (Y.Z.rep _ x p))) := by
  have r := Y.Z.sees_rep x
  have d := (st.crown.origin T.bed).dist_tends r
  have up := (d.const_mul M).add_const C
  have hc := limit_of_bounds (w := fun p => g p (Y.Z.rep _ x p)) up.neg up
    (Eventually.of_forall fun p => by
      constructor
      · rw [dist_comm]
        linear_combination lip p (Y.Z.rep _ x p) ((Y.A p).g.o _) + (abs_le.mp (h p)).1
      · linear_combination lip p ((Y.A p).g.o _) (Y.Z.rep _ x p) + (abs_le.mp (h p)).2)
  have d := (hx.dist_tends r).const_mul M
  rw [dist_self, mul_zero] at d
  have m := hc.sub d
  have p := hc.add d
  rw [sub_zero] at m
  rw [add_zero] at p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le m p
    (fun i => sub_le_comm.mpr (lip ..)) (fun i => ?_)
  rw [dist_comm]
  exact le_add_of_sub_left_le (lip ..)

lemma gauge (st : Y.Stable) {g : ∀ p, (Y.A p).g.X T.bed → ℝ → ℝ} {C}
    (h : ∀ p, |g p ((Y.A p).g.o T.bed) 0| ≤ C)
    (lip : ∀ p, Funds.Gauge (g p))
    (r : ℝ) {x} {u} (hx : Y.Z.Sees u x) :
    Tendsto (fun p => g p (u p) r) Y.U.f
      (𝓝 (limUnder Y.U.f fun p => g p (Y.Z.rep _ x p) r)) := by
  refine keeps st (g := fun p x => g p x r) (C := |r| + C) (M := 1) ?_ ?_ hx
  · intro p
    let w := (Y.A p).g.o T.bed
    have hl : |g p w r - g p w 0| ≤ |r| := by
      rw [← sq_le_sq]
      simpa using lip p w w r 0
    simpa [w] using (abs_add_le ..).trans (add_le_add hl (h p))
  · intro p x y
    rw [dist_comm, one_mul]
    exact le_of_sq_le_sq (by simpa using lip p y x r r) dist_nonneg


variable (st : Y.Stable) {f : Y.Finances} {C}
  (h : ∀ p, (Y.A p).Stock (f p) C)

section
include st h
variable {x : Y.g.X T.bed} {u}

lemma save_G (hx : Y.Z.Sees u x) :
    Tendsto (fun p => (f p).G (u p)) Y.U.f (𝓝 ((Y.save f).G x)) :=
  keeps st (C := 0) (fun p => by rw [(h p).center, abs_zero]) (fun p => (h p).G) hx

lemma save_usual (o r) (hx : Y.Z.Sees u x) :
    Tendsto (fun p => (f p).usual o (u p) r) Y.U.f (𝓝 ((Y.save f).usual o x r)) :=
  gauge st (C := 0) (fun p => by rw [(h p).nil, abs_zero]) (fun p => (h p).usual o) r hx

lemma save_plus (o r) (hx : Y.Z.Sees u x) :
    Tendsto (fun p => (f p).plus o (u p) r) Y.U.f (𝓝 ((Y.save f).plus o x r)) :=
  gauge st (fun p => (h p).cap o) (fun p => (h p).plus o) r hx

lemma save_head (hx : Y.Z.Sees u x) (l L) :
    Tendsto (fun p => (f p).head Y.C l (u p) L) Y.U.f (𝓝 ((Y.save f).head Y.C l x L)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    (((save_plus st h _ _ hx).sub (save_usual st h _ _ hx)).sub_const L).const_mul _

end


lemma wins {d k D : ℝ} (hd : 0 < d) (hk : 0 < k)
    (h : ∀ a : ℝ, 0 < a →
      (a*k + a*k - d*D)^2 ≤ (k^2+k^2)*((a-d)^2 + a^2)) : k ≤ D := by
  by_contra! hD
  have hp : 0 < (k-D) := sub_pos.mpr hD
  obtain ⟨a,ha⟩ := exists_gt ((2*k^2*d^2)/(4*d*k*(k-D)))
  specialize h a (lt_trans (by positivity) ha)
  rw [div_lt_iff₀ (by positivity)] at ha
  exact (show 0 < (0:ℝ) by linear_combination ha + h + sq_nonneg (d*D)).false

include st h

lemma save_draw {o y} (hy : Y.Line o y) (t u : ℝ) (htu : t ≤ u) :
    u - t ≤ (Y.save f).plus o (y t) t - (Y.save f).plus o (y u) u := by
  obtain (ht | rfl) := htu.lt_or_eq
  swap; · simp
  apply wins (st.arena 0).d_pos (sub_pos.mpr ht)
  intro a ha
  have g :=
    (((hy.axis t u ha).add_const (a*(u-t))).sub
      (((save_plus st h o t (Y.Z.sees_rep (y t))).sub
        (save_plus st h o u (Y.Z.sees_rep (y u)))).const_mul T.d)).pow 2
  have k := (((Y.Z.tends _ (y t) (y u)).pow 2).add_const ((t-u)^2)).mul_const
      ((a-T.d)^2 + a^2)
  have k' := le_of_tendsto_of_tendsto' g k fun p => (h p).draw _ _ _ _ _ _ ha

  rwa [hy.iso.dist_eq, Real.dist_eq, sq_abs, show (t-u)^2 = (u-t)^2 by ring] at k'

lemma save_bounds : (Y.save f).Bounds (mass n m) where
  G x y := le_of_tendsto_of_tendsto'
    ((save_G st h (Y.Z.sees_rep y)).sub (save_G st h (Y.Z.sees_rep x)))
    ((Y.Z.tends _ x y).const_mul _) fun p => (h p).G _ _
  usual o x y r s := le_of_tendsto_of_tendsto'
    (((save_usual st h o r (Y.Z.sees_rep x)).sub (save_usual st h o s (Y.Z.sees_rep y))).pow 2)
    (((Y.Z.tends _ x y).pow 2).add_const _) fun p => (h p).usual _ _ _ _ _
  plus o x y r s := le_of_tendsto_of_tendsto'
    (((save_plus st h o r (Y.Z.sees_rep x)).sub (save_plus st h o s (Y.Z.sees_rep y))).pow 2)
    (((Y.Z.tends _ x y).pow 2).add_const _) fun p => (h p).plus _ _ _ _ _


lemma save_grade (tight : Y.Tight) (ε) (he : 0 < ε) :
    ∃ l, (Y.save f).Grade (Y.g.d T.bed) (mass n m) T.ζ Y.C l ε := by
  obtain ⟨l,hl⟩ := arrears tight ε he
  refine ⟨l, ?_⟩
  intro x hx L hL
  let := st.rich
  obtain ⟨u,hu,hm,hv⟩ := st.crown.liftDom hx
  apply le_of_tendsto
    (((((hv false).add (hv true)).add (save_G st h hu)).add_const _).add (save_head st h hu l L))
  filter_upwards [hl, hm, st.K.eventually (eventually_ge_atTop l)] with p hp hmem hlarge
  rw [← st.w p]
  exact ((h p).grade (tight.smooth p) l (Nat.le_succ_of_le hlarge) (u p) hmem L hL).trans
    (mul_le_mul_of_nonneg_right hp hL)

lemma wealthy (tight : Y.Tight) : Y.Wealth (Y.save f) where
  toBounds := save_bounds st h
  draw := save_draw st h
  w := by rw [← st.w 0]; exact (Y.A 0).s.cpos
  reserve := st.crown.capped.reserve _
  grade := save_grade st h tight
  shear := by
    refine ⟨C, fun o x r => ?_⟩
    exact le_of_tendsto_of_tendsto'
      ((save_usual st h o r (st.crown.ins _ _ (Y.Z.sees_rep x))).sub_const _)
      (save_plus st h o r (st.crown.ins _ _ (Y.Z.sees_rep x)))
      fun p => (h p).shear ..


omit h in
/-- Pressure transfer. -/
public theorem wealth (tight : Y.Tight) {C : ℝ} (funded : ∀ p, ∃ F, (Y.A p).Stock F C) :
    ∃ F, Y.Wealth F := by
  choose f h using funded
  exact ⟨_, wealthy st h tight⟩

end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
