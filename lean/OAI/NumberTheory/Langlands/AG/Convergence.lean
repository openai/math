module

public import OAI.NumberTheory.Langlands.AG.Spot.Fence

/-! # Height convergence on fences -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter VHeight

variable {k : Type} [Field k]

lemma ValEnv.Bears.dvd_iff {A : ValEnv k} {a b : A.R} {r s : ℝ}
    (ha : A.Bears a r) (hb : A.Bears b s) : a ∣ b ↔ r ≤ s := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨u, hu⟩ := ValEnv.Bears.exists_val (right_ne_zero_of_mul hb.1)
    rw [hb.unique (ha.mul hu)]
    exact le_add_of_nonneg_right hu.nonneg
  · intro h
    exact A.dvd_of_val_le ha.1 (fun _ => by rw [ha.2, hb.2]; exact h)

lemma VHeight.MinVal.bears {A : ValEnv k} {ι : Type} {g : ι → A.R} {r : ℝ}
    (h : MinVal A g r) (i : ι) (hi : ∀ j, g i ∣ g j) : A.Bears (g i) r := by
  obtain ⟨le, j, hj, rfl⟩ := h
  have hn := ne_zero_of_dvd_ne_zero hj (hi j)
  exact ⟨hn, le_antisymm
    ((ValEnv.Bears.dvd_iff ⟨hn, rfl⟩ ⟨hj, rfl⟩).mp (hi j)) (le i hn)⟩

namespace Spot

private lemma between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ n m : ℕ, (m : ℝ) > 0 ∧ a < n / (m : ℝ) ∧ n / (m : ℝ) < b := by
  obtain ⟨x, l, r⟩ := exists_rat_btwn h
  have hx : 0 ≤ x := by exact_mod_cast ha.trans l.le
  erw [← NNRat.cast_mk x hx, NNRat.cast_def] at l r
  exact ⟨_, _, by exact_mod_cast NNRat.den_pos _, l, r⟩

variable {X : Space k} {G : GD X} {t : Parameter G} {h : VHeight t}

private def weight (s : (unit X).Sec) (n : ℕ) : (unit X).Sec where
  eval {A} x := (s.eval x : A)^n
  naturality := by
    rintro A B x _ f rfl
    have e : f.hom (s.eval x) = _ := s.naturality f rfl
    exact (map_pow f.hom _ n).trans (congrArg (· ^ n) e)

def Converges [ChartedAPI k] (hx : Charted X) (w : Spot t) (h : VHeight t) : Prop :=
  Tendsto (fun u => u.eval h) (fence hx w) (nhds (w.eval h))

variable [ChartedAPI k] [AmpleAPI]

lemma converges_of_sec (hx : Charted X) (w : Spot t) [IsAlgClosed w.A.K]
    (s : (unit X).Sec)
    (hw : w.A.Bears (s.eval w.x) (h w.A ⟨w.x, w.ne⟩))
    (ev : ∀ᶠ u in fence hx w, u.A.Bears (s.eval u.x) (h u.A ⟨u.x, u.ne⟩)) :
    Converges hx w h := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with neg | pos
    · exact ev.mono (fun u b => neg.trans_le (div_nonneg b.nonneg u.scale_pos.le))
    obtain ⟨n, m, mp, l, r⟩ := between pos ha
    have hle := (div_le_div_iff₀ mp w.scale_pos).mp r.le
    rw [mul_comm _ (m : ℝ)] at hle
    filter_upwards [ev, w.dvd hx (weight t.sec n) (weight s m)
      (((w.bears.pow n).dvd_iff (hw.pow m)).mpr hle)] with u b d
    apply l.trans_le
    apply (div_le_div_iff₀ mp u.scale_pos).mpr
    rw [mul_comm _ (m : ℝ)]
    exact ((u.bears.pow n).dvd_iff (b.pow m)).mp d
  · intro a ha
    obtain ⟨n, m, mp, l, r⟩ := between (div_nonneg hw.nonneg w.scale_pos.le) ha
    have hle := (div_le_div_iff₀ w.scale_pos mp).mp l.le
    rw [mul_comm _ (m : ℝ)] at hle
    filter_upwards [ev, w.dvd hx (weight s m) (weight t.sec n)
      (((hw.pow m).dvd_iff (w.bears.pow n)).mpr hle)] with u b d
    apply lt_of_le_of_lt _ r
    apply (div_le_div_iff₀ u.scale_pos mp).mpr
    rw [mul_comm _ (m : ℝ)]
    exact ((b.pow m).dvd_iff (u.bears.pow n)).mp d

lemma converges_byList (hx : Charted X) (w : Spot t) [IsAlgClosed w.A.K]
    (hv : ByList h) : Converges hx w h := by
  obtain ⟨ι, _, s, hm⟩ := hv
  obtain ⟨l, i, hi, eq⟩ := hm _ _ w.ne
  refine converges_of_sec hx w (s i) ⟨hi, eq.symm⟩ ?_
  have ev (j) := w.dvd hx (s i) (s j)
    (w.A.dvd_of_val_le hi (fun a => eq.symm.le.trans (l j a)))
  exact (eventually_all.mpr ev).mono fun u hu => (hm _ _ u.ne).bears i hu

lemma converges_listed (hx : Charted X) (w : Spot t) [IsAlgClosed w.A.K]
    (hv : Listed h) : Converges hx w h := by
  obtain ⟨n, m, pos, b⟩ := hv
  let H := n • h + m • scalar t
  have c : Continuous (fun x : ℝ => (x - m) / n) :=
    (continuous_id'.sub continuous_const).div_const _
  have e (u : Spot t) : u.eval h = (u.eval H - m) / n := by
    have np : (n : ℝ) > 0 := by exact_mod_cast pos
    change _ / u.scale = ((n • h u.A ⟨u.x, u.ne⟩ + m • u.scale) / u.scale - _) / _
    rw [nsmul_eq_mul, nsmul_eq_mul]
    field_simp [np.ne', u.scale_pos.ne']
    ring
  unfold Converges
  simp_rw [e]
  exact (c.tendsto _).comp (converges_byList hx w b)

omit [ChartedAPI k] [AmpleAPI] in
private lemma spot_eq {A : ValEnv k} {x y : X A.R} (e : x = y) {a b c d} :
    (⟨A, x, a, b⟩ : Spot t) = ⟨A, y, c, d⟩ := by cases e; rfl

lemma converges_verdant [ChartedExtra k] (hx : Charted X)
    (w : Spot t) [IsAlgClosed w.A.K]
    (hv : Verdant h) : Converges hx w h := by
  obtain ⟨A, f, hf, ⟨y, ey⟩, l⟩ := hv.piece hx (w.A.center w.x)
  obtain ⟨v, e, -⟩ := w.A.etale_lift hf.etale _ _ ey
  have r : (t.over f).val v = t.val w.x := congrArg t.val e
  let z : Spot (t.over f) := ⟨w.A, v, r ▸ w.ne, r ▸ w.pos⟩
  have eq : push f (t := t) z = w := spot_eq e
  have : IsAlgClosed z.A.K := ‹IsAlgClosed w.A.K›
  rw [← eq]
  exact descend hx hf.domain.charted z (converges_listed hf.domain.charted z l)

end Spot

end OAI.NumberTheory.Langlands.AG
