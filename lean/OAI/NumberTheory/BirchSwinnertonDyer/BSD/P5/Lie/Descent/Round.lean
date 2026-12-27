module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Rota
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Show

/-!
# From trials to approximate pairs

Unpack a trial. Finite generation identities; action on lattice
sections; and archimedean bounds.

`Round.pack`: for one column (X,f), map u ↦ (Xu,fu).
`Team`: sequence of trials at precision n (infinitely many for
convenience, of which we'll take the logarithmic initial segment).
`Team.stack`: sum of such pairs.
`Team.stack_count`, `Team.stack_cost`: entropy lower bound and
loss upper bound to impose desired conditions on that sum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

section
variable {r : Realization} {p : Nat.Primes} {y t : Type}

lemma depth_chart_π (n : ℕ) :
    (depth r p y n).preimage (chartIn r p y) = Part.preimage ⊥ (vecMap y (r.fcπ p n)) := by
  ext U z
  change depth r p y n _ ↔ _ = 0
  rw [depth_chart_iff,
    ← mk_red_iff (r.W.tf_unit p _ (pow_pos p.2.pos n)) z,
    ← r.mk_fcIso, vecMap_comp, comp_apply,
    ← (injective (vecMap y (r.fcIso p n).hom)).eq_iff, PreAb.Hom.app_zero]

variable [Finite t] [Finite y]

lemma pay_depth {m : Matrix y t (r.F p)} (hi : (r.lie p).FI m) (n : ℕ) :
    h (depth r p t 0) ((depth r p y n).preimage (vfin m)) = (r.lie p).len m n := by
  obtain ⟨m, rfl⟩ := (r.lie_FI p).mp hi
  let s := vecMat (m.map (r.fci p))
  have sq : s ≫ chartIn r p y = chartIn r p t ≫ vfin (m.map (r.fi p).subtype) :=
    vecMat_vecMap _ (fun a b => (r.unitι_fc p (m a b)).symm)
  have sq' : s ≫ vecMap y (r.fcπ p n) = vecMap t (r.fcπ p n) ≫ r.vecRed p n m :=
    vecMat_vecMap _ (fun a b => r.fci_π p (m a b) n)
  rw [depth_zero, h_image, ← Part.preimage_comp, ← sq, Part.preimage_comp, depth_chart_π,
    ← Part.preimage_comp, sq', Part.preimage_comp, ← h_image, Part.image_top, ← h_image,
    r.lie_len]
  rfl

lemma pay_arch (M : Matrix y t (End r.W.arch)) {s a u : ℝ}
    (b : exp (s+a) ≤ u) :
    h (ball r t (exp s))
      (((B r y).ball u).preimage (ar r t ≫ (Ban.vecMat M).hom)) ≤
      ocost (Ban.vecMat M) a := by
  rw [Ban.ocost_scaled_preimage _ _ (exp_pos s),
    ← exp_add,add_comm a s,Part.preimage_comp,← h_image]
  exact h_mono (Part.image_le_iff_le_preimage.mpr inf_le_right)
    (Part.preimage_mono _ ((B r y).gauge.ball_mono b))

lemma pay_ball {M : Matrix y t r.AQ} (mi : ∀ a b, M a b ∈ r.W.iAQ)
    {s a u : ℝ} (b : s+a ≤ u) :
    h (ball r t (exp s)) ((ball r y (exp u)).preimage (rat M)) ≤
      ocost (Ban.vecMat (M.map r.W.archAQ)) a := by
  have m : ball r t (exp s) ≤ (box r y).preimage (rat M) :=
    fun _ _ h => rat_box mi h.1
  rw [ball.eq_1 r y,Part.preimage_inf,h_inf_of_le m,← Part.preimage_comp,rat_ar]
  exact pay_arch _ (exp_le_exp.mpr b)

end

namespace Desk
open Ops

variable {r : Realization} {p : Nat.Primes} {x y : Type} [Fintype x] [Fintype y]

abbrev Round (D : Desk r p x y) (k d w n : ℕ) :=
  (r.lie p).Show D.E D.cp D.cr k d w n

variable {D : Desk r p x y} {k d w n : ℕ}

namespace Round
variable (T : D.Round k d w n) (i : Fin w)

/-- f acting on arithmetic wires. -/
abbrev q (z : Type) [Finite z] : Q r z ⟶ Q r z :=
  rat (parcel z (T.f i))

/-- f acting on finite wires. -/
abbrev v (z : Type) [Finite z] : A r p z ⟶ A r p z :=
  vfin (parcel z (r.af p (T.f i)))

abbrev l : A r p y ⟶ A r p y := vfin (parcel y (T.L i))

lemma square (z : Type) [Finite z] : T.q i z ≫ ad r p z = ad r p z ≫ T.v i z := by
  rw [q, rat_ad, parcel_map]

lemma integral (m) :
    (depth r p y m).image (T.v i y) ≤ depth r p y m :=
  Part.image_le_iff_le_preimage.mpr fun _ _ hz =>
    vfin_depth (parcel_mem (r.af_mem p (T.aif i))) hz

lemma lint (m) :
    (depth r p y m).image (T.l i) ≤ depth r p y m :=
  Part.image_le_iff_le_preimage.mpr fun _ _ hz =>
    vfin_depth (parcel_mem (T.fiL i)) hz

lemma cover : ∑ i, T.v i y ≫ T.l i = p.val ^ k • 𝟙 _ := by
  classical
  have e : ∑ i, T.L i * r.af p (T.f i) = (p.val : r.F p) ^ k := T.sum_L
  simp_rw [v, l, ← vfin_mul, parcel_eq_scalar, ← map_mul]
  rw [← map_sum, ← map_sum, e, ← Nat.cast_pow, map_natCast, ← nsmul_one, map_nsmul, vfin_one]

lemma fresh (S : D.Round k d w n) (h : T.Cross S) (j) :
    S.v j y ≫ T.l i = T.l i ≫ S.v j y := by
  classical
  have e : Commute (T.L i) (r.af p (S.f j)) := (h i j).2
  rw [v, l, ← vfin_mul, ← vfin_mul, parcel_eq_scalar, parcel_eq_scalar,
    ← map_mul, ← map_mul, e.eq]

def test := (depth r p y n).preimage
  (ad r p y ≫ vfin (D.cp * (T.X i).map (r.af p) - parcel y (r.af p (T.f i))))

lemma test_cost (R : ℝ) : h (ball r y R) (T.test i) ≤ flake n := by
  have sub : (ball r y R).image (ad r p y) ≤ depth r p y 0 :=
    Part.image_le_iff_le_preimage.mpr fun _ u z => box_depth (p := p) (y := u) z.1
  rw [test, Part.preimage_comp, ← h_image]
  exact (h_mono_left sub _).trans ((pay_depth (T.approx i).1 n).le.trans (T.approx i).2)

lemma front {U} {u : Q r y U} (h : T.test i u) :
    depth r p y n (vfin D.cp (ad r p x (rat (T.X i) u)) - T.v i y (ad r p y u)) := by
  rwa [test, Part.preimage_apply, comp_apply, map_sub, vfin_mul, sub_apply, comp_apply,
    ← ad_rat] at h

lemma commute :
    T.v i x ≫ vfin D.cp = vfin D.cp ≫ T.v i y := by
  rw [← vfin_mul, ← vfin_mul]
  exact congrArg vfin (T.central i)

def pack : Q r y ⟶ Docket r x y :=
  pair (rat (T.X i)) (T.q i y)

lemma pack_congr :
    T.test i ≤ (D.congr n).preimage (T.pack i) := by
  intro U u h
  rw [Part.preimage_apply, Desk.congr, Part.inf_apply, D.fixed_iff]
  constructor
  · change rat D.E (rat (T.X i) u) = rat (T.X i) u
    rw [← comp_apply, ← rat_mul, T.proj]
  · change depth r p y n
      (vfin D.cp (ad r p x (rat (T.X i) u)) - (T.q i y ≫ ad r p y) u)
    rw [T.square]
    exact T.front i h

lemma pack_diff :
    T.pack i ≫ D.diff =
      ar r y ≫ (Ban.vecMat (D.cr * (T.X i).map r.W.archAQ -
        (parcel y (T.f i)).map r.W.archAQ)).hom := by
  rw [map_sub, Ban.vecMat_mul, Ban.sub_hom, Ban.comp_hom,
    diff, Preadditive.comp_sub, Preadditive.comp_sub,
    ← rat_ar, ← Category.assoc (ar r y), ← rat_ar]
  rfl

lemma pack_box (t : ℝ) :
    (boxPair t).preimage (T.pack i) =
      (ball r x t).preimage (rat (T.X i)) ⊓ (ball r y t).preimage (T.q i y) := rfl

lemma pack_cost (s : ℝ) :
    h ((ball r y (exp s)).image (T.pack i))
        (D.approx (exp (s + polylog d n)) (exp (s + -n)) n) ≤ 4 * flake n := by
  rw [show 4 * flake n = flake n + flake n + flake n + flake n by ring,
    h_image, Desk.approx, Part.preimage_inf, Part.preimage_inf]
  refine (h_inf_le ..).trans (add_le_add ?_ ?_)
  · refine (h_inf_le ..).trans (add_le_add ?_
      ((h_anti_right _ (T.pack_congr i)).trans (T.test_cost i _)))
    rw [T.pack_box]
    exact (h_inf_le ..).trans (add_le_add
      ((pay_ball (T.aiX i) le_rfl).trans (T.growX i))
      ((pay_ball (parcel_mem (T.aif i)) le_rfl).trans (T.growy i)))
  · rw [Desk.close, ← Part.preimage_comp, T.pack_diff]
    exact (pay_arch _ le_rfl).trans (T.close i)

end Round

structure Team (D : Desk r p x y) (k d w n : ℕ) where
  width : 0 < w
  round : ℕ → D.Round k d w n
  pairwise : Pairwise (fun a b => (round a).Cross (round b))

namespace Team

variable (T : D.Team k d w n)

def rota : Rota r p y w k where
  Y a i := (T.round a).q i y
  f a i := (T.round a).v i y
  L a i := (T.round a).l i
  square _ _ := Round.square ..
  integral_f _ _ _ := Round.integral ..
  integral_L _ _ _ := Round.lint ..
  cover _ := Round.cover ..
  fresh {a _} h _ _ := (T.round a).fresh _ _ (T.pairwise h.ne') _
  width := T.width

def stack (s : ℝ) : (Docket r x y).Part :=
  ∑ a ∈ Finset.range (Rota.trials w n), ∑ i,
    (ball r y (exp s)).image ((T.round a).pack i)

lemma stack_snd (m : ℕ) :
    (T.stack (m * log p.val)).image (snd _ _) = T.rota.output m (Rota.trials w n) := by
  simp_rw [stack, Part.image_sum, ← Part.image_comp]
  rfl

lemma stack_count {m} (mn : m ≤ n) :
    ENNReal.ofReal (Rota.mass p y m) ≤ ENNReal.ofReal (Rota.mass p y (k+1)) +
      h (T.stack (m * log p.val)) 0 := by
  refine (T.rota.count mn).trans (add_le_add le_rfl ?_)
  rw [← T.stack_snd, h_image]
  exact h_anti_right _ bot_le

lemma stack_cost (s : ℝ) :
    h (T.stack s)
        (D.approx (Rota.trials w n * (w * exp (s + polylog d n)))
          (Rota.trials w n * (w * exp (s + -n))) n)
      ≤ Rota.trials w n * (w * (4 * flake n)) := by
  unfold stack
  conv => lhs; rhs; rw [← Finset.card_range (Rota.trials w n)]
  conv => rhs; rw [← Finset.card_range (Rota.trials w n)]
  apply D.approx_sum_cost (by positivity) (by positivity)
  intro a _
  simpa only [Finset.card_univ, Fintype.card_fin] using D.approx_sum_cost (a := Finset.univ)
    (exp_pos _).le (exp_pos _).le _ (fun i _ => (T.round a).pack_cost i s)

end Team

end Desk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
