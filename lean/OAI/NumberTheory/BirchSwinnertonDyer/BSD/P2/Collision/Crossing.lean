module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Rows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Desk.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Round


namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real Filter Polynomial

namespace BSD.P2.Collision


open Desk

section Patch
variable {F : Level} {p q : Pole} {a : ℝ}

lemma center_patch (j : ℕ) {d : F} (hd : d ≠ 0)
    (pay : a • ((Pole.growth d)⁺ + pad j • Pole.H) ≤ p)
    {K n k l : ℕ} (hn : (n:ℝ) = K*a) (hkl : l+k ≤ n)
    {x} (hx : Price F K n (q-p) 0 x) :
    ∃ y, Price F K n q 0 y ∧ Vanish (x-y) j k ∧ Vanish y (j + d⁻¹) l := by
  let y := atPatch k l (j:F) (linkPoly d) x
  have dy : y.natDegree ≤ n := by
    have h : y.natDegree ≤ l*1+k :=
      natDegree_le_iff_degree_le.mpr (degree_atPatch (degree_linkPoly d)).le
    omega
  refine ⟨y,⟨dy,fun v i => ?_⟩,vanish_sub_atPatch (linkPoly_coeff _),
    vanish_atPatch (by rw [add_sub_cancel_left]; exact root_linkPoly hd)⟩
  let g := gauge F v
  let t := (Pole.growth d)⁺.down F v
  have ht : 0 ≤ t := Pole.down_nonneg (posPart_nonneg _) _
  have gd : g.av d ≤ exp t := by
    apply (log_le_iff_le_exp (g.av.pos hd)).mp
    rw [gauge_av,← Pole.growth_inl]
    dsimp only [t]
    rw [Pole.down_eq]
    exact le_posPart (Pole.growth d) _
  have hj := mul_nonneg (Nat.cast_nonneg j) g.H_nn
  have hx' := g.taylor_fit (hx.paid' v) hx.deg hj (g.av_nat_price j)
  refine ((Gauge.patch_fit_low dy hj (g.av_nat_price j) hx'.low_bound
    (Gauge.link_fit ht gd) (add_nonneg ht g.H_nn)).coeff i).trans (exp_le_exp.mpr ?_)
  have cost : n * (t + pad j * g.H) ≤ K * p.down F v := by
    rw [hn,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    dsimp only [t,g]
    rw [← down_H, ← Pole.down_smul, ← Pole.down_add, ← Pole.down_smul,
      Pole.down_eq, Pole.down_eq]
    exact pay _
  rw [zero_mul,add_zero,Pole.down_sub]
  unfold pad at cost
  have h1 : (k:ℝ)+l ≤ n := by rw [add_comm]; exact_mod_cast hkl
  have h2 : 3*(k:ℝ)+l ≤ 3*n := by linarith
  linarith only [cost,mul_le_mul_of_nonneg_right h2 g.H_nn,
    mul_le_mul_of_nonneg_right h1 (add_nonneg ht g.H_nn),
    mul_nonneg (Nat.cast_nonneg n) (add_nonneg (mul_nonneg (show (0:ℝ) ≤ 6 from by norm_num) hj)
      (mul_nonneg (show (0:ℝ) ≤ 92 from by norm_num) g.H_nn))]

lemma finite_prefix {a t : ℝ} (ha : 0 < a)
    (j : ℕ) {K n k l : ℕ} (hl : K*a*t ≤ (l:ℝ) - k + 1)
    {z : F} {x} (hx : Price F K n q 0 x) (hz : Vanish x z l)
    (v : Place F) (hv : (gauge F v).H = 0)
    (hp : 0 ≤ p.down F v)
    (h : 0 < p.down F v → (gauge F v).av (z-j) ≤ exp (-(p.down F v / a)))
    {i : ℕ} (hi : i < k) :
    (gauge F v).av ((taylor (j:F) x).coeff i) ≤ exp (K * (q - t • p).down F v) := by
  let g := gauge F v
  have hj : g.av j ≤ 1 := (g.ultra hv).apply_natCast_le_one (by simp) (by simp)
  rw [Pole.down_sub,Pole.down_smul]
  have bound (u) (hu : g.av u ≤ 1) : g.Fits (taylor u x) (K * q.down F v) := by
    simpa [g,hv] using g.taylor_fit (hx.paid' v) hx.deg (le_refl 0) (hu.trans (exp_zero.ge))
  rcases hp.eq_or_lt with hp|hp
  · rw [← hp,mul_zero,sub_zero]
    exact (bound _ hj).coeff _
  have ha' := div_nonneg hp.le ha.le
  have hc := (h hp).trans (exp_le_one_iff.mpr (neg_nonpos.mpr ha'))
  have hz' : g.av z ≤ 1 := by
    rw [← sub_add_cancel z j]
    exact (g.ultra hv ..).trans (max_le hc hj)
  rw [← sub_add_cancel (j:F) z, ← taylor_taylor]
  refine (g.close (d := n) (bound _ hz').coeff (by rw [natDegree_taylor]; exact hx.deg)
    (X_pow_dvd_iff.mp hz) ha' (by rw [g.av.map_sub]; exact h hp) i).trans (exp_le_exp.mpr ?_)
  have hi' : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  rw [hv,mul_zero,add_zero,mul_sub]
  apply sub_le_sub_left
  calc
    _ = (K*a*t)*(p.down F v/a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hl.trans (by linarith)) ha'

lemma finite_patch (j : ℕ) {z : F} {a t : ℝ} (ha : 0 < a)
    (hq : q.Valid F) (hp : p.Valid F) (hp₀ : 0 ≤ p)
    (hw : t * p.width + a * pad j < q.width)
    (h : ∀ v : Place F, 0 < p.down F v →
      (gauge F v).H = 0 ∧ (gauge F v).av (z-j) ≤ exp (-(p.down F v / a))) :
    ∀ᶠ K : ℕ in atTop, ∀ n k l : ℕ, (n:ℝ) = K*a → K*a*t ≤ (l:ℝ) - k + 1 →
      ∀ x, Price F K n q 0 x → Vanish x z l →
      ∃ y, Price F K n (q - t • p) 1 y ∧ Vanish (x-y) j k := by
  let r := (q - t • p) - (a * pad j) • Pole.H
  have hr : r.Valid F := (hq.sub (hp.smul _)).sub (Pole.Valid.H.smul _)
  have hrw : 0 < r.width := by simpa [r,sub_pos,lt_sub_iff_add_lt'] using hw
  filter_upwards [round_poly hr hrw] with K hK n k l hn hl x hx hz
  let f := taylor (j:F) x
  let c (v : Place F) := if (gauge F v).H = 0 then 0 else f
  have hd : f.natDegree ≤ n := by simpa [f] using hx.deg
  have dc v : (c v).natDegree ≤ n := by
    unfold c
    split
    · simp
    · exact hd
  obtain ⟨y,dy,vy,py⟩ := hK n k f c hd dc (by simp [c]) (by
    intro v i hi
    unfold c
    split
    · rename_i hv
      rw [sub_zero,Pole.down_sub,Pole.down_smul,down_H,hv,mul_zero,sub_zero]
      exact finite_prefix ha j hl hx hz v hv (Pole.down_nonneg hp₀ _) (fun h' => (h v h').2) hi
    · rw [sub_self,coeff_zero,map_zero]; exact (exp_pos _).le)
  refine ⟨taylor (-(j:F)) y, ⟨by rwa [natDegree_taylor],fun v i => ?_⟩, ?_⟩
  · let g := gauge F v
    have err : g.Fits (taylor (-(j:F)) (y-c v)) (K * (q-t • p).down F v) := by
      refine (g.taylor_fit (py v) ((natDegree_sub_le ..).trans (max_le dy (dc _)))
        (mul_nonneg (Nat.cast_nonneg j) g.H_nn)
        (by simpa using g.av_nat_price j)).mono ?_
      rw [Pole.down_sub,Pole.down_smul,down_H,mul_sub,sub_add,sub_le_self_iff,sub_nonneg,
        ← add_mul, ← mul_assoc (K:ℝ), ← mul_assoc (K:ℝ), ← hn, mul_assoc _ (pad j)]
      gcongr
      · exact g.H_nn
      · unfold pad; linarith
    by_cases hv : g.H = 0
    · rw [show c v = 0 from _root_.ite_eq_left hv, sub_zero] at err
      rw [hv,mul_zero,add_zero]
      exact err.coeff _
    have hpv := le_antisymm
      (le_of_not_gt fun hpv => hv (h v hpv).1) (Pole.down_nonneg hp₀ v)
    rw [show c v = taylor (j:F) x from _root_.ite_eq_right hv,
      _root_.map_sub,taylor_taylor,neg_add_cancel,taylor_zero,Pole.down_sub,
      Pole.down_smul,hpv,mul_zero,sub_zero] at err
    rw [Pole.down_sub,Pole.down_smul,hpv,mul_zero,sub_zero,one_mul,g.cases.resolve_left hv,
      exp_add,mul_comm]
    have h₁ := err.coeff i
    rw [coeff_sub] at h₁
    rw [← sub_add_cancel ((taylor _ y).coeff _) (x.coeff i)]
    refine (g.av.add_le ..).trans ((add_le_add h₁ (hx.paid' v i)).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right Gauge.two_exp (exp_pos _).le
  · rw [Vanish,_root_.map_sub,taylor_taylor,add_neg_cancel,taylor_zero]
    exact vy

end Patch

lemma raise {p : Pole} (hp : Valid p) (x : Qbar) :
    ∃ F : Level, p.Valid F ∧ ∃ y : F, (y:Qbar) = x := by
  obtain ⟨F,hF⟩ := p.exists_atLevel
  obtain ⟨L,hL⟩ := Level.exists_mem x
  exact ⟨F ⊔ L, ⟨hp.1,hF.mono le_sup_left⟩,
    ⟨x,(show L ≤ F ⊔ L by exact le_sup_right) hL⟩,rfl⟩

variable (u : Factorial) {a : ℚ} (ha : 0 < a) {w : ℝ}
include ha

public lemma infinity (j : ℕ) {D : Qbar} (hD : D ≠ 0) {p : Pole} (hp : Valid p)
    (pay : (a:ℝ) • ((Pole.growth D)⁺ + pad j • Pole.H) ≤ p) :
    LevelLe u a w (pin p) 1 ((jet a j).add (jet a (node j D))) 1 := by
  obtain ⟨F,hp',d,rfl⟩ := raise hp D
  let S : Desk := ⟨u,F,a,ha⟩
  let y := j + d⁻¹
  have hq : (w • Pole.H).Valid S.F := Pole.Valid.H.smul _
  rw [show node j d = y by simp [node,y], ← show ((j:F):Qbar) = j by simp]
  refine S.report (here_pin hp') ((here_jet (j:F) a).add (here_jet y a)) ?_
  rw [cut_pin hq hp' hp.2 zero_le_one,one_smul]
  refine add_least (jet_zero hq _) (jet_zero hq _) (fun r s hr hs h => ?_)
  rw [cut_jet,cut_jet]
  refine drop_jets hq (hq.sub hp') (sub_le_self _ hp.2.le) (j:F) y _ _ 0
    (.of_forall fun K n hn x hx => ?_)
  have hd : d ≠ 0 := by rintro he; rw [he] at hD; exact hD rfl
  refine center_patch j hd pay hn ?_ hx
  have sum : (count (s*S.a) K:ℝ) + count (r*S.a) K ≤ K*(S.a:ℝ) := by
    unfold count
    have := S.pos
    refine (add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))).trans ?_
    rw [← mul_add,← add_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left S.pos.le (by rw [add_comm]; exact h.le))
      (Nat.cast_nonneg _)
  rw [← hn] at sum
  exact_mod_cast sum

public lemma collision (j : ℕ) (z : Qbar) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    {p : Pole} (hp : Valid p)
    (small : p.width + a * pad j < w)
    (close : ∀ v : AbsPlace, 0 < p (.inl v) →
      ¬ v.IsArch ∧ v.abs (z-j) ≤ exp (-(p (.inl v) / a))) :
    LevelLe u a w (jet a z) b ((jet a j).add (pin p)) b := by
  obtain ⟨F,hp',x,rfl⟩ := raise hp z
  let S : Desk := ⟨u,F,a,ha⟩
  have hq : (w • Pole.H).Valid S.F := Pole.Valid.H.smul _
  rw [← show ((j:F):Qbar) = j by simp]
  refine S.report (here_jet x _) ((here_jet (j:F) a).add (here_pin hp')) ?_
  refine add_least (jet_zero hq _) (pin_zero hq hp' hp.2) (fun r s hr hs h => ?_)
  rw [cut_jet,cut_jet,cut_pin hq hp' hp.2 hs.le]
  have hqp := sub_le_self (w • Pole.H) (smul_nonneg hs.le hp.2.le)
  refine jet_jet_drop hq (hq.sub (hp'.smul _)) hqp x (j:F) _ _ 1 ?_
  have hw : s*p.width + S.a * pad j < (w • Pole.H).width := by
    rw [Pole.width_smul,Pole.width_H,mul_one]
    exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_left
      (Pole.width_nonneg hp.2.le) (by linarith [hb.2])) le_rfl) small
  filter_upwards [finite_patch j (z := x) S.pos hq hp' hp.2.le hw (by
    intro v
    rw [Pole.down_eq]
    intro h
    obtain ⟨ha,hb⟩ := close _ h
    refine ⟨?_,?_⟩
    · rw [← down_H,Pole.down_eq,Pole.H_inl,_root_.ite_eq_right ha]
    · rw [gauge_av]; simpa using hb)]
    with K hK n hn
  refine hK n _ _ hn ?_
  have := S.pos
  have hr' := Nat.floor_le (show 0 ≤ K * (r * (S.a:ℝ)) by positivity)
  have hb' := Nat.lt_floor_add_one (K * (b * (S.a:ℝ)))
  unfold count
  linarith [mul_le_mul_of_nonneg_left h.le (show 0 ≤ K * (S.a:ℝ) by positivity)]

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
