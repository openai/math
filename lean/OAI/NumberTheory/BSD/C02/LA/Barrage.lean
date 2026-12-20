module
public import OAI.NumberTheory.BSD.C02.LA.Scale
public import OAI.NumberTheory.BSD.C02.LA.Warm

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter Topology
open scoped Classical RankCircuits BigOperators
open RankCircuits (Cp)

variable {B : Bench} {v : B.V} {l : Gear} {i : Time}
variable {A : Row ℕ+} {p : Nat.Primes}

def Silk.cash {K : Type} [Field K] {C : HeckeWeil.T.Tariff K}
    (Q : HeckeWeil.T.Price Arena2 C) (x : Silk Arena2 K) : WithBot ℝ :=
  Q.score x.loc.view x.w x.val

open RankCircuits.ScoreSector in
lemma Bench.Calibrated.cash {P Q} (h : B.Calibrated v l i P Q)
    {x : Silk Arena2 (B.K v)} (hx : x.val ≠ 0) :
    (x.dilate ((l:ℝ)/feed B.grid B.size i.n)).cash Q = ↑((l:ℝ)/feed B.grid B.size i.n * x.warm P) := by
  let s := feed B.grid B.size i.n / (l:ℝ)
  have hs : 0 < s := div_pos (B.fuel_pos _) l.2
  have he : s * ((l:ℝ)/feed B.grid B.size i.n) = 1 := by
    rw [← inv_div, mul_inv_cancel₀ hs.ne']
  have sector (y : Silk Arena2 (B.K v)) :
      ((y.dilate s).send loc).device.price P.P = embedBot (ExtendedRiemannHypothesis.scaleBot s (y.cash Q)) := by
    rw [Silk.dilate, Silk.send_scale, Silk.send_send]
    exact h.sector y.isScore y.val
  have embed_inj : Function.Injective embedBot :=
    fun _ _ e => le_antisymm (embedBot_le.mp e.le) (embedBot_le.mp e.ge)
  apply ExtendedRiemannHypothesis.scaleBot_injective hs.ne'
  apply embed_inj
  rw [← sector, Silk.dilate_dilate, he, Silk.dilate_one, ← Silk.coe_warm P hx,
      ExtendedRiemannHypothesis.scaleBot_coe, ← mul_assoc, he, one_mul, embedBot_coe]

namespace Note

lemma batch_expansion {x y : Note p A} (hx : x.Fits) (hy : y.Fits)
    (g : Grid) (n N t : ℕ+) (H : ℝ) (P : Bell.Rate p t) :
    (Silk.cross H (x.batch g n N t) (y.batch g n N t)).warm P -
      H * Real.log (Fintype.card (g.batch A n N)) =
      ∑ r : (g n).Rep N, contrast x y n ((g n).d r.2.1) H P := by
  have c : Fintype.card (g.batch A n N) =
      Nat.card (A n) ^ Fintype.card ((g n).Rep N) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_fun
  unfold contrast batch
  rw [(Silk.splice_cross_kronPi ..).warm P, Silk.warm_pi, Finset.sum_sub_distrib]
  · rw [c, Nat.cast_pow, Real.log_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_left_comm H]
  · intro r
    exact (hx.free _ _ _).cross_ne_zero (hy.free _ _ _) _

def scaledSum (x y : Note p A) (g : Grid) (M : Scale) (l J : ℝ) (i : Time)
    (N : ℕ+) (P : Bell.Rate p i.t) : ℝ :=
  (l / feed g M i.n) *
    ∑ r : (g i.n).Rep N, contrast x y i.n ((g i.n).d r.2.1) (feed g M i.n / l * J) P

@[implicit_reducible] def volley (x : Note p A) (g : Grid) (M : Scale) (l : ℝ)
    (i : Time) (N : ℕ+) : Silk Arena2 (g.batch A i.n N → Cp p) :=
  (x.batch g i.n N i.t).dilate (l / feed g M i.n)

lemma cash_volley {x y : Note v.val.1 A} (hx : x.Fits) (hy : y.Fits)
    {P Q} (h : B.Calibrated v l i P Q) (N : ℕ+) (J : ℝ) :
    (Silk.cross J (x.volley B.grid B.size l i N) (y.volley B.grid B.size l i N)).cash Q +
        ↑(-(J * Real.log (Fintype.card (B.grid.batch A i.n N)))) =
      ↑(scaledSum x y B.grid B.size l J i N P) := by
  let r := (l:ℝ) / feed B.grid B.size i.n
  let H := feed B.grid B.size i.n / (l:ℝ) * J
  have e : r * H = J := by
    unfold r H
    rw [← mul_assoc, ← inv_div (l:ℝ), mul_inv_cancel₀ (div_pos l.2 (feed_pos ..)).ne', one_mul]
  have turn :
      (Silk.cross H (x.batch B.grid i.n N i.t) (y.batch B.grid i.n N i.t)).dilate r =
      Silk.cross J (x.volley B.grid B.size l i N) (y.volley B.grid B.size l i N) := by
    rw [Silk.dilate_cross, e]
    rfl
  rw [← turn, h.cash, ← WithBot.coe_add, scaledSum, ← batch_expansion hx hy,
    mul_sub, ← mul_assoc r H, e, sub_eq_add_neg]
  exact (hx.free_batch _ _ _ _).cross_ne_zero (hy.free_batch _ _ _ _) _

section estimate

private lemma error_bound {z e m C n d H : ℝ} (he : 0 ≤ e) (hm : 0 < m)
    (hn : 0 ≤ n) (hd : 1 ≤ d) (hH : 0 < H)
    (h : |z - e| ≤ C * e * n / (d * H)) :
    |z / m - e / m| ≤ |C| * (e / m) * (n / H) := by
  rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  calc _ ≤ C * e * n / (d * H) := h
       _ ≤ |C| * e * n / H := by
          have dn : 0 < d := lt_of_lt_of_le one_pos hd
          calc _ ≤ |C| * e * n / (d * H) := by gcongr; exact le_abs_self _
               _ ≤ _ := by gcongr; exact le_mul_of_one_le_left hH.le hd
       _ = _ := by field_simp

private lemma Expands.heart {x y : Note p A} {n d : ℕ+} {H z : ℝ}
    (h : Expands x y n d H z) {m D ε : ℝ}
    (hz : |4 * H * (d:ℝ)^2 * z / m - D| < ε) :
    ∀ᶠ t in divF, ∀ P : Rot.Hot p t,
      |4 * H * (d:ℝ)^2 * contrast x y n d H P.rate / m - D| < ε := by
  have hx : ContinuousAt (fun a => |4 * H * (d:ℝ)^2 * a / m - D|) z :=
    (((continuousAt_const.mul continuousAt_id).div_const m).sub continuousAt_const).abs
  obtain ⟨δ,hδ,k⟩ := Metric.mem_nhds_iff.mp (hx (gt_mem_nhds hz))
  filter_upwards [h δ hδ] with t ht P
  exact k (show contrast x y n d H P.rate ∈ Metric.ball z δ from
    Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact ht P))

private lemma expect_near {I : Type} [Fintype I] [Nonempty I]
    {f : I → ℝ} {D ε : ℝ} (h : ∀ i, |f i - D| < ε) :
    |(𝔼 i, f i) - D| < ε := by
  have lo (i) : D - ε < f i := by linarith [(abs_lt.mp (h i)).1]
  have hi (i) : f i < D + ε := by linarith [(abs_lt.mp (h i)).2]
  obtain ⟨i⟩ := ‹Nonempty I›
  have hl : D - ε < 𝔼 i, f i :=
    Finset.lt_expect (fun j _ => (lo j).le) ⟨i,Finset.mem_univ i,lo i⟩
  have hh : 𝔼 i, f i < D + ε :=
    Finset.expect_lt (fun j _ => (hi j).le) ⟨i,Finset.mem_univ i,hi i⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private def mass (M : Scale) (n : ℕ+) : ℝ := (n : ℝ)^3 * M.M n

private def avg (x y : Note p A) (g : Grid) (M : Scale) (l J : ℝ) (i : Time)
    (P : Rot.Hot p i.t) : ℝ :=
  let H := feed g M i.n / l * J
  𝔼 k, 4 * H * ((g i.n).d k : ℝ)^2 * contrast x y i.n ((g i.n).d k) H P.rate / mass M i.n

private lemma Energy.avg_near {M : Scale} {x y : Note p A} {D l J ε : ℝ}
    (h : Energy M x y D) (g : Grid) (hl : 0 < l) (hJ : 0 < J) (hε : 0 < ε) :
    ∀ᶠ i in timeF, ∀ P, |avg x y g M l J i P - D| < ε := by
  obtain ⟨e,he,C,hC⟩ := h
  let H (n) := feed g M n / l * J
  change Tendsto (fun n => e n / mass M n) divF (𝓝 D) at he
  have slim : Tendsto (fun n : ℕ+ => (n:ℝ) / H n) divF (𝓝 0) := by
    have h' := ((tendsto_pow_div_feed g M (by decide : 1 ≤ 50)).mul_const l).div_const J
    simpa only [H, div_mul_eq_div_div, div_div_eq_mul_div, div_mul_eq_mul_div,
      pow_one, zero_mul, zero_div] using h'
  have tend : Tendsto
      (fun n : ℕ+ => |C| * (e n / mass M n) * ((n:ℝ) / H n) + |e n / mass M n - D|)
      divF (𝓝 0) := by
    simpa only [mul_zero, sub_self, abs_zero, add_zero] using
      ((he.const_mul |C|).mul slim).add (he.sub_const D).abs
  rw [eventually_timeUF]
  filter_upwards [hC,tend.eventually (gt_mem_nhds hε)] with n hn he
  have hH : 0 < H n := mul_pos (div_pos (feed_pos ..) hl) hJ
  have one (d : ℕ+) : ∀ᶠ t in divF, ∀ P : Rot.Hot p t,
      |4 * H n * (d:ℝ)^2 * contrast x y n d (H n) P.rate / mass M n - D| < ε := by
    obtain ⟨z,hz,k⟩ := hn.2 d (H n) hH
    apply hz.heart
    have hm : 0 < mass M n := by unfold mass; positivity
    have step := error_bound hn.1 hm (by positivity) (by exact_mod_cast d.pos) hH k
    exact lt_of_le_of_lt ((abs_sub_le _ (e n / mass M n) _).trans (add_le_add step le_rfl)) he
  filter_upwards [eventually_all.2 (fun k => one ((g n).d k))] with t ht P
  exact expect_near (fun k => ht k P)

private lemma scale_arith {n m c l J U : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hl : 0 < l) (hJ : 0 < J) (hU : 0 < U)
    (h : U ^ 2 = m * n * c / 2) (δ s : ℝ) :
    l / U * (δ * n * s) =
      δ * l ^ 2 / (2 * J) * ((4 * (U / l * J) * s) / m / c) := by
  field_simp
  rw [h]
  ring

private lemma scaledSum_eq (x y : Note p A) (g : Grid) (M : Scale) {l J δ : ℝ}
    (hl : 0 < l) (hJ : 0 < J) (i : Time) {N : ℕ+} (hN : (N:ℝ) = δ * batches i.n)
    (P : Rot.Hot p i.t) :
    scaledSum x y g M l J i N P.rate = δ * l ^ 2 / (2 * J) * avg x y g M l J i P := by
  let f (k : (g i.n).slot) :=
    contrast x y i.n ((g i.n).d k) (feed g M i.n / l * J) P.rate
  dsimp only [scaledSum, avg]
  rw [(g i.n).sum_rep f, hN, Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  simp_rw [mul_assoc (4 * (feed g M i.n / l * J)), ← Finset.mul_sum]
  exact scale_arith (by positivity) (by positivity) hl hJ
    (feed_pos ..) (feed_sq ..) δ _

end estimate

lemma Energy.barrage {M : Scale} {x y : Note p A} {D l J δ : ℝ}
    (h : Energy M x y D) (g : Grid) (hl : 0 < l) (hJ : 0 < J)
    {N : ℕ+ → ℕ+} (hN : ∀ᶠ n in divF, (N n : ℝ) = δ * batches n)
    {I : Type*} {F : Filter I} {time : I → Time} (ht : Tendsto time F timeF)
    (P : ∀ i, Rot.Hot p (time i).t) :
    Tendsto (fun i => scaledSum x y g M l J (time i) (N (time i).n) (P i).rate) F
      (𝓝 (δ * l ^ 2 * D / (2 * J))) := by
  have havg : Tendsto (fun i => avg x y g M l J (time i) (P i)) F (𝓝 D) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (h.avg_near g hl hJ hε)] with i hi
    rw [Real.dist_eq]
    exact hi (P i)
  rw [← div_mul_eq_mul_div]
  apply (havg.const_mul _).congr'
  filter_upwards [(Time.tendsto_n.comp ht).eventually hN] with i hi
  exact (scaledSum_eq x y g M hl hJ (time i) hi (P i)).symm

end Note

namespace Silk

section split

variable {S K I L R : Type} [Fintype I] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq L] [DecidableEq R]

private abbrev restrictLR (e : L ⊕ R ≃ I) (b : I → Type) :
    (∀ i, b i) ≃ (∀ j, b (e (.inl j))) × (∀ j, b (e (.inr j))) :=
  (Equiv.piCongrLeft b e).symm.trans (Equiv.sumPiEquivProdPi _)

private lemma splice_halves [CommMonoid K] {X : Type}
    (z : I → Silk S (X → K)) (e : L ⊕ R ≃ I) :
    ∃ f : ((L → X) × (R → X)) ≃ (I → X),
      (kronPi z).Splice
        (((kronPi (fun j => z (e (.inl j)))).kron
          (kronPi (fun j => z (e (.inr j))))).reindex f) := by
  refine ⟨(restrictLR e (fun _ => X)).symm, restrictLR e (fun i => (z i).slot),
    fun _ _ _ h => ⟨fun j => h _,fun j => h _⟩, ?_, ?_⟩
  · intro p
    funext a
    change _ =
      (kronPi (fun j => z (e (.inl j)))).val
        (fun j => p (e (.inl j))) (fun j => a (e (.inl j))) *
      (kronPi (fun j => z (e (.inr j)))).val
        (fun j => p (e (.inr j))) (fun j => a (e (.inr j)))
    rw [val_kronPi, val_kronPi, val_kronPi, ← e.prod_comp, Fintype.prod_sum_type]
  · intro p
    exact (e.sum_comp (fun i => (z i).w (p i))).symm.trans (Fintype.sum_sum_type _)

end split

lemma Splice.match_spit {K : Type} [Zero K] {R : Slot}
    {x y : Silk Arena2 (R → K)} (h : x.Splice y) :
    (x.spit R).Match (y.spit R) := by
  obtain ⟨e,he,hv,hw⟩ := h
  refine Format.Match.of_equiv e ?_ (fun i => (hw i).symm)
    (fun i => funext fun _ => (hv i).symm)
  intro s i j
  refine ⟨fun h => ?_, fun h => he s h⟩
  have k := he.symm s h
  rwa [e.symm_apply_apply, e.symm_apply_apply] at k

lemma match_origin (K : Type) [Zero K] [One K] (R : Slot) :
    ((record K R 0).spit R).Match (.origin K 1 R) := by
  apply Format.Match.of_equiv (Equiv.prodPUnit _).symm _ (fun _ => rfl)
  · intro i; funext b a
    cases b
    simp [Spray.origin, Spray.core, spit, record, atom]
    exact if_congr (Equiv.symm_apply_eq _) rfl rfl
  · intro s i j
    exact ⟨fun h e => congrArg Prod.fst (h e), fun h e => Prod.ext (h e) rfl⟩

end Silk

namespace Note

section algebra
variable (g : Grid) (M : Scale) (u : ℝ) (i : Time) (N : ℕ+)

lemma volley_splice {x y : Note p A}
    (h : ∀ d, (x i.n d i.t).Splice (y i.n d i.t)) :
    (x.volley g M u i N).Splice (y.volley g M u i N) :=
  (Silk.Splice.kronPi (fun _ => h _)).dilate _

lemma volley_origin :
    ((origin p A).volley g M u i N).Splice
      (Silk.record (Cp p) (g.batch A i.n N) 0) := by
  unfold volley batch origin
  rw [Silk.dilate_kronPi]
  simp_rw [Silk.dilate_record, smul_zero]
  exact Silk.splice_record_kronPi _ _ _

variable {C : Row ℕ+}

lemma volley_reindex (x : Note p A) (e : Row.Iso A C) :
    (x.reindex e).volley g M u i N =
      (x.volley g M u i N).reindex (Equiv.piCongrRight (fun _ => e i.n)) := by
  unfold volley batch reindex
  rw [Silk.kronPi_reindex, Silk.reindex_dilate]

lemma volley_prod (x : Note p A) (y : Note p C) :
    ((x.prod y).volley g M u i N).Splice
      (((x.volley g M u i N).kron (y.volley g M u i N)).reindex
        (Equiv.arrowProdEquivProdArrow ((g i.n).Rep N) (fun _ => A i.n) (fun _ => C i.n)).symm) := by
  unfold volley batch prod
  rw [← Silk.dilate_kron, ← Silk.reindex_dilate]
  exact (Silk.splice_kronPi_kron ..).dilate _

lemma volley_split (x : Note p A) (L R : ℕ+) (h : L + R = N) :
    ∃ f : (g.batch A i.n L × g.batch A i.n R) ≃ g.batch A i.n N,
      (x.volley g M u i N).Splice
      (((x.volley g M u i L).kron (x.volley g M u i R)).reindex f) := by
  subst N
  let G := g i.n
  let e : G.Rep L ⊕ G.Rep R ≃ G.Rep (L+R) :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (.refl _))
  obtain ⟨f,hf⟩ := Silk.splice_halves
    (fun r : G.Rep (L+R) => x i.n (G.d r.2.1) i.t) e
  refine ⟨f, ?_⟩
  rw [volley,volley,volley, ← Silk.dilate_kron, ← Silk.reindex_dilate]
  exact hf.dilate _

end algebra
end Note

namespace LA

/-- Batch counts in successive bisections. -/
@[implicit_reducible] def count : ℕ → ℕ+ → ℕ+
  | 0 => batches
  | k+1 => fun n => (batches n).divExact (2 ^ (k+1))

lemma count_density (k : ℕ) :
    ∀ᶠ n in divF, (count k n : ℝ) = ((2:ℝ) ^ k)⁻¹ * batches n := by
  cases k with
  | zero => simp [count]
  | succ k =>
    filter_upwards [eventually_dvd_batches (2^(k+1))] with n h
    rw [eq_inv_mul_iff_mul_eq₀ (by positivity)]
    simpa [count] using congrArg (fun n : ℕ+ => (n:ℝ)) (PNat.mul_div_exact h)

lemma count_split (k : ℕ) :
    ∀ᶠ n in divF, count (k+1) n + count (k+1) n = count k n := by
  filter_upwards [count_density k,count_density (k+1)] with n hk hs
  apply PNat.eq
  apply Nat.cast_injective (R := ℝ)
  rw [PNat.add_coe, Nat.cast_add, hk, hs, pow_succ, mul_inv_rev]
  ring

variable {R : Run B} {I : Type 1} (T : Trial R v l I)

/-- Row of the repeated play, at bisection depth k. -/
abbrev row (k : ℕ) (A : Row ℕ+) : Row I :=
  fun i => B.grid.batch A (T.time i).n (count k (T.time i).n)

@[implicit_reducible] def raw (k : ℕ) (x : Note v.val.1 A) (j : I) :
    Silk Arena2 (row T k A j → B.K v) :=
  x.volley B.grid B.size l (T.time j) (count k (T.time j).n)

@[implicit_reducible] def repeatStream (k : ℕ) (x : Note v.val.1 A) :
    Stream (B.K v) 1 (row T k A) :=
  fun j => (raw T k x j).spit _

lemma near (k : ℕ) {x : Note v.val.1 A} (hx : x.Fits) :
    (repeatStream T k x).Near T.uf := by
  intro ε hε
  filter_upwards [(Time.tendsto_n.comp T.tendsto_time).eventually
    (hx.small_batch B.grid B.size l ε hε)] with j hj
  exact hj _ _

@[implicit_reducible] def reprise (k : ℕ) {x : Note v.val.1 A} (hx : x.Fits) :
    Mist T.uf (B.K v) 1 (row T k A) :=
  ⟨repeatStream T k x, near T k hx⟩

lemma ofNotes_left (x : ∀ v : B.V, Note v.val.1 A) (L : ℝ) :
    T.left (Duo.ofNotes B x) L = repeatStream T 0 ((x v).dilate (L/l)) :=
  funext fun _ => Duo.getLeft_ofNotes ..

lemma ofNotes_right (x : ∀ v : B.V, Note v.val.1 A) (L : ℝ) :
    T.right (Duo.ofNotes B x) L = repeatStream T 0 ((x v).dilate (L/l)) :=
  ofNotes_left ..

end LA

end OAI.NumberTheory.BSD.C02
