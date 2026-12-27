module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Pen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Rain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Forge

/-!
# Pair fees

Along each one-variable slice of the Hodge field, integrate density
bounds from disk plots, yielding a total energy bound for the restricted
field independent of monodromy complexity. Now the cost on thin lifted
hole pairs is controlled by this energy plus an exponentially small
lip-error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath Macro
open RS MeasureTheory Metric

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {b : Batch L t a}
    {S : World} {A : ℤ → S.Pad Span.core (Fin 2)}
    {D K : ℝ}

section
variable (A)
variable (u : Position b) (j : b.J)

private def slice (x : Univ t.base) :=
  printPad b A (Function.update u j x)

private def ρ (γ : Loop t.base) :=
  labels (b.MC (Pi.mulSingle j γ))

private lemma update_smul (γ) (x : Univ t.base) :
    Function.update u j (γ • x) =
      (Pi.mulSingle j γ : b.J → Loop t.base) • Function.update u j x := by
  funext k
  by_cases h : k = j
  · simp [h]
  · simp [h]

variable {A}

private lemma slice_mon (h : ∀ i, (A (b.w i)).Node) :
    Pad.Mon (ρ j) (slice A u j) where
  integral γ :=
    (stamp_fits (b.M _) ((Group.isUnit _).map b.M) ⟨0,0,le_rfl⟩).low
  equivariant γ x := by
    rw [slice,update_smul,printPad_deck b h]
    rfl

private lemma update_plot {p : ℂ → Univ t.base} {z} (h : HolAt p z) (k) :
    VHS.PlotAt (fun y => Function.update u j (p y) k) z := by
  have g : HolAt (fun y => Function.update u j (p y) k) z := by
    by_cases he : k = j
    · simpa only [he,Function.update_self] using h
    · simp only [Function.update_of_ne he]
      exact holAt_const
  exact ⟨g.eventually.mono (fun _ h => h.continuousAt),
    holAt_complex.mp ((Line.ét_z _).holAt.comp g)⟩

private lemma slice_disk (h : Dots b A D K)
    {p : ℂ → Univ t.base} {z s} (hs : 0 < s) (hp : ÉtOn p (ball z s)) :
    let f := slice A u j ∘ p
    NiceAt f z ∧
      (∃ d ≤ D/s^2, HasDensityAt ((Pad.prim _ _ _).mass f) z d) ∧
      LipschitzOnWith (K/s).toNNReal f (closedBall z (s/2)) :=
  h _ hs fun _ hx => update_plot u j (hp _ hx).holAt

private lemma slice_nice (h : Dots b A D K) (x : Univ t.base) :
    NiceAt (slice A u j) x := by
  obtain ⟨p,hx⟩ := exists_chart x
  have hy := p.map_target hx
  obtain ⟨s,hs,hp⟩ := Metric.isOpen_iff.mp p.open_source _ hy
  rw [←p.right_inv hx,←(p.étAt hy).niceAt_comp_iff]
  exact (slice_disk u j h hs (fun _ hz => p.étAt (hp hz))).1

private lemma slice_dust (h : Dots b A D K) (hD : 0 < D) :
    Dust (Pad.prim _ _ _).toCharge (slice A u j) (2*D) := by
  intro p z s hs hp
  obtain ⟨d,hd,mass⟩ := (slice_disk u j h hs hp).2.1
  have lt : d < 2*D/s^2 := hd.trans_lt
    ((div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith))
  filter_upwards [mass.tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_lt_ofReal_iff
    (by positivity) |>.mpr lt)), self_mem_nhdsWithin] with r hr hrpos
  exact (ENNReal.div_le_iff (measure_closedBall_pos _ _ hrpos).ne'
    measure_closedBall_lt_top.ne).mp hr.le

private lemma slice_dir (h : Dots b A D K) (hK : 0 ≤ K) :
    Dust (dir _) (slice A u j) (K^2) := by
  intro p z s hs hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < s/2 by positivity))] with r hr
  rw [← div_pow, ENNReal.ofReal_pow (by positivity)]
  exact dir_mass_bound_lip measurableSet_closedBall
    (fun _ hz => closedBall_mem_nhds_of_mem ((mem_closedBall.mp hz).trans_lt hr))
    (slice_disk u j h hs hp).2.2

private lemma slice_valid (h : Dots b A D K) (hK : 0 ≤ K)
    (hn : ∀ i, (A (b.w i)).Node) :
    Pad.Valid (Line.arena t.base) (ρ j) (slice A u j) where
  mon := slice_mon u j hn
  nice := slice_nice u j h
  finite := by
    obtain ⟨_,_,h'⟩ := rain (Line.arena t.base)
    exact (h' (slice_dir u j h hK)).trans_lt ENNReal.ofReal_lt_top

end

/-! ## Pair fees -/

variable {T : Tile} (P : Pair b T)

private def track (u : Position b) (i : Bool × P.S) : Position b :=
  Function.update u P.s (i.2.out • P.kit.map i.1 0)

private lemma track_either {u v} (h : P.Joins u v) (i : P.S ⊕ P.S) :
    P.place u v i = track P u ((Equiv.boolProdEquivSum _).symm i) := by
  unfold track
  rw [update_smul]
  cases i with
  | inl i =>
    change _ = _ • Function.update u P.s (P.kit.map false 0)
    rw [h.left,Function.update_eq_self]
    rfl
  | inr i =>
    change _ = _ • Function.update u P.s (P.kit.map true 0)
    have : Function.update u P.s (P.kit.map true 0) = v := by
      funext k
      by_cases he : k = P.s
      · simpa only [he,Function.update_self] using h.right
      · exact (Function.update_of_ne he _ _).trans (h.same _ he)
    rw [this]
    rfl

variable (A) in
private def glimpse (u : Position b) :=
  Pad.view (fun _ => T.B) ∘ slice A u P.s

private lemma glimpse_dist (u : Position b) (x y : Univ t.base) :
    dist (glimpse A P u x) (glimpse A P u y) =
      dist (copy T (slice A u P.s x)) (copy T (slice A u P.s y)) :=
  (Sky.dist_shift_shift ..).symm

private lemma glimpse_period (hn : ∀ i, (A (b.w i)).Node) (u : Position b) :
    IsPeriod P.K (glimpse A P u) := by
  intro γ hγ x
  have e : deck b T (Pi.mulSingle P.s γ) = Equiv.refl _ := P.ker hγ
  rw [←dist_eq_zero,glimpse_dist,slice,slice,update_smul,copy_deck b hn,e,Sky.perm_refl,
    dist_self]

private lemma glimpse_lip (h : Dots b A D K) (hK : 0 ≤ K)
    (u : Position b) (i) (γ : Loop t.base) (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    dist (glimpse A P u (γ • P.kit.map i z)) (glimpse A P u (γ • P.kit.map i 0)) ≤ K * ‖z‖ := by
  rw [glimpse_dist]
  have he : ÉtOn (fun x => γ • P.kit.map i x) (ball 0 1) :=
    fun x hx => ((Line.arena _).ét_smul γ _).comp (P.kit.ét i x hx)
  have hd := (slice_disk u P.s h one_pos he).2.2.dist_le_mul _
    (mem_closedBall_zero_iff.mpr hz) _ (mem_closedBall_self (by norm_num))
  rw [dist_zero_right,div_one,Real.coe_toNNReal _ hK] at hd
  exact (dist_copy_le ..).trans hd

private lemma fee_j {u v} (hj : P.Joins u v)
    (h : Dots b A D K) (hK : 0 ≤ K) (hn : ∀ i, (A (b.w i)).Node)
    (hσ : P.σ ≤ 1/4) :
    W.j P.config (fun i => copy T (printPad b A (P.place u v i))) ≤
      Nat.card P.S * (Pad.J (Line.arena _) (slice A u P.s) + 1000 * (K*P.σ)^2) := by
  have valid := slice_valid u P.s h hK hn
  have cost := P.fill.j_config_le P.kit (valid.reg_view T.B) (glimpse_period P hn u)
    hK (glimpse_lip P h hK u) P.small hσ
  have card : (0:ℝ) < Nat.card P.S := by exact_mod_cast Nat.card_pos
  rw [mul_comm, ←div_le_iff₀ card]
  refine le_trans ?_ (cost.trans (add_le_add (valid.J_view_le T.B) (by
    norm_num [Nat.card_eq_fintype_card])))
  simp only [copy, track_either P hj,Sky.j_shift]
  exact div_le_div_of_nonneg_right (W.j_reindex_le (P.fill.config P.kit P.small)
    (Equiv.boolProdEquivSum _).symm.toEmbedding
    (fun i => glimpse A P u (i.2.out • P.kit.map i.1 0))) card.le

private lemma fee_error (C : ℝ)
    (hσ : P.σ ≤ Real.exp (-(C+2)*T.k)) :
    (Real.exp ((C+1)*T.k) * P.σ)^2 ≤ 1/T.k := by
  have e : Real.exp ((C+1)*T.k) * P.σ ≤ Real.exp (-T.k) := by
    refine (mul_le_mul_of_nonneg_left hσ (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]; congr 1; ring
  refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le P.small.1.le) e 2).trans ?_
  rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg,one_div]
  refine (inv_le_inv₀ (Real.exp_pos _) (by exact_mod_cast T.k_pos)).mpr ?_
  exact le_trans (by push_cast; linarith) (Real.add_one_le_exp _)

variable (b)
    {v : Ultrafilter ℕ} {m : ℕ → ℕ} {hm : Tendsto m v atTop} {ω : ℕ → Draw spine}
    {N : ℤ} {C : ℝ} {Y : Canvas (dialOf hm ω)}

lemma music_fee (l r : ℕ) (h : Grid N C Y)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in v, ∀ P : Pair b (tiles l r m n), P.σ ≤ Real.exp (-(C+2)*(tiles l r m n).k) →
      ∀ {x y}, P.Joins x y →
        W.j P.config (fun i => music b l r Y n (P.place x y i)) ≤
          Nat.card P.S * (ε * (tiles l r m n).r / (tiles l r m n).k) := by
  obtain ⟨B,hB,rain⟩ := rain.{1} (Line.arena t.base)
  let T := tiles l r m
  have ht : Tendsto (fun n => Real.exp (-(C+2)*(T n).k)) v (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp (Tile.tendsto_k (t:=T) hm)).const_mul_atTop
        (show 0 < C+2 by linarith [h.bound]))).congr (by simp; intro; ring)
  have hr : Tendsto (fun n => ε*(T n).r) v atTop :=
    (dialOf hm ω).tendsto_r.const_mul_atTop he
  filter_upwards [pen_dots b l r h hw (show 0 < ε/(4*B) by positivity),
    ht.eventually_le_const (show (0:ℝ)<1/4 by norm_num),hr.eventually_ge_atTop 2000]
    with n dots ht hr
  intro P small x y join
  have node := pen_node b h hw n
  refine (fee_j P join dots (Real.exp_pos _).le node (small.trans ht)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have rp := (tiles l r m n).r_pos
  have kp : 0 < ((tiles l r m n).k : ℝ) := by exact_mod_cast (T n).k_pos
  have e := rain (slice_dust x P.s dots (by positivity))
  rw [(slice_mon x P.s node).J_eq]
  refine le_trans (add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) e)
    (mul_le_mul_of_nonneg_left (fee_error P C small) (by norm_num))) ?_
  change 2000 ≤ ε*(tiles l r m n).r at hr
  field_simp
  linarith

/-! ## Gathering geometry -/

theorem canPlay : CanPlay := by
  intro L t a b q v m hm ω N hw l r hl hr c β C hc hb Y h D _ ε he
  filter_upwards [music_fee b l r h.1 hw he, compact_size b l r fixedInk h hw hl hr he (aux b),
    ghost_close b l r h he, ghost_write b l r h.1 D he, music_near b q l r h.1 hw hc hb he]
    with n fee size close write near
  exact
    { near := near
      tonic :=
        { caps := fun _ => caps_copy _ _
          moves := copy_deck b (pen_node b h.1 hw n) _
          fee := fun P _ _ h => fee P h
          size := size
          surrogate := ⟨_,caps_ghost ..,close,write⟩ } }

/-- Assembling the comparison bridge. -/
theorem canCompare_proof : CanCompare :=
  dispatch canForge canPlay

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
