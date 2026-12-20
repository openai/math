module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Batch
public import OAI.NumberTheory.ShaFiniteness.Edge.Round

/-!
# Thermal admissibility

Extend the batch invariant with a nearby packed array. Good play estimates
transfer to the (unrounded) batch with the help of a lower-temperature
bound on individual endpoints giving tail control. Then exponential
triangle inequality as in `OAI.NumberTheory.ShaFiniteness.Edge.Packing` finishes the
transfer to the packed array.
-/

public section
open MeasureTheory
open Real (exp exp_pos add_one_le_exp sqrt_one)
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Edge
open scoped unitInterval
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
universe u

variable {ι : Type} {L : Type u} [RankLat L] {T : Arena ι L}
variable {π : Equiv.Perm ℕ} {e : RIso L L} {A B : Set ℕ}
variable {c d : Load} {x y : F L} {p : Param} {η t : ℝ}

private lemma transfer {X : Type*} [WBT X] [LawTheory X]
    (hn : rate X = 1) {x y x' y' : X} {r d m H : ℝ}
    (h : Bnd x' y' r d) (k : Bnd x y (r/2) m)
    (hsmall : (dist x x' + dist y y') * exp H ≤ 1)
    (hcut : m ≤ d + (r/2)*H) (hr : r ≤ 1) :
    Bnd x y r (d + 2) := by
  have he : Bill volume ((Set.Iic H).indicator exp) (exp H) :=
    ⟨(integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_Iic H),
      by rw [integral_indicator measurableSet_Iic,integral_exp_Iic]⟩
  have herr := (he.scale (add_nonneg dist_nonneg dist_nonneg)).weaken hsmall
  have hb := (h.bill.add herr).add k.bill
  have ha : r + 1 + r/2 ≤ r * exp ((d + 2 - d) / r) := by
    rw [add_sub_cancel_left]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) h.pos.le)
    rw [mul_add,mul_div_cancel₀ _ h.pos.ne']
    linarith
  refine (Bnd.tent_iff h.pos d).mpr ((hb.weaken ha).mono (tent_meas ..)
    (tent_nonneg _ _ _ _) fun s => ?_)
  rcases le_or_gt s H with hs | hs
  · refine le_trans ?_ (le_add_of_nonneg_right (tent_nonneg ..))
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs),tent,tent,
      mul_comm _ (exp s),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← sub_le_iff_le_add']
    refine (le_abs_self _).trans ((call_distance ..).trans ?_)
    simpa only [hn,sqrt_one,one_mul] using add_le_add (d1_le x x') (d1_le y y')
  rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr hs),mul_zero,add_zero]
  refine le_trans ?_ (le_add_of_nonneg_left (tent_nonneg ..))
  exact mul_le_mul_of_nonneg_left (antitone_call _ _
    (by linarith [mul_le_mul_of_nonneg_left hs.le h.pos.le])) (exp_pos _).le

variable [Fintype ι] [Nonempty ι]

lemma join_dist (T : Arena ι L) (c x y) :
    dist (T.join c x) (T.join c y) ≤ (Fintype.card ι : ℝ) * dist x y := by
  suffices ∀ s : Finset ι, ∀ hs : s.Nonempty,
      dist (s.sup' hs (T.endpoint c x)) (s.sup' hs (T.endpoint c y)) ≤
        s.card * dist x y by simpa [join] using this _ Finset.univ_nonempty
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s hi hs ih =>
    rw [Finset.sup'_cons hs,Finset.sup'_cons hs]
    exact (dist_sup_le ..).trans ((add_le_add (dist_endpoint ..).le ih).trans_eq
      (by rw [Finset.card_cons]; push_cast; ring))

lemma Good.test (hx : T.Good p η c x) (hs : T.Sound)
    (hw : ∀ i ∈ c.s, c.w i ≤ η) (hv : c.v ≤ p.P ^ 2000) :
    Bnd (T.root c x) (T.join c x) (temp p) (c.v/2+p.P) := by
  rcases c.s.eq_empty_or_nonempty with h|h
  · have hz : c.v = 0 := by simp [Load.v,h]
    rw [root,hs.gen_eq_zero hz,cadd_zero,hz,zero_div,zero_add]
    exact ((Bnd.self T.blk.normalized (temp_pos p) x).weaken p.P_pos.le).mono_right
      (Finset.sup'_le _ _ fun k _ => by rw [endpoint,h,hs.hit_empty,run_one])
  simpa using (hx.pass c (.refl _) h).bnd zero_lt_one (by simpa) (by simpa)

lemma temp_half (p) : 1/2 ≤ temp p := by money
lemma temp_le (p) : temp p ≤ 1 := by money

namespace Context

variable {g : T.Context p η}

/-- The batch array inherits the exponential join test (tiny loss). -/
lemma Batch.test (hx : g.Batch A c x)
    (hw : ∀ i ∈ c.s, c.w i ≤ η) (hv : c.v ≤ p.P ^ 2000)
    (low : ∀ i, Bnd (T.root c x) (T.endpoint c x i) (temp p / 2) (10 * c.v)) :
    Bnd (T.root c x) (T.join c x) (temp p) (c.v/2+p.P+2) := by
  obtain ⟨y,hy,hd⟩ := hx.approx (pow_pos p.P_pos 1000) (by rw [← pow_mul]; exact hv)
  refine transfer (H := p.P^4000) T.blk.normalized (hy.test g.sound hw hv)
    (Bnd.union low) ?_ ?_ (temp_le p)
  · have hc : (Fintype.card ι : ℝ) ≤ exp (p.P^105) :=
      (Real.log_le_iff_le_exp (by positivity)).mp g.card.2
    have big := Real.one_le_exp_iff.mpr (pow_nonneg p.P_pos.le 105)
    have h := mul_le_mul hc hd dist_nonneg (exp_pos _).le
    have k := mul_le_mul big hd dist_nonneg (exp_pos _).le
    rw [one_mul] at k
    refine (mul_le_mul_of_nonneg_right (add_le_add ((T.dist_root_le ..).trans k)
      ((T.join_dist ..).trans h)) (exp_pos _).le).trans ?_
    rw [← two_mul]
    money
  · rw [Nat.card_eq_fintype_card]
    have r := (half_pos (temp_pos p)).le
    refine (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
      (mul_le_mul_of_nonneg_left g.card.2 r)).trans ?_
    refine le_add_of_nonneg_of_le (add_nonneg (div_nonneg c.v_nonneg (by norm_num)) p.P_pos.le) ?_
    money

variable {V W : ℝ} {X Y : Option ι → F L}

/-- Thermal admissibility invariant on slot pool A. -/
structure Cluster (g : T.Context p η) (A : Set ℕ) (V : ℝ) (X : Option ι → F L) : Prop where
  nn : 0 ≤ V
  on (l) : T.blk.On (zone A) (X l)
  cap (l) : Capped (X l)
  data : ∃ U c x, U ⊆ A ∧ g.Batch U c x ∧ c.v = V ∧ (∀ i ∈ c.s, c.w i ≤ η) ∧
    Bnd (X none) (T.row c x none) (δ p) (δ p * V) ∧
    (∀ i, Bnd (T.row c x (some i)) (X (some i)) (δ p) (δ p * V)) ∧
    (∀ i, Bnd (T.row c x none) (T.row c x (some i)) (temp p / 2) (10 * V))

lemma empty (g : T.Context p η) (A) : g.Cluster A 0 (fun _ => 0) where
  nn := le_rfl
  on _ := T.blk.on_zero _
  cap _ := by simp
  data := by
    refine ⟨_,_,_,Set.empty_subset _,g.zero_batch,Load.v_zero,by simp,?_⟩
    simp only [g.sound.row_zero,mul_zero]
    exact ⟨Bnd.self T.blk.normalized (δ_pos p) _, fun _ => Bnd.self T.blk.normalized (δ_pos p) _,
      fun _ => Bnd.self T.blk.normalized (half_pos (temp_pos p)) _⟩

lemma Cluster.perm (hX : g.Cluster A V X) (hp : Swap π) (h : T.Switch π e) :
    g.Cluster (π '' A) V (fun l => run e (X l)) where
  nn := hX.nn
  on l := h.on_zone (hX.on l)
  cap l := (hX.cap l).run _
  data := by
    obtain ⟨U,c,x,hu,hb,hv,hw,hr,he,hk⟩ := hX.data
    refine ⟨_,_,_,Set.image_mono hu,hb.perm hp h,(Load.v_perm ..).trans hv,
      fun i hi => hw _ ((Load.mem_perm ..).mp hi), ?_⟩
    simp only [h.row]
    exact ⟨hr.run _, fun i => (he i).run _, fun i => (hk i).run _⟩

lemma Cluster.add (hX : g.Cluster A V X) (hY : g.Cluster B W Y) (h : Disjoint A B)
    {C : Set ℕ} (ha : A ⊆ C) (hb : B ⊆ C) :
    g.Cluster C (V+W) (fun l => cadd (X l) (Y l)) where
  nn := add_nonneg hX.nn hY.nn
  on l := ((hX.on l).mono (zone_mono ha)).cadd ((hY.on l).mono (zone_mono hb))
  cap l := (hX.cap l).cadd (hY.cap l)
  data := by
    obtain ⟨U,c,x,hu,hx,hv,hw,hr,he,hk⟩ := hX.data
    obtain ⟨U',d,y,hu',hy,hv',hw',hr',he',hk'⟩ := hY.data
    have hd := h.mono hu hu'
    have hs := hx.disj hy hd
    refine ⟨_,_,_,Set.union_subset (hu.trans ha) (hu'.trans hb),hx.add hy hd,
      by rw [Load.v_add hs, hv, hv'],?_,?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi|hi
      · exact ((Load.Sub.left hs).eq hi).ge.trans (hw i hi)
      exact ((Load.Sub.right hs).eq hi).ge.trans (hw' i hi)
    have xo (l) := (hx.row_on l).mono (zone_mono hu)
    have yo (l) := (hy.row_on l).mono (zone_mono hu')
    simp only [hx.row_add hy hd,mul_add]
    exact ⟨hr.indep_add hr' (zone_disj h) (hX.on _) (xo _) (hY.on _) (yo _),
      fun i => (he i).indep_add (he' i) (zone_disj h) (xo _) (hX.on _) (yo _) (hY.on _),
      fun i => (hk i).indep_add (hk' i) (zone_disj h) (xo _) (xo _) (yo _) (yo _)⟩

lemma Cluster.witness (hX : g.Cluster A V X) (hv : V ≤ p.P^2000) :
    ∃ J, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, exp t ∂displ (X none) J) ≤ exp (V/2+p.P^2) := by
  let J := Finset.univ.sup' Finset.univ_nonempty (fun i => X (some i))
  refine ⟨J, (fun i => Finset.le_sup' (fun j => X (some j)) (Finset.mem_univ i)),
    Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb) (fun i _ => hX.cap (some i)), ?_⟩
  obtain ⟨U,c,x,_,hx,hc,hw,hr,he,hk⟩ := hX.data
  have h : Bnd (T.row c x none) (T.join c x) (temp p) (V/2+p.P+2) := by
    subst V
    exact hx.test hw hv hk
  have k : Bnd (T.join c x) J (δ p) (δ p * V + δ p * Real.log (Nat.card ι)) :=
    Bnd.union (fun i => (he i).mono_left (T.le_join c x i))
  have m := (hr.trans h).trans k
  rw [show δ p + temp p + δ p = 1 by unfold temp δ; ring, Nat.card_eq_fintype_card] at m
  suffices Bnd (X none) J 1 (V/2+p.P^2) by simpa using this.moment.bound
  apply m.weaken
  have h₁ := mul_le_mul_of_nonneg_left hv (δ_pos p).le
  have h₂ := mul_le_mul_of_nonneg_left g.card.2 (δ_pos p).le
  have a : δ p * p.P^2000 ≤ 1 := by money
  have b : δ p * p.P^105 ≤ 1 := by money
  have c : p.P + 5 ≤ p.P^2 := by money
  linear_combination 2 * h₁ + h₂ + 2 * a + b + c

end Context

end OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
