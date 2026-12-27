module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Sound.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Elementary height machine

In the fibers of the auxiliary pencil, sections with an allowed pole
at x give a lower bound on the total contact.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

open Finset Real

namespace Mirror

structure Pick (P : Pencil) where
  E : Ban
  u : Qbar
  y : P.Point

variable {F : Level} {S : Finset P.Point}
variable (m : P.Mirror F S)

/-- Take more and more excluded places, then u large at excluded places,
then y any point of fiber. -/
def far : Filter (Pick P) where
  sets := {s | ∀ᶠ E : Ban in atTop, ∃ C : ℝ, ∀ u y,
    (∀ v : AbsPlace, v.base ∈ E → C ≤ v.abs u) → P.uVal y (m.form u) = 0 →
      (⟨E,u,y⟩ : Pick P) ∈ s}
  univ_sets := Eventually.of_forall fun _ ↦ ⟨0,by simp⟩
  sets_of_superset := fun h hst ↦ h.mono fun _ he ↦
    let ⟨C,hC⟩ := he
    ⟨C,fun u y hu hy ↦ hst (hC u y hu hy)⟩
  inter_sets := fun h g ↦ (h.and g).mono fun _ he ↦
    let ⟨⟨C,hC⟩,⟨D,hD⟩⟩ := he
    ⟨max C D,fun u y hu hy ↦
      ⟨hC u y (fun v hv ↦ le_trans (le_max_left ..) (hu v hv)) hy,
       hD u y (fun v hv ↦ le_trans (le_max_right ..) (hu v hv)) hy⟩⟩

lemma far_iff (f : Pick P → Prop) : (∀ᶠ a in m.far, f a) ↔ ∀ᶠ E : Ban in atTop, ∃ C : ℝ, ∀ u y,
    (∀ v : AbsPlace, v.base ∈ E → C ≤ v.abs u) → P.uVal y (m.form u) = 0 →
      f ⟨E,u,y⟩ := Iff.rfl

lemma far_E {p : Ban → Prop} (h : ∀ᶠ E in atTop, p E) : ∀ᶠ a in m.far, p a.E :=
  (m.far_iff _).mpr (h.mono fun _ he ↦ ⟨0,fun _ _ _ _ ↦ he⟩)

lemma far_val : ∀ᶠ a in m.far, P.uVal a.y (m.form a.u) = 0 :=
  (m.far_iff _).mpr (.of_forall fun _ ↦ ⟨0,fun _ _ _ h ↦ h⟩)

lemma far_tiny (ε : Ban → ℝ) (he : ∀ E, 0 < ε E) :
    ∀ᶠ a in m.far, ∀ v : AbsPlace, v.base ∈ a.E → v.abs (P.nVal v P.very a.y m.t) ≤ ε a.E := by
  obtain ⟨C,hC,h⟩ := P.nVal_bdd m.clear.left
  rw [m.far_iff]
  refine .of_forall fun E ↦ ⟨C / ε E, fun u y hu hy v hv ↦ ?_⟩
  rw [← P.nVal_eq_zero v P.very,form,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hy
  have hp := hu v hv
  apply le_of_mul_le_mul_left _ ((div_pos (zero_lt_one.trans_le hC) (he E)).trans_le hp)
  rw [← map_mul,← hy]
  exact (h _ _).trans ((div_le_iff₀ (he _)).mp hp)

lemma far_height (g : Ban → ℝ) : ∀ᶠ a in m.far, g a.E ≤ P.ht a.y := by
  let T (E : Ban) := (P.very : ℝ) * (P.deg * g E)
  let e (E : Ban) := min 1 (exp (-T E))
  filter_upwards [m.far_tiny e (fun _ ↦ by unfold e; positivity),
    m.far_E (exclude (outside.nonarch.and (outside.whole m.t))), m.far_val]
    with a tiny regular v0
  have ne := ((m.val_iff ..).mp v0).1
  have pole : P.nLog a.y P.very m.t ≤ (-T a.E) • Pole.H := by
    rintro (v|z)
    · rw [P.nLog_inl _ _ _ ne,Pole.smul_apply,Pole.H_inl,
        log_le_iff_le_exp (v.abs.pos (mt (P.nVal_eq_zero ..).mp ne))]
      by_cases hv : v.base ∈ a.E
      · refine (tiny v hv).trans ?_
        split
        · rw [mul_one]; exact min_le_right ..
        · rw [mul_zero,exp_zero]; exact min_le_left ..
      · obtain ⟨hn,hw⟩ := regular v hv
        rw [_root_.ite_eq_right hn,mul_zero,exp_zero]
        exact P.nVal_le_one v _ hn m.clear.right hw
    · rw [P.nLog_pin _ _ _ z]
      simp [Pole.H]
  have i := Pole.width_le_width pole
  rw [nLog_width,Pole.width_smul,Pole.width_H,mul_one,neg_le_neg_iff] at i
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left i (Nat.cast_pos.mpr P.very_pos))
    (Nat.cast_pos.mpr P.deg_pos)

lemma far_point {p : P.Point → Prop} (h : ∀ᶠ x in cofinite, p x) :
    ∀ᶠ a in m.far, p a.y := by
  obtain ⟨C,hC⟩ := ((eventually_cofinite.mp h).image P.ht).bddAbove
  filter_upwards [m.far_height (fun _ ↦ C+1)] with a ha
  by_contra hn
  exact (not_le.mpr ((lt_add_one C).trans_le ha))
    (hC ⟨a.y,hn,rfl⟩)

abbrev mark (c : Qbar) := P.uY - c • P.linearForm m.b

lemma mark_at (c) : P.At 1 (m.mark c) := P.pure_uY.sub ((P.pure_linearForm _).smul _)

lemma mark_ne (c) : m.mark c ≠ 0 := by
  obtain ⟨x,hx⟩ := P.affineFiber_nonempty m.b
  have val : P.uVal x (m.mark c) = 1 := by simp [mark,linearForm,hx.1,hx.2]
  intro hn
  exact zero_ne_one (by rw [hn,map_zero] at val; exact val)

lemma mark_zero {x} (hx : x ∈ S) : ∃ c, P.uVal x (m.mark c) = 0 := by
  have ne : P.uVal x (P.linearForm m.b) ≠ 0 := by
    intro h
    exact m.den x hx (by rw [denominator,map_pow,h,zero_pow P.very_pos.ne'])
  exact ⟨P.uVal x P.uY / P.uVal x (P.linearForm m.b), by
    rw [mark,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]⟩

lemma far_mark (c : Qbar) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in m.far, ∀ v : AbsPlace,
    v.base ∈ a.E → δ ≤ v.abs (P.nVal v 1 a.y (m.mark c)) := by
  obtain ⟨C,hC⟩ := (((AbsPlace.finite_range_abs m.b).union
    (AbsPlace.finite_range_abs (1+m.b*c))).union (AbsPlace.finite_range_abs c)).bddAbove
  let M := max C 1
  have hp : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  let δ := (1/2:ℝ) / M
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [m.far_tiny (fun _ ↦ δ ^ P.very) (by intro; positivity)]
    with a ha v hv
  have hl := ha v hv
  rw [t,denominator] at hl
  have leq := P.nVal_pow v a.y 1 P.very (P.linearForm m.b)
  rw [mul_one] at leq
  rw [leq,map_pow] at hl
  let A := P.nVal v 1 a.y (m.mark c)
  let B := P.nVal v 1 a.y (P.linearForm m.b)
  have hb : v.abs B ≤ δ := by
    by_contra! he
    exact (not_lt.mpr hl) (pow_lt_pow_left₀ he hd.le P.very_pos.ne')
  by_contra! hm
  have key (r s) (hr : v.abs r ≤ M) (hs : v.abs s ≤ M) : v.abs (r*A+s*B) < 1 := by
    have e : M*δ = 1/2 := mul_div_cancel₀ _ hp.ne'
    refine (v.abs.add_le ..).trans_lt ?_
    rw [map_mul,map_mul]

    have hr' : v.abs r * v.abs A < 1/2 :=
      (mul_le_mul_of_nonneg_right hr (v.abs.nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hm hp).trans_le e.le)
    have hs' := (mul_le_mul hs hb (v.abs.nonneg _) hp.le).trans e.le
    linarith
  rcases P.chart v a.y with hy | ⟨hx,-⟩
  · have eq : 1*A + c*B = 1 := by
      rw [one_mul,show A = P.nY v a.y - c*B by simp [A,B,nY],sub_add_cancel,hy]
    have hv := key 1 c (by rw [map_one]; exact le_max_right ..)
      ((hC (.inr ⟨v,rfl⟩)).trans (le_max_left ..))
    simp only [eq,map_one,lt_self_iff_false] at hv
  · have eq : m.b*A + (1+m.b*c)*B = 1 := by
      simp only [A,B,linearForm,map_sub,map_smul,smul_eq_mul,
        show P.nVal v 1 a.y P.uX = _ from hx]
      ring
    have hv := key m.b (1+m.b*c)
      ((hC (.inl (.inl ⟨v,rfl⟩))).trans (le_max_left ..))
      ((hC (.inl (.inr ⟨v,rfl⟩))).trans (le_max_left ..))
    simp only [eq,map_one,lt_self_iff_false] at hv

private lemma log_ratio {s t : P.USec} {i j n : ℕ} {x : P.Point}
    (hs : P.At i s) (ns : s ≠ 0) (ht : P.At j t) (nt : t ≠ 0)
    (h : t.zeros ≤ s.zeros + Finsupp.single x n) (good : ∀ᶠ v in outside, P.Sound v)
    (δ : ℝ) (hd : 0 < δ)
    (low : ∀ᶠ a in m.far, ∀ v : AbsPlace,
      v.base ∈ a.E → δ ≤ v.abs (P.nVal v j a.y t)) :
    ∃ C : ℝ, ∀ᶠ a in m.far,
      (j * P.deg - (i : ℝ) * P.deg) * P.ht a.y ≤
        n * (P.crop a.E a.y x).width + C * (wall a.E).width := by
  obtain ⟨M,_,hM⟩ := P.nVal_bdd hs
  use log M - log δ
  filter_upwards [m.far_E (exclude (good.and
    ((outside.primitive hs ns).and (outside.primitive ht nt)))), low,
    m.far_point (hs.freq ns), m.far_point (ht.freq nt)]
    with a ha lo sy ty
  suffices P.nLog a.y i s - P.nLog a.y j t ≤
      (n:ℝ) • P.crop a.E a.y x + (log M - log δ) • wall a.E by
    have hw := Pole.width_le_width this
    rw [Pole.width_sub,nLog_width,nLog_width,Pole.width_add,Pole.width_smul,Pole.width_smul] at hw
    convert hw using 1
    ring
  rintro (v|z)
  · rw [Pole.sub_apply,Pole.add_apply,Pole.smul_apply,crop_inl,Pole.smul_apply,wall_inl]
    split

    · rw [mul_zero,mul_one,zero_add,P.nLog_inl v _ _ sy,P.nLog_inl v _ _ ty]
      exact sub_le_sub (log_le_log (v.abs.pos (mt (P.nVal_eq_zero ..).mp sy)) (hM _ _))
        (log_le_log hd (lo _ ‹_›))
    · obtain ⟨hv,ps,pt⟩ := ha v ‹_›
      rw [mul_zero,add_zero,hv.log_value ps sy,hv.log_value pt ty,
        sub_neg_eq_add, neg_add_le_iff_le_add]
      let f (x) (i : ℕ) := i * P.contact v x a.y
      obtain ⟨d,e⟩ := exists_add_of_le h
      have q : (s.zeros + Finsupp.single x n).sum f = (t.zeros + d).sum f :=
        by rw [e]
      have zero (x) : f x 0 = 0 := by simp [f]
      have add (x i j) : f x (i+j) = f x i + f x j := by simp [f,add_mul]
      rw [Finsupp.sum_add_index' zero add, Finsupp.sum_single_index (zero _),
        Finsupp.sum_add_index' zero add] at q
      exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (P.contact_nonneg ..))) q.ge
  · simp [P.nLog_pin _ _ _ z,crop_pin _ _ _ z, wall_pin _ z]

lemma far_width (good : ∀ᶠ v in outside, P.Sound v)
    {x} (hx : x ∈ S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in m.far, (1-ε) * P.ht a.y ≤ (P.crop a.E a.y x).width := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((P.supplyCost + 1 : ℝ) / ε)
  have np : (0:ℝ) < n := lt_trans (by positivity) hn
  obtain ⟨c,hc⟩ := m.mark_zero hx
  let t := m.mark c ^ n
  have ht : P.At n t := (m.mark_at c).power_one n
  have tn : t ≠ 0 := pow_ne_zero _ (m.mark_ne c)
  have lo : Finsupp.single x n ≤ t.zeros := by
    rw [Finsupp.single_le_iff,← _root_.ENat.natCast_le_natCast, ht.zeros_eq tn,Sec.order_pow,nsmul_eq_mul]
    have h₁ := Order.one_le_iff_ne_zero.mpr ((P.order_ne_zero_iff ..).mpr hc)
    exact le_mul_of_one_le_right (by simp) h₁
  obtain ⟨d,hd⟩ := exists_add_of_le lo
  obtain ⟨i,s,hi,hs,ns,hds⟩ := P.supply d
  have h : t.zeros ≤ s.zeros + Finsupp.single x n := by
    rw [hd,add_comm]; exact add_le_add_left hds _
  obtain ⟨δ,hδ,low⟩ := m.far_mark c

  have lt : ∀ᶠ a in m.far, ∀ v : AbsPlace,
      v.base ∈ a.E → δ^n ≤ v.abs (P.nVal v n a.y t) := by
    filter_upwards [low] with a ha v hv
    have e := P.nVal_pow v a.y 1 n (m.mark c)
    rw [mul_one] at e
    rw [e,map_pow]
    exact pow_le_pow_left₀ hδ.le (ha _ hv) _
  obtain ⟨C,hC⟩ := m.log_ratio hs ns ht tn h good _ (pow_pos hδ _) lt
  have weight : n * (1-ε) + 1 ≤ n*P.deg - (i : ℝ)*P.deg := by
    have heq := ht.zeros_sum tn
    rw [hd,Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index rfl] at heq
    have coef : n + (i : ℝ) * P.deg ≤ n*P.deg + P.supplyCost := by
      exact_mod_cast (by omega : n + i * P.deg ≤ n*P.deg + P.supplyCost)
    linarith [(div_lt_iff₀ he).mp hn]
  filter_upwards [hC,m.far_height (fun E ↦ C * (wall E).width)] with a ha hh
  apply le_of_mul_le_mul_left _ np
  linarith [mul_le_mul_of_nonneg_right weight (P.ht_nonneg' a.y)]

lemma far_close (good : ∀ᶠ v in outside, P.Sound v) {x} (hx : x ∈ S) :
    ∀ᶠ a in m.far, ∀ v : AbsPlace,
      P.crop a.E a.y x (.inl v) ≠ 0 → v.abs (a.u - m.z x) < 1 := by
  filter_upwards [m.far_val, m.far_E (exclude (good.and ((outside.whole m.t).and
    ((outside.unit x _ _ (m.den x hx)).and (outside.whole (m.form (m.z x)))))))]
    with a hy he v hn
  rw [crop_inl] at hn
  split at hn
  · exact (hn rfl).elim
  obtain ⟨snd,tw,tx,w⟩ := he v ‹_›
  have near : P.chord v x a.y < 1 := by
    rw [chord]; split
    · exact zero_lt_one
    rw [exp_lt_one_iff,neg_lt_zero]
    exact lt_of_le_of_ne (P.contact_nonneg ..) hn.symm
  have ty : v.abs (P.nVal v P.very a.y m.t) = 1 :=
    (NA.eq snd.metric.nonarch
      (((snd.metric.lip m.clear.right tw x a.y).trans_lt near).trans_le tx.ge)).trans tx
  have close := (snd.metric.lip (m.at_form _) w x a.y).trans_lt near
  rw [(P.nVal_eq_zero ..).mpr (m.hits hx),zero_sub,AbsoluteValue.map_neg] at close
  have eq : m.form (m.z x) = m.form a.u + (a.u - m.z x) • m.t := by
    unfold form; rw [sub_smul]; abel
  rwa [eq,map_add,map_smul,(P.nVal_eq_zero ..).mpr hy,zero_add,smul_eq_mul,map_mul,ty,mul_one] at close

lemma finite_conjugates (b : Qbar) : (Set.range (fun g : GQ ↦ g b)).Finite := by
  obtain ⟨L,c,rfl⟩ := Level.exists_coe b
  refine (Set.finite_range (fun g : L.G ↦ (g c : Qbar))).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨_,Level.coe_res g c⟩

/-- Choose u rational plus offset k. -/
def ShiftOK (k : Qbar) : Prop :=
  ∀ x ∈ S, ∀ g : GQ, P.Simple P.very (m.form (g (m.z x - k) + k))

lemma far_spread (good : ∀ᶠ v in outside, P.Sound v) {k} (hk : m.ShiftOK k) :
    ∀ᶠ a in m.far, ∀ x ∈ S, ∀ v w : AbsPlace,
      (∃ q : ℚ, a.u = q + k) → P.crop a.E a.y x (.inl v) ≠ 0 →
      v.base = w.base → P.Sound w ∧ P.Spread w P.very (m.form a.u) := by
  refine S.finite_toSet.eventually_all.mpr fun x hx ↦ ?_
  have spr : ∀ᶠ w in outside, ∀ g : GQ, P.Spread w P.very (m.form (g (m.z x - k) + k)) := by
    have : ∀ᶠ w in outside, ∀ r ∈ Set.range (fun g : GQ ↦ g (m.z x - k)),
        P.Spread w P.very (m.form (r+k)) := by
      refine (finite_conjugates _).eventually_all.mpr ?_
      rintro _ ⟨g,rfl⟩
      exact outside.spread (hk x hx g)
    exact this.mono fun _ h g ↦ h _ ⟨g,rfl⟩

  filter_upwards [m.far_close good hx,
    m.far_E (exclude (good.and ((outside.whole m.t).and spr)))]
  rintro a hc he v w ⟨q,hq⟩ hn hw
  have hout : w.base ∉ a.E := by
    rw [← hw]; intro h
    exact hn (by rw [crop_inl,_root_.ite_eq_left h])
  obtain ⟨hs,ht,sp⟩ := he w hout
  obtain ⟨g,hg⟩ := AbsPlace.exists_smul_eq hw
  refine ⟨hs,m.tilt hs.metric hs.endpoint ht (sp g) ?_⟩
  have eq : a.u - (g (m.z x - k) + k) = g (a.u - m.z x) := by
    rw [hq,map_sub,map_sub,map_add,map_ratCast]; abel
  rw [eq, ← hg, AbsPlace.abs_smul_apply]
  exact hc v hn

private lemma huge_shift (k : Qbar) (E : Ban) (C : ℝ) :
    ∃ q : ℚ, ∀ v : AbsPlace, v.base ∈ E → C ≤ v.abs (q + k) := by
  obtain ⟨B,hB⟩ := (AbsPlace.finite_range_abs k).bddAbove
  choose x hx using fun i : E ↦ NormedField.exists_lt_norm i.val.Completion (C+B+1)
  obtain ⟨q,hq⟩ := (Place.denseRange_pi (fun i : E ↦ i.val) Subtype.val_injective).exists_dist_lt
    x zero_lt_one
  refine ⟨q,fun v hv ↦ ?_⟩
  let i : E := ⟨v.base,hv⟩
  have large : C+B < v.abs q := by
    rw [AbsPlace.abs_base]
    change C+B < ‖algebraMap ℚ i.val.Completion q‖
    have hi := (dist_pi_lt_iff zero_lt_one).mp hq i
    rw [dist_eq_norm] at hi
    have hb := (norm_sub_norm_le _ _).trans_lt hi
    linarith [hx i]
  have le := v.abs.add_le (q+k) (-k)
  rw [add_neg_cancel_right,AbsoluteValue.map_neg] at le
  linarith [show v.abs k ≤ B from hB ⟨v,rfl⟩]

lemma far_exists (k : Qbar) {p : Pick P → Prop} (h : ∀ᶠ a in m.far, p a) :
    ∃ a, (∃ q : ℚ, a.u = q + k) ∧ p a := by
  obtain ⟨E,C,hc⟩ := ((m.far_iff _).mp h).exists
  obtain ⟨q,hq⟩ := huge_shift k E C
  obtain ⟨y,hy⟩ := (m.at_form (q+k)).zero_val
  exact ⟨⟨E,q+k,y⟩,⟨q,rfl⟩, hc _ _ hq hy⟩


end Mirror

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
