module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Add


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Ops.Compression

open Filter Real Classical

variable {K : Type} [Fintype K] {pens : K → Pencil}

def gen (g : ∀ k, (pens k).Gen) := ∏ k, TSec.gen pens k (g k)

def basis (pens : K → Pencil) : Finset (TSec pens) :=
  (Set.finite_range gen).toFinset

lemma gen_mem (g : ∀ k, (pens k).Gen) : gen g ∈ basis pens :=
  Set.Finite.mem_toFinset _ |>.mpr ⟨g,rfl⟩

lemma exists_extra (pens : K → Pencil) :
    ∃ c, log (Mixed.cap pens) ≤ c ∧ ∀ g, (@gen K _ pens g).height + 1 ≤ c := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun g => (@gen K _ pens g).height + 1)).bddAbove
  exact ⟨_,le_max_left ..,fun g => (hb ⟨g,rfl⟩).trans (le_max_right ..)⟩

def extra (pens : K → Pencil) := (exists_extra pens).choose

lemma extra_gen (g : ∀ k, (pens k).Gen) : (gen g).height + 1 ≤ extra pens :=
  (exists_extra pens).choose_spec.2 g

variable (x : TSec pens)

def salary := log x.s.support.card + (x.peak + extra pens)

lemma peak_le : x.peak ≤ salary x := by
  have h : 0 ≤ extra pens :=
    (log_nonneg (Mixed.one_le_cap pens)).trans (exists_extra pens).choose_spec.1
  unfold salary; linarith [x.log_card_nonneg]

lemma height_le : x.height ≤ salary x :=
  (x.height_le_mass.trans x.mass_le_peak).trans (add_le_add le_rfl
    (add_le_add le_rfl (exists_extra pens).choose_spec.1))

lemma salary_limit :
    Tendsto (fun m : ℕ => salary (x^m) / m) atTop (nhds x.height) := by
  simpa [salary,add_div] using x.card_slow.add (x.tendsto_peak.add
    ((tendsto_const_nhds (x:=extra pens)).div_atTop tendsto_natCast_atTop_atTop))

def rate (m : ℕ) (x : TSec pens) := max x.height (salary (x^m) / m)

lemma rated (m : ℕ) : x.height ≤ rate m x := le_max_left ..

lemma rate_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, rate (zoom N) x ≤ x.height + δ :=
  ((salary_limit x).comp zoom_top |>.eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hδ))).mono (fun _ h =>
      max_le (le_add_of_nonneg_right hδ.le) h)

structure Light (t : ℕ) (x : TSec pens) : Prop where
  budget : salary x ≤ t
  width : ∀ k, x.width k ≤ t
  card : x.s.support.card ≤ t

lemma light : ∀ᶠ N in atTop, Light (param K N) x := by
  obtain ⟨b,hb⟩ := exists_nat_ge (salary x)
  filter_upwards [(param_top K).eventually_ge_atTop b,
    eventually_all.mpr fun k => (param_top K).eventually_ge_atTop (x.width k),
    (param_top K).eventually_ge_atTop x.s.support.card]
    with N h w c
  exact ⟨hb.trans (Nat.cast_le.mpr h),w,c⟩

private lemma room (K : Type) [Fintype K] (c d : ℕ) (hd : d ≤ Fintype.card K + 1) :
    ∀ᶠ N in atTop, zoom N ^ d * c ≤ param K N := by
  filter_upwards [bulb_top.eventually_ge_atTop (2^d * c), zoom_small] with N hc hz
  calc
    _ ≤ (2 * bulb N)^d * c := by gcongr
    _ = bulb N ^ d * (2 ^ d * c) := by ring
    _ ≤ bulb N ^ (d+1) := by rw [pow_succ]; gcongr
    _ ≤ _ := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) (bulb_big N)) (by omega)

private lemma linear_room (K : Type) [Fintype K] (c : ℕ) :
    ∀ᶠ N in atTop, zoom N * c ≤ param K N := by
  simpa using room K c 1 (by omega)

lemma zoom_light : ∀ᶠ N in atTop, Light (param K N) (x ^ zoom N) := by
  obtain ⟨b,hb⟩ := exists_nat_gt x.height
  obtain ⟨c,_,hc⟩ := x.polynomial_bound
  rw [Nat.card_eq_fintype_card] at hc
  filter_upwards [((salary_limit x).comp zoom_top).eventually (ge_mem_nhds hb),
    linear_room K b, zoom_top.eventually_ge_atTop 1,
    eventually_all.mpr (fun k => linear_room K (x.width k)),
    room K c (Fintype.card K) (by omega)] with N hs hc' hp w n
  refine ⟨?_,by simpa, (hc _ hp).trans n⟩
  refine ((div_le_iff₀ (show 0 < (zoom N : ℝ) by positivity)).mp hs).trans ?_
  rw [mul_comm]
  exact_mod_cast hc'

variable {x} {t : ℕ}

lemma Light.height (h : Light t x) : x.height ≤ t :=
  (height_le x).trans h.budget

lemma Light.half (h : Light t x) {u v : TSec pens}
    (e : x.s = u.s + v.s) (hd : Disjoint u.s.support v.s.support)
    (hc : u.s.support.card ≤ x.s.support.card) : Light t u := by
  have hw := TSec.width_eq_iff.mpr (TSec.weight_eq_add e).1
  refine ⟨le_trans ?_ h.budget, hw ▸ h.width,hc.trans h.card⟩
  exact add_le_add (log_le_log (by exact_mod_cast u.card_pos) (Nat.cast_le.mpr hc))
    (add_le_add (TSec.peak_part e hd) le_rfl)

lemma Light.split (h : Light t x) (hc : 1 < x.s.support.card) :
    ∃ u v : TSec pens, x.s = u.s + v.s ∧ Light t u ∧ Light t v ∧
      u.s.support.card + v.s.support.card = x.s.support.card ∧
      lse (salary u) (salary v) ≤ salary x := by
  obtain ⟨u,v,e,d,nu,nv⟩ := x.split hc
  have e' := e.trans (add_comm _ _)
  have add : u.s.support.card + v.s.support.card = x.s.support.card := by omega
  refine ⟨u,v,e,h.half e d (by omega),h.half e' d.symm (by omega),add,?_⟩
  let q := x.peak + extra pens
  calc
    _ ≤ lse (log u.s.support.card + q) (log v.s.support.card + q) :=
      lse_mono (add_le_add le_rfl (add_le_add (TSec.peak_part e d) le_rfl))
        (add_le_add le_rfl (add_le_add (TSec.peak_part e' d.symm) le_rfl))
    _ = salary x := by
      rw [lse_translate,lse,exp_log (by exact_mod_cast u.card_pos),
        exp_log (by exact_mod_cast v.card_pos),← Nat.cast_add,add]
      rfl

lemma factor (hc : x.s.support.card = 1) :
    ∃ (g : ∀ k, (pens k).Gen) (a : Qbar) (ha : IsIntegral ℤ a) (h0 : a ≠ 0) (u v : K → ℕ),
      x = TSec.scalar pens ha h0 * (gen g * TSec.monomial pens u v) ∧
      (TSec.scalar pens ha h0).height ≤ x.peak := by
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp hc
  refine ⟨fun k => (m k).gen, _,x.entire m,
    TSec.coeff_ne_zero (by simp [hm]),
    fun k => (m k).x, fun k => (m k).y,?_,TSec.height_coeff _⟩
  simpa [TSec.ofMon_factor,mul_assoc,Finset.prod_mul_distrib,gen,TSec.monomial_eq]
    using TSec.support_singleton hm

end BSD.P2.Ops.Compression

/-!
## The knot

First the inductive pricing (on the assumption that the
basis generators are already rated); then check the rebates
for the whole list simultaneously.
-/

namespace BSD.P2.Ops.Compression

variable {s : Scale} {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] (v : Hall s I P R)

def Scale.weight (s : Scale) : ℝ := (s.t:ℝ)^4

def Scale.pre (s : Scale) (k : ℕ) := s.weight + k * (8*(s.t:ℝ))

lemma Scale.pre_mono {k l} (h : k ≤ l) : s.pre k ≤ s.pre l := by unfold Scale.pre; gcongr

def Scale.cost (s : Scale) (k : ℕ) := s.N * s.t^9 * (2*k-1)

lemma Scale.pre_nonneg (k) : 0 ≤ s.pre k := by unfold Scale.pre Scale.weight; positivity

lemma Scale.pre_bound {k} (h : k ≤ s.t) : s.pre k ≤ s.weight + (s.t:ℝ)^3 := by
  apply (Scale.pre_mono h).trans
  refine add_le_add le_rfl ?_
  have : (8:ℝ) ≤ s.t := le_trans (by norm_num) s.big'
  linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (s.t:ℝ))]

lemma Scale.pre_short {k} (h : k ≤ s.t) : s.pre k ≤ 2*(s.t:ℝ)^4 :=
  (Scale.pre_bound h).trans (by
    rw [two_mul]; exact add_le_add le_rfl (pow_le_pow_right₀ s.t1 (by decide)))

lemma Scale.pre_fee {k} (h : k ≤ s.t) : s.pre k ≤ (s.t:ℝ)^9 := by
  apply (Scale.pre_short h).trans
  rw [show 9 = 5+4 from rfl, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (show (2:ℝ) ≤ s.t by linarith [s.big']).trans (le_self_pow₀ s.t1 (by decide))

variable {v} {x : TSec P}

def Ground (b : v.Ledger) :=
  ∀ g, Rated b (gen g).s (extra P) (gen g).width s.weight

def Principal (x : TSec P) (b : v.Ledger) :=
  Rated b x.s (rate s.M x) x.width s.weight

namespace Light

lemma low (hx : Light s.t x) : x.height ≤ (s.t:ℝ)^2 :=
  hx.height.trans (le_self_pow₀ s.t1 (by decide))

lemma edge (hx : Light s.t x) (i) : (x.width i : ℝ) ≤ s.wall :=
  (Nat.cast_le.mpr (hx.width i)).trans
    ((le_self_pow₀ s.t1 (by decide)).trans ((le_add_of_nonneg_right zero_le_one).trans s.wall_big))

lemma tiny (hx : Light s.t x) : v.Tiny (v.chip x.s) :=
  v.chip_tiny (.ts _ le_rfl) (hx.low.trans
    ((le_add_of_nonneg_right zero_le_one).trans s.wall_big)) hx.edge

end Light

namespace Plan

private lemma base (hx : Light s.t x) (hc : x.s.support.card = 1) :
    Plan (s.cost 1) Ground fun b : v.Ledger => Rated b x.s (salary x) x.width (s.pre 1) := by
  obtain ⟨g,a,ha,hn,u,w,e,h⟩ := factor hc
  let z := TSec.scalar P ha hn
  let m := TSec.monomial P u w
  have ew : x.width = 0 + ((gen g).width + m.width) := by rw [e]; simp [m]
  have hz : z.height ≤ (s.t:ℝ)^2 :=
    h.trans ((peak_le x).trans (hx.budget.trans (le_self_pow₀ s.t1 (by decide))))
  have wm (i) : (m.width i : ℝ) ≤ s.wall := by
    apply le_trans _ (hx.edge i)
    rw [ew,zero_add]
    exact Nat.cast_le.mpr (Nat.le_add_left ..)
  have print : v.Print (twist x (s.coin s.D))
      (v.chip z.s ^ s.D * (v.chip (gen g).s ^ s.D * v.chip m.s ^ s.D)) := by
    rw [e]
    exact (v.chip_print z _).mul ((v.chip_print _ _).mul (v.chip_print m _))
  have plan := ((scalar_full ha hn hz).pair (monomial u w wm)).pair
    ((v.chip_print x s.D).adjust (p:=Ground) print)
  refine (mint_full (x.height_nonneg.trans (height_le x))
    (Scale.pre_nonneg _) (Scale.pre_fee s.tpos) hx.tiny (plan.map ?_)).mono ?_
  · rintro b gb ⟨⟨hz,hm⟩,c⟩
    refine (c.bid ((hz.pow s.D).mul (((gb g).pow _).mul (hm.pow _)))).mono ?_ ?_ ?_
    · rw [mul_zero,add_zero,← mul_add,salary]
      apply mul_le_mul_of_nonneg_left _ s.D0.le
      linarith [x.log_card_nonneg]
    · rw [ew,smul_add,smul_add]
    · rw [s.cancel,s.cancel]
      unfold Scale.pre
      push_cast
      linarith [s.big']
  · have cost : 0 < s.N*s.t^5 := Nat.mul_pos s.Npos (pow_pos s.tpos _)
    have : 6 ≤ s.t^4 := (show 6 ≤ s.t by linarith [s.big]).trans (Nat.le_self_pow (by decide) _)
    change _ ≤ s.N*s.t^9*1
    linarith [Nat.mul_le_mul_left (s.N*s.t^5) this]

private lemma prices (hx : Light s.t x) :
    Plan (s.cost x.s.support.card) Ground fun b : v.Ledger =>
      Rated b x.s (salary x) x.width (s.pre x.s.support.card) := by
  generalize hk : x.s.support.card = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rcases (show 1 ≤ k from hk ▸ x.card_pos).eq_or_lt with rfl|hc
    · exact base hx hk
    obtain ⟨u,w,e,hu,hw,he,hs⟩ := hx.split (hk.symm ▸ hc)
    have pu := u.card_pos
    have pw := w.card_pos
    have tx : k - 1 ≤ s.t := (Nat.sub_le ..).trans (hk ▸ hx.card)
    let d : Scene s P :=
      ⟨x,u,w,e,salary u,salary w,height_le _,height_le _,s.pre (k-1),
        Scale.pre_nonneg _,Scale.pre_short tx,hu.low,hw.low,fun i =>
          (hx.width i).trans (Nat.le_self_pow (by decide) _)⟩
    have inputs : Plan (s.cost u.s.support.card + s.cost w.s.support.card)
        Ground (d.Input (v:=v)) := by
      refine ((ih _ (by omega) hu rfl).pair (ih _ (by omega) hw rfl)).map ?_
      rintro b _ ⟨u',w'⟩
      constructor
      · rw [←d.uw]; exact u'.mono le_rfl (Scale.pre_mono (by omega))
      · rw [←d.vw]; exact w'.mono le_rfl (Scale.pre_mono (by omega))
    refine ((inputs.cut (add d)).map ?_).mono ?_
    · intro b _ hx
      apply Rated.mono hx hs
      change s.pre (k-1) + _ ≤ _
      have hd : (s.d:ℝ)+8 ≤ s.t := by exact_mod_cast s.depth
      unfold Scale.pre
      rw [Nat.cast_sub hc.le]; push_cast; linarith
    · unfold Scale.cost
      generalize s.N*s.t^9 = c
      rw [←mul_add,←mul_add_one]
      exact Nat.mul_le_mul_left c (by omega)

private lemma rebate (hx : Light s.t (x^s.M)) :
    Plan (s.N*s.t^11) Ground fun b : v.Ledger =>
      Bid b (s.D*rate s.M x) (s.D • x.width) (s.weight-1) (v.chip x.s ^ s.D) := by
  obtain ⟨q,e⟩ := s.Mdvd.trans s.ndvd
  rw [mul_comm] at e
  have e' : (q:ℝ)*s.M = s.D := by exact_mod_cast e.symm
  have print := v.chip_root x s.M q
  rw [← e] at print
  refine (((prices hx).pair ((v.chip_print x s.D).adjust print)).map ?_).mono ?_
  · rintro b _ ⟨g,c⟩
    refine (c.bid (g.pow q)).mono ?_ ?_ ?_
    · have lo : salary (x^s.M) ≤ s.M * rate s.M x :=
        (div_le_iff₀' (by exact_mod_cast Nat.lt_trans zero_lt_one s.Mbig)).mp (le_max_right ..)
      rw [← e',mul_assoc]
      exact mul_le_mul_of_nonneg_left lo (by positivity)
    · rw [TSec.width_pow, ← smul_assoc]; exact (by rw [smul_eq_mul,← e])
    · have hi : s.weight + (s.t:ℝ)^3 ≤ s.M*(s.weight - 2) := by
        have sw : (s.t:ℝ)^3 + 4 ≤ s.weight := by
          unfold Scale.weight
          linarith [mul_le_mul_of_nonneg_right s.big' (show 0 ≤ (s.t:ℝ)^3 by positivity),
            one_le_pow₀ s.t1 (n:=3)]
        linarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ s.M by exact_mod_cast s.Mbig)
          (show 0 ≤ s.weight-2 by linarith [one_le_pow₀ s.t1 (n:=3)])]
      rw [← le_sub_iff_add_le,div_le_iff₀ s.D0,sub_sub,←e',
        mul_comm _ ((q:ℝ)*s.M),mul_assoc]
      norm_num
      exact mul_le_mul_of_nonneg_left ((Scale.pre_bound hx.card).trans hi) (by positivity)
  · unfold Scale.cost
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (show _ ≤ 2*s.t by have := hx.card; omega))
      (le_refl _))
    have : 0 < s.N*s.t^10 := Nat.mul_pos s.Npos (pow_pos s.tpos _)
    linarith [Nat.mul_le_mul_left (s.N*s.t^10) s.big]

end Plan

def Tuned (t m : ℕ) (δ : ℝ) (x : TSec P) :=
  Light t x ∧ Light t (x^m) ∧ rate m x ≤ x.height + δ

open Filter

lemma tuned {δ} (hδ : 0 < δ) (x : TSec P) :
    ∀ᶠ N in atTop, Tuned (param K N) (zoom N) δ x :=
  (light x).and ((zoom_light x).and (rate_le x hδ))

def Ready (L : Finset (TSec P)) (b : v.Ledger) :=
  ∀ x ∈ L, Principal x b

lemma Plan.list {L : Finset (TSec P)} {δ : ℝ} (hδ : δ ≤ 1)
    (hs : L.card ≤ s.t) (hb : basis P ⊆ L) (h : ∀ x ∈ L, Tuned s.t s.M δ x) :
    Plan (s.N * s.t^13) (fun _ => True) (Ready (v:=v) L) := by
  let a (x : TSec P) : Ticket K R :=
    ⟨rate s.M x, x.width, s.weight/s.D, v.chip x.s, s.D⟩
  have ok (x) : (a x).Ok s := by
    refine ⟨x.height_nonneg.trans (rated _ _),div_nonneg ?_ s.D0.le,le_rfl,?_⟩
    · unfold Scale.weight; positivity
    · change s.D * (s.weight/s.D) ≤ _
      rw [← mul_div_assoc,s.cancel]
      exact pow_le_pow_right₀ s.t1 (by decide)
  have reb (x) (hx : x ∈ L) : Plan (s.N*s.t^11) Ground (fun b : v.Ledger => b.Rebate (a x)) := by
    refine (Plan.rebate (h x hx).2.1).map fun b _ g => ?_
    change Bid b _ _ (s.D*(s.weight/s.D)-1) _
    rwa [← mul_div_assoc,s.cancel]
  have via {b : v.Ledger} (hr : Ready L b) : Ground b := by
    intro g
    have hg := hb (gen_mem g)
    exact Rated.mono (hr _ hg)
      (((h _ hg).2.2.trans (add_le_add le_rfl hδ)).trans (extra_gen _)) le_rfl
  refine (knot L a (fun x _ => ok x) (fun x hx => (h x hx).1.tiny)
    ((batch reb).pre (fun _ prem => via prem.2))).mono ?_
  calc
    _ ≤ s.t*(s.N*s.t^11) + s.t := by gcongr
    _ ≤ _ := by
      have : 0 < s.N*s.t^11 := Nat.mul_pos s.Npos (pow_pos s.tpos _)
      linarith [Nat.mul_le_mul_left s.t (show 1 ≤ s.N*s.t^11 from this),
        Nat.mul_le_mul_left (s.N*s.t^12) s.big]

end BSD.P2.Ops.Compression

end OAI.NumberTheory.BirchSwinnertonDyer
