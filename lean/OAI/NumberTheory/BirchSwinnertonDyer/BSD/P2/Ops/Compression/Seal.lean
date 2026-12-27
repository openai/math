module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Chorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Release

/-!
# Assembly for the binomial estimate
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

universe u

open Filter

variable {s : Scale} {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] (v : Hall s I P R)

/-- Configuration for an amount. -/
private def Fund (s : Scale) (ε δ : ℝ) (r : ℚ≥0) : Prop :=
  r*δ ≤ ε ∧ ∃ u, s.coin (u*s.n*s.n) = r ∧ u*s.n*s.n ≤ s.t*s.D

section

variable {ε δ : ℝ} {L : Finset (TSec P)}
  (ht : ∀ x ∈ L, Tuned s.t s.M δ x) (hε : 0 ≤ ε)

private lemma weight_le : s.weight ≤ 2*(s.t:ℝ)^4 := by
  unfold Scale.weight; linarith [one_le_pow₀ s.t1 (n:=4)]

include ht hε

private lemma principal {x : TSec P} {r : ℚ≥0}
    (hx : x ∈ L) (fund : Fund s ε δ r) :
    Plan 1 (Ready (v:=v) L) fun b => Claim b ε (v.d.T x r) (onAxis v.i (x.box r)) := by
  obtain ⟨err,u,rfl,hq⟩ := fund
  let q := u*s.n*s.n
  refine ((v.printed _ _).adjust (v.chip_print x q)).map fun b rows corr => ⟨q*rate s.M x,q • x.width,?_,?_⟩
  · exact (corr.covers (Rated.clean (rows x hx) (.ts x (rated _ _)) q
      (Scale.fee_global hq weight_le))).mono le_rfl le_rfl
        (le_trans (add_le_add (pow_le_pow_right₀ s.t1 (by decide)) le_rfl) s.final_fee)
  · rw [v.box_eq]
    refine gap_le _ hε ?_ (fun _ => le_add_of_nonneg_right hε)
    rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div,← s.cast_coin]
    apply le_trans _ (add_le_add le_rfl err)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (ht x hx).2.2 (by positivity)

private lemma residual (hδ : 0 ≤ δ) (a : Chord P)
    (hx : a.x ∈ L) (hu : a.u ∈ L) (hw : a.v ∈ L)
    (fund : Fund s ε δ a.r) (left : ∀ i, Fund s ε δ (a.left i))
    (right : ∀ i, Fund s ε δ (a.right i))
    (alarm : ∃ l, Alarm s a.S l) (hm : a.m ≤ s.t) :
    Plan (s.N*s.t^10) (Ready (v:=v) L) fun b =>
      ∃ w, a.Eqn v.d.T w ∧ ∀ j, Claim b ε (w j) (onAxis v.i (a.sharp j)) := by
  let d : Scene s P :=
    ⟨a.x,a.u,a.v,a.add,_,_,rated _ s.M,rated _ s.M,s.weight,
      by unfold Scale.weight; positivity,
      weight_le,(ht _ hu).1.low,(ht _ hw).1.low,fun k =>
        ((ht _ hx).1.width k).trans (Nat.le_self_pow (by decide) _)⟩
  obtain ⟨err,u,e,hq⟩ := fund
  have hp : 0 < u := Nat.pos_of_ne_zero (fun h =>
    a.pos.ne (by simpa [h,Scale.coin] using e))
  have clips (i) : Nonempty (Clip s (u*s.n*s.n) (a.S i)) := by
    obtain ⟨_,i',l,_⟩ := left i
    obtain ⟨_,j',r,_⟩ := right i
    exact ⟨⟨i'*s.n*s.n,j'*s.n*s.n,by rw [e]; exact l.symm,by rw [e]; exact r.symm⟩⟩
  obtain ⟨_,alarm⟩ := alarm
  rw [← e] at err
  have pay := Plan.release (v:=v) d hε hδ (ht _ hu).2.2 (ht _ hw).2.2
    hm alarm hp rfl hq err (fun i => (clips i).some)
  rw [e] at pay
  exact pay.pre fun _ rows =>
    ⟨by rw [← d.uw]; exact rows _ hu,by rw [← d.vw]; exact rows _ hw⟩

end

private lemma funds (K : Type) [Fintype K] (S : Finset ℚ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N in atTop,
      ∃ s : Scale, s.N = N ∧ s.t = param K N ∧ s.M = zoom N ∧ ∀ r ∈ S, Fund s ε δ r := by
  obtain ⟨W,hW⟩ := (S.finite_toSet.image (fun r : ℚ≥0 => (r:ℝ))).bddAbove
  obtain ⟨b,hb⟩ := exists_nat_ge (max W 1)
  have bp : (0:ℝ) < b := zero_lt_one.trans_le ((le_max_right ..).trans hb)
  let δ := min 1 (ε/b)
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,dp,min_le_left ..,?_⟩
  obtain ⟨a,ha⟩ := (eventually_all_finite S.finite_toSet |>.mpr
    (fun r _ => Twist.copies_factorial r)).exists
  filter_upwards [scales K (Nat.factorial_pos a), (param_top K).eventually_ge_atTop b]
    with N packs high
  obtain ⟨s,rfl,ht,hm,ed⟩ := packs
  refine ⟨_,rfl,ht,hm,fun r hr => ?_⟩
  let u := Twist.copies r a.factorial * s.n^4
  have h : (r:ℝ) ≤ b :=
    (hW ⟨r,hr,rfl⟩).trans ((le_max_left ..).trans hb)
  have e : (↑(u*s.n*s.n):ℚ) = r*s.D := by
    unfold u; rw [ed]; push_cast; rw [ha r hr]; ring
  refine ⟨?_,u,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right h dp.le).trans
    exact (le_div_iff₀' bp).mp (min_le_right ..)
  · apply Subtype.ext
    simp [Scale.coin]
    exact (div_eq_iff (by exact_mod_cast s.Dpos.ne')).mpr (by simpa using e)
  · have le : (r:ℚ) ≤ s.t := by
      rw [ht]
      exact_mod_cast h.trans (Nat.cast_le.mpr high)
    exact_mod_cast e.trans_le (mul_le_mul_of_nonneg_right le (by positivity))

private lemma alarm_ready (a : Chord P) :
    ∀ᶠ N in atTop, ∀ s : Scale, s.t = param K N →
      a.m ≤ s.t ∧ ∃ l, Alarm s a.S l := by
  obtain ⟨l,hl⟩ := alarm_limit a.cover
  filter_upwards [(param_top K).eventually_ge_atTop a.m,
    (param_top K).eventually_ge_atTop (visits l)] with N h g s ht
  exact ⟨ht.symm ▸ h,l,hl s (ht.symm ▸ g)⟩

private lemma total {j k l : ℕ} (hj : j ≤ s.t) (hk : k ≤ s.t) (hl : l ≤ s.t) :
    s.N*s.t^13 + (j*1 + k*(s.N*s.t^10) + l*1) ≤ s.N*s.t^30 := by
  let unit := s.N*s.t^13
  have : s.t ≤ unit := (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ s.Npos)
  have split : k*(s.N*s.t^10) ≤ unit := calc
    _ ≤ s.t*(s.N*s.t^10) := by gcongr
    _ = s.N*s.t^11 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s.tpos (by decide))
  calc
    _ ≤ unit + (unit + unit + unit) := by
      rw [mul_one,mul_one]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (hj.trans this) split)
        (hl.trans this)) _
    _ ≤ unit*s.t^17 := by
      have : 4 ≤ s.t^17 := (le_trans (by decide) s.big).trans (Nat.le_self_pow (by decide) _)
      linarith [Nat.mul_le_mul_left unit this]
    _ = _ := by unfold unit; ring

theorem estimate (i : I) (C J : ℕ) {ε : ℝ} (hε : 0 < ε)
    (p : Finset (TSec P × ℚ≥0)) (q : Finset (Chord P)) :
    ∀ᶠ N in atTop, Success.{u} i C J ε p q N := by
  classical
  let L := basis P ∪ p.image Prod.fst ∪ q.biUnion (fun a => {a.x,a.u,a.v})
  let here (a : Chord P) (j) : Finset ℚ≥0 := {a.left j,a.right j,(a.S j).l,(a.S j).r}
  let S := p.image Prod.snd ∪ q.biUnion (fun a => insert a.r (Finset.univ.biUnion (here a)))
  have eb : 0 < ε/2 := by positivity
  obtain ⟨δ,dp,dh,scale⟩ := funds K S eb
  filter_upwards [scale,param_small K 18 eb,
    eventually_all_finite L.finite_toSet |>.mpr (fun x _ => tuned dp x),
    eventually_all_finite q.finite_toSet |>.mpr (fun a _ => alarm_ready a),
    (param_top K).eventually_ge_atTop C, (param_top K).eventually_ge_atTop J,
    (param_top K).eventually_ge_atTop p.card,(param_top K).eventually_ge_atTop q.card,
    (param_top K).eventually_ge_atTop L.card] with N hs limit tuned alerts hc hj hp hq hl
  obtain ⟨s,rfl,ht,hm,fund⟩ := hs
  rw [← ht] at limit tuned hc hj hp hq hl
  rw [← hm] at tuned
  intro R _ _ f z d U hu tiny
  let v : Hall s I P R := ⟨i,C,hc,f,z,d⟩
  have main := Plan.list (v:=v) dh hl
    (Finset.subset_union_left.trans Finset.subset_union_left) tuned
  have one := Plan.batch fun a (ha : a ∈ p) =>
    principal v tuned eb.le (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem Prod.fst ha)))
      (fund _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.snd ha)))
  have split (a : Chord P) (ha : a ∈ q) :
      Plan (s.N*s.t^10) (Ready (v:=v) L) fun b =>
        ∃ w, a.Eqn v.d.T w ∧ ∀ j, Claim b (ε/2) (w j) (onAxis v.i (a.sharp j)) := by
    have sec : {a.x,a.u,a.v} ⊆ L :=
      fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
    have rates : insert a.r (Finset.univ.biUnion (here a)) ⊆ S :=
      fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
    have piece (j) : here a j ⊆ S := fun _ hx =>
      rates (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩))
    obtain ⟨len,al⟩ := alerts a ha s ht
    exact residual v tuned eb.le dp.le a (sec (by simp)) (sec (by simp)) (sec (by simp))
      (fund _ (rates (by simp))) (fun j => fund _ (piece j (by simp [here])))
      (fun j => fund _ (piece j (by simp [here]))) al len
  have all := (main.cut ((one.pair (Plan.batch split)).pair
    (Plan.batch (fun y hy => Plan.small_claim (tiny y hy) eb.le)))).mono
      (total hp hq (hu.trans hj))
  refine (Plan.offer ht hε.le limit all).mp ?_
  rintro G D ⟨b,⟨⟨single,many⟩,small⟩,decode⟩
  refine ⟨fun a ha => decode _ _ (single a ha),fun a ha => ?_,fun y hy => decode _ _ (small y hy)⟩
  obtain ⟨w,e,h⟩ := many a ha
  exact ⟨w,e,fun j => decode _ _ (h j)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
