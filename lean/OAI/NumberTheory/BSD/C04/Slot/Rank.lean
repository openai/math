module

public import OAI.NumberTheory.BSD.C04.Slot.Local
public import OAI.NumberTheory.BSD.WindowPNT
import OAI.NumberTheory.BSD.C04.Slot.Maximal
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.C03.Place.Coprime

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof
open Filter Topology

variable {A : AC} {pr : Set Nat.Primes}

variable [A.Tensor]

section
variable {B D : A.Bundle} (V : PlaceEnv A pr)

/-- Vanishing durations summed over places cost degree. -/
theorem cost (f : B ⟶ᵦ D) (he : Surjective f.fiber) (s : Finset (↥pr)) (t : pr → ℝ)
    (hz : ∀ p ∈ s, f.red (V.place p) (t p) = 0) :
    (∑ p ∈ s, max (t p) 0) * D.rank ≤ D.mass + B.price f.fiber.ker - B.mass := by
  have hq : (Q f).vol = 0 := by
    rw [Q, Cut.vol_quot, D.vol_obj, ← Hom.rk, ← f.rk_fiber, Hom.rk_of_surjective he]
    exact sub_self _
  have hd : A.degree (Q f) = D.mass + B.price f.fiber.ker - B.mass := by
    rw [Q, A.degree_quot, f.mass_eq]
    unfold Bundle.mass
    ring
  rw [← hd, Finset.sum_mul]
  refine le_trans ?_ (BarePlace.sum_degree_red_le (fun p => V.place p) t s
    (fun _ _ _ _ h => V.coprime h) hq)
  apply Finset.sum_le_sum
  intro p hp
  have h : f.obj.RExact f.obj.range.proj := ⟨f.obj.range.ker_proj.symm, Cut.proj_surjective _⟩
  let g := ((V.place p).red (t p)).map f.obj.range.proj
  have k : (f.red (V.place p) (t p)).RExact g := AddFun.map_rexact h
  have e : (f.red (V.place p) (t p)).range = g.ker := k.exact
  have hd' := A.dlen_range_add_ker g
  rw [Hom.range_eq_top.mpr k.surjective, A.dlen_top, ← e, hz p hp,
    Hom.range_zero, A.dlen_bot, add_zero, BarePlace.degree_red _ _ D.free, V.wt_one, one_mul,
    D.vol_obj] at hd'
  exact hd'.ge

end

variable {V : PlaceEnv A pr} {X : RDiag A pr} (hx : X.Pre V)
include hx

theorem tape_mass (w : ℝ) : (X.tape w).mass = 0 :=
  (hx.tape_neutral w).1.trans (zero_mul _)

theorem tape_price {w : ℝ} (U : (X.tape w).Cut) : (X.tape w).price U ≤ 0 := by
  by_cases h : (X.tape w).Good U
  · have := (hx.tape_neutral w).2 U
    rwa [Bundle.deg_eq _ h, zero_mul, WithBot.coe_le_coe] at this
  · exact (Bundle.price_of_not_good _ h).le

theorem lower_quot (p : pr) {B : Box} {a w : ℝ}
    (he : Surjective (X.eval B a).fiber) (h : a ≤ w)
    {U : (X.slot B w).Cut} (hu : (X.slot B w).Good U) :
    max (B.depthLo p (w - a)) 0 * ((X.slot B w).rank - len U) ≤
      (X.slot B w).mass - (X.slot B w).price U := by
  let f := (X.slot B w).proj U hu ∘ᵦ X.srad B p h ∘ᵦ X.eval B a
  have hep : Surjective f.fiber := by
    have := Surjective.comp U.proj_surjective (Surjective.comp (hx.sharp B p h).bijective.2 he)
    exact this
  have hh := cost V f hep {p} (fun _ => B.depthLo p (w - a)) (by
    intro q hq
    obtain rfl : q = p := Finset.mem_singleton.mp hq
    unfold f
    rw [Bundle.Hom.red_comp, Bundle.Hom.red_comp, hx.lower, Hom.zero_comp, Hom.comp_zero])
  rw [Finset.sum_singleton, Bundle.rank_quot, Bundle.mass_quot, tape_mass hx, sub_zero] at hh
  exact hh.trans (add_le_of_nonpos_right (tape_price hx _))

theorem lower_quot' (p : pr) {B : Box} {a w : ℝ}
    (he : Surjective (X.eval B a).fiber) (h : a ≤ w)
    {U : (X.slot B w).Cut} (hu : (X.slot B w).Good U) :
    B.depthLo p (w - a) * ((X.slot B w).rank - len U) ≤
      (X.slot B w).mass - (X.slot B w).price U :=
  (mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr (Cut.len_le_vol U))).trans
    (lower_quot hx p he h hu)

theorem image_cost {w : ℝ} {K : (X.tape w).Cut} (hk : (X.tape w).Good K)
    {D : A.Bundle} (f : X.tape w ⟶ᵦ D) (s : Finset (↥pr)) (t : pr → ℝ)
    (hz : ∀ p ∈ s, (f ∘ᵦ (X.tape w).incl K hk).red (V.place p) (t p) = 0) :
    (∑ p ∈ s, t p) * len (f.fiber.map K) ≤
      D.price (f.fiber.map K) - (X.tape w).price K := by
  have hu := hk.map f
  let g := f.subMap hk hu le_rfl
  have he : Surjective g.fiber := by
    intro y
    obtain ⟨x, hx', hm⟩ := Hom.mem_map.mp y.property
    exact ⟨⟨x, hx'⟩, Subtype.ext hm⟩
  have hh := cost V g he s t (by
    intro p hp
    have hi : Injective ((D.incl _ hu).red (V.place p) (t p)) :=
      (V.place p).red_injective_of_strict (t p) (D.isStrict_incl hu) (Cut.incl_injective _)
    unfold g
    rw [← Hom.cancel_left hi, Hom.comp_zero, ← Bundle.Hom.red_comp, f.incl_subMap, hz p hp])
  rw [Bundle.mass_sub, Bundle.mass_sub, Bundle.rank_sub,
    ← Bundle.price_incl_map _ hk] at hh
  refine le_trans ?_ (hh.trans (sub_le_sub (add_le_of_nonpos_right (tape_price hx _)) le_rfl))
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun _ _ => le_max_left ..)
    (Cut.len_nonneg _)

theorem match_zero {w : ℝ} {K : (X.tape w).Cut} (hk : (X.tape w).Good K)
    (p : pr) {B C : Box}
    (hb : B.band.shift (-logp p) ≤ C.band) (hh : B.h < C.h)
    (hk' : K ≤ (X.eval C w).fiber.ker) :
    (X.eval B w ∘ᵦ (X.tape w).incl K hk).red (V.place p)
      (primeMass p * (C.h - B.h) * B.band.lower) = 0 := by
  let t := primeMass p * (C.h - B.h) * B.band.lower
  let I := B.band.shift (-logp p)
  let D := C.onBand I
  have hi : I.lower ≤ B.band.lower := by
    apply Real.exp_le_exp.mpr
    exact add_le_of_nonpos_right (neg_nonpos.mpr (logp_pos p).le)
  have hspec : CrossSpec p t D B := by
    refine ⟨1, ?_, hh, ?_⟩
    · simp [D, I]
    · change t ≤ logp p * min I.lower B.band.lower * (C.h - B.h)
      rw [min_eq_left hi]
      unfold t I primeMass
      rw [Band.shift_lower, Real.exp_neg, exp_logp, div_eq_mul_inv]
      exact le_of_eq (by ring)
  have hc := (hasCross_res hx p (show D ≤ C from ⟨hb, le_rfl⟩) t).trans (hasCross hx p hspec)
  have zero : X.eval C w ∘ᵦ (X.tape w).incl K hk = 0 := by
    apply Bundle.Hom.ext_fiber
    rw [Bundle.Hom.zero_fiber, Bundle.Hom.comp_fiber, Bundle.incl_fiber,
      ← Hom.range_le_ker, Cut.range_incl]
    exact hk'
  rw [Bundle.Hom.red_comp, ← hc.eval, Hom.assoc, ← Bundle.Hom.red_comp, zero,
    Bundle.Hom.red, Bundle.Hom.zero_obj, AddFun.map_zero, Hom.comp_zero]

variable [WindowPNT]

omit hx in
theorem prime_window (V : PlaceEnv A pr) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∃ s : Finset (↥pr),
      (∀ p ∈ s, logp p ∈ Set.Icc (x+a) (x+b)) ∧
      b-a - ε ≤ ∑ p ∈ s, primeMass p := by
  classical
  obtain ⟨M, hM⟩ := ((mem_cofinite.mp V.cofinite).image logp).bddAbove
  filter_upwards [eventually_ge_atTop (M - a), (WindowPNT.mass a b).eventually
    (le_mem_nhds ((sub_lt_self (b-a) he).trans_le (le_max_left _ 0)))]
    with x hx hw
  let t := primesOC (x+a) (x+b)
  let e (p : t) : pr := ⟨p, by
    by_contra hn
    exact (mem_primesOC.mp p.property).1.not_ge
      ((hM ⟨_, hn, rfl⟩).trans (by linarith only [hx]))⟩
  refine ⟨t.attach.image e, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
    exact Set.Ioc_subset_Icc_self (mem_primesOC.mp q.property)
  · have hi : Injective e := fun _ _ h => Subtype.ext (congrArg (Subtype.val (p := (· ∈ pr))) h)
    rw [Finset.sum_image hi.injOn]
    exact le_trans hw (Finset.sum_attach t primeMass).symm.le

section
variable {ι : Type} [Fintype ι] {T : ι → Box}
    (ha : Pairwise fun i j => (T i).Apart (T j)) {w : ℝ}

include ha in
private theorem test (hw : 0 < w) (hm : w < ∑ i, (T i).m)
    {K : (X.tape w).Cut} (hk : (X.tape w).Good K)
    (ht : ∀ i, K ≤ (X.eval (T i) w).fiber.ker) :
    Nonempty (C04.MaxTest (↥pr) T w
      (fun B (_ : Unit) => len ((X.eval B w).fiber.map K))) := by
  obtain ⟨C, hc⟩ := hx.degree_bound
  obtain ⟨p⟩ := V.exists_prime
  have hp := logp_pos p
  refine ⟨{
    rate := fun q => logp q
    wt := fun q => primeMass q
    Match := fun _ _ _ => True
    compat := fun _ _ h => ha h
    d := 1
    window := ?_
    pos := hw
    mass := by rwa [mul_one]
    ρ := X.rho
    nn := X.rho_nonneg
    h₀ := w / logp p
    h₀_pos := div_pos hw hp
    C₁ := 2 * logp p
    C₂ := C
    C₃ := 0
    K := -(X.tape w).price K
    bound := ?_
    estimate := ?_
  }⟩
  · intro _ _ a b ε he
    simpa only [true_and, mul_one] using prime_window V a b he
  · intro B _ _
    rw [← hx.slot_rank B w]
    exact Cut.len_le_vol _
  · intro B _ hb s j hs
    have hab := ((lt_div_iff₀ hp).mp hb).le
    have h₁ := image_cost hx hk (X.eval B w) s
      (fun q => primeMass q * ((T (j q)).h - B.h) * B.band.lower)
      (fun q hq => match_zero hx hk q (hs q hq).2.1 (hs q hq).2.2.2 (ht _))
    have h₂ := lower_quot' hx p (eval_fiber_early hx p (B := B) le_rfl) hab (hk.map (X.eval B w))
    rw [hx.slot_rank, Box.depthLo,
      show w - B.h * logp p - B.h * logp p = w - 2 * logp p * B.h by ring] at h₂
    rw [zero_mul, add_zero, mul_assoc X.rho]
    refine (add_le_add h₁ h₂).trans ?_
    change _ ≤ X.rho * B.budget C w + -(X.tape w).price K
    linarith only [hc B w]

omit hx [WindowPNT] in
theorem pi_image_le {C : Stage} {Y : C.Obj} {Z : ι → C.Obj}
    (f : ∀ i, Y ⟶ₒ Z i) (U : Y.Cut) :
    (Hom.pi f).map U ≤ Cut.pi (fun i => (f i).map U) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp hy
  exact Cut.mem_pi.mpr (fun _ => Hom.mem_map.mpr ⟨x,hx,rfl⟩)

omit hx [WindowPNT] in
theorem pi_len_le {C : Stage} {Y : C.Obj} {Z : ι → C.Obj}
    (f : ∀ i, Y ⟶ₒ Z i) (hf : Injective (Hom.pi f)) (U : Y.Cut) :
    len U ≤ ∑ i, len ((f i).map U) :=
  calc
    _ = len ((Hom.pi f).map U) := (Hom.len_map_of_injective hf U).symm
    _ ≤ _ := (len_mono (pi_image_le f U)).trans_eq (Cut.len_pi _)

omit [WindowPNT] in
theorem fiber_target_vol (T : ι → Box) (w : ℝ) :
    (A.G.pi (fun i => (X.slot (T i) w).fiber)).vol = X.rho * ∑ i, (T i).m :=
  rank_slots hx T w

omit [WindowPNT] in
theorem fiber_period (p : pr) {s : Finset Band} {x : ℝ}
    (hs : Band.Parts s x (x + logp p)) {h : ℝ} (hh : 0 < h) :
    Bijective (X.jointFiber (fun i : s => ⟨i,h,hh⟩) (h * logp p)) := by
  have he : Surjective (X.jointFiber (fun i : s => ⟨i,h,hh⟩) (h * logp p)) := by
    rw [← BDiag.jointEval_fiber]
    apply fiber_surjective V p
    rw [BDiag.jointEval, BarePlace.red_pi_surjective]
    exact (hx.period p hs hh 1).2
  refine ⟨Hom.rk_eq_src.mp ?_, he⟩
  rw [Hom.rk_of_surjective he, fiber_target_vol hx]
  change _ = Bundle.rank _
  rw [hx.tape_rank, max_eq_left (mul_pos hh (logp_pos p)).le,
    Finset.sum_coe_sort s (fun I => (Box.mk I h hh).m), hs.sum_m, add_sub_cancel_left]

include ha

theorem fiber_inj_strict (hw : 0 < w) (hm : w < ∑ i, (T i).m) :
    Injective (X.jointFiber T w) := by
  let K := (X.jointFiber T w).ker
  have hk : (X.tape w).Good K := (X.jointEval T w).good_ker
  have ht (i) : K ≤ (X.eval (T i) w).fiber.ker := by
    intro x hx
    exact Hom.mem_ker.mpr (congrFun (Hom.mem_ker.mp hx) i)
  obtain ⟨M⟩ := test hx ha hw hm hk ht
  have hz : ¬0 < len K := by
    intro he
    obtain ⟨y,hy⟩ := eventually_atTop.mp (M.small he)
    obtain ⟨p₀,hp,hp'⟩ := V.infinite.exists_notMem_finset (primesLE y)
    let p : pr := ⟨p₀,hp⟩
    obtain ⟨hh,x,s,hs,hl⟩ := hy (logp p) (le_of_not_ge (mt mem_primesLE.mpr hp'))
    have hb := fiber_period hx p hs hh
    rw [div_mul_cancel₀ _ (logp_pos p).ne'] at hb
    have hg := pi_len_le (fun i : s => (X.eval ⟨i,_,hh⟩ w).fiber) hb.1 K
    apply hl.not_ge
    simp only [Fintype.sum_unique]
    rw [← Finset.sum_attach]
    exact hg
  apply Hom.ker_eq_bot.mp
  refine (eq_of_len_eq bot_le ?_).symm
  rw [Cut.len_bot]
  exact le_antisymm (Cut.len_nonneg _) (not_lt.mp hz)

omit ha [WindowPNT] in
theorem fiber_rk_mono (T : ι → Box) : Monotone (fun a => (X.jointFiber T a).rk) := by
  obtain ⟨p⟩ := V.exists_prime
  intro a b h
  let r := Hom.piMap (fun i => (X.srad (T i) p h).fiber)
  have sq : r ∘ₒ X.jointFiber T a = X.jointFiber T b ∘ₒ (X.trad p h).fiber := by
    apply Hom.ext
    intro x
    funext i
    unfold r
    rw [Hom.comp_apply, Hom.comp_apply, Hom.piMap_apply, BDiag.jointFiber_apply,
      BDiag.jointFiber_apply, ← Hom.comp_apply, ← Hom.comp_apply, ← Bundle.Hom.comp_fiber,
      ← Bundle.Hom.comp_fiber, hx.eval_rad]
  have hi : Injective r :=
    fun _ _ e => funext fun i => (hx.sharp (T i) p h).bijective.1 (congrFun e i)
  dsimp only
  rw [← Hom.rk_comp_of_injective hi (X.jointFiber T a), sq]
  exact Hom.rk_comp_le_left _ _

end

omit [WindowPNT] in
theorem tape_vol (w : ℝ) : (X.tape w).fiber.vol = X.rho * max w 0 := hx.tape_rank w

omit [WindowPNT] in
theorem slot_vol (B : Box) (w : ℝ) : (X.slot B w).fiber.vol = X.rho * B.m := hx.slot_rank B w

omit hx [WindowPNT] in
theorem sum_m_nn {ι : Type} [Fintype ι] (B : ι → Box) : 0 ≤ ∑ i, (B i).m :=
  Finset.sum_nonneg fun _ _ => (Box.m_pos _).le

-- After the strict injective range, close it and get surjectivity
-- by rank monotonicity (instead of adding and removing a disjoint box).
theorem jointFiber_rk
    {ι : Type} [Fintype ι] {B : ι → Box}
    (ha : Pairwise fun i j => (B i).Apart (B j)) (w : ℝ) :
    (X.jointFiber B w).rk = X.rho * min (max w 0) (∑ i, (B i).m) := by
  apply le_antisymm
  · cases le_total (max w 0) (∑ i, (B i).m) with
    | inl h =>
      rw [min_eq_left h, ← tape_vol hx]
      exact Hom.rk_le_src _
    | inr h =>
      rw [min_eq_right h, ← fiber_target_vol hx B w]
      exact Hom.rk_le_tgt _
  · let m := min (max w 0) (∑ i, (B i).m)
    have ht : Tendsto (fun x => X.rho * x) (𝓝[<] m) (𝓝 (X.rho * m)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.mul tendsto_id)
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with x hx'
    rcases le_or_gt x 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos X.rho_nonneg h).trans (Hom.rk_nonneg _)
    · obtain ⟨hw, hm⟩ := lt_min_iff.mp (show x < m from hx')
      have hi := Hom.rk_of_injective (fiber_inj_strict hx ha h hm)
      rw [tape_vol hx, max_eq_left h.le] at hi
      rw [← hi]
      exact fiber_rk_mono hx B ((lt_max_iff.mp hw).resolve_right h.not_gt).le

theorem jointFiber_injective
    {ι : Type} [Fintype ι] {B : ι → Box}
    (ha : Pairwise fun i j => (B i).Apart (B j)) {w : ℝ} (hw : w ≤ ∑ i, (B i).m) :
    Injective (X.jointFiber B w) := by
  rw [← Hom.rk_eq_src, jointFiber_rk hx ha, tape_vol hx,
    min_eq_left (max_le hw (sum_m_nn B))]

theorem jointFiber_surjective
    {ι : Type} [Fintype ι] {B : ι → Box}
    (ha : Pairwise fun i j => (B i).Apart (B j)) {w : ℝ} (hw : (∑ i, (B i).m) ≤ w) :
    Surjective (X.jointFiber B w) := by
  rw [← Hom.rk_eq_tgt, jointFiber_rk hx ha, fiber_target_vol hx,
    min_eq_right (hw.trans (le_max_left ..))]

theorem eval_rk
    (B : Box) (w : ℝ) :
    (X.eval B w).fiber.rk = X.rho * min (max w 0) B.m := by
  let T := fun _ : Unit => B
  have ha : Pairwise fun i j => (T i).Apart (T j) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  let g := eval (fun i => (X.slot (T i) w).fiber) ()
  have hg : Injective g := fun _ _ e => funext fun | () => e
  change (g ∘ₒ X.jointFiber T w).rk = _
  rw [Hom.rk_comp_of_injective hg, jointFiber_rk hx ha, Fintype.sum_unique]

theorem eval_fiber_injective
    {B : Box} {w : ℝ} (hw : w ≤ B.m) :
    Injective (X.eval B w).fiber := by
  rw [← Hom.rk_eq_src, eval_rk hx, tape_vol hx, min_eq_left (max_le hw B.m_pos.le)]

theorem eval_fiber_surjective
    {B : Box} {w : ℝ} (hw : B.m ≤ w) :
    Surjective (X.eval B w).fiber := by
  rw [← Hom.rk_eq_tgt, eval_rk hx, slot_vol hx, min_eq_right (hw.trans (le_max_left ..))]

omit hx [A.Tensor] [WindowPNT] in
theorem loss_price (X : RDiag A pr) (B : Box) (w : ℝ) :
    X.evalLoss B w = (X.slot B w).mass + (X.tape w).price (X.eval B w).fiber.ker := by
  rw [Bundle.Hom.price_ker]; rfl

theorem evalLoss_nonneg
    {B : Box} {w : ℝ} (hw : B.m ≤ w) :
    0 ≤ X.evalLoss B w := by
  have h := (X.eval B w).mass_le_price
  rw [tape_mass hx, Hom.range_eq_top.mpr (eval_fiber_surjective hx hw), Bundle.price_top] at h
  rwa [loss_price, add_comm]

theorem slot_price_le_mass
    {B : Box} {w : ℝ} (hw : B.m ≤ w)
    {U : (X.slot B w).Cut} (hu : (X.slot B w).Good U) :
    (X.slot B w).price U ≤ (X.slot B w).mass := by
  obtain ⟨p⟩ := V.exists_prime
  refine sub_nonneg.mp (le_trans ?_ (lower_quot hx p (eval_fiber_surjective hx hw) le_rfl hu))
  exact mul_nonneg (le_max_right ..) (sub_nonneg.mpr (Cut.len_le_vol _))

theorem slot_quot_lower
    (p : pr) {B : Box} {w : ℝ} (hw : B.m ≤ w)
    {U : (X.slot B w).Cut} (hu : (X.slot B w).Good U) :
    B.depthLo p (w - B.m) * ((X.slot B w).rank - len U) ≤
      (X.slot B w).mass - (X.slot B w).price U :=
  lower_quot' hx p (eval_fiber_surjective hx le_rfl) hw hu

end SlotProof
end OAI.NumberTheory.BSD
