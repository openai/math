module

public import OAI.NumberTheory.BSD.C04.Slot.Rank
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C03.Interval

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof
open Filter Topology

variable {A : AC} {pr : Set Nat.Primes}

theorem slope_zero (f : ℝ → ℝ) (h : ∀ x, 0 ≤ f x) (m : ℝ)
    (hm : ∀ x y, f y - f x = (y - x) * m) :
    m = 0 := by
  by_contra hn
  let y := (-1 - f 0)/m
  have he := hm 0 y
  rw [sub_zero, show y * m = _ from div_mul_cancel₀ _ hn] at he
  linarith [h y]

theorem constant_slope (f : ℝ → ℝ) (h : ∀ x, 0 ≤ f x) (m : ℝ)
    (hm : ∀ x y, f y - f x = (y - x) * m) (a b : ℝ) :
    f a = f b := by rw [← sub_eq_zero, hm, slope_zero f h m hm, mul_zero]

theorem full_len {B D : A.Bundle} {f : B ⟶ᵦ D} (h : Surjective f.fiber) :
    len f.obj.range = D.obj.vol := by
  rw [← Hom.rk, ← f.rk_fiber, Hom.rk_of_surjective h, D.vol_obj]
  rfl

abbrev fedges (S : RadDiag A pr) : Edges pr (fun w => (S.obj w).fiber) :=
  fun p _ _ h => (S.rad p h).fiber

theorem compatible_fiber {S U : RadDiag A pr} (f : S ⟶ᴰ U) :
    Compatible (fedges S) (fedges U) (fun w => (f.app w).fiber) :=
  fun p _ _ h => congrArg Bundle.Hom.fiber (f.natural_rad p h)

variable [A.Tensor] {V : PlaceEnv A pr} {X : RDiag A pr}

section
variable (hx : X.Pre V)
include hx

theorem eval_epi (B : Box) : ∀ᶠ w in atTop, Surjective (X.eval B w).fiber := by
  obtain ⟨p⟩ := V.exists_prime
  filter_upwards [eventually_ge_atTop (B.h * logp p)] with w h using eval_fiber_early hx p h

theorem eval_detect {Y : RDiag A pr} (hy : Y.Pre V) {B C : Box}
    (f g : X.slotRad B ⟶ᴰ Y.slotRad C)
    (h : ∀ w, f.app w ∘ᵦ X.eval B w = g.app w ∘ᵦ X.eval B w)
    (a : ℝ) : f.app a = g.app a := by
  obtain ⟨p⟩ := V.exists_prime
  apply Bundle.Hom.ext_fiber
  refine (compatible_fiber f).eq (compatible_fiber g) p
    (fun h' => (hy.sharp C p h').bijective.1) ?_ a
  filter_upwards [eval_epi hx B] with w he
  exact (Hom.cancel_right he).mp (congrArg Bundle.Hom.fiber (h w))

theorem hom_ext
    {Y : RDiag A pr} (hy : Y.Pre V) {f g : X ⟶ᴰ Y}
    (h : ∀ w, f.tape w = g.tape w) : f = g := by
  apply BDiag.Hom.ext_rows _ _ h
  intro B
  refine eval_detect hx hy (f.slotRad B) (g.slotRad B) ?_
  intro w
  change f.slot B w ∘ᵦ _ = g.slot B w ∘ᵦ _
  rw [f.natural_eval, g.natural_eval, h]

theorem ker_follows {B C : Box} (h : C ≤ B) (p : pr) :
    (X.slotRad B).Follows p (fun w => (X.res h w).fiber.ker) := by
  intro a b hab
  have sq : (X.res h b).fiber ∘ₒ (X.srad B p hab).fiber =
      (X.srad C p hab).fiber ∘ₒ (X.res h a).fiber :=
    congrArg Bundle.Hom.fiber (hx.res_rad h p hab)
  have e := congrArg Hom.ker sq
  rw [Hom.ker_comp, Hom.ker_comp, Hom.ker_eq_bot.mpr (hx.sharp C p hab).bijective.1,
    Hom.comap_bot] at e
  dsimp only
  rw [← e]
  exact Hom.map_comap_of_surjective (hx.sharp B p hab).bijective.2 _

end

section
variable (hx : X.Full V)
include hx

theorem res_surjective
    {B C : Box} (h : C ≤ B) (w : ℝ) :
    Surjective (X.res h w).obj := by
  let K := fun a => (X.res h a).fiber.ker
  let d := fun a => (X.slot C a).mass - A.dlen (X.res h a).obj.range
  have hl a := full_len (res_fiber_surjective hx.toPre h a)
  have hnn a : 0 ≤ d a := sub_nonneg.mpr (A.dlen_le_degree (hl a))
  obtain ⟨p⟩ := V.exists_prime
  obtain ⟨q, hpq⟩ := V.exists_ne p
  have hc : ∀ a b, d a = d b := by
    apply constant_slope d hnn (X.rho * C.M - X.rho * B.M + (X.slotRad B).rate K)
    intro a b
    have hk :
        (X.slot B b).price (X.res h b).fiber.ker -
            (X.slot B a).price (X.res h a).fiber.ker =
          (b - a) * (X.slotRad B).rate K :=
      price_affine (hx.toPre.isSharp B) hpq (fun _ => Bundle.Hom.good_ker _)
        (ker_follows hx.toPre h q) (ker_follows hx.toPre h p) a b
    unfold d
    rw [mul_add, mul_sub, ← hk, ← slot_mass hx.toPre, ← slot_mass hx.toPre,
      (X.res h b).mass_eq, (X.res h a).mass_eq]
    ring
  have hlim : d w ≤ 0 := by
    apply ge_of_tendsto (hx.fullness C)
    filter_upwards [eval_epi hx.toPre C] with a he
    rw [hc w a, loss_price]
    have hr : (X.eval C a).obj.range ≤ (X.res h a).obj.range := by
      rw [← hx.res_eval h a, Bundle.Hom.comp_obj, Hom.range_comp]
      exact Hom.map_le_range _ _
    have hd := A.dlen_le hr ((full_len he).trans (hl a).symm)
    dsimp only [d]
    linarith only [hd, tape_mass hx.toPre a, (X.eval C a).mass_eq]
  exact Hom.range_eq_top.mp (A.top_of_dlen (hl w) (sub_nonpos.mp hlim))

theorem extend_tape_slot
    {Y : RDiag A pr} (hy : Y.Pre V)
    (f : X.tapeRad ⟶ᴰ Y.tapeRad)
    (r : ∀ B w, (X.slot B w).fiber ⟶ₒ (Y.slot B w).fiber)
    (he : ∀ B w,
      (r B w).comp (X.eval B w).fiber = (Y.eval B w).fiber.comp (f.app w).fiber)
    (hr : ∀ B p a b (h : a ≤ b),
      (r B b).comp (X.srad B p h).fiber = (Y.srad B p h).fiber.comp (r B a)) :
    ∃ g : X ⟶ᴰ Y, g.tapeRad = f ∧ ∀ B w, (g.slot B w).fiber = r B w := by
  have hi (B : Box) (a : ℝ) : (X.slot B a).Integral _ (r B a) := by
    refine integral_of_approx (hy.isSharp B) (hx.toPre.isSharp B) (r B) (hr B) ?_ a
    intro ε hε
    obtain ⟨w,hwe,hw⟩ := ((eval_epi hx.toPre B).and
      ((hx.fullness B).eventually (ge_mem_nhds hε))).exists
    refine ⟨w, _, (X.eval B w).imageIncl, ?_, ?_, ?_⟩
    · refine ⟨Bundle.Hom.injective_iff _ |>.mpr (X.eval B w).imageIncl_injective, fun y => ?_⟩
      obtain ⟨z, rfl⟩ := hwe y
      exact ⟨(X.eval B w).toRange.fiber z, rfl⟩
    · rw [(X.eval B w).mass_image, tape_mass hx.toPre, _root_.zero_sub, sub_neg_eq_add]
      rwa [loss_price] at hw
    · apply Bundle.Hom.integral_desc _ (X.eval B w).toRange_surjective
      rw [Hom.assoc, ← Bundle.Hom.comp_fiber, Bundle.Hom.imageIncl_toRange, he,
        ← Bundle.Hom.comp_fiber]
      exact Bundle.Hom.integral _
  let s (B) : X.slotRad B ⟶ᴰ Y.slotRad B :=
    .ofRad (fun w => (hi B w).lift) (by
      intro p a b h
      apply Bundle.Hom.ext_fiber
      rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, Bundle.Integral.lift_fiber,
        Bundle.Integral.lift_fiber]
      exact hr B p a b h)
  have hs (B) (w) : ((s B).app w).fiber = r B w := (hi B w).lift_fiber
  have hev (B) (w) :
      (s B).app w ∘ᵦ X.eval B w = Y.eval B w ∘ᵦ f.app w := by
    apply Bundle.Hom.ext_fiber
    rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, hs]
    exact he B w
  refine ⟨.ofRows f s hev ?_, ?_, fun B w => hs B w⟩
  · intro B C h
    refine eval_detect hx.toPre hy (s C ∘ᴰ hx.toRLaw.resHom h) (hy.toRLaw.resHom h ∘ᴰ s B) ?_
    intro w
    change ((s C).app w ∘ᵦ X.res h w) ∘ᵦ _ = (Y.res h w ∘ᵦ (s B).app w) ∘ᵦ _
    rw [Bundle.Hom.comp_assoc, Bundle.Hom.comp_assoc, hx.res_eval, hev, hev,
      ← Bundle.Hom.comp_assoc, hy.res_eval]
  · ext; rfl

theorem extend_tape
    {Y : RDiag A pr} (hy : Y.Pre V)
    (f : X.tapeRad ⟶ᴰ Y.tapeRad)
    (hf : ∀ B, ∀ᶠ w in atTop,
      (f.app w).fiber.map (X.eval B w).fiber.ker ≤ (Y.eval B w).fiber.ker) :
    ∃ g : X ⟶ᴰ Y, g.tapeRad = f := by
  obtain ⟨q⟩ := V.exists_prime
  have hex B : ∃ r, Compatible (fedges (X.slotRad B)) (fedges (Y.slotRad B)) r ∧
      ∀ w, r w ∘ₒ (X.eval B w).fiber = (Y.eval B w).fiber ∘ₒ (f.app w).fiber := by
    refine compatible_factor (edge_fiber (hx.slot_law B)) (edge_fiber (hy.slot_law B)) q
      (fun h => (hy.sharp B q h).bijective)
      (compatible_fiber (hx.toRLaw.evalHom B))
      ((compatible_fiber (hy.toRLaw.evalHom B)).comp (compatible_fiber f))
      (eval_epi hx.toPre B) ?_
    filter_upwards [hf B] with w h
    rw [Hom.ker_comp, ← Hom.gc]
    exact h
  choose r hr he using hex
  obtain ⟨g, hg, -⟩ := extend_tape_slot hx hy f r he (fun B p _ _ => hr B p)
  exact ⟨g,hg⟩

end

omit [A.Tensor] in
theorem gain_pi {ι : Type} [Fintype ι] {B D : ι → A.Bundle}
    (f : ∀ i, B i ⟶ᵦ D i) {U : ∀ i, (B i).Cut} (hu : ∀ i, (B i).Good (U i)) :
    (Bundle.Hom.piMap f).gain (Cut.pi U) = ∑ i, (f i).gain (U i) := by
  unfold Bundle.Hom.gain
  rw [Bundle.Hom.piMap_fiber]
  rw [Bundle.price_pi _ hu, Finset.sum_sub_distrib,
    ← Bundle.price_pi _ (fun i => (hu i).map (f i))]
  congr 2
  exact Cut.piMap_map_pi _ _

variable (hx : X.Pre V)
include hx

theorem len_le_sum
    {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m)
    {a : ℝ} (U : (X.slot B a).Cut) :
    len U ≤ ∑ i, len ((X.res (h i) a).fiber.map U) :=
  pi_len_le _ (jointRes_fiber_bijective hx h ha hm a).1 U

theorem joint_gain {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m)
    (p : pr) {a b : ℝ} (hab : a ≤ b)
    {U : (X.slot B a).Cut} (hu : (X.slot B a).Good U) :
    (X.srad B p hab).gain U =
      (Bundle.Hom.piMap (fun i => X.srad (C i) p hab)).gain
        ((X.jointRes h a).fiber.map U) :=
  gain_sq (hx.sharp B p hab) (sharp_pi _ _ (fun i => hx.sharp (C i) p hab))
    (hx.toRLaw.jointRes_rad h p hab) (jointRes_fiber_bijective hx h ha hm a).1
    (fun t => (jointRes_red_bijective hx h ha hm p a t).1)
    (fun t => (jointRes_red_bijective hx h ha hm p b t).1) hu

theorem gain_eq_sum
    {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m)
    (p : pr) {a b : ℝ} (hab : a ≤ b)
    {U : (X.slot B a).Cut} (hu : (X.slot B a).Good U)
    (he : len U = ∑ i, len ((X.res (h i) a).fiber.map U)) :
    (X.srad B p hab).gain U = ∑ i, (X.srad (C i) p hab).gain ((X.res (h i) a).fiber.map U) := by
  rw [joint_gain hx h ha hm p hab hu, ← gain_pi _ (fun i => hu.map (X.res (h i) a))]
  congr 1
  apply eq_of_len_eq (pi_image_le (fun i => (X.res (h i) a).fiber) U)
  change len ((X.jointRes h a).fiber.map U) = _
  rwa [Hom.len_map_of_injective (jointRes_fiber_bijective hx h ha hm a).1, Cut.len_pi]

theorem gain_le_sum
    {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m)
    (p : pr) {a b : ℝ} (hab : a ≤ b)
    {U : (X.slot B a).Cut} (hu : (X.slot B a).Good U) :
    (X.srad B p hab).gain U ≤ ∑ i, (X.srad (C i) p hab).gain ((X.res (h i) a).fiber.map U) := by
  have hg i := hu.map (X.res (h i) a)
  rw [joint_gain hx h ha hm p hab hu, ← gain_pi _ hg]
  have he := sharp_pi _ _ (fun i => hx.sharp (C i) p hab)
  let f := Bundle.Hom.piMap (fun i => X.srad (C i) p hab)
  have hz : f.red (V.place p) 0 = 0 := by
    rw [red_zero_iff]
    rw [BarePlace.ideal_zero]
    exact le_top
  have hle := gain_sub_gain_ge f _ he.bijective hz
    (hu.map (X.jointRes h a)) ((Bundle.good_pi _).mpr hg)
    (pi_image_le (fun i => (X.res (h i) a).fiber) U)
  rwa [max_self, mul_zero, zero_mul, sub_nonneg] at hle

theorem follows_res
    {B C : Box} (h : C ≤ B) {p : pr} {U : ∀ w, (X.slot B w).Cut}
    (hp : (X.slotRad B).Follows p U) :
    (X.slotRad C).Follows p (fun w => (X.res h w).fiber.map (U w)) := by
  intro a b hab
  change (X.srad C p hab).fiber.map ((X.res h a).fiber.map (U a)) =
    (X.res h b).fiber.map (U b)
  rw [← Hom.comp_map, ← Bundle.Hom.comp_fiber, ← hx.res_rad, Bundle.Hom.comp_fiber,
    Hom.comp_map]
  exact congrArg _ (hp hab)

theorem gain_rate {p q : pr} (hpq : p ≠ q) {B} {U : ∀ w, (X.slot B w).Cut}
    (hu : ∀ w, (X.slot B w).Good (U w))
    (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
    {a : ℝ} {s : ℝ} (h : a ≤ a + s) :
    (X.srad B p h).gain (U a) = s * (X.slotRad B).rate U := by
  have he := price_affine (hx.isSharp B) hpq hu hp hq a (a+s)
  rw [add_sub_cancel_left, ← hp h] at he
  exact he

theorem rate_eq_sum
    {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m)
    {p q : pr} (hpq : p ≠ q) {U : ∀ w, (X.slot B w).Cut}
    (hu : ∀ w, (X.slot B w).Good (U w))
    (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
    (a : ℝ) (he : len (U a) = ∑ i, len ((X.res (h i) a).fiber.map (U a))) :
    (X.slotRad B).rate U =
      ∑ i, (X.slotRad (C i)).rate (fun w => (X.res (h i) w).fiber.map (U w)) := by
  rw [← one_mul ((X.slotRad B).rate U),
    ← gain_rate hx hpq hu hp hq (show a ≤ a + 1 by linarith),
    gain_eq_sum hx h ha hm p _ (hu a) he]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (gain_rate hx hpq (fun _ => (hu _).map (X.res (h i) _))
    (follows_res hx (h i) hp) (follows_res hx (h i) hq) _).trans (one_mul _)

omit hx in
theorem compare_slope {x y K : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s*x ≤ s*y + K) : x ≤ y := by
  by_contra! hn
  have hp := sub_pos.mpr hn
  have hk : 0 ≤ K := by linarith [h 0 le_rfl]
  let s := (K+1)/(x-y)
  have he : s * (x-y) = K+1 := div_mul_cancel₀ _ hp.ne'
  linarith [h s (div_nonneg (by linarith) hp.le)]

section
variable {p q : pr} (hpq : p ≠ q)
  {B : Box} {U W : ∀ w, (X.slot B w).Cut}
  (hu : ∀ w, (X.slot B w).Good (U w)) (hw : ∀ w, (X.slot B w).Good (W w))
  (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
  (hwp : (X.slotRad B).Follows p W) (hwq : (X.slotRad B).Follows q W)
  (a : ℝ) (h : U a ≤ W a)
include hpq hu hw hp hq hwp hwq h

theorem lower_rate_sub :
    (len (W a) - len (U a)) * B.band.lower ≤
      (X.slotRad B).rate W - (X.slotRad B).rate U := by
  apply compare_slope (K := B.h * logp p * B.band.lower * (len (W a) - len (U a)))
  intro s hs
  have hab : a ≤ a + s := by linarith
  have hh := gain_sub_gain_ge _ _ (hx.sharp B p hab).bijective (hx.lower B p hab)
    (hu a) (hw a) h
  rw [V.wt_one, one_mul, Box.depthLo, add_sub_cancel_left, gain_rate hx hpq hu hp hq,
    gain_rate hx hpq hw hwp hwq] at hh
  have hlo := (mul_le_mul_of_nonneg_right (le_max_left ..)
    (sub_nonneg.mpr (len_mono h))).trans hh
  linarith only [hlo]

theorem upper_rate_sub
    (hd : ∀ b (hab : a ≤ b),
      (X.srad B p hab).Depth (V.place p) (B.depthLo p (b-a)) (B.depthHi p (b-a))) :
    (X.slotRad B).rate W - (X.slotRad B).rate U ≤
      (len (W a) - len (U a)) * B.band.upper := by
  apply compare_slope (K := B.h * logp p * B.band.upper * (len (W a) - len (U a)))
  intro s hs
  have hab : a ≤ a + s := by linarith
  have hh := (gain_sub_gain_bounds (hd _ hab) (hu a) (hw a) h).2
  rw [V.wt_one, one_mul, Box.depthHi, add_sub_cancel_left, gain_rate hx hpq hu hp hq,
    gain_rate hx hpq hw hwp hwq] at hh
  linarith only [hh]

end

theorem follows_top (B : Box) (p : pr) : (X.slotRad B).Follows p (fun _ => ⊤) :=
  fun h => (Hom.map_top _).trans (Hom.range_eq_top.mpr (hx.sharp B p h).bijective.2)

omit hx [A.Tensor] in
theorem follows_bot {B : Box} {p : pr} : (X.slotRad B).Follows p (fun _ => ⊥) :=
  fun _ => Hom.map_bot _

omit hx [A.Tensor] in
theorem rate_bot (X : RDiag A pr) (B : Box) : (X.slotRad B).rate (fun _ => ⊥) = 0 := by
  simp [BDiag.rate]

theorem rate_top (B : Box) : (X.slotRad B).rate (fun _ => ⊤) = X.rho * B.M := by
  rw [BDiag.rate, Bundle.price_top, Bundle.price_top]
  exact (slot_mass hx B 0 1).trans (by ring)

theorem rate_approx {p q : pr} (hpq : p ≠ q) {B : Box} {U : ∀ w, (X.slot B w).Cut}
    (hu : ∀ w, (X.slot B w).Good (U w))
    (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
    (a : ℝ) {ε} (he : B.band.upper - B.band.lower ≤ ε) :
    |(X.slotRad B).rate U - len (U a) * B.band.avg| ≤ X.rho * B.m * ε := by
  have hlo := lower_rate_sub hx hpq (fun _ => Bundle.good_bot _) hu
    follows_bot follows_bot hp hq a bot_le
  have hhi := lower_rate_sub hx hpq hu (fun _ => Bundle.good_top _)
    hp hq (follows_top hx B p) (follows_top hx B q) a le_top
  have hv : len (⊤ : (X.slot B a).Cut) = X.rho * B.m := hx.slot_rank B a
  rw [Cut.len_bot, rate_bot] at hlo
  rw [hv, rate_top hx, ← B.m_mul_avg] at hhi
  have hL : 0 ≤ B.band.avg - B.band.lower := sub_nonneg.mpr B.band.lower_le_avg
  have hR := (sub_le_sub B.band.avg_le_upper (le_refl B.band.lower)).trans he
  have h₁ := mul_nonneg (Cut.len_nonneg (U a)) hL
  have h₂ := mul_le_mul_of_nonneg_right ((len_mono (show U a ≤ ⊤ from le_top)).trans_eq hv) hL
  have h₃ := mul_le_mul_of_nonneg_left hR (mul_nonneg X.rho_nonneg B.m_pos.le)
  rw [abs_le]
  constructor <;> linarith

theorem rate_uniform
    {p q : pr} (hpq : p ≠ q) {B : Box} {U : ∀ w, (X.slot B w).Cut}
    (hu : ∀ w, (X.slot B w).Good (U w))
    (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
    (a k : ℝ)
    (he : ∀ (C : Box) (h : C ≤ B), C.h = B.h →
      len ((X.res h a).fiber.map (U a)) = k * C.band.ell) :
    (X.slotRad B).rate U = len (U a) * B.band.avg := by
  have hl : len (U a) = k * B.band.ell := by
    simpa [hx.res_id] using he B le_rfl rfl
  have hf : Tendsto (fun δ => X.rho * B.m * δ) (𝓝[>] (0 : ℝ)) (𝓝 (X.rho * B.m * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.mul tendsto_id)
  rw [mul_zero] at hf
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨s, hs, hb⟩ := Band.exists_parts_freq B.band.lt.le (show 0 < δ from hd)
  let C := fun i : s => B.onBand i
  have h (i : s) : C i ≤ B := hs.onBand_le i.property
  have ha : Pairwise fun i j => (C i).Apart (C j) :=
    fun {i j} hij => hs.apart i.property j.property (fun e => hij (Subtype.ext e))
  have hm : ∑ i, (C i).m = B.m :=
    (Finset.sum_attach s (fun I => (B.onBand I).m)).trans hs.sum_onBand_m
  let Y i w := (X.res (h i) w).fiber.map (U w)
  have hy (i : s) : len (Y i a) = k * i.val.ell := he (C i) (h i) rfl
  have hsum : len (U a) = ∑ i, len (Y i a) := by
    simp_rw [hy]
    rw [hl, ← Finset.mul_sum, Finset.sum_coe_sort s Band.ell, hs.sum_ell]
    rfl
  have hforce : len (U a) * B.band.avg = ∑ i, len (Y i a) * (C i).band.avg := by
    change _ = ∑ i : s, len (Y i a) * i.val.avg
    rw [hl]
    simp_rw [hy, mul_assoc, mul_comm (Band.ell _) (Band.avg _), Band.avg_mul_ell]
    rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun I => I.upper - I.lower),
      hs.sum_upper_sub_lower]
    rfl
  rw [rate_eq_sum hx h ha hm hpq hu hp hq a hsum, hforce,
    ← Finset.sum_sub_distrib, ← hm, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  exact rate_approx hx hpq (fun _ => (hu _).map (X.res (h i) _))
    (follows_res hx (h i) hp) (follows_res hx (h i) hq) a (hb i i.property)

end SlotProof
end OAI.NumberTheory.BSD
