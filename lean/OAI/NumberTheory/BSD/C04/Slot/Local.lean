module

public import OAI.NumberTheory.BSD.C04.Slot.Rad
public import OAI.NumberTheory.BSD.C04.Slot.Parts
public import OAI.NumberTheory.BSD.C04.Slot.Sums
import OAI.NumberTheory.BSD.C03.Place.Spec

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof
open Filter Topology

variable {A : AC} {pr : Set Nat.Primes}

variable [A.Tensor] {V : PlaceEnv A pr} {X : RDiag A pr} (hx : X.Pre V)
include hx

theorem srad_red_bijective
    (B : Box) {p q : pr} (hpq : p ≠ q) {a b : ℝ} (h : a ≤ b) (t : ℝ) :
    Bijective ((X.srad B p h).red (V.place q) t) :=
  red_other (hx.sharp B p h) (V.coprime hpq) t

omit hx in
theorem band_period (I : Band) (p : Nat.Primes) : I.hi ≤ I.lo + logp p :=
  (sub_le_iff_le_add'.mp (I.ell_le_logp p))

theorem eval_red_surjective
    (p : pr) {B : Box} {w : ℝ} (hw : B.h * logp p ≤ w) (t : ℝ) :
    Surjective ((X.eval B w).red (V.place p) t) := by
  classical
  obtain ⟨s, hs, hm⟩ := Band.exists_parts_mem le_rfl (band_period B.band p)
  let j : s := ⟨B.band, hm⟩
  have h0 := (hx.period p hs B.pos t).2
  obtain ⟨q, hq⟩ := V.exists_ne p
  intro y
  obtain ⟨z, rfl⟩ := (srad_red_bijective hx B hq hw t).2 y
  obtain ⟨x, he⟩ := h0 (Pi.single j z)
  have hh : (X.eval B _).red _ t x = z :=
    (congrFun he j).trans (Pi.single_eq_same _ _)
  refine ⟨(X.trad q hw).red (V.place p) t x, ?_⟩
  rw [← Hom.comp_apply, Bundle.Hom.red_sq _ _ (hx.eval_rad B q hw), Hom.comp_apply, hh]

theorem res_red_surjective
    (p : pr) {B C : Box} (h : C ≤ B) (w t : ℝ) :
    Surjective ((X.res h w).red (V.place p) t) := by
  let b := max w (C.h * logp p)
  have hw : w ≤ b := le_max_left ..
  obtain ⟨q, hq⟩ := V.exists_ne p
  intro y
  obtain ⟨z, he⟩ := eval_red_surjective hx p (show C.h * logp p ≤ b from le_max_right ..) t
    ((X.srad C q hw).red (V.place p) t y)
  obtain ⟨x, he'⟩ := (srad_red_bijective hx B hq hw t).2 ((X.eval B b).red (V.place p) t z)
  refine ⟨x, (srad_red_bijective hx C hq hw t).1 ?_⟩
  rw [← Hom.comp_apply, ← Bundle.Hom.red_sq _ _ (hx.res_rad h q hw), Hom.comp_apply,
    he', ← Hom.comp_apply, ← Bundle.Hom.red_comp, hx.res_eval, he]

omit hx in
theorem extend_pi {ι κ : Type} [Fintype ι] {e : ι → κ} (he : Injective e)
    (M : κ → Type*) [∀ k, AddCommMonoid (M k)] (z : ∀ i, M (e i)) :
    ∃ y : ∀ k, M k, ∀ i, y (e i) = z i := by
  classical
  refine ⟨∑ i, Pi.single (e i) (z i), fun i => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single i, Pi.single_eq_same]
  · exact fun j _ h => Pi.single_eq_of_ne (he.ne h.symm) _
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem jointRed_surjective
    (p : pr) {ι : Type} [Finite ι] {B : ι → Box}
    (ha : Pairwise fun i j => (B i).Apart (B j))
    (x : ℝ) (hx' : ∀ i, x ≤ (B i).band.lo ∧ (B i).band.hi ≤ x + logp p)
    {w : ℝ} (hw : ∀ i, (B i).h * logp p ≤ w) (t : ℝ) :
    Surjective (X.jointRed (V.place p) t B w) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => exact fun _ => ⟨0, funext (fun i => isEmptyElim i)⟩
  | inr h =>
    have hp := logp_pos p
    let := Fintype.ofFinite ι
    obtain ⟨i₀⟩ := h
    obtain ⟨h, hh, rfl⟩ : ∃ h > 0, w = h * logp p :=
      ⟨w / logp p, div_pos ((mul_pos (B i₀).pos hp).trans_le (hw i₀)) hp,
        (div_mul_cancel₀ _ hp.ne').symm⟩
    let f (i) := (B i).band
    obtain ⟨s, hs, he⟩ := Band.exists_parts_extend (s := Finset.univ.image f)
      (show x ≤ x + logp p by linarith)
      (by
        intro I hi J hj hn
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hj
        exact ha (ne_of_apply_ne f hn))
      (by
        intro I hi
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hi
        exact hx' i)
    let e : ι → s := fun i => ⟨_, he (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
    have hinj : Injective e := by
      intro i j heq
      by_contra hn
      exact Band.Apart.ne (ha hn) (congr_arg Subtype.val heq)
    let C (k : s) : Box := ⟨k, h, hh⟩
    have hr (i) : B i ≤ C (e i) := ⟨le_rfl, le_of_mul_le_mul_right (hw i) hp⟩
    intro y
    choose z hz using fun i => res_red_surjective hx p (hr i) _ t (y i)
    obtain ⟨Y, hY⟩ := extend_pi hinj (fun k => (V.place p).R t (X.slot (C k) _)) z
    obtain ⟨u, hu⟩ := (hx.period p hs hh t).2 Y
    refine ⟨u, funext fun i => ?_⟩
    have hu' : (X.eval (C (e i)) _).red _ _ u = z i :=
      (congrFun hu (e i)).trans (hY i)
    rw [BDiag.jointRed_apply, ← hx.res_eval (hr i), Bundle.Hom.red_comp, Hom.comp_apply,
      hu', hz]

theorem jointRes_red_surjective
    {ι : Type} [Finite ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j)) (p : pr) (w t : ℝ) :
    Surjective ((X.jointRes h w).red (V.place p) t) := by
  rw [BDiag.jointRes, BarePlace.red_pi_surjective]
  let b := max w (B.h * logp p)
  have hw : w ≤ b := le_max_left ..
  have tall := jointRed_surjective hx p ha B.band.lo
    (fun i => ⟨(h i).1.1, (h i).1.2.trans (band_period _ _)⟩)
    (w := b) (fun i => le_max_of_le_right
      (mul_le_mul_of_nonneg_right (h i).2 (logp_pos p).le)) t
  obtain ⟨q, hq⟩ := V.exists_ne p
  intro y
  obtain ⟨z, he⟩ := tall (fun i => (X.srad (C i) q hw).red (V.place p) t (y i))
  obtain ⟨x, he'⟩ := (srad_red_bijective hx B hq hw t).2 ((X.eval B b).red (V.place p) t z)
  refine ⟨x, funext fun i => (srad_red_bijective hx (C i) hq hw t).1 ?_⟩
  rw [Hom.pi_apply, ← Hom.comp_apply, ← Bundle.Hom.red_sq _ _ (hx.res_rad (h i) q hw),
    Hom.comp_apply, he', ← Hom.comp_apply, ← Bundle.Hom.red_comp, hx.res_eval]
  exact congrFun he i

omit hx in
theorem fiber_surjective (V : PlaceEnv A pr) (p : pr) {B D : A.Bundle} {f : B ⟶ᵦ D}
    (h : Surjective (f.red (V.place p) 1)) :
    Surjective f.fiber := by
  have m := (V.place p).map_sp 1 f B.good_top
  rw [BarePlace.sp_top, Hom.map_top, Hom.map_top, Hom.range_eq_top.mpr h] at m
  have d := (V.place p).dlen_sp 1 f.good_range
  rw [top_le_iff.mp m, A.dlen_top, BarePlace.degree_R, V.wt_one,
    max_eq_left (by norm_num), mul_one, one_mul, one_mul] at d
  exact Hom.rk_eq_tgt.mp d.symm

theorem eval_fiber_early (p : pr) {B : Box} {w : ℝ} (hw : B.h * logp p ≤ w) :
    Surjective (X.eval B w).fiber :=
  fiber_surjective V p (eval_red_surjective hx p hw 1)

theorem res_fiber_surjective
    {B C : Box} (h : C ≤ B) (w : ℝ) :
    Surjective (X.res h w).fiber := by
  obtain ⟨p⟩ := V.exists_prime
  exact fiber_surjective V p (res_red_surjective hx p h w 1)

theorem jointRes_fiber_surjective
    {ι : Type} [Finite ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j)) (w : ℝ) :
    Surjective (X.jointRes h w).fiber := by
  obtain ⟨p⟩ := V.exists_prime
  exact fiber_surjective V p (jointRes_red_surjective hx h ha p w 1)

theorem rank_slots {ι : Type} [Fintype ι] (C : ι → Box) (w : ℝ) :
    (Bundle.pi (fun i => X.slot (C i) w)).rank = X.rho * ∑ i, (C i).m := by
  simp only [Bundle.rank_pi, hx.slot_rank, Finset.mul_sum]

theorem jointRes_fiber_bijective
    {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m) (w : ℝ) :
    Bijective (X.jointRes h w).fiber := by
  have hs := jointRes_fiber_surjective hx h ha w
  refine ⟨Hom.rk_eq_src.mp ((Hom.rk_of_surjective hs).trans ?_), hs⟩
  change Bundle.rank _ = (X.slot B w).rank
  rw [rank_slots hx, hm, hx.slot_rank]

theorem jointRes_red_bijective
    {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m) (p : pr) (w t : ℝ) :
    Bijective ((X.jointRes h w).red (V.place p) t) := by
  have hs := jointRes_red_surjective hx h ha p w t
  refine ⟨A.injective_of_degree hs ?_ ?_, hs⟩
  · rw [BarePlace.vol_R, BarePlace.vol_R]
  · rw [BarePlace.degree_R, BarePlace.degree_R, rank_slots hx, hm, hx.slot_rank]

theorem slot_mass
    (B : Box) (a b : ℝ) :
    (X.slot B b).mass - (X.slot B a).mass = (b - a) * (X.rho * B.M) := by
  obtain ⟨C, hb⟩ := hx.degree_bound
  let m := fun w => (X.slot B w).mass
  have h (a b) : m b - m a = (b - a) * (m 1 - m 0) := mass_affine (hx.isSharp B) a b
  let s := m 1 - m 0 - X.rho * B.M
  have hs (w : ℝ) : w * s ≤ X.rho * B.budget C 0 - m 0 := by
    have hw : m w ≤ X.rho * B.budget C w := hb B w
    unfold s
    unfold Box.budget at *
    linarith [h 0 w]
  have hs0 : s = 0 := by
    by_contra hn
    have := hs ((X.rho * B.budget C 0 - m 0 + 1) / s)
    rw [div_mul_cancel₀ _ hn] at this
    linarith
  exact (h a b).trans (congrArg _ (sub_eq_zero.mp hs0))

section
omit hx
variable {P : Type*} {C : Stage} {T S U : ℝ → C.Obj}
abbrev Edges (P : Type*) (T : ℝ → C.Obj) :=
  P → ∀ {a b : ℝ}, a ≤ b → T a ⟶ₒ T b

def Compatible (s : Edges P S) (u : Edges P U) (f : ∀ w, S w ⟶ₒ U w) : Prop :=
  ∀ p {a b} (h : a ≤ b), f b ∘ₒ s p h = u p h ∘ₒ f a

variable {t : Edges P T} {s : Edges P S} {u : Edges P U}

theorem Compatible.comp {f : ∀ w, T w ⟶ₒ S w} {g : ∀ w, S w ⟶ₒ U w}
    (hg : Compatible s u g) (hf : Compatible t s f) :
    Compatible t u (fun w => g w ∘ₒ f w) := by
  intro p a b h
  rw [Hom.assoc, hf, ← Hom.assoc, hg, Hom.assoc]

theorem Compatible.eq {f g : ∀ w, T w ⟶ₒ U w}
    (hf : Compatible t u f) (hg : Compatible t u g)
    (q : P) (hq : ∀ {a b} (h : a ≤ b), Injective (u q h))
    (he : ∀ᶠ w in atTop, f w = g w) (w : ℝ) :
    f w = g w := by
  obtain ⟨b, h, he⟩ := ((eventually_ge_atTop w).and he).exists
  rw [← Hom.cancel_left (hq h), ← hf, ← hg, he]

-- Same argument as Cat.Env.Gate.
theorem ker_factor {W Y Z : C.Obj} {e : W ⟶ₒ Y} (hs : Surjective e)
    {g : W ⟶ₒ Z} (h : e.ker ≤ g.ker) : ∃ f, f ∘ₒ e = g := by
  let i := e.quotIso hs rfl
  refine ⟨g.descend e.ker h ∘ₒ i.symm.hom, Hom.ext fun x => ?_⟩
  have hm : i.symm.hom (e x) = e.ker.proj x :=
    i.injective ((i.apply_symm_apply _).trans (e.quotIso_proj hs rfl x).symm)
  rw [Hom.comp_apply, Hom.comp_apply, hm, Hom.descend_proj]

theorem compatible_factor (hs : EdgeLaw S s) (hu : EdgeLaw U u)
    (q : P) (hq : ∀ {a b} (h : a ≤ b), Bijective (u q h))
    {e : ∀ w, T w ⟶ₒ S w} {g : ∀ w, T w ⟶ₒ U w}
    (he : Compatible t s e) (hg : Compatible t u g)
    (hse : ∀ᶠ w in atTop, Surjective (e w))
    (hk : ∀ᶠ w in atTop, (e w).ker ≤ (g w).ker) :
    ∃ f, Compatible s u f ∧ ∀ w, f w ∘ₒ e w = g w := by
  obtain ⟨c, hc⟩ := eventually_atTop.mp (hse.and hk)
  choose f hf using fun w h => ker_factor (hc w h).1 (hc w h).2
  obtain ⟨f', hf', ht⟩ := extend_arrow hs hu q hq c f (by
    intro p a b ha hb h
    apply (Hom.cancel_right (hc a ha).1).mp
    rw [Hom.assoc, ← he, ← Hom.assoc, hf, hg, Hom.assoc, hf])
  have hm : Compatible s u f' := fun p a b => hf' p a b
  refine ⟨f', hm, (hm.comp he).eq hg q (fun h => (hq h).1) ?_⟩
  filter_upwards [eventually_ge_atTop c] with w h
  rw [ht w h, hf]

end

omit hx [A.Tensor] in
abbrev slotE (v : A.BarePlace) (t : ℝ) (X : RDiag A pr) (B : Box) :
    Edges pr (fun w => v.R t (X.slot B w)) :=
  fun p _ _ h => (X.srad B p h).red v t

omit hx [A.Tensor] in
abbrev tapeE (v : A.BarePlace) (t : ℝ) (X : RDiag A pr) :
    Edges pr (fun w => v.R t (X.tape w)) :=
  fun p _ _ h => (X.trad p h).red v t

theorem localLaw (p : pr) (t : ℝ) (B : Box) :
    EdgeLaw _ (slotE (V.place p) t X B) :=
  fun r q _ _ _ _ hab hbd hac hcd he =>
    Bundle.Hom.red_sq _ _ ((hx.slot_law B).rad_comm r q hab hbd hac hcd he)

theorem local_eval (v : A.BarePlace) (t : ℝ) (B : Box) :
    Compatible (tapeE v t X) (slotE v t X B) (fun w => (X.eval B w).red v t) :=
  fun r _ _ h => Bundle.Hom.red_sq v t (hx.eval_rad B r h)

theorem local_epi (p : pr) (t : ℝ) (B : Box) :
    ∀ᶠ w in atTop, Surjective ((X.eval B w).red (V.place p) t) := by
  filter_upwards [eventually_ge_atTop (B.h * logp p)] with w h
  exact eval_red_surjective hx p h t

theorem hasCross_iff
    (p : pr) (t : ℝ) (B C : Box) :
    X.HasCross (V.place p) t B C ↔ ∀ᶠ w in atTop, X.CanCross (V.place p) t B C w := by
  constructor
  · intro h
    refine Eventually.of_forall fun w => ?_
    rw [BDiag.CanCross, ← h.eval w]
    intro x hx'
    rw [Hom.mem_ker] at hx' ⊢
    rw [Hom.comp_apply, hx', map_zero]
  · intro h
    obtain ⟨q, hq⟩ := V.exists_ne p
    obtain ⟨f, hf, he⟩ := compatible_factor (localLaw hx p t B) (localLaw hx p t C)
      q (fun hab => srad_red_bijective hx C hq hab t)
      (local_eval hx (V.place p) t B) (local_eval hx (V.place p) t C) (local_epi hx p t B) h
    exact BDiag.IsCross.has (f := f) ⟨he, hf⟩

theorem hasCross
    (p : pr) {t : ℝ} {B C : Box} (h : CrossSpec p t B C) :
    X.HasCross (V.place p) t B C :=
  (hasCross_iff hx p t B C).mpr (hx.crossing p h)

theorem cross_surjective
    {p : pr} {t : ℝ} {B C : Box}
    (h : X.HasCross (V.place p) t B C) (w : ℝ) :
    Surjective (X.cross (V.place p) t B C w) := by
  obtain ⟨q, hq⟩ := V.exists_ne p
  obtain ⟨b, hb, he⟩ := ((eventually_ge_atTop w).and (local_epi hx p t C)).exists
  intro y
  obtain ⟨z, hz⟩ := he ((X.srad C q hb).red _ _ y)
  obtain ⟨x, hx'⟩ := (srad_red_bijective hx B hq hb t).2 ((X.eval B b).red (V.place p) t z)
  refine ⟨x, (srad_red_bijective hx C hq hb t).1 ?_⟩
  rw [← Hom.comp_apply, ← h.rad, Hom.comp_apply, hx', ← Hom.comp_apply, h.eval, hz]

theorem cross_eq
    {p : pr} {t : ℝ} {B C : Box} {f}
    (h : X.IsCross (V.place p) t B C f) (w : ℝ) :
    X.cross (V.place p) t B C w = f w := by
  obtain ⟨q, hq⟩ := V.exists_ne p
  obtain ⟨b, hb, he⟩ := ((eventually_ge_atTop w).and (local_epi hx p t B)).exists
  have high : X.cross (V.place p) t B C b = f b := by
    rw [← Hom.cancel_right he, h.has.eval, h.eval]
  rw [← Hom.cancel_left (srad_red_bijective hx C hq hb t).1, ← h.has.rad, ← h.rad, high]

theorem cross_comp
    {p : pr} {t : ℝ} {B C : Box}
    (h : X.HasCross (V.place p) t B C) {D : Box}
    (g : X.HasCross (V.place p) t C D) (w : ℝ) :
    (X.cross (V.place p) t C D w).comp (X.cross (V.place p) t B C w) =
      X.cross (V.place p) t B D w :=
  (cross_eq hx (g.comp h) w).symm

theorem res_isCross (v : A.BarePlace) {B C : Box} (h : C ≤ B) (t : ℝ) :
    X.IsCross v t B C (fun w => (X.res h w).red v t) where
  eval := by intro; rw [← Bundle.Hom.red_comp, hx.res_eval]
  rad p _ _ hab := Bundle.Hom.red_sq v t (hx.res_rad h p hab)

theorem hasCross_res
    (p : pr) {B C : Box} (h : C ≤ B) (t : ℝ) :
    X.HasCross (V.place p) t B C :=
  (res_isCross hx (V.place p) h t).has

theorem cross_res
    (p : pr) {B C : Box} (h : C ≤ B) (t w : ℝ) :
    X.cross (V.place p) t B C w = (X.res h w).red (V.place p) t :=
  cross_eq hx (res_isCross hx (V.place p) h t) w

omit hx [A.Tensor] in
theorem shorter_red (v : A.BarePlace) {s t : ℝ} (hle : s ≤ t) {B D : A.Bundle} (f : B ⟶ᵦ D) :
    v.shorter hle _ ∘ₒ f.red v t = f.red v s ∘ₒ v.shorter hle _ :=
  v.shorter_natural hle f.obj

omit hx [A.Tensor] in
theorem shorten_cross {v : A.BarePlace} {t} {B C : Box}
    (h : X.HasCross v t B C) {s} (hle : s ≤ t) :
    ∃ f, X.IsCross v s B C f ∧
      ∀ w, f w ∘ₒ v.shorter hle _ = v.shorter hle _ ∘ₒ X.cross v t B C w := by
  choose f hf using fun w =>
    ker_factor (v.shorter_surjective hle (X.slot B w).obj)
      (g := v.shorter hle _ ∘ₒ X.cross v t B C w) (by
        rw [Hom.ker_comp, BarePlace.ker_shorter, BarePlace.ker_shorter, ← Hom.gc]
        exact v.map_ideal_le _ _)
  refine ⟨f, ⟨?_, ?_⟩, hf⟩
  · intro w
    rw [← Hom.cancel_right (v.shorter_surjective hle _), Hom.assoc,
      ← shorter_red, ← shorter_red, ← Hom.assoc, hf, Hom.assoc, h.eval]
  · intro p a b hab
    rw [← Hom.cancel_right (v.shorter_surjective hle _)]
    rw [Hom.assoc, Hom.assoc, hf, ← shorter_red, ← Hom.assoc, hf, Hom.assoc, h.rad,
      ← Hom.assoc, shorter_red, Hom.assoc]

set_option linter.unusedSectionVars false in
theorem hasCross_mono
    {p : pr} {t : ℝ} {B C : Box}
    (h : X.HasCross (V.place p) t B C) {s : ℝ} (hle : s ≤ t) :
    X.HasCross (V.place p) s B C := by
  obtain ⟨_, hf, -⟩ := shorten_cross h hle
  exact hf.has

theorem shorter_cross
    {p : pr} {t : ℝ} {B C : Box}
    (h : X.HasCross (V.place p) t B C) {s : ℝ} (hle : s ≤ t) (w : ℝ) :
    ((V.place p).shorter hle _).comp (X.cross (V.place p) t B C w) =
      (X.cross (V.place p) s B C w).comp ((V.place p).shorter hle _) := by
  obtain ⟨_, hf, he⟩ := shorten_cross h hle
  rw [cross_eq hx hf, he]

theorem natural_cross
    {Y : RDiag A pr} (hy : Y.Pre V) (f : X ⟶ᴰ Y)
    {p : pr} {t : ℝ} {B C : Box}
    (h : X.HasCross (V.place p) t B C) (h' : Y.HasCross (V.place p) t B C)
    (w : ℝ) :
    ((f.slot C w).red (V.place p) t).comp (X.cross (V.place p) t B C w) =
      (Y.cross (V.place p) t B C w).comp ((f.slot B w).red (V.place p) t) := by
  obtain ⟨q, hq⟩ := V.exists_ne p
  obtain ⟨b, hb, he⟩ := ((eventually_ge_atTop w).and (local_epi hx p t B)).exists
  have high :
      (f.slot C b).red (V.place p) t ∘ₒ X.cross (V.place p) t B C b =
      Y.cross (V.place p) t B C b ∘ₒ (f.slot B b).red (V.place p) t := by
    rw [← Hom.cancel_right he, Hom.assoc, Hom.assoc,
      Bundle.Hom.red_sq _ _ (f.natural_eval B b), h.eval,
      Bundle.Hom.red_sq _ _ (f.natural_eval C b)]
    rw [← h'.eval, Hom.assoc]
  rw [← Hom.cancel_left (srad_red_bijective hy C hq hb t).1,
    ← Hom.assoc, ← Bundle.Hom.red_sq _ _ (f.natural_srad C q hb),
    Hom.assoc, ← h.rad, ← Hom.assoc, high, Hom.assoc,
    Bundle.Hom.red_sq _ _ (f.natural_srad B q hb),
    ← Hom.assoc, h'.rad, Hom.assoc]

end SlotProof
end OAI.NumberTheory.BSD
