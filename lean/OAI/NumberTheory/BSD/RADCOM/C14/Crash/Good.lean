module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Bnd
public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Zone
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra

/-!
# Convexity and invariances of good positions
-/

public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Edge
open scoped unitInterval
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
universe u

variable {ι : Type} {L : Type u} [RankLat L] {T : Arena ι L}
variable {π : Equiv.Perm ℕ} {e : RIso L L} {A B : Set ℕ}
variable {c d : Load} {x y : F L} {p : Param} {η t : ℝ}

lemma Switch.on_zone (h : T.Switch π e) (hx : T.blk.On (zone A) x) :
    T.blk.On (zone (π '' A)) (run e x) := by simpa using h.on hx

lemma Switch.on_safe (h : T.Switch π e)
    (hx : T.blk.On (zone A \ fresh c.s) x) :
    T.blk.On (zone (π '' A) \ fresh (c.perm π).s) (run e x) := by
  simpa [Set.image_sdiff (relabel π).injective, Finset.coe_map] using h.on hx

lemma Switch.root (h : T.Switch π e) (c x) :
    T.root (c.perm π) (run e x) = run e (T.root c x) := by
  rw [Arena.root,Arena.root,run_cadd,h.gen]

lemma Switch.endpoint (h : T.Switch π e) (c x k) :
    T.endpoint (c.perm π) (run e x) k = run e (T.endpoint c x k) := (h.hit ..).symm

lemma Sound.scale_root (hs : T.Sound) (ht : 0 < t) (c x) :
    T.root (c.scale t) (dil t x) = dil t (T.root c x) := by
  rw [root,root,dil_cadd,hs.gen_scale _ ht]

lemma scale_endpoint (T : Arena ι L) (t c x k) :
    T.endpoint (c.scale t) (dil t x) k = dil t (T.endpoint c x k) := run_dil ..

variable [Fintype ι] [Nonempty ι]

lemma le_join (T : Arena ι L) (c x k) : T.endpoint c x k ≤ T.join c x :=
  Finset.le_sup' _ (Finset.mem_univ k)

lemma Good.sub (hx : T.Good p η c x) (hs : d.Sub c) : T.Good p η d x where
  centered := hx.centered
  capped := hx.capped
  support := hx.support.imp fun _ h => h.mono <|
    Set.sdiff_subset_sdiff_right (fresh_mono hs.subset)
  ok j hj := hs.eq hj ▸ hx.ok j (hs.subset hj)
  pass _ hd := hx.pass _ (hd.trans hs)

lemma Pass.perm (hx : T.Pass p η c x) (h : T.Switch π e) :
    T.Pass p η (c.perm π) (run e x) where
  motion k := by
    rw [h.root, Load.perm_s, ← h.hit, dist_run, Load.v_perm]
    exact hx.motion k
  bnd ht hw hv := by
    rw [Load.v_perm] at hv
    have hw' : ∀ i ∈ c.s, _ := fun i hi => hw _ ((c.apply_mem_perm ..).mpr hi)
    simp only [Load.perm_w, Equiv.symm_apply_apply] at hw'
    rw [h.root, ← run_dil, Load.v_perm]
    apply ((hx.bnd ht hw' hv).run e).mono_right
    rw [run_dil]
    exact dil_mono _ (Finset.sup'_le _ _ <| fun k _ => (h.endpoint ..).trans_le
      (run_mono _ (T.le_join ..)))

lemma Good.perm (hx : T.Good p η c x) (hp : Swap π) (h : T.Switch π e) :
    T.Good p η (c.perm π) (run e x) where
  centered := by rw [len_run,hx.centered]
  capped := hx.capped.run _
  support := by
    obtain ⟨s,hs⟩ := hx.support
    exact ⟨s.map π.toEmbedding, by rw [Finset.coe_map]; exact h.on_safe hs⟩
  ok j hj := by
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [← run_dil, Load.perm_w, Equiv.symm_apply_apply]
    exact h.ok (hx.ok i ((Load.apply_mem_perm ..).mp hj))
  pass d hd hn := by
    have hs := hd.perm π
    rw [hp.perm_perm] at hs
    simpa [hp.perm_perm] using (hx.pass _ hs (by simpa)).perm h

lemma Pass.scale (hx : T.Pass p η c x) (hs : T.Sound) (ht : 0 < t) :
    T.Pass p η (c.scale t) (dil t x) where
  motion k := by
    rw [hs.scale_root ht, Load.scale_s, run_dil, dist_dil ht.le, Load.v_scale _ ht, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hx.motion k) (sq_nonneg t)).trans_eq (by ring)
  bnd hu hw hv := by
    simp only [Load.scale_s, Load.scale_w _ ht, ← mul_assoc] at hw
    rw [hs.scale_root ht, dil_dil hu.le ht.le]
    rw [Load.v_scale _ ht, ← mul_assoc, ← mul_pow] at hv ⊢
    apply (hx.bnd (mul_pos hu ht) hw hv).mono_right
    rw [← dil_dil hu.le ht.le]
    exact dil_mono _ (Finset.sup'_le _ _ <| fun k _ => (T.scale_endpoint ..).trans_le
      (dil_mono _ (T.le_join ..)))

lemma Good.scale (hx : T.Good p η c x) (hs : T.Sound) (ht : 0 < t) :
    T.Good p η (c.scale t) (dil t x) where
  centered := by rw [len_dil ht.le,hx.centered,mul_zero]
  capped := hx.capped.dil _
  support := hx.support.imp fun _ h => h.dil _
  ok j hj := by
    rw [dil_dil (inv_nonneg.mpr (Load.nonneg ..)) ht.le, Load.scale_w _ ht, mul_inv_rev,
      inv_mul_cancel_right₀ ht.ne']
    exact hx.ok j hj
  pass d hd hn := by
    have h := hd.scale (inv_pos.mpr ht)
    rw [Load.scale_inv _ ht] at h
    simpa [Load.inv_scale _ ht] using (hx.pass _ h hn).scale hs ht

lemma Good.safe (hx : T.Good p η c x) : T.blk.On (fresh c.s)ᶜ x := by
  obtain ⟨_,hs⟩ := hx.support
  exact hs.mono fun _ h => h.2

private lemma convex_sq {a b s d : ℝ} {u : I} (ha : a^2 ≤ d) (hb : b^2 ≤ d)
    (hs : 0 ≤ s) (h : s ≤ (1 - (u : ℝ)) * a + u * b) : s^2 ≤ d := by
  have hv := sub_nonneg.mpr u.2.2
  refine (pow_le_pow_left₀ hs h _).trans ?_
  have hu := u.2.1
  linear_combination (1 - (u:ℝ)) * ha + (u:ℝ) * hb +
    mul_nonneg (mul_nonneg u.2.1 hv) (sq_nonneg (a-b))

lemma Good.interpolate (hx : T.Good p η c x) (hy : T.Good p η c y)
    (hs : T.Sound) (u : I) : T.Good p η c (chord x y u) where
  centered := by rw [len_chord,hx.centered,hy.centered]; ring
  capped := hx.capped.chord hy.capped _
  support := by
    obtain ⟨s,h⟩ := hx.support
    obtain ⟨t,k⟩ := hy.support
    refine ⟨s ∪ t, (h.mono ?_).chord (k.mono ?_) _⟩
    · exact Set.sdiff_subset_sdiff_left (zone_mono Finset.subset_union_left)
    · exact Set.sdiff_subset_sdiff_left (zone_mono Finset.subset_union_right)
  ok j hj := by
    rw [dil_chord]
    exact hs.ok_chord (hx.ok j hj) (hy.ok j hj) _
  pass d hd hn := by
    have a := hx.pass d hd hn
    have b := hy.pass d hd hn
    have eq : T.root d (chord x y u) = chord (T.root d x) (T.root d y) u := by
      unfold root
      rw [T.blk.chord_add disjoint_compl_left (hx.sub hd).safe (hs.gen_on d)
        (hy.sub hd).safe (hs.gen_on d), chord_same]
    constructor
    · intro k
      rw [eq, run_chord]
      exact convex_sq (a.motion k) (b.motion k) dist_nonneg (dist_chord_le ..)
    intro t ht hw hv
    rw [eq,dil_chord]
    apply ((a.bnd ht hw hv).chord (b.bnd ht hw hv) u).mono_right
    rw [← dil_chord]
    exact dil_mono _ (Finset.sup'_le _ _ <| fun k _ => (run_chord ..).trans_le
      (chord_mono (T.le_join d x k) (T.le_join d y k) _))

/-! ## Minimum norm and its uniform bound -/

/-- Fixed context for the proof of Impact. -/
structure Context (T : Arena ι L) (p : Param) (η : ℝ) : Prop where
  card : Real.log (Fintype.card ι) ∈ Set.Icc (p.P^95) (p.P^105)
  pos : 0 < η
  sound : T.Sound
  seed : T.Seed p η

namespace Context

variable (g : T.Context p η)
include g

lemma all (c : Load) : ∃ y z : F L, T.Good p η c y ∧
    (∃ s : Finset ℕ, Disjoint c.s s ∧ T.blk.On (zone s) z) ∧
    dist y z ^ 2 ≤ p.X^20 * c.v := by
  rcases c.s.eq_empty_or_nonempty with h|h
  · refine ⟨0,0, ?_, ⟨∅,by simp,T.blk.on_zero _⟩, by simp [Load.v,h]⟩
    exact ⟨by simp, by simp, ⟨∅, T.blk.on_zero _⟩, by simp [h],
      fun d hd hn => ((hn.mono hd.subset).ne_empty h).elim⟩
  exact g.seed c h

/-- Canonical response (minimum-norm play in closure). -/
noncomputable def K (_ : T.Context p η) (c : Load) : F L :=
  OAI.NumberTheory.Transcendence.Schanuel.CAT.project (closure {x | T.Good p η c x}) 0

lemma projects (c) : Projects (closure {x | T.Good p η c x}) 0 (g.K c) := by
  have cv : Geoconvex {x | T.Good p η c x} := fun _ hx _ hy =>
    Good.interpolate hx hy g.sound
  obtain ⟨x,_,hx,_⟩ := g.all c
  exact cv.closure.projects isClosed_closure.isComplete ⟨x,subset_closure hx⟩ 0

lemma pair_K (hx : T.Good p η c x) : size (g.K c)^2 ≤ pair x (g.K c) := by
  have h := (g.projects c).sq_le (subset_closure hx)
  rw [dist_comm (g.K c), dist_sq_eq x, dist_comm 0, dist_comm 0] at h
  unfold size at *
  linarith only [h]

lemma of_closed (c) {s : Set (F L)} (hs : IsClosed s)
    (hx : ∀ x, T.Good p η c x → x ∈ s) : g.K c ∈ s :=
  closure_minimal hx hs (g.projects c).mem

lemma K_centered (c) : len (g.K c) = 0 :=
  g.of_closed c (isClosed_eq continuous_len continuous_const) fun _ hx => hx.centered

lemma approx (c) {ε : ℝ} (he : 0 < ε) : ∃ x, T.Good p η c x ∧ dist x (g.K c) ≤ ε := by
  obtain ⟨x,hx,h⟩ := Metric.mem_closure_iff.mp (g.projects c).mem _ he
  exact ⟨x,hx,(dist_comm ..).trans_le h.le⟩

lemma fix_K (hp : Swap π) (h : T.Switch π e) (hc : c.perm π = c) :
    run e (g.K c) = g.K c := by
  refine (g.projects c).unique ?_ ?_
  · exact g.of_closed c (isClosed_closure.preimage (run_isometry e).continuous)
      fun _ hx => subset_closure (hc ▸ hx.perm hp h)
  rw [← run_zero e, dist_run, run_zero]

/-- Support for the minimizer. The block system doesn't require an intersection
axiom: use any infinite pool. Swap each approximant into it. -/
lemma K_on (ha : A.Infinite) (hc : ↑c.s ⊆ A) : T.blk.On (zone A) (g.K c) := by
  change g.K c ∈ {x | T.blk.On (zone A) x}
  rw [← (T.blk.on_closed _).closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨x,hx,hclose⟩ := Metric.mem_closure_iff.mp (g.projects c).mem _ he
  obtain ⟨s,hs⟩ := Good.support hx
  obtain ⟨π,hp,hpa,hpf⟩ := swap_image_fix s.finite_toSet ha c.s.finite_toSet hc
  obtain ⟨e,h⟩ := g.sound.switch hp
  refine ⟨run e x, (h.on_zone (hs.mono Set.sdiff_subset)).mono (zone_mono hpa), ?_⟩
  rw [← g.fix_K hp h (hp.perm_eq hpf), dist_run]
  exact hclose

lemma K_bound (c) : size (g.K c)^2 ≤ p.X^20 * c.v := by
  obtain ⟨x,z,hx,⟨s,hs,hz⟩,hd⟩ := g.all c
  have hk := g.K_on s.finite_toSet.infinite_compl (c := c)
    (fun _ hi => Finset.disjoint_left.mp hs hi)
  have h := (le_abs_self _).trans (abs_pair_sub_left x z (g.K c))
  rw [T.blk.pair_eq (zone_disj disjoint_compl_right) hz hk,
      g.K_centered, mul_zero, sub_zero] at h
  exact le_trans (by nlinarith only [sq_nonneg (dist x z - size (g.K c)), g.pair_K hx, h]) hd

end Context

/-- Tolerance for maximizing and approximating (far smaller than motion tolerances). -/
@[expose, money_unfold] noncomputable def dust (p : Param) : ℝ := Real.exp (-(p.P^5000))

lemma dust_pos (p : Param) : 0 < dust p := Real.exp_pos _

namespace Context

variable (g : T.Context p η)

lemma exists_best : ∃ c : Load, c.v = 1 ∧ ∀ d : Load,
    size (g.K d)^2 ≤ (size (g.K c)^2 + dust p ^ 2) * d.v := by
  let S := (fun c => size (g.K c)^2) '' {c : Load | c.v = 1}
  have hn : S.Nonempty := ⟨_,Load.unit,Load.unit_v,rfl⟩
  have hb : BddAbove S := ⟨p.X^20, by
    rintro _ ⟨c,hc : c.v = 1,rfl⟩
    simpa [hc] using g.K_bound c⟩
  obtain ⟨_,⟨c,hc,rfl⟩,hm⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup S) (pow_pos (dust_pos p) 2))
  refine ⟨c,hc,fun d => ?_⟩
  rcases d.v_nonneg.eq_or_lt with hd|hd
  · simpa [← hd] using g.K_bound d
  let t := Real.sqrt d.v
  have ht : 0 < t := Real.sqrt_pos.2 hd
  have he : t ^ 2 = d.v := Real.sq_sqrt hd.le
  let b := d.scale t⁻¹
  have hb' : b.v = 1 := by
    unfold b
    rw [Load.v_scale _ (inv_pos.mpr ht), inv_pow, he, inv_mul_cancel₀ hd.ne']
  have hb'' : size (g.K b)^2 ≤ size (g.K c)^2 + dust p ^ 2 :=
    (le_csSup hb ⟨b,hb',rfl⟩).trans (sub_lt_iff_lt_add.mp hm).le
  have h : size (g.K d) ≤ size (dil t (g.K b)) := by
    rw [size, size, dist_comm, dist_comm (dil ..)]
    apply (g.projects d).dist_le
    apply g.of_closed b (isClosed_closure.preimage
      (continuous_dil.comp (continuous_const.prodMk continuous_id)))
    intro x hx
    have hx' := hx.scale g.sound ht
    rw [show b.scale t = d from d.inv_scale ht] at hx'
    exact subset_closure hx'
  refine (pow_le_pow_left₀ (size_nonneg _) h _).trans ?_
  rw [size_dil ht.le, mul_pow, he, mul_comm]
  exact mul_le_mul_of_nonneg_right hb'' hd.le

noncomputable def best : Load := g.exists_best.choose

noncomputable def rate : ℝ := size (g.K g.best)^2

lemma best_v : g.best.v = 1 := g.exists_best.choose_spec.1
lemma best_size : size (g.K g.best)^2 = g.rate := by unfold rate; rfl

lemma sup_bound (c) : size (g.K c)^2 ≤ (g.rate + dust p ^ 2) * c.v :=
  g.exists_best.choose_spec.2 c

end Context

end OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
