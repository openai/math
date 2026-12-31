module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Aligned

/-!
# Thin-source inclusion

In each orbit cell of step increments the source has at most one lane.
Select a matching target at the lower endpoint in the limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Set

section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {v : FinPlace K}
    {a b c d : Profile Gal(K/ℚ)} {H : ℝ}

omit [IsGalois ℚ K] in
lemma alive (hle : a ≤ c) {x} (hx : a x ≠ 0) : c x ≠ 0 :=
  (((a.nonneg_apply x).lt_of_ne hx.symm).trans_le (hle x)).ne'

lemma ThinOrbits.mono (h : ThinOrbits v a) (hle : c ≤ a) :
    ThinOrbits v c := fun x y ho hx hy => h x y ho (alive hle hx) (alive hle hy)

lemma MatchedThrough.witness (h : MatchedThrough v a b H) (hp : 0 < H)
    {x} (hx : a x ≠ 0) :
    ∃ y, Orbit v x y ∧ x ≠ y ∧ a x < b y ∧ H ≤ (b y - a x)*contact v x y := by
  obtain ⟨y,hy⟩ := h x hx
  have hc : contact v x y ≠ 0 := by
    intro e
    rw [e,mul_zero] at hy
    exact hp.not_ge hy
  refine ⟨y,of_not_not fun h => hc (contact_off h), ?_, ?_, hy⟩
  · rintro rfl; exact hc (contact_self ..)
  · exact sub_pos.mp (pos_of_mul_pos_left (hp.trans_le hy) (contact_nonneg ..))

lemma MatchedThrough.split (h : MatchedThrough v (a+c) (b+d) H) (hp : 0 < H)
    (ho : Away v a d) :
    MatchedThrough v a b H := by
  intro x hx
  obtain ⟨y,hy,-,-,hk⟩ := h.witness hp (alive (le_add_of_nonneg_right bot_le) hx)
  have e := (mul_eq_zero.mp (ho x y hy)).resolve_left hx
  rw [Profile.add_apply,e,add_zero,Profile.add_apply] at hk
  exact ⟨y,hk.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub le_rfl (le_add_of_nonneg_right (c.nonneg x))) (contact_nonneg ..))⟩

lemma MatchedThrough.lane (h : MatchedThrough v a b H) (hp : 0 < H) {p : Lane v}
    {t} (ht : t ∈ domain v) (hx : a (p.point t) ≠ 0) :
    ∃ q : Lane v, p ≠ q ∧ a (p.point t) < b (q.point t) ∧
      H ≤ (b (q.point t) - a (p.point t))*p.touch ⊥ q t := by
  obtain ⟨y,ho,hn,hb,hk⟩ := h.witness hp hx
  obtain ⟨q,s,hs,rfl⟩ := Lane.point_exists v y
  obtain ⟨rfl,-⟩ := (p.orbit_point_iff q ht hs).mp ho
  exact ⟨q,fun e => hn (by rw [e]), hb, by rwa [Lane.touch_bot]⟩
end

namespace Setup
open Filter Topology Real

variable {F : GField} {C : Cellar F} {v : FinPlace F} (R : Setup C v)
  {f : Profile F.G} {H : ℝ}

private lemma through_cell (hf : f.Step) (hp : 0 < H)
    (s t : Finset (Lane v)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ logPrime v.p)
    (a b : Lane v → ℝ) (ha : ∀ p ∈ s, 0 < a p) (hb : ∀ q ∈ t, 0 < b q)
    (r : Lane v) (ho : ∀ p ∈ s, r.Linked p)
    (ht : ThinOrbits v (slab s x y a)) (hm : MatchedThrough v (slab s x y a) (slab t x y b) H)
    (hwa : R.ok (f + slab s x y a)) (hwb : R.ok (f + slab t x y b)) :
    C.S H (f + slab s x y a) ≤ C.S H (f + slab t x y b) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|⟨p,hps⟩
  · simp only [slab, Finset.sum_empty,add_zero]
    exact C.S_add ..
  have sub := Ioc_subset_Ioc hx hy
  have hl : y-x ≤ logPrime v.p := by linarith
  have eval (p) (hp : p ∈ s) (z) (hz : z ∈ Ioc x y) : slab s x y a (p.point z) = a p := by
    rw [slab_apply s a sub p (sub hz), ite_eq_left ⟨hp,hz⟩,max_eq_left (ha p hp).le]

  have alive (p) (hp : p ∈ s) (z) (hz : z ∈ Ioc x y) :=
    (eval p hp z hz).trans_ne (ha p hp).ne'
  have e : s = {p} := by
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hps)
    intro q hq
    have h := right_mem_Ioc.mpr hxy
    have eq := ht _ _ ((q.orbit_point_iff p (sub h) (sub h)).mpr
      ⟨rfl,(ho q hq).symm.trans (ho p hps)⟩) (alive q hq y h) (alive p hps y h)
    exact Finset.mem_singleton.mpr (q.point_inj p hl h h eq).2
  have es : slab s x y a = p.band ⊥ x y (a p) := by rw [e,slab,Finset.sum_singleton]
  rw [es] at hwa ⊢
  have ht : Tendsto (fun z => H * exp (x-z)) (𝓝[>] x) (𝓝 H) := by
    have hc : Continuous (fun z => H * exp (x-z)) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi x) (x := x) |>.tendsto
  refine C.S_le_of_tendsto hp.le ht (Eventually.of_forall fun _ => by positivity)
    tendsto_const_nhds tendsto_const_nhds ?_
  filter_upwards [Ioc_mem_nhdsGT hxy] with z hz
  obtain ⟨q,hd,ha',hk⟩ := hm.lane hp (sub hz) (alive p hps z hz)
  rw [eval p hps z hz,slab_apply t b sub q (sub hz)] at ha' hk
  have hq : q ∈ t := by
    by_contra h
    rw [ite_eq_right (fun h' => h h'.1)] at ha'
    exact (ha p hps).not_ge ha'.le

  rw [ite_eq_left ⟨hq,hz⟩,max_eq_left (hb q hq).le] at ha' hk
  have le : f + q.band ⊥ x y (b q) ≤ f + slab t x y b :=
    add_le_add le_rfl (Finset.single_le_sum (f := fun q => q.band ⊥ x y (b q))
      (fun _ _ => bot_le) hq)
  refine (R.gate_bot.through hxy hl ((p.apart_bot q).mpr hd) (ha p hps).le ha'.le hf
    (R.enlarge hwa) (R.enlarge (R.down le hwb)) (by positivity) ?_).trans (C.mono _ le)
  refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_comm _ (exp _), Lane.touch_exp _ _ _ z,
      ← mul_assoc (exp _), ← exp_add,sub_add_cancel,Lane.touch_exp ⊥ p q x]

lemma through_step (hf : f.Step) (hp : 0 ≤ H) {a b : Profile F.G} (ha : a.Step) (hb : b.Step) :
    ThinOrbits v a → MatchedThrough v a b H → R.ok (f+a) → R.ok (f+b) →
      C.S H (f+a) ≤ C.S H (f+b) := by
  rcases hp.eq_or_lt with rfl|hp
  · rw [C.S_zero,C.S_zero]; intros; exact le_rfl
  refine GridClosed.induction (v := v)
    (P := fun a b => ThinOrbits v a → MatchedThrough v a b H → R.ok (f+a) → R.ok (f+b) →
      C.S H (f+a) ≤ C.S H (f+b))
    (OrbitClosed.gridClosed ⟨?_,?_⟩) ha hb
  · intro r s t x y a b hx hxy hy ha hb ho _
    exact R.through_cell hf hp s t hx hxy hy a b ha hb r ho
  intro a b c d ha hb hc hd h k ho ht hm hwa hwb
  have l (a b : Profile F.G) : a ≤ a+b := le_add_of_nonneg_right bot_le
  have r (a b : Profile F.G) : b ≤ a+b := le_add_of_nonneg_left bot_le
  rw [← add_assoc, ← R.sup_away ha hc (ho.mono (l a b) (l c d)) hf
    (by rwa [add_assoc]) hp.le]
  have hm' : MatchedThrough v (c+a) (d+b) H := by rwa [add_comm c,add_comm d]
  have la := add_le_add (le_refl f) (l a c)
  have lc := add_le_add (le_refl f) (r a c)
  have lb := add_le_add (le_refl f) (l b d)
  have ld := add_le_add (le_refl f) (r b d)

  exact sup_le
    ((h (ht.mono (l a c)) (hm.split hp (ho.mono (l a b) (r c d)))
      (R.down la hwa) (R.down lb hwb)).trans (C.mono _ lb))
    ((k (ht.mono (r a c)) (hm'.split hp (ho.symm.mono (l c d) (r a b)))
      (R.down lc hwa) (R.down ld hwb)).trans (C.mono _ ld))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Setup
