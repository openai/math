module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk.EntryShift
import OAI.ArithmeticGeometry.Langlands.PairIntersectionFormula
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Step

/-!
# Vertical slots, radices and their actions on entries

In a high-precision tape, a supported vertical reads as the kernel
met by the corresponding radix operation -- including when used as
an endomorphism, **not** respecting the width bound. Also the simpler
kernel statement when the width bound is respected.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open OrdFrame Digit Mixed Filter

variable {o : OrdFrame} {p : Nat.Primes} {F : GField}

def upright (ι : F →+* Cp p) (k : ℕ → ℕ) (t : ℝ) : Header p F :=
  ⟨ι,0,k,t⟩

abbrev vertical (ι : F →+* Cp p) (t : ℝ) :=
  upright ι (ticks p t) t

variable (ι : F →+* Cp p)

lemma upright_size (m : Axes o) (k : ℕ → ℕ) (t : ℝ) :
    (upright ι k t).size m = m.r F * t := by
  simp [Header.size,upright]

lemma upright_I (k : ℕ → ℕ) (t H : ℝ) (i u) :
    (upright ι k t).I H i u =
      boxSlice p ((p.val : AinfOrder p F)^k i) (roundDepth p i.factorial H u) := by
  simp [Header.I,upright,slotIdeal,word]

lemma vertical_good {t : ℝ} (ht : 0 ≤ t) : (vertical ι t).Good o :=
  ⟨.zero,ht,o.trend_ticks p ht⟩

lemma vertical_exact (t H : ℝ) : (vertical ι t).Exact (o.ppow p t) H := by
  refine ⟨ppow_pure p t, .of_forall fun n u _ => ?_⟩
  rw [vertical,upright_I]
  change ((p.val ^ ticks p t n : ℕ) : AinfOrder p F) ∈ _
  rw [Nat.cast_pow]
  exact boxPair_left _ _

lemma factor_dvd (p : Nat.Primes) (F : GField) (i : Ix) (n : ℕ) :
    ((factor i n : ℕ) : AinfOrder p F) ∣ (p.val : AinfOrder p F)^ticks p (i p) n ∧
    (p.val : AinfOrder p F)^ticks p (i p) n ∣ ((factor i n : ℕ) : AinfOrder p F) := by
  rw [factor_eq n (Finset.subset_insert p _), ← Finset.insert_erase (Finset.mem_insert_self p _),
    Finset.prod_insert (Finset.notMem_erase _ _), Nat.cast_mul, Nat.cast_pow]
  refine ⟨?_,dvd_mul_right ..⟩
  refine (mul_dvd_mul_left _ ?_).trans (dvd_of_eq (mul_one _))
  suffices h : ∀ k : ℕ, Nat.Coprime p k → IsUnit (k : AinfOrder p F) by
    refine (h _ ?_).dvd
    refine Nat.Coprime.prod_right fun q hq => (Nat.Coprime.pow_right _
      ((Nat.coprime_primes p.prop q.prop).mpr (fun e =>
        (Finset.mem_erase.mp hq).1 (Subtype.ext e.symm))))
  intro k hk
  have hd : IsUnit (k : ℤ_[p.val]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hk)
  simpa only [map_natCast] using
    (hd.map (algebraMap _ (AinfC p))).map (algebraMap _ (AinfOrder p F))

namespace Disk

variable [Fire] [BoxBranchAPI] {L : Disk o p} (h : L.Valid) {r : Header p F}
    (m : Axes o) {U V W : Width o} {a b : ℝ}

/-- The literal action in a pure tape. If the slot is visible at that precision,
the action doesn't need extra width. -/
lemma Works.raw_rad (e : L.Works r) (hab : a ≤ b) (hu : r.Exact U (b-a)) (i : Ix) :
    let x := L.entry r m U a b
    ((L.seg a b).map (rad F m U U i)).push x ≤ x := by
  have t := e.tag m hu hab
  refine (weightBar ..).sends (Divides.refl _) t t ?_
  exact .of_forall fun _ _ _ _ h n => by
    simp only [weightBar,LinearMap.smul_apply, LinearMap.id_coe,id_eq,Pi.smul_apply]
    exact Submodule.smul_of_tower_mem _ _ (h n)

omit [Fire] [BoxBranchAPI] in
private lemma residual {k : ℕ → ℕ} {t H : ℝ} {n u} {x}
    (hx : x ∈ (upright ι k t).I H n u) :
    ∃ z, x - (p.val : AinfOrder p F)^(k n) * z ∈ r.I H n u := by
  rw [upright_I] at hx
  obtain ⟨s,t,rfl⟩ := mem_boxPair.mp hx
  refine ⟨s, ?_⟩
  rw [mul_comm _ s, add_sub_cancel_left]
  exact Ideal.mul_mem_left _ _ (boxPair_right _ _)

lemma Works.residual_le
    (e : L.Works r) (hab : a ≤ b) (hu : r.Exact U (b-a))
    {l : Axes o} {f : Op F l F m}
    (R : Typebar p f)
    {k : ℕ → ℕ} {t : ℝ} (g : L.Works (upright ι k t))
    (hv : (upright ι k t).Exact U (b-a))
    (hp : ∀ᶠ n in o.U.f, ∀ u ∈ slit p, ∀ z : blot p F m n, ∃ y : blot p F l n,
      ∀ j, R.map n y j - (p.val : AinfOrder p F)^(k n) * z j ∈ r.I (b-a) n u) :
    L.entry r m U a b ⊓ ((L.seg a b).map (arrow U U f)).ker ≤
      L.entry (upright ι k t) m U a b := by
  refine R.ker_le (Divides.refl _) hu.1 hab (e.tag m hu hab) (g.tag m hv hab) ?_
  filter_upwards [hp] with n hn u hu x hx
  choose z hz using fun j => residual (r:=r) ι (hx j)
  obtain ⟨y,hy⟩ := hn u hu z
  refine ⟨y,fun j => ?_⟩
  have hg := Submodule.sub_mem _ (hz j) (hy j)
  rwa [sub_sub_sub_cancel_right] at hg

lemma Works.rad_meet (e : L.Works r) (hab : a ≤ b) (hu : r.Exact U (b-a))
    (i : Ix) (hi : 0 ≤ i p)
    (hv : (vertical ι (i p)).Exact U (b-a)) :
    L.entry r m U a b ⊓ ((L.seg a b).map (rad F m U U i)).ker =
      L.entry r m U a b ⊓ L.entry (vertical ι (i p)) m U a b := by
  have g : L.Works (vertical ι (i p)) := ⟨e.ready,vertical_good _ hi⟩
  apply le_antisymm
  · refine le_inf inf_le_left (e.residual_le ι m hab hu (weightBar ..) g hv ?_)
    refine .of_forall fun n u _ z => ?_
    obtain ⟨d,hd⟩ := (factor_dvd p F i n).1
    refine ⟨fun j => d * z j,fun j => ?_⟩
    simp [weightBar,hd,nsmul_eq_mul,mul_assoc]
  · refine inf_le_inf le_rfl ?_
    rw [← Mor.pull_bot, ← Mor.push_le_iff]
    refine (weightBar ..).sends (Divides.refl _) (L.tag_empty e.ready hv.1) (g.tag m hv hab) ?_
    refine .of_forall fun n u _ z _ j => ?_
    simp only [weightBar,LinearMap.smul_apply,LinearMap.id_coe,id_eq,Pi.smul_apply,
      vertical,upright_I]
    rw [nsmul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (factor_dvd p F i n).2 (boxPair_left _ _))

lemma Works.away (e : L.Works r) (hab : a ≤ b)
    {i : Ix} (hi : 0 ≤ i) (hz : i p = 0) (hw : V.w + i.degree ≤ U.w) :
    ((L.seg a b).map (rad F m U V i)).push (L.entry r m U a b) = L.entry r m V a b := by
  have g : L.Works (vertical r.ι (i p)) := ⟨e.ready,vertical_good _ (hi p)⟩
  have ha := sub_nonneg.mpr hab
  obtain ⟨W,hr,hv,le⟩ := ((e.good.larger ha).and ((g.good.larger ha).and
    (larger_tendsto.eventually (eventually_ge_atTop V.w)))).exists
  have mnt := e.rad_meet r.ι m hab hr i (hi p) hv
  have bot : L.entry (vertical r.ι (i p)) m W a b = ⊥ := by
    have := g.fit m hv hab
    rw [Fits,vertical,upright_size] at this
    apply (eq_of_le_of_rk_ge bot_le _).symm
    simpa [hz] using this.le
  rw [bot,inf_bot_eq] at mnt
  have eq := eq_of_le_of_rk_ge (e.raw_rad m hab hr i) (Mor.MonicOn.rk_push (disjoint_iff.mpr mnt)).ge
  rw [rad, e.op_lift (factor_fits F m hi hw) hab hr le, ← rad, eq, e.send m V hr hab]

omit [Fire] [BoxBranchAPI] in
private lemma rad_zero_ppow (F : GField) (t : ℝ) :
    rad F m (o.ppow p t) W (Finsupp.single p t) = 0 := by
  rw [rad, ← map_zero (arrow ..), arrow_dual, arrow_dual]
  congr 1
  refine step_eq _ _ (.of_forall fun n x => ?_)
  simp only [operate,scaleOp_apply,factor_single,map_nsmul,Pi.zero_apply,
    AddMonoidHom.zero_apply, map_zero]
  ext j
  change (((o.ppow p t).L n : ℕ) • (_ : vec F m (o.ppow p t) n)) j = 0
  rw [Pi.smul_apply,nsmul_eq_mul]
  simp

lemma Works.killed (e : L.Works r) (hab : a ≤ b)
    {t : ℝ} (ht : 0 ≤ t)
    (hw : V.w + t ≤ U.w)
    (hu : r.Exact (o.ppow p t) (b-a)) :
    L.entry r m U a b ≤ ((L.seg a b).map (rad F m U V (Finsupp.single p t))).ker := by
  rw [← Mor.pull_bot, ← Mor.push_le_iff, ← e.send m U hu hab, ← Mor.seq_push, ← AF.map_seq,
    rad_comp _ _ _ _ _ le_rfl (Finsupp.single_nonneg.mpr ht)
      (by rwa [Finsupp.degree_single]),
    zero_add, rad_zero_ppow, AF.map_zero, Mor.zero_push]

lemma Works.rank_mono (e : L.Works r) (hab : a ≤ b) (hw : V.w ≤ U.w) :
    rk (L.entry r m V a b) ≤ rk (L.entry r m U a b) := by
  rw [← e.away m hab (i:=0) le_rfl rfl (U:=U) (V:=V) (by simpa using hw)]
  exact (len _).sb_push_le ..

include h in
lemma vertical_ker {t : ℝ} (hab : a ≤ b) (hop : Hop U.w V.w (Finsupp.single p t)) :
    L.entry (vertical ι t) m U a b = ((L.seg a b).map (rad F m U V (Finsupp.single p t))).ker := by
  have ht := Finsupp.single_nonneg.mp hop.nn
  have hw := hop.sub_degree
  rw [Finsupp.degree_single] at hw
  have g : L.Works (vertical ι t) := ⟨h,vertical_good _ ht⟩
  have hu : (vertical ι t).Exact (o.ppow p t) (b-a) := vertical_exact ..
  refine eq_of_le_of_rk_ge (g.killed m hab ht (by linarith) hu) ?_
  rw [rad_ker hab h F m hop,Finsupp.degree_single]
  have hf := g.fit m hu hab
  rw [Fits,vertical,upright_size] at hf
  refine hf.ge.trans (g.rank_mono m hab ?_)
  rw [ppow_w _ ht]
  linarith [V.nonneg]

open Topology

lemma Works.cutoff (e : L.Works r) (C : Cover p r.f)
    {t : ℝ} (ht : 0 ≤ t) (hc : r.t + C.charge ≤ t)
    (hw : V.w + t ≤ U.w) (hab : a ≤ b)
    (hd : b-a ≤ (t - r.t - C.charge)*Real.exp C.x) :
    L.entry r m U a b ≤ ((L.seg a b).map (rad F m U V (Finsupp.single p t))).ker := by
  let f := L.W.win.map (rad F m U V (Finsupp.single p t))
  rw [← inf_eq_left]
  apply eq_of_le_of_rk_ge inf_le_left
  have ac : Active p r.f (U.w-r.t) := ⟨C,by linarith [V.nonneg]⟩
  have fit : ∀ {a b : ℝ}, a ≤ b → L.Fits r m U a b := fun h => e.active m h ac
  unfold Fits at fit
  rw [fit hab]
  rcases hab.eq_or_lt with rfl | lt
  · rw [sub_self, zero_mul]
    exact (len _).sb_nonneg _
  have htend : Tendsto (fun c : ℝ => (c-a)*r.size m) (𝓝[<] b) (𝓝 ((b-a)*r.size m)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds |>.sub_const a).mul_const _
  apply le_of_tendsto htend
  filter_upwards [Ioo_mem_nhdsLT lt] with c h
  have h₁ := h.1.le
  have h₂ := h.2
  have hu : r.Exact (o.ppow p t) (c-a) :=
    ⟨ppow_pure p _, C.preciseV _ e.good.trend (ppow_pure p _) (sub_nonneg.mpr h₁)
      (by rw [ppow_w _ ht]; linarith)⟩
  rw [← fit h₁]
  have mn := (L.W.law (tape F m U)).toExact.monic a h₂.le
  refine le_trans ((len _).sb_push_monic mn _).ge ?_
  refine (len _).sb_mono (le_inf (e.sub m U le_rfl h₂.le) ?_)
  change _ ≤ (f.seg a b).ker
  rw [← Mor.pull_bot, ← Mor.push_le_iff, ← Mor.seq_push, f.seg_nat le_rfl h₂.le, Mor.seq_push]
  have ht' : (f.seg a c).push (L.entry r m U a c) = ⊥ := by
    rw [← le_bot_iff,Mor.push_le_iff,Mor.pull_bot]
    exact e.killed m h₁ ht hw hu
  rw [ht', Mor.push_bot]

end Disk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
