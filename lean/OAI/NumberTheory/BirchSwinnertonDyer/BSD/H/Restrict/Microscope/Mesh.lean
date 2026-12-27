module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Call


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score

structure Mesh (X Y : Type)
    [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
    (ω D : ℝ) where
  r : ℝ → X → Y
  mass : 0 ≤ ω
  dur : 0 ≤ D
  mono {a} (ha : a ∈ Icc 0 D) : Monotone (r a)
  size_r {a} (ha : a ∈ Icc 0 D) (x) : size (r a x) = ω * a * size x
  crop {a b} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (x) :
    r b x ⊓ r a ⊤ = r a x

namespace Mesh
variable {X Y : Type}
    [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
    {ω D : ℝ} (M : Mesh X Y ω D)
    {a b : ℝ}

lemma inc (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (x) : M.r a x ≤ M.r b x := by
  rw [← M.crop ha hab hb x]; exact inf_le_left

lemma bot (ha : a ∈ Icc 0 D) : M.r a ⊥ = ⊥ :=
  size_eq_zero.mp (by simp [M.size_r ha])

lemma zero (x) : M.r 0 x = ⊥ :=
  size_eq_zero.mp (by rw [M.size_r ⟨le_rfl,M.dur⟩]; ring)

lemma dist_le (ha : a ∈ Icc 0 D) (x y) : dist (M.r a x) (M.r a y) ≤ ω * a * dist x y := by
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, mul_sub, ← M.size_r ha, ← M.size_r ha]
  exact sub_le_sub
    (size_mono (sup_le (M.mono ha le_sup_left) (M.mono ha le_sup_right)))
    (size_mono (le_inf (M.mono ha inf_le_left) (M.mono ha inf_le_right)))

lemma continuous (ha : a ∈ Icc 0 D) : Continuous (M.r a) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_,mul_nonneg M.mass ha.1⟩) (M.dist_le ha)).continuous

@[expose] def gen (b : ℝ) (f : Score X) : Y :=
  ⨆ t ∈ Ioc 0 b, M.r t (f.strict t)

lemma into {t : ℝ} (ht : 0 < t) (htb : t ≤ b) (f) : M.r t (f.strict t) ≤ M.gen b f :=
  le_iSup₂ (f := fun t _ => M.r t (f.strict t)) t ⟨ht,htb⟩

lemma bound (hb : b ≤ D) (f) : M.gen b f ≤ M.r b ⊤ :=
  iSup₂_le fun _ ht => (M.inc ht.1.le ht.2 hb _).trans
    (M.mono ⟨ht.1.le.trans ht.2,hb⟩ le_top)

lemma gen_mono (hab : a ≤ b) (f) : M.gen a f ≤ M.gen b f :=
  iSup₂_le fun _ ht => M.into ht.1 (ht.2.trans hab) f

lemma late (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (f) :
    M.gen b f ≤ M.gen a f ⊔ M.r b (f.strict a) := by
  refine iSup₂_le fun t ht => ?_
  rcases le_total t a with h | h
  · exact (M.into ht.1 h f).trans le_sup_left
  · exact (M.inc ht.1.le ht.2 hb _).trans
      ((M.mono ⟨ha.trans hab,hb⟩ (f.antitone_strict h)).trans le_sup_right)

lemma last (ha : 0 ≤ a) (f) : M.r a (f.strict a) ≤ M.gen a f := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,M.zero]; exact bot_le
  · exact M.into h le_rfl f

lemma gen_crop (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (f) :
    M.gen b f ⊓ M.r a ⊤ = M.gen a f := by
  have h := M.bound (hab.trans hb) f
  refine le_antisymm ((inf_le_inf (M.late ha hab hb f) le_rfl).trans ?_)
    (le_inf (M.gen_mono hab f) h)
  rw [sup_inf_assoc_of_le _ h,M.crop ha hab hb]
  exact sup_le le_rfl (M.last ha _)

private lemma step (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (f) :
    size (M.gen b f) - size (M.gen a f) ∈
    Icc (ω * ((b-a) * size (f.strict b))) (ω * ((b-a) * size (f.strict a))) := by
  have eq (x) (hx : x ≤ f.strict a) :
      size (M.gen a f ⊔ M.r b x) - size (M.gen a f) = ω * ((b-a) * size x) := by
    have e : M.gen a f ⊓ M.r b x = M.r a x := by
      refine le_antisymm ?_ (le_inf
        ((M.mono ⟨ha,hab.trans hb⟩ hx).trans (M.last ha f)) (M.inc ha hab hb x))
      rw [← M.crop ha hab hb, inf_comm]
      exact inf_le_inf le_rfl (M.bound (hab.trans hb) f)
    have p := size_inf_add_size_sup (M.gen a f) (M.r b x)
    rw [e,M.size_r ⟨ha,hab.trans hb⟩,M.size_r ⟨ha.trans hab,hb⟩] at p
    linarith only [p]
  rw [← eq _ le_rfl,← eq _ (f.antitone_strict hab)]
  exact ⟨sub_le_sub_right (size_mono (sup_le (M.gen_mono hab f)
    (M.last (ha.trans hab) f))) _,sub_le_sub_right (size_mono (M.late ha hab hb f)) _⟩

private lemma mesh_error {b : ℝ} (hb : 0 ≤ b) (g e : ℝ → ℝ)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b → |e y - e x| ≤ (y-x)*(g x - g y)) :
    e b = e 0 := by
  have hn (n : ℕ) (x y) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      |e y - e x| ≤ ((y-x)*(g x - g y)) / 2^n := by
    induction n generalizing x y with
    | zero => simpa using h x y hx hxy hy
    | succ n ih =>
      let z := (x+y)/2
      have l : x ≤ z := by unfold z; linarith
      have r : z ≤ y := by unfold z; linarith
      refine (abs_sub_le _ (e z) _).trans ((add_le_add
        (ih z y (hx.trans l) r hy) (ih x z hx l (r.trans hy))).trans ?_)
      unfold z; exact le_of_eq (by ring)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto'
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
    (fun n => hn n 0 b le_rfl hb le_rfl)))

lemma size_gen [CompleteSpace X] (hb : b ∈ Icc 0 D) {f : Score X}
    (hf : 0 ≤ f) (hl : f.L1) :
    size (M.gen b f) = ω * (f ⊓ const b).trace := by
  have hz : M.gen 0 f = ⊥ := by
    simpa [M.zero] using M.bound M.dur f
  let e t := size (M.gen t f) + ω * f.call t
  suffices e b = e 0 by
    unfold e at this
    rw [hz,size_bot,call_low hf, call_via_inf hl] at this
    linarith only [this]
  apply mesh_error hb.1 (fun t => ω * size (f.strict t))
  intro x y hx hxy hy
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨hu,hv⟩ := M.step hx hxy.le (hy.trans hb.2) f
  obtain ⟨cl,ch⟩ := call_slope_bounds hl hxy
  have h := mul_le_mul_of_nonneg_left ((le_div_iff₀' (sub_pos.mpr hxy)).mp
    ((size_mono (f.strict_le_level y)).trans cl)) M.mass
  have k := mul_le_mul_of_nonneg_left ((div_le_iff₀' (sub_pos.mpr hxy)).mp ch) M.mass
  rw [abs_le]
  unfold e
  constructor <;> linarith only [hu,hv,h,k]

/-- Quotient specialization, represented above the reduction of k.
Its generators are the shortened reductions of the *joined* cuts. -/
@[expose] def shed (b : ℝ) (k : X) (f : Score X) : Y :=
  M.r b k ⊔ ⨆ t ∈ Ioc 0 b, M.r t (k ⊔ f.strict t)

/-- Quotient charge. -/
@[expose] def net (b : ℝ) (k x : X) (f : Score X) : ℝ :=
  size (M.r b x ⊓ M.shed b k f) - size (M.r b k)

/-- Unprojected charge difference. -/
@[expose] def diff (b : ℝ) (k x : X) (f : Score X) : ℝ :=
  size (M.r b x ⊓ M.gen b f) - size (M.r b k ⊓ M.gen b f)

variable {k x : X}

private lemma diff_proj (hx : k ≤ x) (hb : b ∈ Icc 0 D) (f) :
    M.diff b k x f = size (M.r b x ⊓ (M.r b k ⊔ M.gen b f)) - size (M.r b k) := by
  have h := M.mono hb hx
  rw [show M.r b x ⊓ (M.r b k ⊔ M.gen b f) = M.r b k ⊔ M.r b x ⊓ M.gen b f by
    rw [inf_comm,sup_inf_assoc_of_le _ h,inf_comm]]
  have e := size_inf_add_size_sup (M.r b k) (M.r b x ⊓ M.gen b f)
  rw [← inf_assoc,inf_eq_left.mpr h] at e
  unfold diff
  linarith only [e]

lemma diff_trim (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D)
    (hx : k ≤ x) {f : Score X} (hf : f.strict a ≤ k) :
    M.diff b k x f = M.diff a k x f := by
  have H : b ∈ Icc 0 D := ⟨ha.trans hab,hb⟩
  have h : M.r b k ⊔ M.gen b f = M.r b k ⊔ M.gen a f := by
    refine le_antisymm (sup_le le_sup_left ((M.late ha hab hb f).trans
      (sup_le le_sup_right ?_))) (sup_le_sup le_rfl (M.gen_mono hab f))
    exact (M.mono H hf).trans le_sup_left
  have e (x) : M.r b x ⊓ M.gen a f = M.r a x ⊓ M.gen a f := by
    rw [← M.crop ha hab hb,inf_assoc,inf_eq_right.mpr (M.bound (hab.trans hb) f)]
  rw [M.diff_proj hx H,h,inf_comm,sup_inf_assoc_of_le _ (M.mono H hx),inf_comm,diff]
  have h' := size_inf_add_size_sup (M.r b k) (M.r b x ⊓ M.gen a f)
  rw [← inf_assoc, inf_eq_left.mpr (M.mono H hx)] at h'
  rw [← e, ← e k]
  linarith only [h']

lemma shed_of {t : ℝ} (ht : 0 < t) (htb : t ≤ b) (k f) :
    M.r t (k ⊔ f.strict t) ≤ M.shed b k f := by
  refine le_trans ?_ le_sup_right
  exact le_iSup₂ (f := fun t _ => M.r t (k ⊔ f.strict t)) t ⟨ht,htb⟩

lemma boost [CompleteSpace X] [CompleteSpace Y]
    (hb : b ∈ Icc 0 D) (hx : k ≤ x) {g : Score X} (hg : g.strict 0 = k)
    (f : Score X) :
    Tendsto (fun n : ℕ => M.diff b k x (g.scale (n+1) ⊔ f))
      atTop (𝓝 (M.net b k x f)) := by
  simp_rw [M.diff_proj hx hb]
  let p (n : ℕ) := M.r b k ⊔ M.gen b (g.scale (n+1) ⊔ f)
  have hp : Monotone p := by
    intro i j hij
    refine sup_le_sup le_rfl (iSup₂_mono fun t ht =>
      M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ ?_)
    rw [strict_sup,strict_sup,strict_scale _ (by positivity),strict_scale _ (by positivity)]
    exact sup_le_sup (g.antitone_strict
      (div_le_div_of_nonneg_left ht.1.le (by positivity) (by gcongr))) le_rfl
  suffices (⨆ n, p n) = M.shed b k f by
    rw [net, ← this]
    exact (((continuous_size.tendsto _).comp
      (tendsto_const_nhds.inf_nhds (tendsto_atTop_iSup hp))).sub_const _)
  apply le_antisymm
  · refine iSup_le fun n => sup_le le_sup_left (iSup₂_le fun t ht =>
      (M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ ?_).trans (M.shed_of ht.1 ht.2 k f))
    rw [strict_sup,strict_scale _ (by positivity)]
    exact sup_le_sup ((g.antitone_strict (div_nonneg ht.1.le (by positivity))).trans hg.le) le_rfl
  · refine sup_le (le_trans le_sup_left (le_iSup p 0)) (iSup₂_le fun t ht => ?_)
    have h : Tendsto (fun n : ℕ => t / (n+1 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
        .of_forall fun _ => div_pos ht.1 (by positivity)⟩
    have h' := (g.tendsto_strict_right 0).comp h
    rw [hg] at h'
    refine le_of_tendsto' (((M.continuous ⟨ht.1.le,ht.2.trans hb.2⟩).tendsto _).comp
      (h'.sup_nhds tendsto_const_nhds)) (fun n => ?_)
    refine le_trans ?_ (le_iSup p n)
    dsimp only [Function.comp_apply]
    rw [← strict_scale _ (by positivity), ← strict_sup]
    exact (M.into ht.1 ht.2 _).trans le_sup_right

lemma shed_le (hb : b ∈ Icc 0 D) (hx : k ≤ x)
    {f : Score X} (h : ∀ t ∈ Ioc 0 b, M.r t (k ⊔ f.strict t) ≤ M.r t x) :
    M.shed b k f ≤ M.r b x :=
  sup_le (M.mono hb hx) (iSup₂_le fun _ ht =>
    (h _ ht).trans (M.inc ht.1.le ht.2 hb.2 x))

lemma full (hb : b ∈ Icc 0 D) (hx : k ≤ x) (f : Score X) :
    M.net b k x f = M.net b k ⊤ f ↔
      ∀ t ∈ Ioc 0 b, M.r t (k ⊔ f.strict t) ≤ M.r t x := by
  have ht : M.shed b k f ≤ M.r b ⊤ :=
    M.shed_le hb le_top fun _ ht => M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ le_top
  rw [net,net,inf_eq_right.mpr ht,sub_left_inj]
  refine ⟨fun h t ht => ?_, fun h => by rw [inf_eq_right.mpr (M.shed_le hb hx h)]⟩
  have e := inf_eq_right.mp (eq_of_le_of_size_le inf_le_right h.ge)
  rw [← M.crop ht.1.le ht.2 hb.2 x]
  exact le_inf ((M.shed_of ht.1 ht.2 k f).trans e)
    (M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ le_top)

lemma zero_net (hb : b ∈ Icc 0 D) (hx : k ≤ x) {y : X} (hy : k ≤ y)
    (f : Score X) (hf : f.strict 0 ≤ y) (h : M.r b x ⊓ M.r b y ≤ M.r b k) :
    M.net b k x f = 0 := by
  have e : M.shed b k f ≤ M.r b y :=
    M.shed_le hb hy fun _ ht => M.mono ⟨ht.1.le,ht.2.trans hb.2⟩
      (sup_le hy ((f.antitone_strict ht.1.le).trans hf))
  rw [net, le_antisymm ((inf_le_inf le_rfl e).trans h) (le_inf (M.mono hb hx) le_sup_left), sub_self]

lemma of_zero (hb : b ∈ Icc 0 D) (hx : k ≤ x)
    {f : Score X} (h : M.net b k x f = 0) {t} (ht : t ∈ Ioc 0 b) :
    M.r t x ⊓ M.r t (k ⊔ f.strict t) ≤ M.r t k := by
  have e : M.r b k = M.r b x ⊓ M.shed b k f :=
    eq_of_le_of_size_le (le_inf (M.mono hb hx) le_sup_left) (sub_nonpos.mp h.le)
  rw [← M.crop ht.1.le ht.2 hb.2 k,e]
  exact le_inf (inf_le_inf (M.inc ht.1.le ht.2 hb.2 x) (M.shed_of ht.1 ht.2 k f))
    (inf_le_left.trans (M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ le_top))

end Mesh
end BSD.H.Restrict.Microscope

end OAI.NumberTheory.BirchSwinnertonDyer
