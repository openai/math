module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.DNull
import Mathlib.Tactic.Ring

/-! # The real action on tropical symbols -/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

/-- Rational approximation, fast enough for profile of tolerances e. -/
structure Fast (a : ℝ) (q : ℕ → ℚ) (e : ℕ → ℝ) : Prop where
  lim : Tendsto (fun i => (q i : ℝ)) atTop (𝓝 a)
  err : Tendsto (fun i => ((q i : ℝ) - a) * e i) atTop (𝓝 0)

namespace Fast

variable {a b : ℝ} {q r : ℕ → ℚ} {e f : ℕ → ℝ}

lemma const (a : ℚ) (e : ℕ → ℝ) : Fast a (fun _ => a) e where
  lim := tendsto_const_nhds
  err := by simpa only [sub_self, zero_mul] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))

lemma add (h : Fast a q e) (k : Fast b r e) : Fast (a+b) (q+r) e where
  lim := by simpa using h.lim.add k.lim
  err := by
    simpa only [Pi.add_apply, Rat.cast_add, add_sub_add_comm, add_mul, add_zero]
      using h.err.add k.err

lemma neg (h : Fast a q e) : Fast (-a) (-q) e where
  lim := by simpa using h.lim.neg
  err := by
    simpa only [Pi.neg_apply, Rat.cast_neg, ← neg_sub', neg_mul, neg_zero]
      using h.err.neg


lemma sub (h : Fast a q e) (k : Fast b r e) : Fast (a-b) (q-r) e := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Fast a q e) (k : Fast b r e) : Fast (a*b) (q*r) e where
  lim := by simpa using h.lim.mul k.lim
  err := by
    have := (h.err.mul k.lim).add (k.err.const_mul a)
    rw [zero_mul, mul_zero, add_zero] at this
    refine this.congr ((fun i => ?_))
    simp only [Pi.mul_apply, Rat.cast_mul]
    ring

lemma mul_err (h : Fast a q e) (k : Tendsto f atTop (𝓝 b)) :
    Fast a q (fun i => f i * e i) where
  lim := h.lim
  err := by
    have := k.mul h.err
    rw [mul_zero] at this
    exact this.congr (fun _ => mul_left_comm ..)

lemma mono (h : Fast a q e) (he : ∀ i, |f i| ≤ |e i|) : Fast a q f where
  lim := h.lim
  err := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) (?_ : Tendsto (fun i => |((q i:ℝ)-a) * e i|) _ _)
    · rw [Function.comp_apply, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    · simpa using h.err.abs

lemma le (h : Fast a q e) (hf : 0 ≤ f) (hfe : f ≤ e) : Fast a q f :=
  h.mono fun i => (abs_of_nonneg (hf i)).le.trans ((hfe i).trans (le_abs_self _))


end Fast

lemma exists_fast (a : ℝ) (e : ℕ → ℝ) : ∃ q, Fast a q e := by
  obtain ⟨δ, -, hd, hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let f i := max 1 |e i|
  have hf i : 1 ≤ f i := le_max_left ..
  have hf' i : 0 < f i := lt_of_lt_of_le zero_lt_one (hf i)
  choose q hq hq' using fun i =>
    exists_rat_btwn (lt_add_of_pos_right a (div_pos (hd i) (hf' i)))
  have ht i := sub_pos.mpr (hq i)
  have h i : ((q i : ℝ) - a) * f i ≤ δ i :=
    (le_div_iff₀ (hf' i)).mp (sub_le_iff_le_add'.mpr (hq' i).le)
  have hfast : Fast a q f := by
    refine ⟨tendsto_sub_nhds_zero_iff.mp ?_,
      squeeze_zero (fun i => mul_nonneg (ht i).le (hf' i).le) h hd'⟩
    exact squeeze_zero (fun i => (ht i).le) (fun i =>
      (le_mul_of_one_le_right (ht i).le (hf i)).trans (h i)) hd'
  exact ⟨q, hfast.mono (fun i => (le_max_right 1 _).trans (le_abs_self (f i)))⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open HeckeLFunctions

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}
variable {x y : d.DSeq} {e f : ℕ → ℝ} {a : ℝ} {q r : ℕ → ℚ}

lemma DPays.fast_eq (hx : d.DPays x e)
    (hq : Fast a q e) (hr : Fast a r e) :
    d.draw (fun i => q i • x i) = d.draw (fun i => r i • x i) := by
  apply (draw_eq (hx.ok.scale _) (hx.ok.scale _)).mpr
  have h : Fast 0 (q-r) e := (sub_self a) ▸ hq.sub hr
  have he : (fun i => q i • x i) - (fun i => r i • x i) =
      (fun i => (q-r) i • x i) := funext fun _ => (sub_smul ..).symm
  rw [he]
  refine ⟨_, hx.scale _, ?_⟩
  have := h.err.abs
  rw [abs_zero] at this
  exact this.congr (fun i => by rw [sub_zero, abs_mul, abs_of_nonneg (hx.nonneg i)])

lemma fast_unique (hx : d.DPays x e) (hy : d.DPays y f)
    (h : d.draw x = d.draw y) (hq : Fast a q e) (hr : Fast a r f) :
    d.draw (fun i => q i • x i) = d.draw (fun i => r i • y i) := by
  obtain ⟨z,hz⟩ := exists_fast a (e ⊔ f)
  rw [hx.fast_eq hq (hz.le hx.nonneg le_sup_left), hy.fast_eq hr (hz.le hy.nonneg le_sup_right)]

  apply (draw_eq (hx.ok.scale _) (hy.ok.scale _)).mpr
  have he : (fun i => z i • x i) - (fun i => z i • y i) =
      (fun i => z i • (x - y) i) := funext fun _ => (smul_sub ..).symm
  rw [he]
  exact ((draw_eq hx.ok hy.ok).mp h).scale hz.lim

lemma exists_scaled (a : ℝ) (w : d.DRaw) :
    ∃ w', ∀ (x : d.DSeq) (e q), d.draw x = w → d.DPays x e → Fast a q e →
      d.draw (fun i => q i • x i) = w' := by
  obtain ⟨y, ⟨f,hy⟩, rfl⟩ := exists_draw w
  obtain ⟨r,hr⟩ := exists_fast a f
  exact ⟨_, fun _ _ _ h hx hq => fast_unique hx hy h hq hr⟩

instance : SMul ℝ d.DRaw :=
  ⟨fun a w => (exists_scaled a w).choose⟩

lemma draw_fast (hx : d.DPays x e) (hq : Fast a q e) :
    d.draw (fun i => q i • x i) = a • d.draw x :=
  (exists_scaled ..).choose_spec x e q rfl hx hq

lemma draw_rat (hx : d.DOk x) (r : ℚ) :
    d.draw (fun i => r • x i) = (r : ℝ) • d.draw x :=
  hx.elim fun _ hx => draw_fast hx (Fast.const ..)

instance : Module ℝ d.DRaw where
  one_smul w := by
    obtain ⟨x,hx,rfl⟩ := exists_draw w
    simpa using (draw_rat hx 1).symm
  zero_smul w := by
    obtain ⟨x,hx,rfl⟩ := exists_draw w
    rw [← Rat.cast_zero (α := ℝ), ← draw_rat hx]
    simpa using! (draw_zero (d := d))
  smul_zero a := by
    obtain ⟨q,hq⟩ := exists_fast a 0
    rw [← draw_zero, ← draw_fast DPays.zero hq]
    exact congrArg _ (funext fun _ => smul_zero _)
  add_smul a b w := by
    obtain ⟨x, ⟨e,hx⟩, rfl⟩ := exists_draw w
    obtain ⟨q,hq⟩ := exists_fast a e
    obtain ⟨r,hr⟩ := exists_fast b e
    rw [← draw_fast hx (hq.add hr), ← draw_fast hx hq, ← draw_fast hx hr,
      ← draw_add (hx.ok.scale q) (hx.ok.scale r)]
    exact congrArg _ (funext fun _ => add_smul ..)
  mul_smul a b w := by
    obtain ⟨x, ⟨e,hx⟩, rfl⟩ := exists_draw w
    obtain ⟨q,hq⟩ := exists_fast a e
    obtain ⟨r,hr⟩ := exists_fast b e
    rw [← draw_fast hx (hq.mul hr), ← draw_fast hx hr,
      ← draw_fast (hx.scale r) (hq.mul_err hr.lim.abs)]
    exact congrArg _ (funext fun _ => mul_smul ..)

  smul_add a w v := by
    obtain ⟨x, ⟨e,hx⟩, rfl⟩ := exists_draw w
    obtain ⟨y, ⟨f,hy⟩, rfl⟩ := exists_draw v
    obtain ⟨q,hq⟩ := exists_fast a (e + f)
    rw [← draw_add hx.ok hy.ok, ← draw_fast (hx.add hy) hq,
      ← draw_fast hx (hq.le hx.nonneg (le_add_of_nonneg_right hy.nonneg)),
      ← draw_fast hy (hq.le hy.nonneg (le_add_of_nonneg_left hx.nonneg)),
      ← draw_add (hx.ok.scale q) (hy.ok.scale q)]
    exact congrArg _ (funext fun _ => smul_add ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory HeckeLFunctions

variable {k : Type} [Field k] {R S T : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

def Hom.dSeq (h : d.Hom d' f) : d.DSeq →ₗ[ℚ] d'.DSeq :=
  LinearMap.pi (fun i => (Trop.map h.merMap.hom).comp (LinearMap.proj i))

lemma Hom.dSeq_apply (h : d.Hom d' f) (x) (i) :
    h.dSeq x i = Trop.map h.merMap.hom (x i) := rfl

lemma dSeq_id (x : d.DSeq) : d.hom_id.dSeq x = x := by
  funext i
  rw [Hom.dSeq_apply, merMap_id]
  exact Trop.map_id _

lemma Hom.dSeq_comp (h : d.Hom d' f) (h' : d'.Hom d'' g) (x) :
    (h.comp h').dSeq x = h'.dSeq (h.dSeq x) := by
  funext i
  rw [dSeq_apply, Hom.merMap_comp h h']
  exact Trop.map_comp h.merMap.hom h'.merMap.hom (x i)

variable {x : d.DSeq} {e : ℕ → ℝ}

lemma DPays.map (hx : d.DPays x e) (h : d.Hom d' f) : d'.DPays (h.dSeq x) e := by
  obtain ⟨_, hc, hx⟩ := hx
  refine ⟨_, hc.map h, fun i => ?_⟩
  rw [Hom.dSeq_apply, ← Trop.map_abs]
  exact (hx i).map _ _ h.mer_merMap

lemma DOk.map (hx : d.DOk x) (h : d.Hom d' f) : d'.DOk (h.dSeq x) :=

  hx.elim fun _ hx => (hx.map h).ok

lemma DNull.map (hx : d.DNull x) (h : d.Hom d' f) : d'.DNull (h.dSeq x) :=
  hx.elim fun _ hx => ⟨_, hx.1.map h, hx.2⟩

namespace Hom

variable (h : d.Hom d' f)

def dMapAdd : d.DRaw →+ d'.DRaw :=
  QuotientAddGroup.map _ _
    (((h.dSeq.toAddMonoidHom).comp d.dAdm.subtype).codRestrict d'.dAdm (fun x => DOk.map x.2 h))
    (fun _ hx => DNull.map hx h)

lemma dMapAdd_draw (hx : d.DOk x) :
    h.dMapAdd (d.draw x) = d'.draw (h.dSeq x) := by
  rw [draw_eq_mk hx, draw_eq_mk (hx.map h)]
  rfl

/-- Transport tropical symbols. -/
def dMap : d.DRaw →ₗ[ℝ] d'.DRaw where
  __ := h.dMapAdd
  map_smul' a w := by
    obtain ⟨x,⟨e,hx⟩,rfl⟩ := exists_draw w
    obtain ⟨q,hq⟩ := exists_fast a e
    change h.dMapAdd (a • d.draw x) = a • h.dMapAdd (d.draw x)
    rw [dMapAdd_draw h hx.ok, ← draw_fast hx hq, ← draw_fast (hx.map h) hq,
      dMapAdd_draw h (hx.ok.scale q)]
    exact congrArg _ (funext fun i => map_smul (Trop.map h.merMap.hom) (q i) (x i))

lemma dMap_draw (hx : d.DOk x) :
    h.dMap (d.draw x) = d'.draw (h.dSeq x) := h.dMapAdd_draw hx

lemma dMap_comp (h' : d'.Hom d'' g) :
    (h.comp h').dMap = h'.dMap.comp h.dMap := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨x,hx,rfl⟩ := exists_draw w
  rw [LinearMap.comp_apply, dMap_draw _ hx, dMap_draw _ hx, dMap_draw _ (hx.map h), dSeq_comp h h']

end Hom

lemma dMap_id (d : Deco R) : d.hom_id.dMap = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨x,hx,rfl⟩ := exists_draw w
  rw [Hom.dMap_draw _ hx, dSeq_id, LinearMap.id_apply]

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
