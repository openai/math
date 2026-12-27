module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open scoped ENNReal
variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C]

def Box.rate (P : Box I p) (D : T I p) (i : I) : ℝ :=
  if i ∈ P.active then mass (P.d i).1 else wid D i

lemma Box.rate_nn {P : Box I p} {D} (hd : Good P.active D) (i) : 0 ≤ P.rate D i := by
  unfold Box.rate; split
  · exact map_nonneg _ (P.d i).2
  · exact hd.nn ‹_›

variable [Fintype I]

structure Sound (B : Ledger I p (Stop p) C) (c : ℝ) : Prop where
  nn : 0 ≤ c
  length {P D} : Good P.active D →
    elen (B.obj P D) = ENNReal.ofReal (c * ∏ i, Box.rate P D i)
  press_epi {P Q D} (h : Press P Q) : Good P.active D → Epi (B.res h.le D)
  press_kernel {P Q D} (h : Press P Q) : Good P.active D →
    kernelSubobject (B.res h.le D) = ⨆ i ∈ P.active, B.ideal P D (pin i (Q.d i))
  pad_iso {P : Box I p} {D i r} (hi : i ∈ P.active) (hr : 0 ≤ r) : Good P.active D →
    IsIso (B.up P (show D ≤ D + pad i r from le_add_of_nonneg_right (pad_nonneg hr)))
  crt {P : Box I p} {i} {f g : Stop p} : i ∈ P.active → apart f.1 g.1 →
    B.Bound P (pin i f) (pin i g) 0
  triangle {P : Box I p} {i j} {E : Cut Seam} {f g : Stop p} :
    i ≠ j → i ∈ P.active → j ∈ P.active → E.1.Compact → TriangleF f.1 g.1 E.1 →
    B.Bound P (pin i f) (pin j g) (seamCut i j E)
  side {P : Box I p} {i j} {E : Cut Seam} {f g : Stop p} :
    i ≠ j → i ∈ P.active → j ∈ P.active → E.1.Compact → SideF E.1 f.1 g.1 →
    B.Bound P (seamCut i j E) (pin j f) (pin i g)
  edge {P : Box I p} {i j k} {E F G : Cut Seam} :
    i ≠ j → i ≠ k → j ≠ k → i ∈ P.active → j ∈ P.active → k ∈ P.active →
    E.1.Compact → F.1.Compact → G.1.Compact →
    Profile.Triangle F.1.transpose G.1.transpose E.1 →
    B.Bound P (seamCut i k F) (seamCut j k G) (seamCut i j E)
  wake_pin {P Q : Box I p} {i D} (h : Wake i P Q) : Good P.active D →
    wid D i = mass (Q.d i).1 → IsIso (B.res h.le D)
  wake_edge {P Q : Box I p} {i j D} (h : Wake i P Q) (hj : j ∈ P.active)
      {E : Cut Seam} {g : Stop p} :
    Good P.active D → E.1.Compact → wid D i = E.1.mu →
    SideF E.1 (P.d j).1 g.1 → g ≤ Q.d i →
    Interpolates (B.res h.le D) (B.ideal Q D (seamCut i j E))

namespace Sound
variable {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    {P Q : Box I p} {D : T I p} {i : I}
include s

lemma finite (hd : Good P.active D) : elen (B.obj P D) ≠ ⊤ := by
  rw [s.length hd]; exact ENNReal.ofReal_ne_top

lemma hit (hd : Good P.active D) (hi : i ∈ P.active) :
    B.ideal P D (pin i (P.d i)) = ⊥ := by
  have h := s.press_kernel (.refl P) hd
  rw [Ledger.res,B.tr_id,Subobject.kernel_eq_bot_iff.mpr inferInstance] at h
  exact le_bot_iff.mp ((le_iSup₂ (f := fun j _ => B.ideal P D (pin j (P.d j))) i hi).trans h.ge)

lemma killed (hd : Good P.active D) (hi : i ∈ P.active)
    {e} (he : pin i (P.d i) ≤ e) : B.ideal P D e = ⊥ :=
  le_bot_iff.mp ((B.anti he).trans (s.hit hd hi).le)

lemma narrow_kernel (h : Narrow i P Q) (hd : Good P.active D) :
    kernelSubobject (B.res h.le D) = B.ideal P D (pin i (Q.d i)) := by
  rw [s.press_kernel h.toPress hd]
  refine le_antisymm (iSup₂_le fun j hj => ?_) (le_iSup₂_of_le i h.here le_rfl)
  by_cases n : j=i
  · subst j; exact le_rfl
  · rw [h.rest n hj, s.hit hd hj]; exact bot_le

lemma smaller_kernel (hi : i ∈ P.active) {f} (hf : f ≤ P.d i) (hd : Good P.active D) :
    kernelSubobject (B.res (Row.narrow_to hi hf).le D) = B.ideal P D (pin i f) := by
  rw [s.narrow_kernel (Row.narrow_to hi hf) hd, Row.set_d]

lemma length_lower (hd : Good P.active D) {e} (he : Internal P.active e) :
    elen (B.obj P (D-e.1)) = elen (B.obj P D) := by
  rw [s.length hd,s.length (hd.lower he)]
  congr 2; refine Finset.prod_congr rfl fun i _ => ?_
  unfold Box.rate; split
  · rfl
  · exact he.wid_sub ‹_›

omit s in
def factor (c : ℝ) (P : Box I p) (D : T I p) (i : I) : ℝ :=
  c * ∏ j ∈ Finset.univ.erase i, P.rate D j

lemma factor_nn (hd : Good P.active D) (i) : 0 ≤ factor c P D i :=
  mul_nonneg s.nn (Finset.prod_nonneg fun j _ => Box.rate_nn hd j)

lemma length_one (hd : Good P.active D) (i) :
    elen (B.obj P D) = ENNReal.ofReal (P.rate D i * factor c P D i) := by
  rw [s.length hd, ← Finset.univ.mul_prod_erase _ (Finset.mem_univ i), factor, mul_left_comm]

omit s in
lemma factor_congr (c : ℝ) {E}
    (h : ∀ j, j ≠ i → P.rate D j = Q.rate E j) :
    factor c P D i = factor c Q E i := by
  unfold factor; rw [Finset.prod_congr rfl (fun j hj => h j (Finset.mem_erase.mp hj).1)]

lemma length_set (hd : Good P.active D) (hi : i ∈ P.active) (f : Stop p) :
    elen (B.obj (P.set i f) D) = ENNReal.ofReal (mass f.1 * factor c P D i) := by
  have h : factor c (P.set i f) D i = factor c P D i :=
    factor_congr c fun j n => by simp [Box.rate,n]
  rw [s.length_one (P := P.set i f) hd i,h]
  simp [Box.rate,hi]

lemma length_split (hd : Good P.active D) (hi : i ∈ P.active)
    {f g} (h : f+g = P.d i) :
    elen (B.obj P D) = elen (B.obj (P.set i f) D) + elen (B.obj (P.set i g) D) := by
  rw [s.length_one hd i, s.length_set hd hi, s.length_set hd hi]
  have : Box.rate P D i = mass f.1 + mass g.1 := by simp [Box.rate,hi,← h]
  rw [this,add_mul,ENNReal.ofReal_add]
  · exact mul_nonneg (map_nonneg _ f.2) (s.factor_nn hd _)
  · exact mul_nonneg (map_nonneg _ g.2) (s.factor_nn hd _)

lemma size_pin (hd : Good P.active D) (hi : i ∈ P.active)
    {f g} (h : f+g = P.d i) :
    esize (B.ideal P D (pin i f)) = elen (B.obj (P.set i g) D) := by
  have hf : f ≤ P.d i := by rw [← h]; exact le_self_add
  have hn := Row.narrow_to hi hf
  have := s.press_epi hn.toPress hd
  have e := esize_kernel_add_erk (B.res hn.le D)
  rw [s.smaller_kernel hi hf hd, erk_of_epi, s.length_split hd hi h] at e
  exact (ENNReal.add_left_inj (s.finite (P := P.set i f) hd)).mp (e.trans (add_comm ..))

lemma kernel_pin (hd : Good P.active D) (hi : i ∈ P.active)
    {f g} (h : f+g = P.d i) :
    kernelSubobject (B.inc P D (pin i f)) = B.ideal P _ (pin i g) := by
  have hu : Internal P.active (pin i f) := .pin hi
  refine (eq_of_le_of_esize_le ?_ ?_ (esize_ne_top _ (s.finite (hd.lower hu)))).symm
  · rw [← Subobject.push_eq_bot_iff, B.push_inc, ← pin_add, h, s.hit hd hi]
  · have e := esize_kernel_add_erk (B.inc P D (pin i f))
    rw [← esize_imageSubobject,B.image_inc,s.size_pin hd hi h,s.length_lower hd hu,
      s.length_split hd hi h] at e
    rw [s.size_pin (hd.lower hu) hi ((add_comm ..).trans h),
      s.length_lower (P := P.set i f) hd hu]
    exact ((ENNReal.add_left_inj (s.finite (P := P.set i g) hd)).mp e).le

lemma iso_apart (hd : Good P.active D) (hi : i ∈ P.active)
    {f : Stop p} (h : apart f.1 (P.d i).1) :
    IsIso (B.inc P D (pin i f)) := by
  have : Epi (B.inc P D (pin i f)) := by
    rw [← Subobject.image_eq_top_iff,B.image_inc,← top_le_iff]
    simpa [s.hit hd hi] using s.crt hi h hd
  exact isIso_of_epi_of_elen_le _ (s.length_lower hd (.pin hi)).le (s.finite hd)

lemma inf_apart (hd : Good P.active D) (hi : i ∈ P.active)
    {f g : Stop p} (h : apart f.1 g.1) (hg : g ≤ P.d i) :
    B.ideal P D (pin i f) ⊓ B.ideal P D (pin i g) = B.ideal P D (pin i (f+g)) := by
  have := s.iso_apart (P := P.set i g) hd hi (f := f) (by simpa)
  rw [← B.image_inc, ← Subobject.push_pull, ← s.smaller_kernel hi hg hd,
    ← Subobject.kernel_comp, B.tr_inc, Subobject.kernel_comp,
    Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot,
    s.smaller_kernel hi hg (hd.lower (.pin hi)), B.push_inc, pin_add]

lemma iso_pad (hd : Good P.active D) (hi : i ∈ P.active)
    {E r} (h : D ≤ E) (hr : 0 ≤ r) (he : E = D + pad i r) :
    IsIso (B.up P h) := by subst E; exact s.pad_iso hi hr hd

open Filter Topology

lemma length_pad_limit (hd : Good P.active D) (hi : i ∉ P.active) (hw : 0 < wid D i) :
    Tendsto (fun t => elen (B.obj P (D + pad i t))) (𝓝 0) (𝓝 (elen (B.obj P D))) := by
  rw [s.length_one hd i]
  have h : Tendsto (fun t => wid D i + t) (𝓝 0) (𝓝 (P.rate D i)) := by
    simpa [Box.rate,hi] using! (continuous_const.add continuous_id :
      Continuous (fun t => wid D i + t)).tendsto 0
  refine (ENNReal.tendsto_ofReal (h.mul_const (factor c P D i))).congr' ?_
  filter_upwards [lt_mem_nhds (neg_neg_of_pos hw)] with t ht
  rw [s.length_one (hd.pad (fun _ => (neg_le_iff_add_nonneg'.mp (le_of_lt ht)))) i]
  have eq : factor c P (D + pad i t) i = factor c P D i :=
    factor_congr c (fun j n => by simp [Box.rate,n])
  simp [Box.rate,hi,eq]

lemma interpolate (h : Wake i P Q) (K : ∀ D, Subobject (B.obj Q D)) {w : ℝ}
    (lift : ∀ {E F r} (d : E ≤ F), Good Q.active E → 0 ≤ r → F = E + pad i r →
      (K E).push (B.up Q d) = K F)
    (low : ∀ E, Good P.active E → 0 < wid E i → wid E i < w →
      (K E).pull (B.res h.le E) = ⊥)
    (high : ∀ E, Good P.active E → w < wid E i →
      ⊤ ≤ imageSubobject (B.res h.le E) ⊔ K E)
    (hd : Good P.active D) (hw : 0 < w) (hwd : wid D i = w) :
    Interpolates (B.res h.le D) (K D) := by
  subst w
  have ht := s.length_pad_limit hd h.fresh hw
  have hm : elen (B.obj P D) ≤ erk (B.res h.le D ≫ (K D).proj) := by
    refine le_of_tendsto (ht.mono_left (show 𝓝[<] 0 ≤ _ from nhdsWithin_le_nhds)) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (neg_neg_of_pos hw))]
      with t (ht : t < 0) (ht' : -wid D i < t)
    let E := D + pad i t
    have he : Good P.active E := hd.pad (fun _ => by linarith)
    have k := low E he (by simp [E]; linarith) (by simp [E,ht])
    have de : D = E + pad i (-t) := by rw [map_neg]; dsimp [E]; simp
    have hn := neg_nonneg.mpr ht.le
    have l : E ≤ D := de.ge.trans' (le_add_of_nonneg_right (pad_nonneg hn))
    have := s.iso_pad (he.move h.le) h.mem l hn de
    refine le_trans ?_ (erk_comp_le_right (B.up P l) _)
    have comm : B.up P l ≫ B.res h.le D = B.res h.le E ≫ B.up Q l := by
      rw [B.tr_comp,B.tr_comp]
    rw [← Category.assoc, comm]
    have : Mono ((B.res h.le E ≫ B.up Q l) ≫ (K D).proj) := by
      rw [Interpolates.mono_iff, Subobject.pull_comp,
          ← lift l (he.move h.le) hn de, Subobject.pull_push_of_mono,k]
    rw [erk_of_mono]
  have := mono_of_elen_le_erk hm (s.finite hd)
  refine Interpolates.iff_iso.mpr (isIso_of_mono_of_elen_le _ ?_ (s.finite hd))
  refine ge_of_tendsto (ht.mono_left (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let E := D + pad i t
  have he : Good P.active E := hd.pad (fun _ => by linarith)
  have := Interpolates.epi_iff.mpr (high E he (by simp [E,ht]))
  refine le_trans ?_ (elen_le_of_epi (B.res h.le E ≫ (K E).proj))
  have l : D ≤ E := le_add_of_nonneg_right (pad_nonneg ht.le)
  have := s.iso_pad (hd.move h.le) h.mem l ht.le rfl
  rw [elen_quot _ (esize_ne_top _ (s.finite (hd.move h.le))),
      elen_quot _ (esize_ne_top _ (s.finite (he.move h.le))),
      elen_of_isIso (B.up Q l), ← lift l (hd.move h.le) ht.le rfl, esize_push_of_mono]

lemma press_onto (h : Press P Q) (hd : Good P.active D) {e} (he : Internal P.active e) :
    (B.ideal P D e).push (B.res h.le D) = B.ideal Q D e :=
  B.onto _ _ _ (s.press_epi h (hd.lower he))

lemma press_cover {R : Box I p} {M : Subobject (B.obj Q D)} {N : Subobject (B.obj R D)}
    {k : P ≤ Q} (h : Press Q R) (hd : Good Q.active D)
    (hm : ⊤ ≤ imageSubobject (B.res k D) ⊔ M)
    (hp : M.push (B.res h.le D) ≤ N) :
    ⊤ ≤ imageSubobject (B.res (k.trans h.le) D) ⊔ N := by
  have q := Subobject.push_mono (B.res h.le D) hm
  rw [Subobject.push_top, Subobject.image_eq_top_iff.mpr (s.press_epi h hd),
    Subobject.push_sup, ← Subobject.image_comp, ← B.res_trans] at q
  exact q.trans (sup_le_sup_left hp _)

omit s [LengthInf C] [SubobjectComplete C] [Fintype I] in
lemma lift_cover (h : P ≤ Q) (e : Cut (T I p))
    {K : Subobject (B.obj Q (D-e.1))}
    (hk : ⊤ ≤ imageSubobject (B.res h _) ⊔ K) :
    B.ideal Q D e ≤ (B.ideal P D e).push (B.res h D) ⊔ K.push (B.inc Q D e) := by
  rw [B.push_ideal, ← Subobject.push_sup]
  refine le_trans ?_ (Subobject.push_mono _ hk)
  rw [Subobject.push_top, B.image_inc]

lemma pin_deep (h : Wake i P Q) (hd : Good P.active D)
    {f : Stop p} (hw : wid D i = mass f.1) (hf : f ≤ Q.d i) :
    Interpolates (B.res h.le D) (B.ideal Q D (pin i f)) := by
  let hn := Row.narrow_to h.mem hf
  let k := h.set f
  have := s.wake_pin k hd (by simpa)
  rw [← s.smaller_kernel h.mem hf (hd.move h.le)]
  constructor
  · rw [← Subobject.kernel_comp, ← B.res_trans]
    exact Subobject.kernel_eq_bot_iff.mpr inferInstance
  · rw [sup_comm, ← Subobject.pull_push, ← Subobject.image_comp, ← B.res_trans]
    rw [Subobject.image_eq_top_iff.mpr inferInstance,Subobject.pull_top]

lemma pin_cover (h : Wake i P Q) (hd : Good P.active D)
    {f : Stop p} (hw : wid D i = mass f.1) :
    ⊤ ≤ imageSubobject (B.res h.le D) ⊔ B.ideal Q D (pin i f) := by
  have k := h.set (Q.d i + f)
  have hn := Row.narrow_from h.mem (show Q.d i ≤ Q.d i + f from le_self_add)
  exact s.press_cover hn.toPress (hd.move k.le)
    (s.pin_deep k hd hw (by simp)).covers (B.forward ..)

end Sound
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
