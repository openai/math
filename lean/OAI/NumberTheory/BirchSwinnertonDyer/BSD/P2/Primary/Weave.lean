module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Cut

/-!
# Generic rectangular layout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {ι : Type} [Fintype ι] {c : Coords σ}
open Finset
open scoped Topology


lemma steps_ratio (σ : Scale) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ (⌊(σ.k n : ℝ) * x⌋₊ : ℝ) / σ.k n) σ.f (𝓝 x) := by
  have h : Tendsto (fun n ↦ x - 1 / (σ.k n : ℝ)) σ.f (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_const_nhds.div_atTop σ.k_real
      (a := (1:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_) <;>
    have hp : 0 < (σ.k n : ℝ) := Nat.cast_pos.mpr (σ.k_pos n)
  · rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne',mul_comm x]
    exact (Nat.sub_one_lt_floor _).le
  · rw [div_le_iff₀ hp,mul_comm x]
    exact Nat.floor_le (mul_nonneg hp.le hx)

namespace Reel.Good

variable {r : Reel} (hr : r.Good σ F)
include hr

lemma eventually_card {y : ℝ} (hy : 0 ≤ y) (hle : y < 1) :
    ∀ᶠ n in σ.f, ⌊(σ.k n : ℝ) * (r.a * y)⌋₊ < r.card n := by
  have ht := steps_ratio σ (mul_nonneg hr.pos.le hy)
  filter_upwards [ht.eventually_lt hr.card (mul_lt_of_lt_one_right hr.pos hle)] with n hn
  exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (σ.k_pos n))).mp hn)


omit hr in
def pickEquiv (r : Reel) (σ : Scale) {y : ℝ} (hy : y < 1) (n)
    (h : ⌊(σ.k n : ℝ) * (r.a * y)⌋₊ ≤ r.card n) :
    {u : r.A n | r.Pick σ y u} ≃ Fin ⌊(σ.k n : ℝ) * (r.a * y)⌋₊ where
  toFun u := ⟨r.num u.val,u.prop.resolve_left hy.not_ge⟩
  invFun j := ⟨(r.order n).symm (Fin.castLE h j), Or.inr (by simp [num])⟩
  left_inv u := Subtype.ext (by simp [num])
  right_inv j := Fin.ext (by simp [num])

lemma rate {y : ℝ} (hy : 0 ≤ y) (hle : y ≤ 1) :
    Tendsto (fun n ↦ (Fintype.card {u : r.A n | r.Pick σ y u} : ℝ) / σ.k n)
      σ.f (𝓝 (r.a * y)) := by
  obtain hlt|rfl := hle.lt_or_eq
  · refine (steps_ratio σ (mul_nonneg hr.pos.le hy)).congr' ?_
    filter_upwards [hr.eventually_card hy hlt] with n hn
    simp only [Fintype.card_congr (pickEquiv r σ hlt n hn.le),Fintype.card_fin]
  · rw [mul_one]
    simpa [Reel.card, Pick.one] using hr.card

end Reel.Good


namespace Loom
variable (l : Loom ι c)

lemma frame_card (n) : c.card n = ∏ i, (l.reel i).card n := by
  rw [Index.card,Fintype.card_congr (l.e n),Fintype.card_pi]
  rfl

lemma card_pick (y) (n) :
    (l.pick y).coords.card n =
      ∏ i, Fintype.card {u : (l.reel i).A n | (l.reel i).Pick σ (y i) u} := by
  let e : (l.pick y).coords n ≃ (∀ i, {u : (l.reel i).A n | (l.reel i).Pick σ (y i) u}) :=
    { toFun := fun u i ↦ ⟨l.e n u.val i,u.prop i⟩
      invFun := fun v ↦ ⟨(l.e n).symm (fun i ↦ (v i).val), fun i ↦ by simpa only [Equiv.apply_symm_apply,_root_.Set.mem_ofPred] using (v i).prop⟩
      left_inv := fun u ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ funext fun i ↦ Subtype.ext (by simp) }
  rw [Index.card,Fintype.card_congr e,Fintype.card_pi]

lemma Good.cap_pick {l} (hl : Good (ι := ι) (c := c) l F) {y} (hy : Cube y) :
    cap F (l.pick y).coords = cap F c * ∏ i, y i := by
  let d := (l.pick y).coords
  let k n := (σ.k n : ℝ) ^ Fintype.card ι
  let a := ∏ i, (l.reel i).a
  have ha : a ≠ 0 := (prod_pos fun i _ ↦ (hl i).pos).ne'
  have hc : Tendsto (fun n ↦ (c.card n : ℝ) / k n) σ.f (𝓝 a) := by

    simpa [prod_div_distrib,k,l.frame_card] using tendsto_finsetProd univ (fun i _ ↦ (hl i).card)
  have hd : Tendsto (fun n ↦ (d.card n : ℝ) / k n) σ.f (𝓝 (a * ∏ i, y i)) := by
    simpa [prod_div_distrib,k,d,l.card_pick,a,prod_mul_distrib] using
      tendsto_finsetProd univ (fun i _ ↦ (hl i).rate (hy.1 i) (hy.2 i))
  have he : d.volume * a = c.volume * (a * ∏ i, y i) :=
    tendsto_nhds_unique ((d.tendsto.mul hc).congr (fun n ↦ by ring)) (c.tendsto.mul hd)
  have hd' : d.volume = c.volume * ∏ i, y i := mul_right_cancel₀ ha (he.trans (by ring))
  change cap F d = _
  rw [cap,hd',cap,mul_right_comm]


/-- The rectangular layout. -/
def weave (w : World σ F) (W : ℝ) : Layout (l.ink F) (w.Cond c W) where
  rect x B p y := w.probe W (l.basis p) (l.pick y) B {x}

variable {l}

omit [Fintype ι] in
lemma ink_cnt : (l.ink F).cnt = F.degree := by
  rw [← F.card_G,Nat.card_eq_fintype_card]
  rfl

namespace Good

variable (hl : l.Good F) (w : World σ F) [w.Good] {W : ℝ}
include hl

lemma col (hw : 0 ≤ W) (x B) :
    (l.weave w W).col x B = OrderDual.toDual (w.box c W B x) := by
  simp only [Layout.col,weave,l.pick_one]
  rw [w.probe_top hw (hl.moderate _) (hl.inj _)]
  simp [World.parcel]

lemma single (hw : 0 ≤ W) (x B p i) {y}
    (hf : ∀ j, j ≠ i → y j = 1) {V} (hv : W ≤ V)
    (hs : (l.reel i).Costs σ F (p i) (y i) (V - W)) :
    ((l.weave w W).rect x B p y).ofDual = (w.box c V B x).pull
      (w.through W V (l.solo i ((l.reel i).head σ (p i) (y i)))) := by
  dsimp only [weave]
  rw [hl.one_axis w hw _ _ hf, w.send_eq hw hv (l.solo_allowed i hs)]
  simp [conduct,World.parcel]


lemma rect_size (x) {B : FreqBox} (hB : B.μ ≤ W) (p) {y} (hy : Cube y) :
    size ((l.weave w W).rect x B p y) =
      cap F c * (B.μ / F.degree) * ∏ i, y i := by
  dsimp only [weave]
  rw [w.size_probe (hl.moderate p) (hl.inj p) _ hB,hl.cap_pick hy]
  simp [mul_right_comm]

lemma rect_le (x) {B B' : FreqBox} (h : B ≤ B') (hw : 0 ≤ W)
    {p p' : l.Labels} {y y' : ι → ℝ} (hy : y ≤ y') (hy' : y' ≤ 1)
    (hp : ∀ i, y' i < 1 → p i = p' i) :
    (l.weave w W).rect x B p y ≤ (l.weave w W).rect x B' p' y' := by
  dsimp only [weave]
  rw [← hl.change_label w hw _ hy' hp]
  exact w.probe_mono hw (hl.moderate p) (hl.pick_mono hy) h le_rfl


lemma rect_axis_size (x) {B : FreqBox} (hB : B.μ ≤ W) (p) (i)
    {y} (hy : Cube y) (hf : ∀ j, j ≠ i → y j = 1) :
    size ((l.weave w W).rect x B p y) = cap F c * (B.μ / F.degree) * y i := by
  rw [hl.rect_size w x hB p hy,prod_eq_single i (fun j _ ↦ hf j) (by simp)]

lemma axis (x) {B : FreqBox} (hB : B.μ ≤ W) (i)
    {K : Type} [Fintype K] (p : K → l.Labels) (y : K → ι → ℝ)
    (hp : Function.Injective (fun j ↦ p j i))
    (hy : ∀ j, Cube (y j)) (hf : ∀ j i', i' ≠ i → y j i' = 1)
    (hs : ∑ j, y j i ≤ 1) :
    ∑ j, size ((l.weave w W).rect x B (p j) (y j)) ≤
      size (⨆ j, (l.weave w W).rect x B (p j) (y j)) := by
  let f := ∑ j, size ((l.weave w W).rect x B (p j) (y j))
  have ht : Tendsto (fun r ↦ f * r) (𝓝[<] 1) (𝓝 f) := by
    simpa using (tendsto_const_nhds (x := f)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id (s := Set.Iio (1 : ℝ)) (a := 1))

  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  let z j k := if k = i then y j i * r else y j k
  have hzy j : z j ≤ y j := fun k ↦ by
    unfold z; split
    · subst k; exact mul_le_of_le_one_right ((hy j).1 i) hr.2.le
    · exact le_rfl
  have hz j : Cube (z j) :=
    ⟨fun k ↦ by
      unfold z; split
      · exact mul_nonneg ((hy j).1 i) hr.1.le
      · exact (hy j).1 k,
    (hzy j).trans (hy j).2⟩
  have hf' j k (hne : k ≠ i) : z j k = 1 := by simp [z,hne,hf j k hne]
  have hs' : ∑ j, z j i < 1 := by
    simp only [z, ↓reduceIte,← sum_mul]
    exact (mul_le_of_le_one_left hr.1.le hs).trans_lt hr.2
  have h : f * r = ∑ j, size ((l.weave w W).rect x B (p j) (z j)) := by
    dsimp only [f]
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hl.rect_axis_size w x hB _ i (hy j) (hf j), hl.rect_axis_size w x hB _ i (hz j) (hf' j)]
    simp [z,mul_assoc]
  rw [h]
  refine le_trans (hl.free w hB {x} i p z hp (fun j ↦ (hz j).1 _) hf' hs').symm.le ?_
  apply size_mono
  exact iSup_mono fun j ↦ hl.rect_le w x le_rfl (B.μ_pos.le.trans hB)
    (hzy j) (hy j).2 (fun _ _ ↦ rfl)


open OrderDual

omit [w.Good] hl in
lemma tape_size (hw : 0 ≤ W) : size (⊤ : w.Cond c W) = cap F c * W := by
  change size (toDual (⊥ : Subobject (w.tape c W))) = _
  rw [size_toDual,size_top,w.len_tape,posPart_eq_self.mpr hw,size_bot,sub_zero]

lemma size_col (x) {B : FreqBox} (hB : B.μ ≤ W) :
    size ((l.weave w W).col x B) = cap F c * (B.μ / F.degree) := by
  rw [Layout.col,hl.rect_size w x hB _ cube_one]; simp

lemma weave_good (hc : 0 < cap F c) (hw : 0 < W) : (l.weave w W).Good W where
  pos := hw
  mass := by rw [tape_size w hw.le]; exact mul_pos hc hw
  rect_size x _ hB p _ hy := by
    rw [hl.rect_size w x hB p hy,ink_cnt,tape_size w hw.le,mul_div_cancel_right₀ _ hw.ne']
    ring
  rect_le x _ _ _ _ _ _ h _ _ := hl.rect_le w x h hw.le
  col_comp x B _ := by
    have ht : (Tint.single F x).Good F := show F ≤ F from le_rfl
    rw [hl.col w hw.le, ← w.dye_single]
    obtain ⟨z,hz,hz'⟩ := w.comp_dye c hw.le B ht
    exact ⟨_,hz',hz⟩
  col_indep s x B hB hd hs := by
    rw [ink_cnt] at hs
    rw [sum_congr rfl (fun j hj ↦ hl.size_col w (x j) (hB j hj)), ← mul_sum]
    simp only [hl.col w hw.le]
    change size (toDual (⨅ i ∈ s, w.box c W (B i) (x i))) = _
    rw [size_toDual, size_top, w.len_tape,posPart_eq_self.mpr hw.le,
      World.Good.size_joint c hw.le s B x hd,posPart_eq_self.mpr (sub_nonneg.mpr hs)]
    ring
  axis_indep x B hB i J s p y hy hf hp hs := by
    apply le_antisymm
    · rw [← Finset.sup_eq_iSup]
      exact size_finset_sup_le ..
    have h := hl.axis w x hB i (fun j : s ↦ p j) (fun j ↦ y j)
      (fun j k h ↦ Subtype.ext (hp j.prop k.prop h))
      (fun _ ↦ hy _ (Subtype.prop _)) (fun _ ↦ hf _ (Subtype.prop _))
      (le_trans (Finset.sum_attach s (fun j ↦ y j i)).le hs)
    rw [iSup_subtype] at h
    exact (s.sum_attach _).ge.trans h

end Good
end Loom
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
