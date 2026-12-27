module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.decay.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Ambient.ApiAmbient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Basic API for Pad
-/

open CAT Labels RS _root_.Filter Filter Topology Set EquivLike

namespace World.Pad

variable {S : World} {I : Span} {α β : Type} [Finite α] [Finite β]

lemma indoor (x : S.Pad I α) : x.val.Indoor := by
  apply closure_minimal (t := {y : S.Ambient I α | y.Indoor}) _
    Ambient.indoor_stable.closed x.property
  exact fun _ hx => hx.1

lemma caps_view (x : S.Pad I α) (b : α → Band) : (x.view b).BoundedBy I :=
  x.indoor b

lemma view_ext {x y : S.Pad I α} (h : ∀ b, x.view b = y.view b) : x = y :=
  ext (Ambient.view_ext h)

lemma view_ten (b : α ⊕ β → Band) (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).view b =
      Sky.pairBand b (x.view (b ∘ Sum.inl)) (y.view (b ∘ Sum.inr)) :=
  Ambient.view_ten ..

lemma view_perm (e : α ≃ β) (b : β → Band) (x : S.Pad I α) :
    (x.perm e).view b = (x.view (b ∘ e)).perm (toEquiv (relabel e b)) :=
  Ambient.view_perm ..

lemma lipschitz_view (b : α → Band) : LipschitzWith 1 (view (S:=S) (I:=I) b) :=
  fun x y => Ambient.lipschitz_view b x.val y.val

@[fun_prop] lemma continuous_view (b : α → Band) :
    Continuous (view (S:=S) (I:=I) b) :=
  (lipschitz_view b).continuous

lemma dist_grade (x y : S.Pad I (α ⊕ β)) :
    dist x.head y.head ^ 2 + dist x.tail y.tail ^ 2 ≤ dist x y ^ 2 :=
  Ambient.dist_grade x.val y.val

section

variable {γ δ : Type} [Finite γ] [Finite δ]

lemma lipschitz_head : LipschitzWith 1 (head (S:=S) (I:=I) (α:=α) (β:=β)) :=
  fun x y => Ambient.lipschitz_head x.val y.val

@[simp] lemma head_ten (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).head = x :=
  ext (Ambient.head_ten x.val y.val)

lemma head_sumCongr (e : α ≃ γ) (f : β ≃ δ) (x : S.Pad I (α ⊕ β)) :
    (x.perm (e.sumCongr f)).head = x.head.perm e :=
  ext (Ambient.head_sumCongr e f x.val)

lemma head_shuffle (x : S.Pad I (α ⊕ β)) (y : S.Pad I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm ..)).head = x.head.ten y.head :=
  ext (Ambient.head_shuffle x.val y.val)

lemma lipschitz_tail : LipschitzWith 1 (tail (S:=S) (I:=I) (α:=α) (β:=β)) :=
  fun x y => Ambient.lipschitz_tail x.val y.val

@[simp] lemma tail_ten (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).tail = y :=
  ext (Ambient.tail_ten x.val y.val)

lemma tail_sumCongr (e : α ≃ γ) (f : β ≃ δ) (x : S.Pad I (α ⊕ β)) :
    (x.perm (e.sumCongr f)).tail = x.tail.perm f :=
  ext (Ambient.tail_sumCongr e f x.val)

lemma tail_shuffle (x : S.Pad I (α ⊕ β)) (y : S.Pad I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm ..)).tail = x.tail.ten y.tail :=
  ext (Ambient.tail_shuffle x.val y.val)

end

lemma split (x : S.Pad I (α ⊕ β))
    (h : (x.ten x).perm
      (((Equiv.sumSumSumComm ..).trans
        ((Equiv.refl _).sumCongr (Equiv.sumComm ..))).trans
        (Equiv.sumSumSumComm ..)) = x.ten x) :
    x = x.head.ten x.tail :=
  ext (Ambient.split x.val (congrArg val h))

lemma stable_preimage (s : Set (S.Ambient I α)) (h : W.Stable s) :
    W.Stable (val ⁻¹' s) := by
  refine ⟨h.closed.preimage isometry_val.continuous, ⟨?_⟩, ?_⟩
  · intro t ht x y hx hy
    change (mix t x y).val ∈ s
    rw [val_mix]
    exact h.mix.mix_mem ht hx hy
  · intro b hb hm
    change (W.center b).val ∈ s
    rw [preserves_val.map_center hb]
    exact h.center_mem (isometry_val.continuous.comp_continuousOn hb) hm

lemma cool_stable (K h : ℝ) : W.Stable {x : S.Pad I α | x.Cool K h} := by
  have hs := stable_preimage _ (Ambient.indoor_cool_stable (S:=S) (I:=I) (α:=α) K h)
  convert hs using 1
  ext x
  exact (and_iff_right x.indoor).symm

lemma warm_stable (K h : ℝ) : W.Stable {x : S.Pad I α | x.Warm K h} :=
  stable_preimage _ (Ambient.warm_stable ..)

lemma grade_rate (α β : Type) [Finite α] [Finite β] (K : ℝ) :
    ∃ K', ∀ {S : World} {I : Span} {x : S.Pad I (α ⊕ β)} {h},
      (x.Cool K h → x.head.Cool K' h ∧ x.tail.Cool K' h) ∧
      (x.Warm K h → x.head.Warm K' h ∧ x.tail.Warm K' h) := by
  obtain ⟨K',g⟩ := Ambient.grade_rate α β K
  exact ⟨K', fun {_ _ x _} => g x.indoor⟩

section

variable {K L h g : ℝ} {x y : S.Pad I α} {z : S.Pad I β}

lemma Cool.perm (e : α ≃ β) (hx : x.Cool K h) : (x.perm e).Cool K h :=
  Ambient.Cool.perm e hx

lemma Cool.ten (hx : x.Cool K h) (hz : z.Cool K h) : (x.ten z).Cool K h :=
  Ambient.Cool.ten hx hz

lemma Cool.mix (hx : x.Cool K h) (hy : y.Cool K h) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (mix t x y).Cool K h :=
  (cool_stable K h).mix.mix_mem ht hx hy

lemma cool_empty [IsEmpty α] (x : S.Pad I α) (K h : ℝ) : x.Cool K h :=
  Ambient.cool_empty x.val K h

lemma Warm.perm (e : α ≃ β) (hx : x.Warm K h) : (x.perm e).Warm K h :=
  Ambient.Warm.perm e hx

lemma Warm.ten (hx : x.Warm K h) (hz : z.Warm K h) : (x.ten z).Warm K h :=
  Ambient.Warm.ten hx hz

lemma Warm.mix (hx : x.Warm K h) (hy : y.Warm K h) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (mix t x y).Warm K h :=
  (warm_stable K h).mix.mix_mem ht hx hy

lemma warm_empty [IsEmpty α] (x : S.Pad I α) (K h : ℝ) : x.Warm K h :=
  Ambient.warm_empty x.val K h

lemma Cool.retarget (hx : x.Cool K h) (h' : ℝ) {d : ℝ} (hd : h' ≤ h + d) :
    x.Cool (decay.pull 1 d K) h' :=
  fun b j m => (hx b j m).trans (mul_le_mul_of_nonneg_right
    (decay.shift K d (by linarith)) (Real.sqrt_nonneg _))

lemma Warm.retarget (hx : x.Warm K h) (h' : ℝ) {d : ℝ} (hd : h ≤ h' + d) :
    x.Warm (decay.pull 1 d K) h' :=
  fun b j m => (hx b j m).trans (mul_le_mul_of_nonneg_right
    (decay.shift K d (by linarith)) (Real.sqrt_nonneg _))

lemma local_of_rates (hc : x.Cool K h) (hw : x.Warm L g) : x.Local :=
  ⟨_,(hc.retarget 0 (le_of_eq (add_neg_cancel h).symm)).mono (le_max_left ..) le_rfl,
    (hw.retarget 0 (le_of_eq (zero_add g).symm)).mono (le_max_right ..) le_rfl⟩

lemma local_empty [IsEmpty α] (x : S.Pad I α) : x.Local :=
  ⟨0,x.cool_empty _ _,x.warm_empty _ _⟩

lemma Local.common (hx : x.Local) (hz : z.Local) :
    ∃ K, x.Cool K 0 ∧ x.Warm K 0 ∧ z.Cool K 0 ∧ z.Warm K 0 := by
  obtain ⟨K,c,w⟩ := hx
  obtain ⟨L,d,u⟩ := hz
  exact ⟨max K L,c.mono (le_max_left ..) le_rfl,w.mono (le_max_left ..) le_rfl,
    d.mono (le_max_right ..) le_rfl,u.mono (le_max_right ..) le_rfl⟩

lemma Local.ten (hx : x.Local) (hz : z.Local) : (x.ten z).Local := by
  obtain ⟨K,c,w,d,u⟩ := hx.common hz
  exact ⟨K,c.ten d,w.ten u⟩

lemma Local.mix (hx : x.Local) (hy : y.Local) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (mix t x y).Local := by
  obtain ⟨K,c,w,d,u⟩ := hx.common hy
  exact ⟨K,c.mix d ht,w.mix u ht⟩

lemma Local.perm (hx : x.Local) (e : α ≃ β) : (x.perm e).Local := by
  obtain ⟨K,c,w⟩ := hx
  exact ⟨K,c.perm e,w.perm e⟩

lemma Local.head {x : S.Pad I (α ⊕ β)} (hx : x.Local) : x.head.Local := by
  obtain ⟨K,c,w⟩ := hx
  obtain ⟨L,g⟩ := grade_rate α β K
  exact ⟨L,(g.1 c).1,(g.2 w).1⟩

lemma Local.tail {x : S.Pad I (α ⊕ β)} (hx : x.Local) : x.tail.Local := by
  obtain ⟨K,c,w⟩ := hx
  obtain ⟨L,g⟩ := grade_rate α β K
  exact ⟨L,(g.1 c).2,(g.2 w).2⟩

end

/-! ## Representatives -/

lemma approx_view (x : S.Pad I α) {b : ℕ → α → Band} (h : Tendsto b atTop atTop) :
    x.Approx (fun n => x.view (b n)) :=
  ⟨x.val.view_conv h,.of_forall fun _ => x.caps_view _⟩

lemma approx_window (x : S.Pad I α) :
    x.Approx (fun n => x.view (window α n)) :=
  x.approx_view (tendsto_window α)

section

variable {b : ℕ → α → Band} {x y : S.Pad I α}
  {X Y : ∀ n, S.Sky (Labels (b n))}

lemma Local.rated_view (hx : x.Local) (h : Tendsto b atTop atTop) :
    x.Rated (fun n => x.view (b n)) := by
  obtain ⟨K,c,w⟩ := hx
  exact ⟨x.approx_view h,K,.of_forall fun _ => ⟨c _,w _⟩⟩

lemma Local.rated_window (hx : x.Local) :
    x.Rated (fun n => x.view (window α n)) :=
  hx.rated_view (tendsto_window α)

lemma Approx.unique (hx : x.Approx X) (hy : y.Approx X) : x = y :=
  ext (hx.toConv.unique hy.toConv)

lemma Approx.congr (hx : x.Approx X) (he : ∀ᶠ n in atTop, X n = Y n) : x.Approx Y := by
  refine ⟨hx.toConv.congr he,?_⟩
  filter_upwards [he,hx.bounded] with n h using h ▸ id

lemma Approx.subseq (hx : x.Approx X) {p : ℕ → ℕ} (h : Tendsto p atTop atTop) :
    x.Approx (fun n => X (p n)) :=
  ⟨hx.toConv.subseq h,h.eventually hx.bounded⟩

lemma Approx.cool (hx : x.Approx X) {K h : ℝ}
    (hc : ∀ᶠ n in atTop, (X n).Cool I.lo K h) : x.Cool K h :=
  hx.toConv.cool hx.bounded hc

lemma Approx.warm (hx : x.Approx X) {K h : ℝ}
    (hw : ∀ᶠ n in atTop, (X n).Warm I.hi K h) : x.Warm K h :=
  hx.toConv.warm hw

lemma Rated.loc (hx : x.Rated X) : x.Local := by
  obtain ⟨K,c⟩ := hx.rate
  exact ⟨K,hx.cool (c.mono fun _ => And.left),hx.warm (c.mono fun _ => And.right)⟩

lemma Rated.congr (hx : x.Rated X) (he : ∀ᶠ n in atTop, X n = Y n) : x.Rated Y := by
  obtain ⟨K,c⟩ := hx.rate
  refine ⟨hx.toApprox.congr he,K,?_⟩
  filter_upwards [he,c] with n h using h ▸ id

lemma Rated.subseq (hx : x.Rated X) {p : ℕ → ℕ} (h : Tendsto p atTop atTop) :
    x.Rated (fun n => X (p n)) := by
  obtain ⟨K,c⟩ := hx.rate
  exact ⟨hx.toApprox.subseq h,K,h.eventually c⟩

lemma Rated.common (hx : x.Rated X) {c : ℕ → β → Band} {z : S.Pad I β}
    {Z : ∀ n, S.Sky (Labels (c n))} (hz : z.Rated Z) :
    ∃ K, ∀ᶠ n in atTop,
      ((X n).Cool I.lo K 0 ∧ (X n).Warm I.hi K 0) ∧
      ((Z n).Cool I.lo K 0 ∧ (Z n).Warm I.hi K 0) := by
  obtain ⟨K,h⟩ := hx.rate
  obtain ⟨L,g⟩ := hz.rate
  refine ⟨max K L,?_⟩
  filter_upwards [h,g] with _ p q using
    ⟨⟨p.1.mono (le_max_left ..) le_rfl,p.2.mono (le_max_left ..) le_rfl⟩,
     q.1.mono (le_max_right ..) le_rfl,q.2.mono (le_max_right ..) le_rfl⟩

lemma Approx.mix (hx : x.Approx X) (hy : y.Approx Y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (mix t x y).Approx (fun n => mix t (X n) (Y n)) := by
  refine ⟨?_,?_⟩
  · rw [val_mix]
    exact hx.toConv.mix hy.toConv t
  · filter_upwards [hx.bounded,hy.bounded] with _ p q using
      (Sky.stable_boundedBy I).mix.mix_mem ht p q

lemma Rated.mix (hx : x.Rated X) (hy : y.Rated Y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (mix t x y).Rated (fun n => mix t (X n) (Y n)) := by
  obtain ⟨K,h⟩ := hx.common hy
  refine ⟨hx.toApprox.mix hy.toApprox ht,K,?_⟩
  filter_upwards [h] with n p using
    ⟨(Sky.cool_stable ..).mix.mix_mem ht p.1.1 p.2.1,
     (Sky.warm_stable ..).mix.mix_mem ht p.1.2 p.2.2⟩

lemma rated_exists {v : S.Ambient I α} (hx : v.Conv X)
    (hb : ∀ᶠ n in atTop, (X n).BoundedBy I)
    {K : ℝ} (hr : ∀ᶠ n in atTop, (X n).Cool I.lo K 0 ∧ (X n).Warm I.hi K 0) :
    ∃ x : S.Pad I α, x.val = v ∧ x.Rated X :=
  ⟨⟨v,Ambient.mem_site (hx.indoor hb) (hx.cool hb (hr.mono fun _ => And.left))
    (hx.warm (hr.mono fun _ => And.right))⟩,rfl,⟨hx,hb⟩,K,hr⟩

end

section

variable (b : ℕ → α ⊕ β → Band) {x : S.Pad I α} {y : S.Pad I β}
    {X : ∀ n, S.Sky (Labels (b n ∘ Sum.inl))}
    {Y : ∀ n, S.Sky (Labels (b n ∘ Sum.inr))}

lemma Approx.ten (hx : x.Approx X) (hy : y.Approx Y) :
    (x.ten y).Approx (fun n => Sky.pairBand (b n) (X n) (Y n)) :=
  ⟨hx.toConv.ten b hy.toConv,
   (hx.bounded.and hy.bounded).mono fun _ p => Sky.caps_pairBand _ p.1 p.2⟩

lemma Rated.ten (hx : x.Rated X) (hy : y.Rated Y) :
    (x.ten y).Rated (fun n => Sky.pairBand (b n) (X n) (Y n)) := by
  obtain ⟨K,h⟩ := hx.common hy
  refine ⟨hx.toApprox.ten b hy.toApprox,K,?_⟩
  filter_upwards [h] with _ p using
    ⟨p.1.1.pairBand _ p.2.1,p.1.2.pairBand _ p.2.2⟩

variable {b} {z : S.Pad I (α ⊕ β)} {Z : ∀ n, S.Sky (Labels (b n))}

lemma Approx.head (hz : z.Approx Z) : z.head.Approx (fun n => (Z n).fstBand) :=
  ⟨hz.toConv.head,hz.bounded.mono fun _ p => (Sky.caps_gradeBand p).1⟩

lemma Rated.head (hz : z.Rated Z) : z.head.Rated (fun n => (Z n).fstBand) := by
  obtain ⟨K,h⟩ := hz.rate
  obtain ⟨L,g⟩ := Sky.gradeBand_rate α β K
  refine ⟨hz.toApprox.head,L,?_⟩
  filter_upwards [h] with _ p using ⟨(g.1 p.1).1,(g.2 p.2).1⟩

lemma Approx.tail (hz : z.Approx Z) : z.tail.Approx (fun n => (Z n).sndBand) :=
  ⟨hz.toConv.tail,hz.bounded.mono fun _ p => (Sky.caps_gradeBand p).2⟩

lemma Rated.tail (hz : z.Rated Z) : z.tail.Rated (fun n => (Z n).sndBand) := by
  obtain ⟨K,h⟩ := hz.rate
  obtain ⟨L,g⟩ := Sky.gradeBand_rate α β K
  refine ⟨hz.toApprox.tail,L,?_⟩
  filter_upwards [h] with _ p using ⟨(g.1 p.1).2,(g.2 p.2).2⟩

end

section

variable (e : α ≃ β) (b : ℕ → β → Band)
    {x : S.Pad I α} {X : ∀ n, S.Sky (Labels (b n ∘ e))}

lemma Approx.perm (hx : x.Approx X) :
    (x.perm e).Approx (fun n => (X n).perm (toEquiv (relabel e (b n)))) :=
  ⟨hx.toConv.perm e b,hx.bounded.mono fun _ p => Sky.caps_relabel e _ p⟩

lemma Rated.perm (hx : x.Rated X) :
    (x.perm e).Rated (fun n => (X n).perm (toEquiv (relabel e (b n)))) := by
  obtain ⟨K,h⟩ := hx.rate
  refine ⟨hx.toApprox.perm e b,K,?_⟩
  filter_upwards [h] with _ p using ⟨p.1.relabel e _,p.2.relabel e _⟩

end

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
  [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι] (H : Config R ι)

lemma j_val (x : ι → S.Pad I α) :
    W.j H (fun i => (x i).val) = W.j H x :=
  preserves_val.j_eq isometry_val H x

lemma j_view (b : α → Band) (x : ι → S.Pad I α) :
    W.j H (fun i => (x i).view b) ≤ W.j H x := by
  rw [← j_val]
  exact Ambient.j_view H b (fun i => (x i).val)

lemma j_grade (x : ι → S.Pad I (α ⊕ β)) :
    W.j H (fun i => (x i).head) + W.j H (fun i => (x i).tail) ≤ W.j H x := by
  simpa only [← j_val H,val_head,val_tail] using Ambient.j_grade H (fun i => (x i).val)

lemma Approx.j_lim {x : ι → S.Pad I α} {b : ℕ → α → Band}
    {X : ι → ∀ n, S.Sky (Labels (b n))} (h : ∀ i, (x i).Approx (X i)) :
    Tendsto (fun n => W.j H (fun i => X i n)) atTop (𝓝 (W.j H x)) := by
  rw [← j_val]
  exact Ambient.Conv.j_lim H (fun i => (h i).toConv)

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
