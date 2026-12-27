module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Api
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.ApiPeel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.TailBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.W
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Finite slices

Cut x at t by comparing with the t-beacon.
Carry analysis at the two endpoints of a band uses the two
sections of the comparison flag. In adding new low digits, the
correction shifts x in its bottom layer. In adding new high digits,
the correction shifts the fresh t-beacon there, controlled by old
borrow digits; predictable using just high-digit supplies from x.
-/

open Set
open EquivLike CAT _root_.Filter Filter Topology Labels RS

namespace World

variable {S : World} {I J : Span}

namespace Sky

variable {X Y : Type} [Finite X] [Finite Y] [AddCommGroup X] [AddCommGroup Y]

lemma perm_clip_impl : ∀ (J : Span) (e : X ≃+ Y) (x : S.Sky X),
    (x.clip J).perm (toEquiv e) = (x.perm (toEquiv e)).clip J := by
  intro J e x
  unfold clip
  have p (x y : S.Sky X) := compare_perm x y e
  change (∀ x y : S.Sky X, (x.perm (toEquiv e)).low (y.perm (toEquiv e)) =
    (x.low y).perm (toEquiv e) ∧ (x.perm (toEquiv e)).high (y.perm (toEquiv e)) =
    (x.high y).perm (toEquiv e)) at p
  rw [← (p ..).1,← (p ..).2,perm_beacon,perm_beacon]

lemma clip_ten_impl : ∀ (J : Span) (x : S.Sky X) (y : S.Sky Y),
    (x.ten y).clip J = (x.clip J).ten (y.clip J) := by
  intro J x y
  rw [clip,← ten_beacon,← ten_beacon,(compare_ten ..).2,(compare_ten ..).1]
  rfl

private def middle (le : J ≤ I) : Span :=
  ⟨J.lo, I.hi, J.le.trans le.2, (sub_le_sub le_rfl le.1).trans I.small⟩

private lemma bounded_middle (le : J ≤ I) {x : S.Sky X} (hx : x.BoundedBy I) :
    (x.high (S.beacon _ J.lo)).BoundedBy (middle le) :=
  (hx.cut le.1 (J.le.trans le.2)).2

lemma lipschitz_clip_impl : ∀ (J : Span), LipschitzWith 1 (clip (S:=S) (X:=X) J) := by
  intro J
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [clip,clip,NNReal.coe_one,one_mul,low,low]
  refine (dist_head ..).trans ?_
  rw [dist_ten_right,high,high]
  exact (dist_tail ..).trans (dist_ten_right ..).le

lemma caps_clip_impl : J ≤ I → ∀ {x : S.Sky X}, x.BoundedBy I → (x.clip J).BoundedBy J := by
  intro le x hx
  exact ((bounded_middle le hx).cut J.le le.2).1

lemma clip_eq_self_impl : ∀ {x : S.Sky X}, x.BoundedBy J → x.clip J = x := by
  intro x hx
  rw [clip, ← (hx.compare_swap (caps_beacon le_rfl J.le)).2,
    (lower_iff_push.mp hx.lower).compare.2]
  exact (upper_iff_push.mp hx.upper).compare.1

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
    [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]

lemma j_clip_impl : ∀ (H : Config R ι) (J : Span) (x : ι → S.Sky X),
    W.j H (fun i => (x i).clip J) ≤ W.j H x := by
  intro H J x
  let y i := (x i).high (S.beacon _ J.lo)
  have h := j_compare_le H x (fun _ => S.beacon _ J.lo)
  have g := j_compare_le H y (fun _ => S.beacon _ J.hi)
  rw [W.j_const,add_zero] at h g
  exact (le_add_of_nonneg_right (W.j_nonneg ..)).trans
    (g.trans ((le_add_of_nonneg_left (W.j_nonneg ..)).trans h))

/-! ## Tail rates -/

omit [AddCommGroup Y] in
lemma disp_middle [Nonempty Y] (le : J ≤ I) {x : S.Sky X} (hx : x.BoundedBy I) (f : Y → X) :
    (S.beacon _ J.lo).disp f (x.high (S.beacon _ J.lo)) ≤
      (S.beacon _ I.lo).disp f x := by
  refine (disp_tail _ (Flag.diff X).e _ _ (fun u => (f u,f u)) ?_).trans
    ((disp_column ..).trans ?_)
  swap
  · rw [((lower_beacon le_rfl).push (upper_beacon le_rfl) f).disp,add_zero]
    have h : J.lo ∈ Icc I.lo I.hi := ⟨le.1,J.le.trans le.2⟩
    rw [← segment_eq_Icc I.le,segment_eq_image] at h
    obtain ⟨t,ht,e⟩ := h
    have d := disp_mix (S.beacon _ I.lo) (S.beacon _ I.hi) x x f ht
    simp only [smul_eq_mul] at e
    rw [blend_beacon _ _ ht,e,mix_self,((lower_beacon le_rfl).push hx.upper f).disp,
      mul_zero,add_zero] at d
    exact d.trans (mul_le_of_le_one_left (disp_nonneg ..) (by linarith [ht.1]))
  · rintro u ⟨a,b⟩
    simp

variable {α : Type} [Finite α]
  {b c d : α → Band} {K h : ℝ}

private lemma cool_middle (le : J ≤ I) {x : S.Sky (Labels b)} (hx : x.BoundedBy I)
    (hc : x.Cool I.lo K h) :
    (x.high (S.beacon _ J.lo)).Cool J.lo K h :=
  fun j m => (disp_middle le hx _).trans (hc j m)

private lemma warm_middle {x : S.Sky (Labels b)} (hx : x.BoundedBy I)
    (hc : x.Warm I.hi K h) :
    (x.high (S.beacon _ J.lo)).Warm I.hi K h :=
  warm_high_left hx.capped (capped_beacon _) hc

lemma clip_rate_impl : ∀ (α : Type) [Finite α] (K : ℝ),
    ∃ K', ∀ {I J}, J ≤ I →
    ∀ {S : World} {b : α → Band} {x : S.Sky (Labels b)}, x.BoundedBy I →
    ∀ {t},
    (x.Cool I.lo K t → (x.clip J).Cool J.lo K' t) ∧
    (x.Warm I.hi K t → (x.clip J).Warm J.hi K' t) := by
  intro α _ K
  refine ⟨max K (buffered 0 (predictK α K (errorRate α 2))), ?_⟩
  intro I J le S b x hx t
  have hy := bounded_middle le hx
  constructor
  · intro hc
    exact (cool_low_left hy.capped (capped_beacon _) (cool_middle le hx hc)).mono
      (le_max_left ..) le_rfl
  · intro hw
    refine Warm.mono (warm_buffered (caps_clip_impl le hx) ?_) (le_max_right ..) le_rfl
    intro j m hj
    rw [sub_zero,clip,warmCost,low]
    refine (head_disp ..).trans ?_
    exact read_predict_with hy (warm_middle (I:=I) hx hw) ⟨J.le,le.2⟩ (sub_nonneg.mp hj) _
      (fun q => shannon_toggle_diff b j q m)

/-! ## Comparing across bands -/

section

private abbrev duo (b : α → Band) := Labels b × Labels b

/-- Compare cuts on a split against cuts taken separately on the
two bands. If grading coordinates ('i' etc.) match after correcting
the high pair by a low-dependent translation, each output difference
is controlled by the cost of that correction. -/
private lemma compare_stack (g : Split b c d)
    (i : Equiv.Perm (duo b)) (u : Equiv.Perm (duo c)) (v : Equiv.Perm (duo d))
    (f : duo c → duo d)
    (he : ∀ a e h k,
      i (g.equiv.symm (a,h-(f (a,e)).1), g.equiv.symm (e,k-(f (a,e)).2)) =
        (g.equiv.symm ((u (a,e)).1,(v (h,k)).1),
         g.equiv.symm ((u (a,e)).2,(v (h,k)).2)))
    (z : S.Sky (Labels b)) (t : ℝ)
    (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    let whole := z ⊗ₛ S.beacon (Labels b) t
    let left := x ⊗ₛ S.beacon (Labels c) t
    let right := y ⊗ₛ S.beacon (Labels d) t
    let cost := dist z (stack g x y) + left.disp f right
    dist (whole.head i) (stack g (left.head u) (right.head v)) ≤ cost ∧
    dist (whole.tail i) (stack g (left.tail u) (right.tail v)) ≤ cost := by
  intro whole left right cost
  let e := (Equiv.prodProdProdComm ..).trans (g.equiv.symm.prodCongr g.equiv.symm)
  let w := e ◂ₛ shear f ◂ₛ (left ⊗ₛ right)
  have ee : e ◂ₛ (left ⊗ₛ right) = stack g x y ⊗ₛ S.beacon (Labels b) t := by
    rw [← stack_beacon g t]
    dsimp only [left,right,stack]
    dance
    intros; rfl
  have hd : dist whole w ≤ cost := by
    refine (dist_triangle whole (e ◂ₛ (left ⊗ₛ right)) w).trans ?_
    dsimp only [cost,w,whole]
    rw [dist_perm,ee,dist_ten_right]
    rfl
  obtain ⟨a,m⟩ := grade_ten_of left right u v (v:=w) (f:=i) (r:=g.equiv.symm) (s:=g.equiv.symm)
    (by
      dsimp only [w]
      dance
      rintro ⟨_,_⟩ ⟨_,_⟩
      exact he ..)
  rw [stack, stack, ← a, ← m]
  exact ⟨(dist_head ..).trans hd,(dist_tail ..).trans hd⟩

omit [Finite α] in
private lemma borrow_tiny {p : ℤ} (hp : lo d ≤ fun _ => p) (x y : Labels c) :
    TinyMove p (borrowShift c d x y) := by
  apply TinyMove.of_decode
  intro i
  have e := tiny_stride d (d i).lo (fun j => (c j).borrow (x j) (y j)) 1 i
  rw [decode_apply,stride_apply,Pi.one_apply,mul_one] at e
  exact e.trans (zpow_le_zpow_right₀ (by norm_num) (hp i))

private def addLow (α : Type) (K : ℝ) :=
  tinyK α (decay.viaPeel α K)

private lemma cut_low (g : Split b c d) {p : ℤ} (hp : 0 ≤ (p:ℝ)) (hd : lo d ≤ fun _ => -p)
    (z : S.Sky (Labels b)) {x : S.Sky (Labels d)} (hx : x.BoundedBy I) (hc : x.Cool I.lo K 0)
    {t : ℝ} (ht : t ∈ Icc I.lo I.hi) :
    let cost := dist z (stack g (S.beacon _ I.lo) x) + decay (addLow α K) p
    dist (z.low (S.beacon _ t)) (stack g (S.beacon _ I.lo) (x.low (S.beacon _ t))) ≤ cost ∧
    dist (z.high (S.beacon _ t)) (stack g (S.beacon _ t) (x.high (S.beacon _ t))) ≤ cost := by
  let f : duo c → Labels d := fun a => borrowShift c d a.1 a.2
  have w := compare_stack g (Flag.diff _).e (Flag.diff _).e (Flag.diff _).e
    (fun a => (-f a,0)) (by
      intro a e h k
      simp [g.borrow_sub,f]
      abel) z t (S.beacon _ I.lo) x
  dsimp only at w
  rw [disp_inl,disp_neg] at w
  rw [← low,← low,← low,← high,← high,← high] at w
  rw [(compare_beacon ..).1, (compare_beacon ..).2,
    min_eq_left ht.1,max_eq_right ht.1] at w
  have d := disp_tiny hx hc ((caps_beacon le_rfl I.le).ten (caps_beacon ht.1 ht.2))
    (p:=-p) (by simpa only [Int.cast_neg, neg_nonpos]) f (fun _ => borrow_tiny hd _ _)
  rw [Int.cast_neg,zero_sub,neg_neg] at d
  exact ⟨w.1.trans (add_le_add le_rfl d), w.2.trans (add_le_add le_rfl d)⟩

private def addHigh (α : Type) (K : ℝ) :=
  predictK α K (errorRate α 1)

private lemma cut_high (g : Split b c d) {p : ℤ} (hp : 0 ≤ (p:ℝ)) (hb : (fun _ => p) ≤ hi c)
    {z : S.Sky (Labels b)} (hz : z.BoundedBy I)
    {x : S.Sky (Labels c)} (hx : x.BoundedBy I) (hc : x.Warm I.hi K 0)
    {t : ℝ} (ht : t ∈ Icc I.lo I.hi) :
    let cost := dist z (stack g x (S.beacon _ I.hi)) + decay (addHigh α K) p
    dist (z.low (S.beacon _ t)) (stack g (x.low (S.beacon _ t)) (S.beacon _ t)) ≤ cost ∧
    dist (z.high (S.beacon _ t)) (stack g (x.high (S.beacon _ t)) (S.beacon _ I.hi)) ≤ cost := by
  let f : duo c → Labels d := fun a => borrowShift c d a.1 a.2
  have w := compare_stack g (Flag.diff' _).e (Flag.diff' _).e (Flag.diff' _).e
    (fun a => (0,f a)) (by
      intro a e h k
      simp [g.borrow_sub,f]
      abel) z t x (S.beacon _ I.hi)
  obtain ⟨lz,uz⟩ := hz.compare_section (caps_beacon ht.1 ht.2)
  obtain ⟨lx,ux⟩ := hx.compare_section (caps_beacon ht.1 ht.2)
  have hy : (S.beacon (Labels d) I.hi).BoundedBy I := caps_beacon I.le le_rfl
  obtain ⟨ly,uy⟩ := hy.compare_section (caps_beacon ht.1 ht.2)
  dsimp only at w
  rw [disp_inr,←lz,←uz,←lx,←ux,←ly,←uy] at w
  rw [(compare_beacon ..).1, (compare_beacon ..).2,
    min_eq_right ht.2,max_eq_left ht.2] at w
  have d' := read_predict_with hx hc ht hp f (fun q => shannon_borrowShift c d p q hb)
  rw [sub_zero] at d'
  exact ⟨w.1.trans (add_le_add le_rfl d'), w.2.trans (add_le_add le_rfl d')⟩

private lemma clip_low (le : J ≤ I)
    (g : Split b c d) {p : ℤ} (hp : 0 ≤ (p:ℝ)) (hd : lo d ≤ fun _ => -p)
    (z : S.Sky (Labels b)) {x : S.Sky (Labels d)} (hx : x.BoundedBy I) (hc : x.Cool I.lo K 0) :
    dist (z.clip J) (stack g (S.beacon _ J.lo) (x.clip J)) ≤
      dist z (stack g (S.beacon _ I.lo) x) + 2 * decay (addLow α K) p := by
  have h := (cut_low g hp hd z hx hc ⟨le.1,J.le.trans le.2⟩).2
  rw [clip, clip, two_mul, ← add_assoc]
  exact (cut_low g hp hd _ (bounded_middle le hx) (cool_middle le hx hc)
    ⟨J.le,le.2⟩).1.trans (add_le_add h le_rfl)

private lemma clip_high (le : J ≤ I)
    (g : Split b c d) {p : ℤ} (hp : 0 ≤ (p:ℝ)) (hb : (fun _ => p) ≤ hi c)
    {z : S.Sky (Labels b)} (hz : z.BoundedBy I)
    {x : S.Sky (Labels c)} (hx : x.BoundedBy I) (hc : x.Warm I.hi K 0) :
    dist (z.clip J) (stack g (x.clip J) (S.beacon _ J.hi)) ≤
      dist z (stack g x (S.beacon _ I.hi)) + 2 * decay (addHigh α K) p := by
  have h := (cut_high g hp hb hz hx hc ⟨le.1,J.le.trans le.2⟩).2
  rw [clip, clip, two_mul, ← add_assoc]
  exact (cut_high g hp hb (bounded_middle le hz) (bounded_middle le hx)
    (warm_middle (I:=I) hx hc) ⟨J.le,le.2⟩).1.trans (add_le_add h le_rfl)

end

end Sky

/-! ## Cauchy criterion -/

namespace Pad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Ambient Sky

variable {α : Type} [Finite α]

private def put (x : S.Pad I α) (b : α → Band) :=
  insertBand I (x.view b)

private def chopped (J : Span) (x : S.Pad I α) (b : α → Band) :=
  insertBand J ((x.view b).clip J)

private lemma insert_stack_l {b c d : α → Band} (g : Split b c d)
    (I : Span) (z : S.Sky (Labels b)) (y : S.Sky (Labels d)) :
    dist (insertBand I z) (insertBand I y) =
      dist z (stack g (S.beacon _ I.lo) y) := by
  rw [← insertBand_expand g.right I y,dist_insertBand,expand_cold g]

private lemma insert_stack_h {b c d : α → Band} (g : Split b c d)
    (I : Span) (z : S.Sky (Labels b)) (y : S.Sky (Labels c)) :
    dist (insertBand I z) (insertBand I y) =
      dist z (stack g y (S.beacon _ I.hi)) := by
  rw [← insertBand_expand g.left I y,dist_insertBand,expand_hot g]

private lemma chopped_cauchy (le : J ≤ I) {x : S.Pad I α} (hx : x.Local) :
    Cauchy (map (chopped J x) atTop) := by
  obtain ⟨K,hc,hw⟩ := hx
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, ?_⟩
  intro ε he
  have he' : 0 < ε / 16 := by positivity
  have h : Tendsto (put x) atTop (𝓝 x.val) := x.val.tendsto_view
  obtain ⟨b₀,h₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h _ he')
  obtain ⟨p,hp,hl,hu⟩ := ((tendsto_window α).eventually (eventually_ge_atTop b₀) |>.and
    ((((decay_tendsto (addLow α K)).comp tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds he')).and
      (((decay_tendsto (addHigh α K)).comp tendsto_natCast_atTop_atTop).eventually
        (ge_mem_nhds he')))).exists
  refine ⟨Metric.ball (chopped J x (window α p)) (ε/2), ?_, fun y hy z hz => ?_⟩
  · apply mem_map.mpr
    filter_upwards [eventually_ge_atTop (window α p)] with b hb
    change dist (chopped J x b) _ < ε / 2
    obtain ⟨c,d,e,g,k⟩ := split_inner hb
    have h1 : dist (chopped J x b) (chopped J x e) ≤
        dist (put x b) (put x e) + 2 * decay (addLow α K) p := by
      unfold put chopped
      rw [insert_stack_l g,insert_stack_l g]
      exact_mod_cast clip_low le g (p:=p) (by positivity) k.bottom.le (x.view b)
        (x.caps_view _) (hc e)
    have h2 : dist (chopped J x e) (chopped J x (window α p)) ≤
        dist (put x e) (put x (window α p)) + 2 * decay (addHigh α K) p := by
      unfold put chopped
      rw [insert_stack_h k,insert_stack_h k]
      exact_mod_cast clip_high le k (p:=p) (by positivity) le_rfl (x.caps_view e)
        (x.caps_view _) (hw (window α p))
    apply (dist_triangle ..).trans_lt
    apply (add_le_add h1 h2).trans_lt
    change decay _ _ ≤ _ at hl hu
    linarith [h₀ _ hp, h₀ _ (hp.trans hb), h₀ _ (hp.trans k.left),
      dist_triangle_right (put x b) (put x e) x.val,
      dist_triangle_right (put x e) (put x (window α p)) x.val]
  · exact (dist_triangle_right ..).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)).trans_le (by linarith))

private lemma chopped_local (le : J ≤ I) {x : S.Pad I α} (hx : x.Local) :
    ∃ y : S.Pad J α, Tendsto (chopped J x) atTop (𝓝 y.val) := by
  obtain ⟨v,hv⟩ := cauchy_iff_exists_le_nhds.mp (chopped_cauchy le hx)
  change Tendsto _ _ _ at hv
  have h : v.Conv (fun n => (x.view (window α n)).clip J) :=
    ⟨tendsto_window _,hv.comp (tendsto_window _)⟩
  obtain ⟨K,hc,hw⟩ := hx
  obtain ⟨L,hL⟩ := clip_rate_impl α K
  obtain ⟨y,rfl,_⟩ := rated_exists (K:=L) h
    (.of_forall fun _ => caps_clip_impl le (x.caps_view _))
    (.of_forall fun _ =>
      ⟨(hL le (x.caps_view _)).1 (hc _), (hL le (x.caps_view _)).2 (hw _)⟩)
  exact ⟨y,hv⟩

private lemma chopped_le (J : Span) (x y : S.Pad I α) (b : α → Band) :
    dist (chopped J x b) (chopped J y b) ≤ dist x y := by
  unfold chopped
  rw [dist_insertBand]
  simpa using ((lipschitz_clip_impl J).comp (Pad.lipschitz_view b)).dist_le_mul x y

private lemma chopped_all (le : J ≤ I) (x : S.Pad I α) :
    ∃ y : S.Pad J α, Tendsto (chopped J x) atTop (𝓝 y.val) := by
  obtain ⟨f,lift,p⟩ := extend_relation_one
    (fun x : S.Pad I α => fun y : S.Pad J α => Tendsto (chopped J x) atTop (𝓝 y.val))
    (dense_local.mono fun _ hx => chopped_local le hx)
    (by
      intro x y u v hx hu
      rw [← dist_val]
      exact le_of_tendsto (hx.dist hu) (.of_forall fun _ => chopped_le ..))
  refine ⟨f x,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp (dense_local x) (ε/3) (by positivity)
  obtain ⟨y,hy⟩ := chopped_local le hu
  rw [← p hy] at hy
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with b hb
  have hf : dist (f x) (f u) ≤ dist x u := by simpa using lift.dist_le_mul x u
  refine (dist_triangle4 _ (chopped J u b) (f u).val _).trans_lt ?_
  rw [dist_val,dist_comm (f u)]
  linarith [chopped_le J x u b]

lemma clip_ready_impl : J ≤ I → ∀ (x : S.Pad I α),
    ∃ y : S.Pad J α, ∀ {b : ℕ → α → Band} {X : ∀ n, S.Sky (Labels (b n))},
      x.Approx X → y.Approx (fun n => (X n).clip J) := by
  intro le x
  obtain ⟨y,hy⟩ := chopped_all le x
  refine ⟨y,?_⟩
  intro b X hx
  refine ⟨⟨hx.wide, (hy.comp hx.wide).congr_dist ?_⟩,
    hx.bounded.mono fun n => caps_clip_impl le⟩
  have h := (x.approx_view hx.wide).dist_lim hx.toConv
  rw [dist_self] at h
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro n
  rw [Function.comp_apply,chopped,dist_insertBand]
  simpa using (lipschitz_clip_impl J).dist_le_mul (x.view (b n)) (X n)

end Pad
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
