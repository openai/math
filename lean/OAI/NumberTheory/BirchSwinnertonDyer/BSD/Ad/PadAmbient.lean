module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.IIDW
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# The ambient direct limit over bands
-/

open _root_.Filter Filter Topology Set CAT Labels RS

lemma bands_wide {α : Type*} [Finite α] {b : ℕ → α → Band} :
    Tendsto b atTop atTop ↔ ∀ i, Tendsto (fun n => b n i) atTop atTop := by
  constructor
  · intro h i
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (fun _ => c))] with n hn using hn i
  · intro h
    exact tendsto_atTop.mpr fun c => eventually_all.mpr fun i =>
      (h i).eventually (eventually_ge_atTop (c i))

namespace World

variable {S : World} {α β : Type} [Finite α] [Finite β]

namespace Sky

lemma preserves_stack {b c d : α → Band} (g : Split b c d) :
    W.Preserves₂ (stack (S:=S) g) :=
  (preserves_perm _).comp₂ preserves_ten

lemma preserves_pairBand (b : α ⊕ β → Band) :
    W.Preserves₂ (pairBand (S:=S) b) :=
  (preserves_perm _).comp₂ preserves_ten

lemma preserves_expand (I : Span) {b c : α → Band} (h : b ≤ c) :
    W.Preserves (expand (S:=S) (b:=b) I c) := by
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  rw [funext (expand_eq I g k)]
  exact (preserves_stack g).unary (.const _) ((preserves_stack k).unary .id (.const _))

end Sky

variable (S) (I : Span) (α : Type) [Finite α] in
opaque tower : W.DirectLimit (X := fun b : α → Band => S.Sky (Labels b))
    (fun _ c => Sky.expand I c) := Classical.choice (by
  let : W.Uniform (fun b : α → Band => S.Sky (Labels b)) := ⟨fun H => by
    obtain ⟨C,d,h⟩ := Sky.regular H
    exact ⟨C,d,fun _ => h ..⟩⟩
  exact W.exists_direct_limit _
    (fun h => Sky.isometry_expand h I) (fun h => Sky.preserves_expand I h)
    (fun h g => Sky.expand_expand g h I)
    (window α 0) (S.beacon _ 0))

def Ambient (S : World) (I : Span) (α : Type) [Finite α] : Type 1 :=
  (S.tower I α).carrier

variable {I : Span}

namespace Ambient

instance : MetricSpace (S.Ambient I α) := (S.tower I α).metric
instance : CAT0 (S.Ambient I α) := (S.tower I α).cat
instance : CompleteSpace (S.Ambient I α) := (S.tower I α).complete
instance : WSpace (S.Ambient I α) := (S.tower I α).ws

def insertBand (I : Span) {b : α → Band} :
    S.Sky (Labels b) → S.Ambient I α :=
  (S.tower I α).incl b

variable {b c : α → Band}

lemma isometry_insertBand (I : Span) : Isometry (insertBand (S:=S) (b:=b) I) :=
  (S.tower I α).iso _

@[simp] lemma dist_insertBand (I : Span) (x y : S.Sky (Labels b)) :
    dist (insertBand I x) (insertBand I y) = dist x y :=
  (isometry_insertBand I).dist_eq ..

lemma preserves_insertBand (I : Span) : W.Preserves (insertBand (S:=S) (b:=b) I) :=
  (S.tower I α).pres _

lemma insertBand_expand (h : b ≤ c) (I : Span) (x : S.Sky (Labels b)) :
    insertBand I (x.expand I c) = insertBand I x :=
  (S.tower I α).comm h x

lemma dense : Dense {x : S.Ambient I α | ∃ b, x ∈ range (insertBand (b:=b) I)} :=
  (S.tower I α).dense

end Ambient

def step (S : World) (I : Span) (α : Type) [Finite α] (k : ℤ) : S.Ambient I α :=
  Ambient.insertBand I (b := nil (fun _ => k)) (S.beacon _ 0)

namespace Ambient

instance : Nonempty (S.Ambient I α) := ⟨S.step I α 0⟩

lemma insertBand_stepBand (I : Span) (k : ℤ) {b : α → Band} (h : nil (fun _ => k) ≤ b) :
    insertBand I (S.stepBand I b k) = S.step I α k := by
  rw [step, ← insertBand_expand h, Sky.expand_step I k h]

/-- Convergence along expanding bands in ambient. -/
structure Conv (x : S.Ambient I α) {b : ℕ → α → Band}
    (X : ∀ n, S.Sky (Labels (b n))) : Prop where
  wide : Tendsto b atTop atTop
  tends : Tendsto (fun n => insertBand I (X n)) atTop (𝓝 x)

lemma conv_exists (x : S.Ambient I α) {b : ℕ → α → Band} (h : Tendsto b atTop atTop) :
    ∃ X : ∀ n, S.Sky (Labels (b n)), x.Conv X := by
  let s n := range (insertBand (S:=S) (b:=b n) I)
  have key n : ∃ y : S.Sky (Labels (b n)),
      dist x (insertBand I y) < Metric.infDist x (s n) + 1/((n:ℝ)+1) := by
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := (Metric.infDist_lt_iff (range_nonempty _)).mp
      (show Metric.infDist x (s n) < _ from lt_add_of_pos_right _ (show 0 < 1/((n:ℝ)+1) by positivity))
    exact ⟨_,hy⟩
  choose X hX using key
  refine ⟨X,h,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨_,⟨c,y,rfl⟩,hy⟩ := dense.exists_dist_lt x (half_pos hε)
  filter_upwards [h.eventually (eventually_ge_atTop c),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with n hn hr
  rw [dist_comm]
  have hmem : insertBand I y ∈ s n := ⟨_,insertBand_expand hn I y⟩
  exact (hX n).trans (add_halves ε ▸
    add_lt_add ((Metric.infDist_le_dist_of_mem hmem).trans_lt hy) hr)

lemma window_exists (x : S.Ambient I α) :
    ∃ X : ∀ n, S.Sky (Labels (window α n)), x.Conv X :=
  conv_exists x (tendsto_window α)

namespace Conv

variable {b : ℕ → α → Band} {x y : S.Ambient I α}
  {X Y : ∀ n, S.Sky (Labels (b n))}

lemma congr (hx : x.Conv X) (he : ∀ᶠ n in atTop, X n = Y n) : x.Conv Y := by
  refine ⟨hx.wide,hx.tends.congr' ?_⟩
  filter_upwards [he] with n hn using congrArg (insertBand I) hn

lemma unique (hx : x.Conv X) (hy : y.Conv X) : x = y :=
  tendsto_nhds_unique hx.tends hy.tends

lemma eq (hx : x.Conv X) (hy : y.Conv Y) (he : ∀ n, X n = Y n) : x = y :=
  (hx.congr (.of_forall he)).unique hy

lemma dist_lim (hx : x.Conv X) (hy : y.Conv Y) :
    Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 (dist x y)) := by
  simpa only [dist_insertBand] using hx.tends.dist hy.tends

lemma subseq (hx : x.Conv X) {f : ℕ → ℕ} (h : Tendsto f atTop atTop) :
    x.Conv (fun n => X (f n)) :=
  ⟨hx.wide.comp h,hx.tends.comp h⟩

lemma step (k : ℤ) (h : Tendsto b atTop atTop) :
    (S.step I α k).Conv (fun n => S.stepBand I (b n) k) := by
  refine ⟨h,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h.eventually (eventually_ge_atTop (nil (fun _ => k)))] with n hn
  exact (insertBand_stepBand I k hn).symm

lemma mix (hx : x.Conv X) (hy : y.Conv Y) (t : ℝ) :
    (mix t x y).Conv (fun n => mix t (X n) (Y n)) := by
  refine ⟨hx.wide,?_⟩
  simp only [(isometry_insertBand I).catMix]
  exact tendsto_const_nhds.catMix hx.tends hy.tends

lemma solve {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
    [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι] (H : Config R ι)
    {x : ι → S.Ambient I α} {X : ι → ∀ n, S.Sky (Labels (b n))}
    (h : ∀ i, (x i).Conv (X i)) (z : R) :
    (W.solve H x z).Conv (fun n => W.solve H (fun i => X i n) z) := by
  refine ⟨(h (Classical.ofNonempty)).wide,?_⟩
  simp only [(preserves_insertBand I).map_solve]
  exact W.solve_tendsto H (fun i => (h i).tends) z

end Conv

instance [IsEmpty α] : Subsingleton (S.Ambient I α) := by
  constructor
  intro x y
  obtain ⟨X,hx⟩ := x.window_exists
  obtain ⟨Y,hy⟩ := y.window_exists
  exact hx.eq hy fun _ => Subsingleton.elim ..

open EquivLike
lemma perm_exists (e : α ≃ β) :
    ∃ p : S.Ambient I α → S.Ambient I β, Isometry p ∧
      ∀ b x, p (insertBand I x) = insertBand I (x.perm (toEquiv (relabel e b))) := by
  let R (x : S.Ambient I α) (y : S.Ambient I β) :=
    ∃ b u, x = insertBand I u ∧ y = insertBand I (u.perm (toEquiv (relabel e b)))
  suffices ∃ p, Isometry p ∧ ∀ {x y}, R x y → p x = y from
    ⟨this.choose,this.choose_spec.1,fun b u => this.choose_spec.2 ⟨b,u,rfl,rfl⟩⟩
  apply extend_isometry
  · intro x
    obtain ⟨X,hx⟩ := x.window_exists
    exact mem_closure_of_tendsto hx.tends (.of_forall fun n => ⟨_,window β n,X n,rfl,rfl⟩)
  · rintro _ _ _ _ ⟨b,x,rfl,rfl⟩ ⟨c,y,rfl,rfl⟩
    obtain ⟨d,hb,hc⟩ := exists_ge_ge b c
    have hb' : b ∘ e ≤ d ∘ e := fun _ => hb _
    have hc' : c ∘ e ≤ d ∘ e := fun _ => hc _
    rw [← insertBand_expand hb, ← insertBand_expand hc, ← insertBand_expand hb',
      ← insertBand_expand hc', ← Sky.relabel_expand hb, ← Sky.relabel_expand hc,
      dist_insertBand, dist_insertBand, Sky.dist_perm]

def perm (e : α ≃ β) : S.Ambient I α → S.Ambient I β :=
  (perm_exists e).choose

lemma isometry_perm (e : α ≃ β) :
    Isometry (perm (S:=S) (I:=I) e) :=
  (perm_exists e).choose_spec.1

@[simp] lemma dist_perm (e : α ≃ β) (x y : S.Ambient I α) :
    dist (x.perm e) (y.perm e) = dist x y :=
  (isometry_perm e).dist_eq ..

lemma insertBand_perm (I : Span) (e : α ≃ β) (b : β → Band)
    (x : S.Sky (Labels (b ∘ e))) :
    insertBand I (x.perm (toEquiv (relabel e b))) = (insertBand I x).perm e :=
  ((perm_exists e).choose_spec.2 _ _).symm

lemma Conv.perm (e : α ≃ β) (b : ℕ → β → Band)
    {x : S.Ambient I α} {X : ∀ n, S.Sky (Labels (b n ∘ e))}
    (hx : x.Conv X) :
    (x.perm e).Conv (fun n => (X n).perm (toEquiv (relabel e (b n)))) := by
  constructor
  · refine bands_wide.mpr fun i => ?_
    obtain ⟨i,rfl⟩ := e.surjective i
    exact bands_wide.mp hx.wide i
  · simp only [insertBand_perm]
    exact ((isometry_perm e).continuous.tendsto _).comp hx.tends

lemma preserves_perm (e : α ≃ β) :
    W.Preserves (perm (S:=S) (I:=I) e) := by
  apply W.Preserves.of_solve (isometry_perm e).continuous
  intro _ _ _ _ _ _ _ _ _ H x z
  choose X hx using fun i => (x i).window_exists
  exact ((Conv.solve H hx z).perm e (window β)).eq
    (Conv.solve H (fun i => (hx i).perm e (window β)) z)
    fun n => (Sky.preserves_perm _).map_solve H _ z

lemma ten_exists :
    ∃ p : S.Ambient I α → S.Ambient I β → S.Ambient I (α ⊕ β), IsTensor p ∧
      ∀ b x y, p (insertBand I x) (insertBand I y) = insertBand I (Sky.pairBand b x y) := by
  let R (x : S.Ambient I α) (y : S.Ambient I β) (z : S.Ambient I (α ⊕ β)) :=
    ∃ b u v, x = insertBand I u ∧ y = insertBand I v ∧ z = insertBand I (Sky.pairBand b u v)
  suffices ∃ p, IsTensor p ∧ ∀ {x y z}, R x y z → p x y = z from
    ⟨this.choose,this.choose_spec.1,fun b u v => this.choose_spec.2 ⟨b,u,v,rfl,rfl,rfl⟩⟩
  apply extend_tensor
  · rintro ⟨x,y⟩
    obtain ⟨X,hx⟩ := x.window_exists
    obtain ⟨Y,hy⟩ := y.window_exists
    exact mem_closure_of_tendsto (hx.tends.prodMk_nhds hy.tends)
      (.of_forall fun n => ⟨_,window _ n,X n,Y n,rfl,rfl,rfl⟩)
  · rintro _ _ _ _ _ _ ⟨b,x,y,rfl,rfl,rfl⟩ ⟨c,u,v,rfl,rfl,rfl⟩
    obtain ⟨d,hb,hc⟩ := exists_ge_ge b c
    have hbl : b ∘ Sum.inl ≤ d ∘ Sum.inl := fun _ => hb _
    have hcl : c ∘ Sum.inl ≤ d ∘ Sum.inl := fun _ => hc _
    have hbr : b ∘ Sum.inr ≤ d ∘ Sum.inr := fun _ => hb _
    have hcr : c ∘ Sum.inr ≤ d ∘ Sum.inr := fun _ => hc _
    rw [← insertBand_expand hb, ← insertBand_expand hc, ← insertBand_expand hbl,
      ← insertBand_expand hcl, ← insertBand_expand hbr, ← insertBand_expand hcr,
      ← Sky.pairBand_expand hb, ← Sky.pairBand_expand hc, dist_insertBand, dist_insertBand,
      dist_insertBand, (Sky.pairBand_tensor d).dist_sq]

def ten : S.Ambient I α → S.Ambient I β → S.Ambient I (α ⊕ β) :=
  ten_exists.choose

lemma isTensor : IsTensor (ten (S:=S) (I:=I) (α:=α) (β:=β)) :=
  ten_exists.choose_spec.1

lemma dist_sq_ten (x : S.Ambient I α) (y : S.Ambient I β)
    (u : S.Ambient I α) (v : S.Ambient I β) :
    dist (x.ten y) (u.ten v)^2 = dist x u ^ 2 + dist y v ^ 2 :=
  isTensor.dist_sq ..

lemma insertBand_pairBand (I : Span) (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))) :
    insertBand I (Sky.pairBand b x y) = (insertBand I x).ten (insertBand I y) :=
  (ten_exists.choose_spec.2 b x y).symm

lemma Conv.ten (b : ℕ → α ⊕ β → Band)
    {x : S.Ambient I α} {y : S.Ambient I β}
    {X : ∀ n, S.Sky (Labels (b n ∘ Sum.inl))}
    {Y : ∀ n, S.Sky (Labels (b n ∘ Sum.inr))}
    (hx : x.Conv X) (hy : y.Conv Y) :
    (x.ten y).Conv (fun n => Sky.pairBand (b n) (X n) (Y n)) := by
  constructor
  · refine bands_wide.mpr ?_
    rintro (i|i)
    · exact bands_wide.mp hx.wide i
    · exact bands_wide.mp hy.wide i
  · simp only [insertBand_pairBand]
    exact isTensor.tendsto hx.tends hy.tends

lemma preserves_ten : W.Preserves₂ (ten (S:=S) (I:=I) (α:=α) (β:=β)) := by
  apply W.Preserves₂.of_solve isTensor.continuous
  intro _ _ _ _ _ _ _ _ _ H x y z
  choose X hx using fun i => (x i).window_exists
  choose Y hy using fun i => (y i).window_exists
  exact ((Conv.solve H hx z).ten (window _) (Conv.solve H hy z)).eq
    (Conv.solve H (fun i => (hx i).ten (window _) (hy i)) z)
    fun n => (Sky.preserves_pairBand _).map_solve H _ _ z

end Ambient

@[simp] lemma ten_step (I : Span) (k : ℤ) :
    (S.step I α k).ten (S.step I β k) = S.step I (α ⊕ β) k :=
  ((Ambient.Conv.step _ (tendsto_window α)).ten (window _) (.step _ (tendsto_window β))).eq
    (.step _ (tendsto_window _)) (fun _ => Sky.pairBand_step ..)

@[simp] lemma perm_step (I : Span) (k : ℤ) (e : α ≃ β) :
    (S.step I α k).perm e = S.step I β k :=
  ((Ambient.Conv.step _ (tendsto_window α)).perm e (window _)).eq
    (.step _ (tendsto_window _)) (fun _ => Sky.relabel_step ..)

end World

lemma Labels.relabel_const {α β : Type*} (e : α ≃ β) (d : Band) (x) (i : β) :
    relabel e (fun _ => d) x i = x (e.symm i) := by
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [relabel_apply, Equiv.symm_apply_apply]

namespace World

variable {S : World} {I : Span}
  {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]

namespace Ambient

@[simp] lemma perm_refl (x : S.Ambient I α) :
    x.perm (Equiv.refl α) = x := by
  obtain ⟨X,hx⟩ := x.window_exists
  refine (hx.perm _ (window _)).eq hx fun n => ?_
  dance
  intro a
  funext i
  exact relabel_apply (Equiv.refl α) _ _ i

lemma perm_trans (e : α ≃ β) (f : β ≃ γ) (x : S.Ambient I α) :
    x.perm (e.trans f) = (x.perm e).perm f := by
  obtain ⟨X,hx⟩ := x.window_exists
  refine (hx.perm _ (window _)).eq ((hx.perm e (window _)).perm f (window _)) fun n => ?_
  dance
  intro a
  funext i
  simp only [AddEquiv.coe_toEquiv,window,relabel_const]
  rfl

variable (x : S.Ambient I α) (y : S.Ambient I β)

lemma ten_swap :
    (x.ten y).perm (Equiv.sumComm _ _) = y.ten x := by
  obtain ⟨X,hx⟩ := x.window_exists
  obtain ⟨Y,hy⟩ := y.window_exists
  refine ((hx.ten (window _) hy).perm _ (window _)).eq (hy.ten (window _) hx) fun n => ?_
  unfold Sky.pairBand
  dance
  intro a b
  funext i
  simp only [AddEquiv.coe_toEquiv,window,relabel_const]
  cases i <;> rfl

lemma ten_assoc (z : S.Ambient I γ) :
    ((x.ten y).ten z).perm (Equiv.sumAssoc _ _ _) = x.ten (y.ten z) := by
  obtain ⟨X,hx⟩ := x.window_exists
  obtain ⟨Y,hy⟩ := y.window_exists
  obtain ⟨Z,hz⟩ := z.window_exists
  refine (((hx.ten (window _) hy).ten (window _) hz).perm _ (window _)).eq
    (hx.ten (window _) (hy.ten (window _) hz)) fun n => ?_
  unfold Sky.pairBand
  dance
  intro a b c
  funext i
  simp only [AddEquiv.coe_toEquiv,window,relabel_const]
  rcases i with _|(_|_) <;> rfl

lemma perm_sumCongr (e : α ≃ γ) (f : β ≃ δ) :
    (x.ten y).perm (e.sumCongr f) = (x.perm e).ten (y.perm f) := by
  obtain ⟨X,hx⟩ := x.window_exists
  obtain ⟨Y,hy⟩ := y.window_exists
  refine ((hx.ten (window _) hy).perm _ (window _)).eq
    ((hx.perm e (window _)).ten (window _) (hy.perm f (window _))) fun n => ?_
  unfold Sky.pairBand
  dance
  intro a b
  funext i
  simp only [AddEquiv.coe_toEquiv,window,relabel_const]
  cases i with
  | inl i => exact (relabel_const e _ _ i).symm
  | inr i => exact (relabel_const f _ _ i).symm

@[simp] lemma ten_empty_left [IsEmpty α] :
    (x.ten y).perm (Equiv.emptySum _ _) = y := by
  obtain ⟨X,hx⟩ := x.window_exists
  obtain ⟨Y,hy⟩ := y.window_exists
  refine ((hx.ten (window _) hy).perm _ (window _)).eq hy fun n => ?_
  let : Unique (Labels (window α n)) := ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  refine Eq.trans ?_ (Sky.ten_unique_left (X n) (Y n))
  unfold Sky.pairBand
  dance
  intro a b
  funext i
  simp only [AddEquiv.coe_toEquiv,window,relabel_const]
  rfl

@[simp] lemma ten_empty_right [IsEmpty β] :
    (x.ten y).perm (Equiv.sumEmpty _ _) = x := by
  have : Equiv.sumEmpty α β = (Equiv.sumComm _ _).trans (Equiv.emptySum _ _) := by
    refine Equiv.ext ?_
    rintro (i|i)
    · rfl
    · exact isEmptyElim i
  rw [this, perm_trans, ten_swap, ten_empty_left]

@[simp] lemma dist_ten_left (y' : S.Ambient I β) :
    dist (x.ten y) (x.ten y') = dist y y' :=
  (isTensor.isometry_right x).dist_eq ..

@[simp] lemma dist_ten_right (x' : S.Ambient I α) :
    dist (x.ten y) (x'.ten y) = dist x x' :=
  (isTensor.isometry_left y).dist_eq ..

lemma ten_eq_ten {x x' : S.Ambient I α} {y y' : S.Ambient I β} :
    x.ten y = x'.ten y' ↔ x = x' ∧ y = y' :=
  ⟨isTensor.injective, by rintro ⟨rfl,rfl⟩; rfl⟩

variable {x y}

lemma perm_inj (e : α ≃ β) {x' : S.Ambient I α} :
    x.perm e = x'.perm e ↔ x = x' :=
  (isometry_perm e).injective.eq_iff

lemma dist_congr (e : α ≃ β) {x' : S.Ambient I α} {y' : S.Ambient I β}
    (h : x.perm e = y) (h' : x'.perm e = y') : dist x x' = dist y y' := by
  rw [← h, ← h', dist_perm]

@[simp] lemma perm_symm_perm (e : α ≃ β) (x : S.Ambient I α) :
    (x.perm e).perm e.symm = x := by simp [← perm_trans]

@[simp] lemma perm_perm_symm (e : α ≃ β) (y : S.Ambient I β) :
    (y.perm e.symm).perm e = y := by simp [← perm_trans]

lemma perm_eq_iff (e : α ≃ β) (x : S.Ambient I α) (y : S.Ambient I β) :
    x.perm e = y ↔ x = y.perm e.symm := by constructor <;> rintro rfl <;> simp

lemma perm_mix (e : α ≃ β) (t : ℝ) (x x' : S.Ambient I α) :
    (mix t x x').perm e = mix t (x.perm e) (x'.perm e) :=
  (isometry_perm e).catMix ..

lemma ten_mix (t : ℝ) (x x' : S.Ambient I α) (y y' : S.Ambient I β) :
    (mix t x x').ten (mix t y y') = mix t (x.ten y) (x'.ten y') :=
  isTensor.map_mix ..

end Ambient

def ambientUnit (S : World) (I : Span) : S.Ambient I Empty := Classical.ofNonempty

def ambientSystem (S : World) (I : Span) : Dance.System Dance.axes where
  Pt a := S.Ambient I a.X
  unit := S.ambientUnit I
  put := Ambient.perm
  ten := Ambient.ten
  put_id := Ambient.perm_refl
  put_put _ _ _ := (Ambient.perm_trans ..).symm
  natural _ _ _ _ := Ambient.perm_sumCongr ..
  assoc := Ambient.ten_assoc
  swap := Ambient.ten_swap
  left x := Ambient.ten_empty_left _ x

instance : Dance.Chart (S.Ambient I α) (S.ambientSystem I) ⟨α⟩ where
  check := rfl

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
