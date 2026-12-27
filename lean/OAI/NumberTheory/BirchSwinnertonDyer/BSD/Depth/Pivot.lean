module
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Comparison with a smoothing operator

Abstract sequential comparison used for both paired pivots and
projector-detection. In an abelian category with exact sequential
colimits, suppose `X₀ → X₁ → ⋯` has compatible endomorphisms
`pₙ : Xₙ → Xₙ` such that the `pₙ - 1` lower levels. Then the square with
vertical maps from the initial level into the colimit and horizontal maps
the `p`s is bicartesian. Thus the vertical maps induce isomorphisms on
kernels and cokernels of the `p`s.

We apply this to the comparison of a pivot at a particular speed
with its action on the growth realization: `Acts.pivotSquare`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Depth

variable {C : Type*} [Category* C]

/-- A lowering correction factors compatibly through the smaller stage. -/
lemma bicartesian_of_lowering [Preadditive C] {X Y : C} {f : X ⟶ Y}
    {p : X ⟶ X} {q : Y ⟶ Y} (σ : Y ⟶ X)
    (hp : f ≫ σ = p - 𝟙 _) (hq : σ ≫ f = q - 𝟙 _) :
    BicartesianSq p f f q := by
  have cp := (sub_eq_iff_eq_add.mp hp.symm)
  have cq := (sub_eq_iff_eq_add.mp hq.symm)
  have hw : p ≫ f = f ≫ q := by
    rw [cp, cq, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      Category.id_comp, Category.comp_id]
  apply BicartesianSq.of_isPullback_isPushout
  · have hf (s : PullbackCone f q) : (s.fst - s.snd ≫ σ) ≫ f = s.snd := by
      rw [Preadditive.sub_comp, s.condition, Category.assoc, hq, Preadditive.comp_sub,
          Category.comp_id, sub_sub_cancel]
    have hp' {T : C} (m : T ⟶ X) : m ≫ p = (m ≫ f) ≫ σ + m := by
      rw [cp, Preadditive.comp_add, Category.comp_id, Category.assoc]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw (fun s => s.fst - s.snd ≫ σ)
      ?_ hf ?_)
    · intro s
      rw [hp', hf, add_sub_cancel]
    · intro s m h₁ h₂
      rw [← h₁, hp', h₂, add_sub_cancel_left]
  · have hf (s : PushoutCocone p f) : f ≫ (s.inr - σ ≫ s.inl) = s.inl := by
      rw [Preadditive.comp_sub, ← s.condition, ← Category.assoc, hp, Preadditive.sub_comp,
          Category.id_comp, sub_sub_cancel]
    have hq' {T : C} (m : Y ⟶ T) : q ≫ m = σ ≫ f ≫ m + m := by
      rw [cq, Preadditive.add_comp, Category.id_comp, Category.assoc]
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw (fun s => s.inr - σ ≫ s.inl)
      hf ?_ ?_)
    · intro s
      rw [hq', hf, add_sub_cancel]
    · intro s m h₁ h₂
      rw [← h₂, hq', h₁, add_sub_cancel_left]

section

variable {J : Type*} [Category* J] [HasColimitsOfShape J C]

private lemma colim_comm {X Y : J ⥤ C} (f : X ⟶ Y)
    {x : Cocone X} {y : Cocone Y} (hx : IsColimit x) (hy : IsColimit y)
    {φ : x.pt ⟶ y.pt}
    (w : ∀ i, x.ι.app i ≫ φ = f.app i ≫ y.ι.app i) :
    colim.map f ≫ (colimit.isoColimitCocone ⟨_, hy⟩).hom =
      (colimit.isoColimitCocone ⟨_, hx⟩).hom ≫ φ := by
  change colim.map f ≫ colimit.desc _ y = colimit.desc _ x ≫ φ
  refine colimit.hom_ext fun i => ?_
  erw [colimit.ι_map_assoc, colimit.ι_desc, colimit.ι_desc_assoc, w]

/-- Exact colimits preserve pointwise bicartesian squares. -/
lemma bicartesian_colimit [HasExactColimitsOfShape J C] {X Y Z W : J ⥤ C}
    (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) (k : Z ⟶ W)
    (hSq : ∀ i, BicartesianSq (f.app i) (g.app i) (h.app i) (k.app i))
    {x : Cocone X} {y : Cocone Y} {z : Cocone Z} {w : Cocone W}
    (hx : IsColimit x) (hy : IsColimit y) (hz : IsColimit z) (hw : IsColimit w)
    {f' : x.pt ⟶ y.pt} {g' : x.pt ⟶ z.pt} {h' : y.pt ⟶ w.pt} {k' : z.pt ⟶ w.pt}
    (wf : ∀ i, x.ι.app i ≫ f' = f.app i ≫ y.ι.app i)
    (wg : ∀ i, x.ι.app i ≫ g' = g.app i ≫ z.ι.app i)
    (wh : ∀ i, y.ι.app i ≫ h' = h.app i ≫ w.ι.app i)
    (wk : ∀ i, z.ι.app i ≫ k' = k.app i ≫ w.ι.app i) :
    BicartesianSq f' g' h' k' := by
  have ef := colim_comm f hx hy wf
  have eg := colim_comm g hx hz wg
  have eh := colim_comm h hy hw wh
  have ek := colim_comm k hz hw wk
  apply BicartesianSq.of_isPullback_isPushout
  · have H : IsPullback f g h k :=
      .of_forall_isPullback_app fun i => (hSq i).toIsPullback
    exact (H.map colim).of_iso _ _ _ _ ef eg eh ek
  · have H : IsPushout f g h k :=
      .of_forall_isPushout_app fun i => (hSq i).toIsPushout
    exact (H.map colim).of_iso _ _ _ _ ef eg eh ek

end

variable {X : ℕ ⥤ C}

/-- Bicartesian comparison from stage zero by checking successor steps. -/
lemma bicartesian_of_steps [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    {c : Cocone X} (hc : IsColimit c)
    (p : ∀ n, X.obj n ⟶ X.obj n) {q : c.pt ⟶ c.pt}
    (w : ∀ n, c.ι.app n ≫ q = p n ≫ c.ι.app n)
    (h : ∀ n, BicartesianSq (p n) (X.map (homOfLE (Nat.le_succ n)))
                            (X.map (homOfLE (Nat.le_succ n))) (p (n+1))) :
    BicartesianSq (p 0) (c.ι.app 0) (c.ι.app 0) q := by
  have sq {m n : ℕ} (e : m ≤ n) :
      BicartesianSq (p m) (X.map (homOfLE e)) (X.map (homOfLE e)) (p n) := by
    induction n,e using Nat.le_induction with
    | base =>
      erw [X.map_id m]
      exact .of_isPullback_isPushout (.of_vert_isIso ⟨by simp⟩) (.of_vert_isIso ⟨by simp⟩)
    | succ n e ih =>
      rw [show homOfLE (e.trans (Nat.le_succ n)) = homOfLE e ≫ homOfLE (Nat.le_succ n)
          from Subsingleton.elim .., X.map_comp]
      exact .of_isPullback_isPushout
        (ih.toIsPullback.paste_vert (h n).toIsPullback)
        (ih.toIsPushout.paste_vert (h n).toIsPushout)
  let k : X ⟶ X := ⟨p, fun _ _ e => (sq (leOfHom e)).w.symm⟩
  let g : (Functor.const ℕ).obj (X.obj 0) ⟶ X :=
    ⟨fun n => X.map (homOfLE (Nat.zero_le n)), by
      intro m n e
      erw [Functor.const_obj_map, Category.id_comp, ← X.map_comp]
      rfl⟩
  have wg (i : ℕ) :
      (constCocone ℕ (X.obj 0)).ι.app i ≫ c.ι.app 0 = g.app i ≫ c.ι.app i := by
    change 𝟙 (X.obj 0) ≫ _ = _
    rw [Category.id_comp]
    exact (c.w (homOfLE (Nat.zero_le i))).symm
  have := IsFiltered.isConnected (C := ℕ)
  exact bicartesian_colimit ((Functor.const ℕ).map (p 0)) g g k (fun i => sq _)
    (isColimitConstCocone ..) (isColimitConstCocone ..) hc hc
    (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm) wg wg w

/-- Bicartesian comparison from stage zero when the correction lowers. -/
lemma bicartesian_of_smoothed [Preadditive C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C]
    {c : Cocone X} (hc : IsColimit c)
    (p : ∀ n, X.obj n ⟶ X.obj n) {q : c.pt ⟶ c.pt}
    (w : ∀ n, c.ι.app n ≫ q = p n ≫ c.ι.app n)
    (h : ∀ n, ∃ σ : X.obj (n+1) ⟶ X.obj n,
      X.map (homOfLE (Nat.le_succ n)) ≫ σ = p n - 𝟙 _ ∧
      σ ≫ X.map (homOfLE (Nat.le_succ n)) = p (n+1) - 𝟙 _) :
    BicartesianSq (p 0) (c.ι.app 0) (c.ι.app 0) q :=
  bicartesian_of_steps hc p w fun n => by
    obtain ⟨σ, hσ, hσ'⟩ := h n
    exact bicartesian_of_lowering σ hσ hσ'

end BSD.Depth


open BSD.P3.Vol

namespace BSD.Depth

/-! ## A cofinal geometric schedule of speeds -/

namespace Speed

instance : OrderTopology Speed :=
  inferInstanceAs (OrderTopology (Set.Ioi (0:ℝ)))

def climb (s c : Speed) : ℕ → Speed
  | 0 => s
  | n+1 => climb s c n * c

lemma climb_mono (s : Speed) {c : Speed} (hc : 1 < c) : Monotone (s.climb c) :=
  monotone_nat_of_le_succ fun n => by
    rw [climb]
    exact le_mul_of_one_le_right' hc.le

lemma val_climb (s c : Speed) (n : ℕ) :
    (s.climb c n : ℝ) = (s:ℝ) * (c:ℝ)^n := by
  induction n with
  | zero => simp [climb]
  | succ n ih =>
    rw [climb, pow_succ, ← mul_assoc, ← ih]
    rfl

def schedule (s : Speed) {c : Speed} (hc : 1 < c) : ℕ ⥤ Speed :=
  (s.climb_mono hc).functor

instance (s : Speed) {c : Speed} (hc : 1 < c) : (s.schedule hc).Final := by
  refine ((s.climb_mono hc).final_functor_iff).mpr fun t => ?_
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((t:ℝ)/(s:ℝ)) (show 1 < (c:ℝ) from hc)
  refine ⟨n, ?_⟩
  change (t:ℝ) ≤ _
  rw [val_climb]
  exact ((div_lt_iff₀' s.pos).mp hn).le

end Speed

/-! ## Strict margin on speeds -/

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X Y Z : EntCat C} {s t u : Speed} {f f' : X ⟶ Y}

/-- The propagator delay suffices for action from one speed to another,
with positive slack (on objects of nonnegative depth). -/
structure SpeedSlack (f : X ⟶ Y) (s t : Speed) : Prop where
  source : X.seq.toShape.Nonneg
  target : Y.seq.toShape.Nonneg
  bound : ∃ a, Delayed a f ∧ s * Real.exp (-a/2) < (t:ℝ)

lemma Delayed.slack {a : ℝ} (hf : Delayed a f)
    (hX : X.seq.toShape.Nonneg) (hY : Y.seq.toShape.Nonneg)
    (hst : s * Real.exp (-a/2) < (t:ℝ)) : SpeedSlack f s t :=
  ⟨hX, hY, _, hf, hst⟩

lemma Delayed.slack_same {a : ℝ} (hf : Delayed a f)
    (hX : X.seq.toShape.Nonneg) (hY : Y.seq.toShape.Nonneg)
    (ha : 0 < a) (s : Speed) : SpeedSlack f s s :=
  hf.slack hX hY (mul_lt_of_lt_one_right s.pos (Real.exp_lt_one_iff.mpr (by linarith)))

namespace SpeedSlack

lemma decays (h : SpeedSlack f s t) :
    EDecays f.mat (X.seq.level s) (Y.seq.level t) := by
  obtain ⟨_, hf, ha⟩ := h.bound
  exact hf.decays h.source h.target ha

lemma mono {s' t' : Speed} (h : SpeedSlack f s t) (hs : s' ≤ s) (ht : t ≤ t') :
    SpeedSlack f s' t' := by
  obtain ⟨_, hf, ha⟩ := h.bound
  exact hf.slack h.source h.target
    ((mul_le_mul_of_nonneg_right (show (s':ℝ) ≤ _ from hs) (Real.exp_pos _).le).trans_lt
      (ha.trans_le ht))

lemma climb (h : SpeedSlack f s t) (c : Speed) (n : ℕ) :
    SpeedSlack f (s.climb c n) (t.climb c n) := by
  obtain ⟨_, hf, ha⟩ := h.bound
  refine hf.slack h.source h.target ?_
  rw [Speed.val_climb, Speed.val_climb, mul_right_comm]
  exact mul_lt_mul_of_pos_right ha (pow_pos c.pos _)

open Filter Topology in
lemma eventually_lowers (h : SpeedSlack f s t) :
    ∀ᶠ c in 𝓝[>] (1 : Speed),
      ∀ n, SpeedSlack f (s.climb c (n+1)) (t.climb c n) := by
  obtain ⟨a, hf, ha⟩ := h.bound
  have hne : ∀ᶠ c : Speed in 𝓝 (1 : Speed),
      s * Real.exp (-a/2) * (c:ℝ) < (t:ℝ) :=
    (continuous_const.mul continuous_subtype_val).continuousAt.eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with c hc n
  refine hf.slack h.source h.target ?_
  rw [Speed.val_climb, Speed.val_climb, mul_right_comm, pow_succ', ← mul_assoc]
  exact mul_lt_mul_of_pos_right hc (pow_pos c.pos _)

lemma zero (hX : X.seq.toShape.Nonneg) (hY : Y.seq.toShape.Nonneg) :
    SpeedSlack (0 : X ⟶ Y) s t := by
  obtain ⟨b,hb⟩ := (Real.tendsto_exp_atBot.eventually
    (gt_mem_nhds (div_pos t.pos s.pos))).exists
  refine (Delayed.zero (a := -(b*2))).slack hX hY ?_
  rw [neg_neg, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (lt_div_iff₀' s.pos).mp hb

lemma neg (h : SpeedSlack f s t) : SpeedSlack (-f) s t := by
  obtain ⟨_, hf, ha⟩ := h.bound
  exact hf.neg.slack h.source h.target ha

lemma add (h : SpeedSlack f s t) (h' : SpeedSlack f' s t) : SpeedSlack (f + f') s t := by
  obtain ⟨a, hf, ha⟩ := h.bound
  obtain ⟨a', hf', ha'⟩ := h'.bound
  rcases le_total a a' with he|he
  · exact (hf.add (hf'.mono he)).slack h.source h.target ha
  · exact ((hf.mono he).add hf').slack h.source h.target ha'

lemma sub (h : SpeedSlack f s t) (h' : SpeedSlack f' s t) : SpeedSlack (f - f') s t := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma comp {g : Y ⟶ Z} (h : SpeedSlack f s t) (k : SpeedSlack g t u) :
    SpeedSlack (f ≫ g) s u := by
  obtain ⟨a, hf, ha⟩ := h.bound
  obtain ⟨b, hg, hb⟩ := k.bound
  refine (hf.comp hg).slack h.source k.target ?_
  rw [neg_add, add_div, Real.exp_add, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right ha (Real.exp_pos _)).trans hb

lemma positive (h : SpeedSlack f s s) :
    ∃ a > 0, Delayed a f := by
  obtain ⟨a, hf, ha⟩ := h.bound
  refine ⟨a, ?_, hf⟩
  have : -a/2 < 0 := Real.exp_lt_one_iff.mp ((mul_lt_iff_lt_one_right s.pos).mp ha)
  linarith

lemma other (h : SpeedSlack f s s) (t : Speed) :
    SpeedSlack f t t := by
  obtain ⟨_, ha, hf⟩ := h.positive
  exact hf.slack_same h.source h.target ha t

end SpeedSlack

variable [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]

abbrev SpeedSlack.operator (h : SpeedSlack f s t) : stage X ⟶ stage Y :=
  h.decays.operator

lemma SpeedSlack.acts (h : SpeedSlack f s t) : Acts f s t h.operator :=
  h.decays.acts

variable {D : Type*} [Category* D] [HasColimitsOfShape Speed D]
    (F : Entire C ⥤ D)

/-- The schedule computes the growth colimit. -/
def scheduleColimit (X : EntCat C) (s : Speed) {c : Speed} (hc : 1 < c) :
    IsColimit ((growthCocone F X).whisker (s.schedule hc)) :=
  (Functor.Final.isColimitWhiskerEquiv (s.schedule hc) _).symm (growthColimit F X)

variable [Preadditive D] [F.Additive] [HasColimitsOfShape ℕ D] [HasExactColimitsOfShape ℕ D]

open Filter Topology in
/-- A pivot, the identity plus a positively delayed correction: comparison
of its level action with its action in the growth realization. -/
theorem Acts.pivotSquare {p : X ⟶ X} {p' : stage X ⟶ stage X}
    (ha : Acts p s s p') (hp : SpeedSlack (p - 𝟙 _) s s) :
    BicartesianSq (F.map p') (growthι F X s) (growthι F X s) ((growth F).map p) := by
  obtain ⟨c,hc,hl⟩ := (eventually_mem_nhdsWithin.and hp.eventually_lowers).exists
  change 1 < c at hc
  let b (n : ℕ) := (hp.climb c n).operator + 𝟙 _
  have hb (n : ℕ) : Acts p (s.climb c n) (s.climb c n) (b n) := by
    have h := (hp.climb c n).acts.add Acts.id
    rw [sub_add_cancel] at h
    exact h
  rw [ha.unique (hb 0)]
  refine bicartesian_of_smoothed (scheduleColimit F X s hc) (fun n => F.map (b n))
    (q := (growth F).map p) (fun n => (hb n).naturality F) (fun n => ?_)
  have e := s.climb_mono hc (Nat.le_succ n)
  refine ⟨F.map (hl n).operator, ?_, ?_⟩
  · change F.map (raise X e) ≫ F.map (hl n).operator = F.map (b n) - 𝟙 (F.obj (stage X))
    rw [← F.map_comp, ((hl n).acts.pre e).unique ((hb n).sub .id), F.map_sub, F.map_id]
  · change F.map (hl n).operator ≫ F.map (raise X e) = F.map (b (n+1)) - 𝟙 (F.obj (stage X))
    rw [← F.map_comp, ((hl n).acts.post e).unique ((hb (n+1)).sub .id), F.map_sub, F.map_id]

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
