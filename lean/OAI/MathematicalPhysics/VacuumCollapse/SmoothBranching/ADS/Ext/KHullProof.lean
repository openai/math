module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Closure and normality results for hulls
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

-- For internal theorems, allow the full context of dependencies on
-- contracts and of instances.

set_option linter.unusedSectionVars false

noncomputable section

namespace HullImpl
open ZoomCalc Hull Filter

variable [Zoom] [GenericTheory] [IntegrationTheory] [ArcTheory]
variable {β γ X R Y S : Type} [Prices X] [Reps X R] [Prices Y] [Reps Y S]
  {P : (β → X → KC) → Prop} {f g : β → X → KC}
variable {I J : Type} [Reps I J] {μ : MeasureZ I} {F : I → β → X → KC}

theorem liftsOn_at (h : Joint μ F) (b : β) (x : X) :
    LiftsOn (fun i => F i b x) μ.set :=
  (h b).comp (.pair .id (.const _)) fun _ hi => ⟨hi, trivial⟩

theorem normalOn_add {T U : (β → X → KC) → γ → Y → KC}
    (t : NormalOn P T) (u : NormalOn P U) :
    NormalOn P (fun f => T f + U f) where
  good h b := .add (t.good h b) (u.good h b)
  map_zero h := by rw [t.map_zero h, u.map_zero h, add_zero]
  map_add h k e := by rw [t.map_add h k e, u.map_add h k e, add_add_add_comm]
  map_smul z h e := by rw [t.map_smul z h e, u.map_smul z h e, smul_add]
  map_lim hh h e b p q := by
    refine ((t.map_lim hh h e b p q).and (u.map_lim hh h e b p q)).mono ?_
    intro i hi x hx
    simp only [Pi.add_apply]
    rw [add_sub_add_comm]
    exact (hi.1 x hx).add (hi.2 x hx)
  map_bary hh h e := by
    obtain ⟨l,m⟩ := t.map_bary hh h e
    obtain ⟨l',m'⟩ := u.map_bary hh h e
    refine ⟨fun b => .add (l b) (l' b), ?_⟩
    rw [m, m']
    funext b x
    exact (integralZ_add ..).symm

variable [AddCommGroup X] [Module K X] [Arcs X] [Cart X]
  [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable [AddCommGroup Y] [Module K Y] [Arcs Y] [Cart Y]
  [AddCommGroup S] [Module ℝ S] [RepsCart Y S]

/-! ## Stable predicates -/

theorem good_bary [μ.Finite] (h : Joint μ F) :
    Good (bary μ F) := by
  intro b
  apply LiftsOn.integralZ_finite
  exact (h b).comp (.pair (.snd .id) (.fst .id)) fun _ hz => ⟨hz.2,trivial⟩

theorem stable_good : Stable (Good (β:=β) (X:=X)) where
  good h := h
  zero _ := .const _
  add h k b := .add (h b) (k b)
  smul _ h b := .mul (.const _) (h b)
  limNet hh h b := by
    refine .of_price fun q => .limit fun p => ?_
    obtain ⟨n,e⟩ := (hh b p q).exists
    exact ⟨_, (h n b).mono (Set.subset_univ _), fun _ hx => e _ hx.2⟩
  integral h _ := good_bary h

theorem loc_lim {A : Type} {l : Filter A} {G : A → β → X → KC}
    (hh : LocLimAt l G f) (b : β) (x : X) (p : ℝ) :
    ∀ᶠ n in l, Price p (G n b x - f b x) := by
  obtain ⟨q,hq⟩ := exists_price x
  exact (hh b p q).mono fun _ h => h x hq

theorem stable_zeroAt (b : β) (x : X) :
    Stable (fun f => Good f ∧ f b x = 0) where
  good h := h.1
  zero := ⟨stable_good.zero,rfl⟩
  add h k := ⟨stable_good.add h.1 k.1, by rw [Pi.add_apply, Pi.add_apply, h.2, k.2, add_zero]⟩
  smul _ h :=
    ⟨stable_good.smul _ h.1, by rw [Pi.smul_apply, Pi.smul_apply, h.2, smul_zero]⟩
  limNet hh h := by
    refine ⟨stable_good.limNet hh (fun n => (h n).1), zero_of_price fun p => ?_⟩
    obtain ⟨n,e⟩ := (loc_lim hh b x p).exists
    simpa only [(h n).2, sub_zero] using e.sub_symm
  integral hh h :=
    ⟨good_bary hh, (integralZ_congr' (fun i hi => (h i hi).2)).trans (integralZ_zero _)⟩

theorem stable_eqAt (b : β) (x : X) (b' : β) (x' : X) :
    Stable (fun f => Good f ∧ f b x = f b' x') where
  good h := h.1
  zero := ⟨stable_good.zero,rfl⟩
  add h k := ⟨stable_good.add h.1 k.1, congrArg₂ (· + ·) h.2 k.2⟩
  smul z h := ⟨stable_good.smul _ h.1, congrArg (z * ·) h.2⟩
  limNet hh h := by
    refine ⟨stable_good.limNet hh (fun n => (h n).1), sub_eq_zero.mp (zero_of_price fun p => ?_)⟩
    obtain ⟨n,e,e'⟩ := ((loc_lim hh b x p).and (loc_lim hh b' x' p)).exists
    simpa only [(h n).2, sub_add_sub_cancel] using e.sub_symm.add e'
  integral hh h := ⟨good_bary hh, integralZ_congr' (fun i hi => (h i hi).2)⟩

theorem stable_eq_zero : Stable (fun f : β → X → KC => f = 0) := by
  have h : Stable (fun f : β → X → KC => Good f ∧ ∀ b x, f b x = 0) :=
    stable_good.forall_of_and fun b => stable_good.forall_of_and (stable_zeroAt b)
  refine h.congr fun f => ⟨fun h => funext fun b => funext (h.2 b), ?_⟩
  rintro rfl
  exact ⟨stable_good.zero, fun _ _ => rfl⟩

-- We don't need arc regularity of the sampling path. For the barycentre
-- this is thanks to the pointwise arc principle. For general limits one
-- must take care to be able to extract a sequence: we use local uniformity
-- in x and only work at a single parameter value here.

theorem stable_arc (b : β) (u : K → X) :
    Stable (fun f => Good f ∧ Arc (fun t => f b (u t))) where
  good h := h.1
  zero := ⟨stable_good.zero,.const _⟩
  add h k := ⟨stable_good.add h.1 k.1, h.2.add k.2⟩
  smul _ h := ⟨stable_good.smul _ h.1, .mul (.const _) h.2⟩
  limNet hh h := by
    refine ⟨stable_good.limNet hh (fun i => (h i).1), ?_⟩
    choose i hi using fun n : ℕ => (hh b n (-n)).exists
    refine arc_of_convs (fun n => (h (i n)).2) fun t _ p => ?_
    obtain ⟨q,hq⟩ := exists_price (u t)
    obtain ⟨n,hn⟩ := exists_nat_gt (max p (-q))
    refine (eventually_ge_atTop n).mono fun m him => ?_
    obtain ⟨hp,hq'⟩ := max_le_iff.mp (hn.le.trans (Nat.cast_le.mpr him))
    exact (hi m (u t) (hq.mono (neg_le.mp hq'))).mono hp
  integral hh h := ⟨good_bary hh,
    arc_integralZ_finite (fun i hi => (h i hi).2) (fun _ _ => liftsOn_at hh _ _)⟩

theorem stable_uniform (w : ℝ) :
    Stable (fun f : β → X → KC => ∀ b, UniformZ w (f b)) := by
  have h : Stable (fun f : β → X → KC => Good f ∧ ∀ b x, Hol (f b) (disc w x)) := by
    iterate 5
      apply stable_good.forall_of_and
      intro
    exact stable_arc _ _
  exact h.congr fun _ => ⟨fun h b => ⟨h.1 b, h.2 b⟩,
    fun h => ⟨fun b => (h b).lifts, fun b => (h b).hol⟩⟩

/-! ## Kernel operations -/

theorem compact_price (q : ℝ) :
    ∃ s : Set X, CompactZ s ∧ ∀ x, Price q x → x ∈ s := by
  let r := mon (q - 1)
  refine ⟨_, (boxZ (Cart.const (-r)) (Cart.const r)).compact_set, fun x hx i => ?_⟩
  rw [Cart.coord_const, Cart.coord_const]
  have h : Price q (Cart.coord x i) := Cart.price_iff.mp hx i
  exact Set.Icc_subset_uIcc (abs_le.mp (h.high (sub_lt_self q one_pos)).abs_lt_mon.le)

theorem mul_integralZ (z : KC) (f : I → KC) :
    z * integralZ μ f = ∫ᶻ i, z * f i ∂μ :=
  map_integralZ μ f (LinearMap.mul K KC z)

theorem normal_kernel (μ : MeasureZ I) [μ.Finite] (i : γ → β)
    {k : γ → Y → I → KC} {u : γ → Y → I → X}
    (hk : ∀ c, LiftsOn (fun p => k c p.1 p.2) (Set.univ ×ˢ μ.set))
    (hu : ∀ c, LiftsOn (fun p => u c p.1 p.2) (Set.univ ×ˢ μ.set)) :
    IsNormal (fun f c y => ∫ᶻ t, k c y t * f (i c) (u c y t) ∂μ) where
  good h c := .integralZ_finite ((hk c).mul ((hu c).post (h (i c))))
  map_zero _ := by funext c y; simp only [Pi.zero_apply, mul_zero, integralZ_zero]
  map_add _ _ _ := by funext c y; simp only [Pi.add_apply, mul_add, integralZ_add]
  map_smul z _ _ := by
    funext c y
    simp only [Pi.smul_apply, smul_eq_mul, mul_integralZ]
    exact integralZ_congr' fun _ _ => mul_left_comm _ z _
  map_lim hh h e c p q := by
    obtain ⟨s,cs,hs⟩ := compact_price (X:=Y) q
    have he : s ×ˢ μ.set ⊆ Set.univ ×ˢ μ.set := fun _ hz => ⟨trivial,hz.2⟩
    obtain ⟨a,ha⟩ := (cs.prod μ.compact_set).exists_price_image ((hk c).mono he)
    obtain ⟨b,hb⟩ := (cs.prod μ.compact_set).exists_price_image ((hu c).mono he)
    obtain ⟨d,hd⟩ := exists_price μ.mass
    refine (hh (i c) (p - d - a) b).mono fun n hn y hy => ?_
    have lk : LiftsOn (k c y) μ.set :=
      (hk c).comp (.pair (.const y) .id) fun _ ht => ⟨trivial,ht⟩
    have lu : LiftsOn (u c y) μ.set :=
      (hu c).comp (.pair (.const y) .id) fun _ ht => ⟨trivial,ht⟩
    rw [← integralZ_sub, show p = d + (p-d) by abel]
    apply price_integralZ_finite hd
      ((lk.mul (lu.post (h n _))).sub (lk.mul (lu.post (e _))))
    intro t ht
    have hy' : (y,t) ∈ s ×ˢ μ.set := ⟨hs _ hy, ht⟩
    rw [← mul_sub, show p-d = a + (p-d-a) by abel]
    exact (ha _ hy').mul (hn _ (hb _ hy'))
  map_bary := by
    intro A B _ ν _ F hh _ _
    have l (c : γ) :
        LiftsOn (Function.uncurry fun z : A × Y => fun t =>
          k c z.2 t * F z.1 (i c) (u c z.2 t)) ((ν.set ×ˢ Set.univ) ×ˢ μ.set) :=
      .mul
        ((hk c).comp (.pair (.snd (.fst .id)) (.snd .id)) fun _ hz => ⟨trivial,hz.2⟩)
        ((hh (i c)).comp (.pair (.fst (.fst .id))
          ((hu c).comp (.pair (.snd (.fst .id)) (.snd .id)) fun _ hz => ⟨trivial,hz.2⟩))
          fun _ hz => ⟨hz.1.1,trivial⟩)
    refine ⟨fun c => (l c).integralZ_finite, ?_⟩
    funext c y
    simp only [bary, mul_integralZ]
    exact integralZ_swap_finite ((l c).comp
      (.pair (.pair (.snd .id) (.const y)) (.fst .id)) fun _ hz => ⟨⟨hz.2,trivial⟩,hz.1⟩)

theorem normal_mul (h : Good g) : IsNormal (fun f => g * f) := by
  have H := normal_kernel (unitZ : MeasureZ K) (id : β → β)
    (k:=fun b x _ => g b x) (u:=fun _ x _ => x)
    (fun b => .post (.fst .id) (h b)) (fun _ => .fst .id)
  exact H.congr fun _ _ => funext fun _ => funext fun _ => unitZ_const _

theorem normal_pull (i : γ → β) {u : γ → Y → X} (hu : ∀ c, Lifts (u c)) :
    IsNormal (fun f c y => f (i c) (u c y)) := by
  have H := normal_kernel (unitZ : MeasureZ K) i
    (k:=fun _ _ _ => 1) (u:=fun c y _ => u c y)
    (fun _ => .const _) (fun c => .post (.fst .id) (hu c))
  simpa only [one_mul, unitZ_const] using H

theorem normal_integral (ν : MeasureZ Y) [ν.Finite] :
    IsNormal (fun f b x => ∫ᶻ y, f (b : β) ((x : X), y) ∂ν) := by
  have H := normal_kernel ν (id : β → β)
    (k:=fun _ _ _ => 1) (u:=fun _ x y => ((x : X),y))
    (fun _ => .const _) (fun _ => .id)
  simp only [one_mul] at H
  exact H

/-! ## Local normality -/

theorem normalOn_local {T : (β → X → KC) → γ → Y → KC}
    (h : ∀ c r, ∃ U : (β → X → KC) → γ → Y → KC, NormalOn P U ∧
      ∀ f, P f → ∀ y, Price r y → T f c y = U f c y) :
    NormalOn P T where
  good hf c := by
    refine .of_price fun r => ?_
    obtain ⟨U,n,m⟩ := h c r
    exact ((n.good hf c).mono (Set.subset_univ _)).congr fun _ hy => (m _ hf _ hy.2).symm
  map_zero hf := by
    funext c y
    obtain ⟨r,hy⟩ := exists_price y
    obtain ⟨U,n,m⟩ := h c r
    rw [m _ hf y hy, n.map_zero hf]
  map_add hf hg e := by
    funext c y
    obtain ⟨r,hy⟩ := exists_price y
    obtain ⟨U,n,m⟩ := h c r
    rw [Pi.add_apply, Pi.add_apply, m _ hf y hy, m _ hg y hy, m _ e y hy, n.map_add hf hg e]
    rfl
  map_smul z hf e := by
    funext c y
    obtain ⟨r,hy⟩ := exists_price y
    obtain ⟨U,n,m⟩ := h c r
    rw [Pi.smul_apply, Pi.smul_apply, m _ hf y hy, m _ e y hy, n.map_smul z hf e]
    rfl
  map_lim hh hf e c p q := by
    obtain ⟨U,n,m⟩ := h c q
    refine (n.map_lim hh hf e c p q).mono fun i hi y hy => ?_
    beta_reduce
    rw [m _ (hf i) y hy, m _ e y hy]
    exact hi _ hy
  map_bary hh hf e := by
    constructor
    · intro c
      refine .of_price_comp (.snd .id) fun r => ?_
      obtain ⟨U,n,m⟩ := h c r
      exact (((n.map_bary hh hf e).1 c).mono (fun _ hz => hz.1)).congr
        fun _ hz => (m _ (hf _ hz.1.1) _ hz.2).symm
    · funext c y
      obtain ⟨r,hy⟩ := exists_price y
      obtain ⟨U,n,m⟩ := h c r
      rw [m _ e y hy, (n.map_bary hh hf e).2]
      exact integralZ_congr' fun i hi => (m _ (hf i hi) y hy).symm

theorem normalOn_localIntegral (μ : MeasureZ Y) [μ.Local] {P : (β → X × Y → KC) → Prop}
    (hg : ∀ f, P f → Good f)
    (h : ∀ b r, ∃ v, CompactZ v ∧ v ⊆ μ.set ∧
      ∀ f, P f → ∀ x, Price r x → ∀ y ∈ μ.set, f b (x,y) ≠ 0 → y ∈ v) :
    NormalOn P (fun f b x => ∫ᶻ y, f b (x,y) ∂μ) := by
  refine normalOn_local fun b r => ?_
  obtain ⟨v,c,s,H⟩ := h b r
  obtain ⟨ν,crop⟩ := μ.crop c s
  have := crop.finite
  exact ⟨_, (normal_integral ν).mono hg, fun _ hf x hx =>
    crop.integral (.post (.pair (.const x) .id) (hg _ hf b)) (H _ hf x hx)⟩

/-! ## Differentiation -/

def Regular (P : (β → X → KC) → Prop) : Prop :=
  ∀ (b : β) r, ∃ w, ∀ f, P f → ∀ x, Price r x → Hol (f b) (disc w x)

theorem Regular.atZ (h : Regular P) (hf : P f) (b : β) (x : X) : HolAt (f b) x :=
  let ⟨r,hx⟩ := exists_price x
  let ⟨w,hw⟩ := h b r
  ⟨w, hw _ hf _ hx⟩

variable [TransferTheory] [FilterTheory]

theorem joint_difZ (v : X) (h : Regular P) (hj : Joint μ F) (hf : ∀ i ∈ μ.set, P (F i)) :
    Joint μ (fun i b x => difZ (F i b) x v) := by
  intro b
  refine .of_price_comp (.snd .id) fun r => ?_
  obtain ⟨w,hw⟩ := h b r
  exact .difZ_family
    ((hj b).comp (.pair (.fst (.fst .id)) (.snd .id)) fun _ hz => ⟨hz.1.1.1,trivial⟩)
    (fun _ hz => hw _ (hf _ hz.1.1) _ hz.2) (.snd .id) (.const _)

theorem normalOn_difZ (v : X) (hg : ∀ f, P f → Good f) (h : Regular P) :
    NormalOn P (fun f b x => difZ (f b) x v) where
  good hf b := by
    refine .of_price fun r => ?_
    obtain ⟨w,hw⟩ := h b r
    exact .difZ_family (.post (.snd .id) (hg _ hf b)) (fun _ hz => hw _ hf _ hz.2)
      .id (.const _)
  map_zero _ := funext fun _ => funext fun _ => difZ_const ..
  map_add hf hf' _ := funext fun _ => funext fun _ =>
    (h.atZ hf _ _).difZ_add (h.atZ hf' _ _) _
  map_smul z hf _ := funext fun _ => funext fun _ =>
    (h.atZ hf _ _).difZ_linear (LinearMap.mul K KC z) _
  map_lim hh hf e b p r := by
    obtain ⟨w,hw⟩ := h b r
    obtain ⟨q,hq⟩ := exists_price v
    refine (hh b (p+w-q) (min r w)).mono fun n hn x hx => ?_
    beta_reduce
    rw [← (h.atZ (hf n) b x).difZ_sub (h.atZ e b x), show p = p+w-q+q-w by abel]
    refine ((hw _ (hf n) x hx).sub (hw _ e x hx)).price_difZ_disc ?_ mem_disc_self hq
    intro y hy
    have t := ((mem_disc.mp hy).price.mono (min_le_right r w)).add (hx.mono (min_le_left ..))
    rw [sub_add_cancel] at t
    exact hn _ t
  map_bary := by
    intro A B _ ν _ F hh hf _
    have hj := joint_difZ v h hh hf
    refine ⟨hj, ?_⟩
    funext b x
    apply HasDifZ.difZ
    apply hasDifZ_line_iff.mp
    have d (t : K) : HasDifZ (fun t => x + t • v) t 1 v := by
      simpa only [zero_add, one_smul, smul_zero, add_zero] using
        ((HasDifZ.const (x:=t) (v:=1) x).add (.smul .id (.const v)))
    have l : LiftsOn (fun z : K × A => (z.2, x + z.1 • v)) (Set.univ ×ˢ ν.set) :=
      .pair (.snd .id) (.add (.const _) (.smul (.fst .id) (.const _)))
    have lj := (hj b).comp l (fun _ hz => ⟨hz.2,trivial⟩)
    have hd :=
      (hasDifZ_integralZ (f:=fun t i => F i b (x + t • v))
        (g:=fun t i => difZ (F i b) (x + t • v) v) (μ:=ν) (t:=0) NearZ.univ
        ((hh b).comp l fun _ hz => ⟨hz.2,trivial⟩)
        lj
        (fun t _ i hi => (d t).comp (g:=F i b) (h.atZ (hf i hi) b _)))
    simp only [zero_smul, add_zero] at hd
    exact hd

end HullImpl

open ZoomCalc HullImpl

public theorem makeHullTheory [GenericTheory] [IntegrationTheory] [ArcTheory]
    [TransferTheory] [FilterTheory] : HullTheory where
  stable_good := stable_good
  stable_eq_zero := stable_eq_zero
  stable_zeroAt := stable_zeroAt
  stable_eqAt := stable_eqAt
  stable_arc b _ _ := stable_arc b _
  stable_uniform := stable_uniform
  normal_pull := normal_pull
  normal_mul := normal_mul
  normalOn_add := normalOn_add
  normal_integral := normal_integral
  normal_kernel := normal_kernel
  normalOn_localIntegral := normalOn_localIntegral
  normalOn_local := normalOn_local
  normalOn_difZ v := normalOn_difZ v

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.makeHullTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
