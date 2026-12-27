module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.JumpPatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary

/-! # Finite patching and passage to arbitrary measurable tops -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Duration
open MeasureTheory Filter P2

variable {p : Nat.Primes} {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [Finite α] {c : Phase p → α} (hc : Measurable c)

private lemma memLp_code (hc : Measurable c) (f : α → ℝ) :
    MemLp (fun x => f (c x)) ⊤ volume := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => ‖f i‖)).bddAbove
  refine MemLp.of_bound (((measurable_of_finite f).comp hc).aestronglyMeasurable) b
    (Eventually.of_forall fun _ => hb (Set.mem_range_self _))

private def codeVal (hc : Measurable c) (f : α → ℝ) : Duration p :=
  (memLp_code hc f).toLp _

private lemma codeVal_ae (f : α → ℝ) :
    codeVal hc f =ᵐ[volume] (fun x => f (c x)) :=
  MemLp.coeFn_toLp _

/-- Durations depending on a finite measurable color. -/
def code (hc : Measurable c) : (α → ℝ) →+o Duration p where
  toFun := codeVal hc
  map_zero' := Lp.ext (by
    filter_upwards [codeVal_ae hc 0] with x h
    rw [h,zero_apply]; rfl)
  map_add' f g := Lp.ext (by
    filter_upwards [codeVal_ae hc (f+g),Lp.coeFn_add (codeVal hc f) (codeVal hc g),
      codeVal_ae hc f,codeVal_ae hc g] with x h a b d
    rw [a, Pi.add_apply,h,b,d]; rfl)
  monotone' := by
    intro f g le
    change codeVal hc f ≤ codeVal hc g
    rw [le_iff]
    filter_upwards [codeVal_ae hc f,codeVal_ae hc g] with x h k
    rw [h,k]
    exact le _

lemma code_ae (f : α → ℝ) :
    code hc f =ᵐ[volume] (fun x => f (c x)) :=
  codeVal_ae hc f

lemma code_const (r : ℝ) : code hc (fun _ => r) = const p r :=
  Lp.ext (by
    filter_upwards [code_ae hc (fun _ => r)] with x h
    rw [h,const_apply])

lemma code_apart (f g : α → ℝ) (h : ∀ i, f i = 0 ∨ g i = 0) :
    apart (code hc f) (code hc g) := by
  rw [apart_iff]
  filter_upwards [code_ae hc f,code_ae hc g] with x hf hg
  rw [hf,hg]
  exact h _


/-- Approximation from above in a finite partition. -/
theorem exists_code (g : Duration p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (c : Phase p → ↥s) (hc : Measurable c) (f : ↥s → ℝ),
      g ≤ code hc f ∧ code hc f ≤ g + const p ε := by
  let s := Finset.Icc ⌈-‖g‖/ε⌉ ⌈‖g‖/ε⌉
  let g' (x) := min ‖g‖ (max (-‖g‖) (g x))
  let c (x) : ↥s := ⟨⌈g' x / ε⌉, by
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_mono (by gcongr; exact le_min (neg_le_self (norm_nonneg _)) (le_max_left ..)),
      Int.ceil_mono (by gcongr; exact min_le_left ..)⟩⟩
  have hc : Measurable c :=
    (Int.ceil_mono.measurable.comp (show Measurable (fun x => g' x / ε) by fun_prop)).subtype_mk
  have e : ∀ᵐ x, g' x = g x := by
    filter_upwards [le_iff.mp (abs_le_const_norm g), Lp.coeFn_abs g] with x h k
    rw [k,const_apply,abs_le] at h
    simp only [g',max_eq_right h.1,min_eq_right h.2]
  let f : ↥s → ℝ := fun i => i.val * ε
  refine ⟨s,c,hc,f,le_iff.mpr ?_,le_iff.mpr ?_⟩
  · filter_upwards [e,code_ae hc f] with x h k
    rw [k,← h]
    exact (div_le_iff₀ hε).mp (Int.le_ceil _)
  · filter_upwards [e,code_ae hc f,Lp.coeFn_add g (const p ε)] with x h k r
    rw [k,r, Pi.add_apply,const_apply,← h]
    change _ * ε ≤ _
    rw [← le_div_iff₀ hε,add_div,div_self hε.ne']
    exact (Int.ceil_lt_add_one _).le

end BSD.P3.Duration

namespace BSD.P2.Realization.WindowPort
open P3 RefinedPole SharedCat QSlot
open scoped Cut ENNReal NNReal

variable {R : Realization} [R.World] {p : Nat.Primes} {n : ℕ} {x : ℝ}
  {I : Type} [Finite I] [Subsingleton I] [LinearOrder I] {i : I}
  {M : Type*} [Category* M] [Preadditive M]
  {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  {P : Obj M ⥤ C} [P.Additive] [PreservesFiniteLimits P]
  {H : WindowHub p}
  {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass S ℝ]

local notation "T" => Twist I (RefinedPole p) S


omit [Finite I] [LinearOrder I] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [Mass S ℝ] in
private lemma unary_here (t : T) (i : I) : Twist.unary i (t.pole i) = t := by
  apply Twist.ext
  · funext j
    rw [Subsingleton.elim j i,Twist.pole_unary_eq]
  · ext j k; rw [Subsingleton.elim j k]; simp


private lemma finite_approx {r : RayData I ℝ T} {G : Rules T}
    {lo hi : I → ℝ} {X : Sh I T (Obj M)}
    {D : R.WindowPort p x X [window p i 1]}
    (hx : r.IsSheaf X) (fr : IsFrame lo hi G (RΓ X))
    (basic : ∀ y : Pole, D.Receives P H n (.unary i (ordinary _ y))) (t : T)
    (w : ℝ≥0) (hw : 0 < w) :
    ∃ s, t ≤ s ∧ s ≤ t + (window p i w).val ∧ D.Receives P H n s := by
  let y := t.pole i
  let b := ordinary (RefinedPole p) y.away
  obtain ⟨A,c,hc,f,l,u⟩ := Duration.exists_code y.here (mul_pos hw (Phase.period_pos p))
  let v := ofDuration.comp (Duration.code hc)
  have co (r : ℝ) : v (fun _ => r) =
      ordinary (RefinedPole p) (r • Pole.atBase (.finite p)) := by
    simp [v,Duration.code_const,ordinary_uniform]
  have e : t = Twist.unary i (b + ofDuration y.here) := by
    rw [show b + ofDuration y.here = t.pole i from y.decomp]
    exact (unary_here ..).symm
  refine ⟨.unary i (b + v f),?_,?_,?_⟩
  · conv_lhs => rw [e]
    exact Twist.unary_mono i (add_le_add le_rfl (ofDuration.monotone' l))
  · conv_rhs => rw [e]
    rw [coe_window,Pole.window_eq,ordinary_uniform,← Twist.unary_add,add_assoc,← map_add]
    exact Twist.unary_mono i (add_le_add le_rfl (ofDuration.monotone' u))
  · rw [Twist.unary_add]
    apply receives_shapes hx fr v (fun d => by rw [co,Pole.window_eq]) _ _ _ (Set.finite_range _)
    · intro f g h
      simp only [v, OrderAddMonoidHom.comp_apply]
      simpa using Duration.code_apart hc f g h
    · intro r
      rw [co,← Twist.unary_add]
      dsimp only [b]
      rw [← map_add]
      exact basic _

/-- On refined unary frames it suffices to test tops induced by ordinary
poles. Small-duration length bound along any sequence tending to zero
is enough if uniform in top. -/
theorem receives_refined {r : RayData I ℝ T} {G : Rules T}
    {lo hi : I → ℝ} {X : Sh I T (Obj M)}
    {D : R.WindowPort p x X [window p i 1]}
    (hx : r.IsSheaf X) (fr : IsFrame lo hi G (RΓ X))
    (small : ∀ ε : ℝ≥0∞, 0 < ε → ∃ w : ℝ≥0, 0 < w ∧
      ∀ s, elen ((inspect X P (window p i w)).obj s) < ε)
    (basic : ∀ y : Pole, D.Receives P H n (.unary i (ordinary _ y))) (t : T) :
    D.Receives P H n t := by
  apply Receives.approx
  intro d q ε hε
  obtain ⟨w,hw,few⟩ := small ε hε
  obtain ⟨s,l,u,hs⟩ := finite_approx hx fr basic t w hw
  exact ⟨s,homOfLE l,(kernel_le_single (sections I _ ⋙ P) (fr.reg hx _) (fr.reg hx _) _ u).trans_lt
    (few _),hs⟩

end BSD.P2.Realization.WindowPort

end OAI.NumberTheory.BirchSwinnertonDyer
