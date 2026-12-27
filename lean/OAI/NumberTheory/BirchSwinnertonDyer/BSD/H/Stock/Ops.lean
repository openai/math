module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic
import Mathlib.Analysis.Convex.Cone.InnerDual

/-!
# Derived API for pressure operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

namespace Stock

/-! ## Continuations -/

namespace Step
variable {X Y : Stock F A} {e : Axis}

lemma values (h : X.Step e Y) : Y.values = X.values := by
  obtain ⟨_,p,_,_,hp,hy,_⟩ := h
  rw [Stock.values, hy, Set.range_comp, hp.range_eq, Set.image_univ]
  rfl

lemma map (h : X.Step e Y) (f : A → B) : (X.map f).Step e (Y.map f) := by
  obtain ⟨k,p,d,a,hp,hq,hd,ha,hs⟩ := h
  exact ⟨k,p,d,a,hp, congrArg (f ∘ ·) hq, hd, ha, fun s =>
    ⟨(hs s).1, fun l l' g => congrArg f ((hs s).2 l l' g)⟩⟩
end Step

namespace Continues
variable {X Y Z : Stock F A} {e : Axis}

lemma refl (X : Stock F A) (e) : X.Continues e X :=
  ⟨.refl,fun _ _ => le_rfl⟩

lemma trans (h : X.Continues e Y) (h' : Y.Continues e Z) : X.Continues e Z :=
  ⟨h.steps.trans h'.steps, fun f d => (h'.le f d).trans (h.le f d)⟩

lemma values (h : X.Continues e Y) : Y.values = X.values := by
  obtain ⟨s,-⟩ := h
  induction s with
  | refl => rfl
  | tail _ step ih => exact (Step.values step).trans ih

lemma map (h : X.Continues e Y) (f : A → B) : (X.map f).Continues e (Y.map f) := by
  refine ⟨?_, fun g d => h.le (g ∘ f) d⟩
  obtain ⟨s,-⟩ := h
  induction s with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (Step.map step f)

lemma entropy_le (h : X.Continues e Y) (d) : Y.entropy d ≤ X.entropy d := h.le id d

lemma free (h : X.Continues e Y) {d} (hd : X.entropy d = 0) : Y.entropy d = 0 :=
  ((h.entropy_le d).trans_eq hd).antisymm (Y.entropy_nonneg d)

end Continues

/-! ## Witnesses -/

lemma Witness.map {X : Stock F A} {P : Page} {d : Plane}
    (h : X.Witness P d) (f : A → B) : (X.map f).Witness P d := by
  obtain ⟨i,h⟩ := h
  exact ⟨i, fun s l l' g => congrArg f (h s l l' g)⟩

lemma Witness.adjoin {X : Stock F A} {P : Page} {d : Plane}
    (h : X.Witness P d) (W : Config F A) : (X.adjoin W).Witness P d := by
  obtain ⟨i,h⟩ := h
  refine ⟨i, fun s => (h s).mono ?_⟩
  rw [eval_adjoin]
  exact Multiset.le_add_right ..

lemma witness_adjoin (X : Stock F A) (W : Config F A) (P : Page) (d : Plane)
    (f : A → B) (h : Obs.record (P.place d) f ∈ W) :
    ((X.adjoin W).map f).Witness P d := by
  refine ⟨X.bound, fun s => ?_⟩

  change Config.Holds ((X.adjoin W).state.eval s) _ (f ∘ X.sym)
  rw [eval_adjoin]
  refine ((Config.holds_record ?_).pull X.sym).mono (Multiset.le_add_left ..)
  exact Multiset.mem_map.mpr ⟨_, h, by
    simp [Obs.dilate, Obs.record, Pose.dilate, P.dilate_place (s X.bound).coe_nonneg]⟩

lemma also_record (X : Stock F A) (v : Base) (f : A → B) :
    ((X.adjoin {Obs.record v.place f}).map f).Also v :=
  witness_adjoin X _ _ _ _ (by simp [Base.place, Base.plane])

lemma Ready.entropy_back {X : Stock F A} {e : Axis} (h : X.Ready e) :
    X.entropy (-e.val) = 0 := X.entropy_zero_of_also h.behind

/-- Exact copying increment on a ready desk, even at a local (sub)mean. -/
lemma Ready.through_copy {X : Stock F A} {e : Axis} (h : X.Ready e)
    (c : Channel F) {t : ℝ} (ht : 0 ≤ t) :
    X.through c {Obs.record (Base.place (t • e.val)) id} = t * X.entropy e.val := by
  simpa [through_zero] using h.free_shift c 0 ht

/-! ## Entropy -/
variable (X : Stock F A)

@[simp] lemma entropy_zero : X.entropy 0 = 0 := by simpa using X.entropy_smul le_rfl 0

lemma through_record (d : Base) (f : A → B) :
    X.through none {Obs.record d.place f} = (X.map f).entropy d := by
  rw [entropy, through_map]
  rfl

lemma map_of_determines {f : A → B} {g : A → C}
    (h : ∀ x ∈ X.values, ∀ y ∈ X.values, f x = f y → g x = g y) :
    ∃ j : B → C, X.map g = (X.map f).map j := by
  have : Nonempty C := X.nonempty_values.to_subtype.map (g ∘ Subtype.val)
  obtain ⟨j,hj⟩ := (Function.factorsThrough_iff (X.values.domRestrict g)
    (f := X.values.domRestrict f)).mp
    (fun x y => h _ x.property _ y.property)
  exact ⟨j, X.map_congr (f := g) (g := j ∘ f) fun x hx => congrFun hj ⟨x,hx⟩⟩

lemma entropy_mono {f : A → B} {g : A → C}
    (h : ∀ x ∈ X.values, ∀ y ∈ X.values, f x = f y → g x = g y) (d : Base) :
    (X.map g).entropy d ≤ (X.map f).entropy d := by
  obtain ⟨j,hj⟩ := X.map_of_determines h
  rw [hj]
  exact entropy_map_le ..

lemma entropy_map_eq (f : A → B) (h : Set.InjOn f X.values) :
    (X.map f).entropy = X.entropy :=
  funext fun d => (X.entropy_map_le f d).antisymm (X.entropy_mono (g := id) (@h) d)

lemma height_mono {f : A → B} {g : A → C}
    (h : ∀ x ∈ X.values, ∀ y ∈ X.values, f x = f y → g x = g y) :
    (X.map g).height ≤ (X.map f).height := by
  obtain ⟨j,hj⟩ := X.map_of_determines h
  rw [hj]
  exact height_map ..

lemma height_map_eq (f : A → B) (h : Set.InjOn f X.values) :
    (X.map f).height = X.height :=
  (X.height_map f).antisymm (X.height_mono (g := id) (@h))

lemma entropy_le_of_values {T : Set A} (hT : T.Finite) (h : X.values ⊆ T) (d : Base) :
    X.entropy d ≤ ‖d‖ * Real.log (Nat.card T) := by
  have := hT.fintype
  refine (X.entropy_le d).trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (norm_nonneg d))
  · exact_mod_cast Nat.card_pos
  · exact_mod_cast Nat.card_le_card_of_injective _ (Set.inclusion_injective h)

lemma entropy_eq_zero [Subsingleton A] (d : Base) : X.entropy d = 0 := by
  apply le_antisymm _ (X.entropy_nonneg d)
  simpa using X.entropy_le d

/-- Tuple entropy bound (also gives comparison with any determining tuple). -/
lemma entropy_tuple [Fintype I] {D : I → Type} (f : A → (i : I) → D i) (d : Base) :
    (X.map f).entropy d ≤ ∑ i, (X.map fun a => f a i).entropy d := by
  have h (s : Finset I) :
      (X.map fun a (i : s) => f a i).entropy d ≤ ∑ i ∈ s, (X.map fun a => f a i).entropy d := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [entropy_eq_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine le_trans (X.entropy_mono ?_ d) ((X.entropy_pair (fun a => f a i)
        (fun a (j : s) => f a j) d).trans (by gcongr))
      intro x _ y _ he
      funext j
      rcases j with ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) ⟨j,hj⟩

  refine le_trans (X.entropy_mono ?_ d) (h Finset.univ)
  intro x _ y _ he
  exact funext fun i => congrFun he ⟨i,Finset.mem_univ i⟩

lemma continuous_entropy : Continuous X.entropy := by
  have h : 0 ≤ Real.log (Nat.card X.values) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  refine LipschitzWith.continuous <| (lipschitzWith_iff_dist_le_mul (K := ⟨_, h⟩)).mpr ?_
  intro x y
  rw [Real.dist_eq, dist_eq_norm_sub, mul_comm]
  have hx := X.entropy_add (x-y) y
  have hy := X.entropy_add (y-x) x
  have hl := X.entropy_le (y-x)
  rw [norm_sub_rev] at hl
  rw [sub_add_cancel] at hx hy
  change _ ≤ _ * Real.log (Nat.card X.values)
  rw [abs_le]
  constructor <;> linarith [X.entropy_le (x-y)]

open scoped RealInnerProductSpace in
/-- Free-direction condition implied by polar inequalities. -/
lemma free_of_polar (v : Base)
    (h : ∀ q : Base, (∀ d, X.entropy d = 0 → ⟪d,q⟫ ≤ 0) → ⟪v,q⟫ ≤ 0) :
    X.entropy v = 0 := by
  let C : ProperCone ℝ Base :=
    ⟨{ carrier := {x | X.entropy x = 0}
       zero_mem' := X.entropy_zero
       add_mem' := fun {x y} (hx : X.entropy x = 0) (hy : X.entropy y = 0) =>
         ((X.entropy_add x y).trans (by simp [hx, hy])).antisymm (X.entropy_nonneg _)
       smul_mem' := fun a x (hx : X.entropy x = 0) =>
         (X.entropy_smul a.property x).trans (by rw [hx,mul_zero]) },
     isClosed_eq X.continuous_entropy continuous_const⟩
  change v ∈ C
  by_contra hv
  obtain ⟨q,hq,hv⟩ := C.hyperplane_separation' hv
  have := h (-q) fun d hd => by simpa using hq d hd
  simp [hv.not_ge] at this

lemma free_mapped {v : Base} (h : X.entropy v = 0) (f : A → B) :
    (X.map f).entropy v = 0 :=
  ((X.entropy_map_le f v).trans_eq h).antisymm ((X.map f).entropy_nonneg v)

lemma free_tuple [Fintype I] {D : I → Type} (f : A → (i : I) → D i) (d : Base)
    (h : ∀ i, (X.map fun a => f a i).entropy d = 0) :
    (X.map f).entropy d = 0 := by
  apply le_antisymm _ ((X.map f).entropy_nonneg _)
  exact (X.entropy_tuple f d).trans_eq (by simp [h])

lemma free_change_axis (e e' : Axis) (a : ℝ) (ha : 0 ≤ a)
    (h : X.entropy (a • e.val - e'.val) = 0) :
    a * X.entropy e.val ≤ X.entropy e'.val := by
  have p := X.entropy_add (a • e.val - e'.val) e'.val
  rwa [sub_add_cancel, X.entropy_smul ha, h, zero_add] at p

/-! ## Height -/

lemma bill_singleton (o : Obs F A) : X.bill {o} = X.chargeObs o 0 :=
  markSum_singleton ..

lemma bill_record (x : Point) (f : A → B) : X.bill {Obs.record x f} = 0 := by
  rw [bill_singleton]
  simp [chargeObs, Obs.record]

lemma height_adjoin (W : Config F A) : (X.adjoin W).height ≤ X.height + X.bill W := by
  simpa using X.height_bill W ∅

lemma height_record (x : Point) (f : A → B) :
    (X.adjoin {Obs.record x f}).height ≤ X.height := by
  simpa only [bill_record, add_zero] using X.height_adjoin {Obs.record x f}

lemma cost (W : Config F A) (s : Finset (FPlace F)) :
    ∑ v ∈ s, wf v * (X.through none W - X.through (some (.full v)) W)
      ≤ X.height + X.bill W := by
  refine le_trans ?_ (sub_nonneg.mp ((X.adjoin W).height_nonneg.trans (X.height_bill W s)))
  have h : W.dilate 1 = W := by
    have hs : Obs.dilate (F := F) (Λ := A) 1 = id := by
      funext o
      obtain ⟨k,x,r⟩ := o
      obtain ⟨P,⟨z,rfl⟩,_⟩ := Pages.two x x
      simp [Obs.dilate, Pose.dilate, P.dilate_place zero_le_one]
    simp [Config.dilate, hs]
  apply Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (wf_pos _).le
  simpa only [h] using X.le_gap_adjoin (.full v) W 1

/-! ## Enforcing free directions -/

/-- Copying in any finite list of free directions. Use e.g. with an index
for each facet normal, and get actual receding witnesses in the resulting
stock (hence an exact spectral condition). Does not change any through-costs.
-/
lemma enforce [Finite I] {D : I → Type}
    (f : ∀ i, A → D i) (v : I → Base) (h : ∀ i, (X.map (f i)).entropy (v i) = 0) :
    ∃ Y : Stock F A, (∀ e, X.Continues e Y) ∧ Y.through = X.through ∧
      Y.height ≤ X.height ∧ (∀ e, X.Ready e → Y.Ready e) ∧ ∀ i, (Y.map (f i)).Also (v i) := by
  classical

  let _ := Fintype.ofFinite I
  suffices k : ∀ s : Finset I, ∃ Y : Stock F A, (∀ e, X.Continues e Y) ∧
      Y.through = X.through ∧ Y.height ≤ X.height ∧ (∀ e, X.Ready e → Y.Ready e) ∧
      ∀ i ∈ s, (Y.map (f i)).Also (v i) by simpa using k Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨X, .refl X, rfl, le_rfl, fun _ => id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Y,hc,ht,hh,hr,hw⟩ := ih
    have ht' := Y.through_adjoin_free (f i) (v i)
      (by rw [← through_record, ht, through_record, h i])
    refine ⟨_, fun e => (hc e).trans (Y.continues_adjoin _ e), ht'.trans ht,
      (Y.height_record _ _).trans hh, ?_, ?_⟩
    · intro e he
      have he' := hr e he
      exact ⟨he'.behind.adjoin _, by intro _ _ _ _; rw [entropy, ht']; exact he'.free_shift _ _ ‹_›⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Y.also_record _ _
    obtain ⟨n,hj⟩ := hw j hj
    exact ⟨n, fun s => (hj s).mono (by
      change Y.state.eval s ≤ (Y.adjoin _).state.eval s
      rw [eval_adjoin]
      exact Multiset.le_add_right ..)⟩

lemma enforce_all [Finite I] (v : I → Base) (h : ∀ i, X.entropy (v i) = 0) :

    ∃ Y : Stock F A, (∀ e, X.Continues e Y) ∧ Y.entropy = X.entropy ∧
      Y.height ≤ X.height ∧ (∀ e, X.Ready e → Y.Ready e) ∧ ∀ i, Y.Also (v i) := by
  obtain ⟨Y,hc,ht,hh,hr,hw⟩ := X.enforce (fun _ => id) v h
  exact ⟨Y,hc, by unfold entropy; rw [ht],hh,hr,hw⟩

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
