module

public import OAI.DifferentialTopology.Handles.Cylinders

/-! A path transport assigns group elements to continuous paths and satisfies a compatibility law on squares. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {A B X Y : Type}
 [TopologicalSpace A]
 [TopologicalSpace B]
 [TopologicalSpace X]
 [TopologicalSpace Y]

structure ContinuousInto (f : A → X) (U : Set X) : Prop where
  continuous : Continuous f
  mapsInto : ∀ t, f t ∈ U

variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

variable {R S : Set X} {p q : timeParameter → X} {T : Set Y}

lemma ContinuousInto.precomp {f : A → X} (a : ContinuousInto f U)
   {s : B → A} (c : Continuous s) : ContinuousInto (f ∘ s) U :=
   ⟨a.continuous.comp c, fun _ => a.mapsInto _⟩

lemma ContinuousInto.mono {f : A → X} (a : ContinuousInto f R) (s : R ⊆ S) : ContinuousInto f S :=
   ⟨a.continuous, fun x => s (a.mapsInto x)⟩

lemma ContinuousInto.comp {f : A → X} (a : ContinuousInto f U) {g : X → Y}
   (s : ContinuousOn g U) (m : MapsTo g U T) : ContinuousInto (g ∘ f) T :=
   ⟨s.comp_continuous a.continuous a.mapsInto, fun x => m (a.mapsInto x)⟩

lemma ContinuousInto.const {x} (w : x ∈ U) : ContinuousInto (fun _ : A => x) U :=
    ⟨continuous_const, fun _ => w⟩

def toPath (a : ContinuousInto p U) : Path (p 0) (p 1) :=
   ⟨⟨p, a.continuous⟩, rfl, rfl⟩

def concatPath (p q : timeParameter → X) (t : timeParameter) :=
 if e : t.val ≤ 1/2 then p ⟨2*t.val, by obtain ⟨m, n⟩ := t.prop; constructor <;> simp at * <;> linarith⟩
 else q ⟨2*t.val-1, by obtain ⟨m, n⟩ := t.prop; constructor <;> simp at * <;> linarith⟩
infixr:80 " |>+ " => concatPath

omit [TopologicalSpace X] in
@[simp] lemma concatPath_zero (p q : timeParameter → X) : (p |>+ q) 0 = p 0 := by simp [concatPath]

omit [TopologicalSpace X] in
@[simp] lemma concatPath_one (p q : timeParameter → X) : (p |>+ q) 1 = q 1 := by
 unfold concatPath; rw [dite_eq_right (by norm_num)]
 congr
 norm_num

lemma ContinuousInto.link (a : ContinuousInto p U) (b : ContinuousInto q U) (e : p 1 = q 0) :
   ContinuousInto (p |>+ q) U := by
 refine ⟨?_, by intro t; unfold concatPath; split <;> first | exact a.mapsInto _ | exact b.mapsInto _⟩
 convert! ((toPath a).trans ((toPath b).cast e rfl)).continuous
 ext
 rw [Path.trans_apply]
 rfl

def intervalSegment (a b t : timeParameter) : timeParameter :=
 ⟨(1-t.val)*a.val + t.val*b.val,
   (convex_Icc _ _ (𝕜 := ℝ) a.prop b.prop
    (a := 1-t.val) (b := t.val)
    (sub_nonneg.mpr t.prop.2) t.prop.1 (by ring))⟩

@[simp] lemma intervalSegment_l (a b) : intervalSegment a b 0 = a := by simp [intervalSegment]
@[simp] lemma intervalSegment_r (a b) : intervalSegment a b 1 = b := by simp [intervalSegment]
@[simp] lemma intervalSegment_self (a t) : intervalSegment a a t = a :=
 Subtype.ext (by simp [intervalSegment]; ring)
@[simp] lemma intervalSegment_unit (t : timeParameter) : intervalSegment 0 1 t = t := by simp [intervalSegment]
@[simp] lemma intervalSegment_rev (t : timeParameter) : intervalSegment 1 0 t = unitInterval.symm t := by simp [intervalSegment]; rfl
@[fun_prop] lemma continuous_interpolation {a b t : X → timeParameter} (x : Continuous a) (y : Continuous b)
    (z : Continuous t) : Continuous (fun u => intervalSegment (a u) (b u) (t u)) := by
 unfold intervalSegment; fun_prop

structure IsPathTransport (U : Set X) (H : (timeParameter → X) → G) : Prop where
 const : ∀ x ∈ U, H (fun _ => x) = 1
 squareLaw : ∀ {p : timeParameter × timeParameter → X}, ContinuousInto p U →
    H (fun t => p (t, 0)) * H (fun t => p (1, t)) =
    H (fun t => p (0, t)) * H (fun t => p (t, 1))

lemma IsPathTransport.pieces (h : IsPathTransport U H) (v : ContinuousInto p U)
    (a b c : timeParameter) :
 H (p ∘ intervalSegment a b) * H (p ∘ intervalSegment b c) = H (p ∘ intervalSegment a c) := by
 have w := h.squareLaw (v.precomp
    (s := fun z : timeParameter × timeParameter => intervalSegment (intervalSegment a b z.1) (intervalSegment a c z.1) z.2)
    (by fun_prop))
 simpa only [comp_apply, intervalSegment_l, intervalSegment_r, intervalSegment_self, h.const _ (v.mapsInto a), one_mul] using! w

lemma IsPathTransport.map_reverse (h : IsPathTransport U H) (a : ContinuousInto p U) :
    H (p ∘ unitInterval.symm) = (H p)⁻¹ := by
  have w := h.pieces a 0 1 0
  apply eq_inv_of_mul_eq_one_right
  simpa only [comp_def, intervalSegment_unit, intervalSegment_rev, intervalSegment_self, h.const _ (a.mapsInto 0)] using w

lemma IsPathTransport.map_concat (h : IsPathTransport U H) (a : ContinuousInto p U)
    (b : ContinuousInto q U)
   (e : p 1 = q 0) :
 H (p |>+ q) = H p * H q := by
 let d : timeParameter := ⟨1/2, by norm_num⟩
 have w := h.pieces (a.link b e) 0 d 1
 simp only [comp_def, intervalSegment_unit] at w
 conv_lhs => rw [← w]
 congr 1 <;> congr 1
 · funext x
   rw [concatPath, dite_eq_left (by simp [intervalSegment, d]; linarith [x.prop.2])]
   exact congr_arg p (Subtype.ext (by simp [intervalSegment, d]; ring))
 · funext x
   rw [concatPath]
   split
   · rename_i m
     simp [intervalSegment, d] at m
     have : x = 0 := Subtype.ext (by show x.val = 0; linarith [x.prop.1])
     subst x
     rw [←e]
     exact congr_arg p (Subtype.ext (by simp [d]))
   exact congr_arg q (Subtype.ext (by simp [intervalSegment, d]; ring))

lemma IsPathTransport.restrict (h : IsPathTransport U H) (s : R ⊆ U) : IsPathTransport R H :=
  ⟨fun _ t => h.const _ (s t), fun w => h.squareLaw (w.mono s)⟩

lemma IsPathTransport.pullback
   {h : (timeParameter → Y) → G} (a : IsPathTransport T h)
   {f : X → Y} (u : ContinuousOn f U) (v : MapsTo f U T) :
   IsPathTransport U (fun p => h (f ∘ p)) :=
  ⟨fun _ w => a.const _ (v w), fun w => a.squareLaw (w.comp u v)⟩

end DifferentialTopology.Handles

end

end

end OAI
