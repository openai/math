module

public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Extensions represented by cocycles
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalRing k]

variable {X Y Z : FRep k G}

/-- Coboundary, when the action is continuous. -/
def coboundary (h : X.IsContinuous) : X →ₗ[k] X.Z1 where
  toFun x := .mk (fun g => X.ρ g x - x)
    (fun g g' => by simp)
    (fun f => by simpa only [map_sub] using! (h x f).sub (continuous_const (y := f x)))
  map_add' := by intros; ext; simp; abel
  map_smul' := by intros; ext; simp [smul_sub]

@[simp] lemma coboundary_apply (h : X.IsContinuous) (x g) :
    coboundary h x g = X.ρ g x - x := rfl

@[simp] lemma mkH1_coboundary (h : X.IsContinuous) (x : X) :
    X.mkH1 (coboundary h x) = 0 :=
  (mkH1_eq_zero _).2 ⟨x, fun _ => rfl⟩

lemma exact_coboundary_mkH1 (h : X.IsContinuous) :
    Function.Exact (coboundary h) X.mkH1 := by
  intro c
  constructor
  · rintro h0
    obtain ⟨x, hx⟩ := (mkH1_eq_zero _).1 h0
    exact ⟨x, (Z1.ext _ _ hx).symm⟩
  · rintro ⟨x, rfl⟩
    exact mkH1_coboundary _ _

lemma Hom.injective_pushZ1 (i : X.Hom Y) (hi : Function.Injective i) :
    Function.Injective i.pushZ1 := by
  intro c d h
  exact Z1.ext _ _ (fun g => hi (congrArg (fun z : Y.Z1 => z g) h))

lemma Hom.lift_pushZ1 (i : X.Hom Y) (hi : Function.Injective i)
    (d : Y.Z1) (hd : ∀ g, d g ∈ Set.range i) :
    ∃ c, i.pushZ1 c = d := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective i.toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  have hid (g) : i (f (d g)) = d g := by
    obtain ⟨x, hx⟩ := hd g
    rw [← hx]
    congr 1
    exact congrArg (fun l => l x) hf
  let c : X.Z1 := .mk (fun g => f (d g))
    (fun g h => hi (by rw [hid, map_add, i.isIntertwining, hid, hid, d.map_mul]))
    (fun q => d.continuous (q ∘ₗ f))
  exact ⟨c, Z1.ext _ _ hid⟩

lemma ShortExact.exact_pushZ1 {i : X.Hom Y} {p : Y.Hom Z}
    (h : ShortExact i p) : Function.Exact i.pushZ1 p.pushZ1 := by
  intro d
  constructor
  · intro hd
    exact i.lift_pushZ1 h.injective d (fun g => (h.exact _).1
      (congrArg (fun z => z g) hd))
  · rintro ⟨c, rfl⟩
    exact Z1.ext _ _ (fun g => h.exact.apply_apply_eq_zero (c g))

namespace Z1

variable (c : X.Z1)

def incl : X.Hom c.extension where
  __ := LinearMap.inl k X k
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    change (X.ρ g x, (0 : k)) = (X.ρ g x + (0 : k) • c g, 0)
    simp

def proj : c.extension.Hom 1 where
  __ := LinearMap.snd k X k
  isIntertwining' _ := rfl

lemma shortExact : ShortExact c.incl c.proj where
  injective _ _ h := congrArg Prod.fst h
  surjective y := ⟨(0,y), rfl⟩
  exact := by
    intro z
    constructor
    · intro h; exact ⟨z.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl

lemma extension_isContinuous (h : X.IsContinuous) : c.extension.IsContinuous := by
  rintro ⟨x,a⟩ f
  let f' := f ∘ₗ c.incl.toLinearMap
  have eq (g : G) :
      f (c.extension.ρ g (x,a)) = f' (X.ρ g x) + a * f' (c g) + f (0,a) := by
    change _ = f (X.ρ g x, 0) + a • f (c g, 0) + _
    rw [← map_smul, ← map_add, ← map_add]
    congr 1
    rw [extension_action]
    apply Prod.ext
    · exact (add_zero _).symm
    · change a = 0 + a • (0 : k) + a
      simp
  simp_rw [eq]
  exact ((h x f').add (continuous_const.mul (c.continuous f'))).add continuous_const

/-- The extension has a fixed lift of 1 iff the class vanishes. -/
lemma mkH1_eq_zero_iff_fixed :
    X.mkH1 c = 0 ↔ ∃ z : c.extension, z.2 = 1 ∧ ∀ g, c.extension.ρ g z = z := by
  rw [mkH1_eq_zero]
  constructor

  · rintro ⟨x, hx⟩
    refine ⟨(-x,1), rfl, fun g => ?_⟩
    refine Prod.ext ?_ rfl
    change X.ρ g (-x) + (1 : k) • c g = -x
    simp [hx, sub_eq_add_neg, ← add_assoc]
  · rintro ⟨⟨x,t⟩, rfl : t = 1, h⟩
    refine ⟨-x, fun g => ?_⟩
    rw [map_neg, sub_neg_eq_add]
    apply add_left_cancel (a := X.ρ g x)
    have h' : X.ρ g x + (1 : k) • c g = x := congrArg Prod.fst (h g)
    simpa using h'

/-- To map out, give a map on the subrepresentation and a point satisfying a coboundary
equation. -/
def desc (i : X.Hom Y) (y : Y) (h : ∀ g, Y.ρ g y = i (c g) + y) :
    c.extension.Hom Y where
  toFun z := i z.1 + z.2 • y
  map_add' := by
    intro z w
    change i (z.1 + w.1) + (z.2 + w.2) • y = _
    rw [map_add, add_smul]
    abel
  map_smul' := by
    intro a z
    change i (a • z.1) + (a * z.2) • y = a • (i z.1 + z.2 • y)
    rw [map_smul, mul_smul, smul_add]
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    change i (X.ρ g z.1 + z.2 • c g) + z.2 • y = Y.ρ g (i z.1 + z.2 • y)
    simp [i.isIntertwining, h, smul_add, add_assoc]

lemma desc_apply (i : X.Hom Y) (y h z) :
    c.desc i y h z = i z.1 + z.2 • y := rfl

/-- Pushout morphism. -/
def extensionMap (i : X.Hom Y) : c.extension.Hom (i.pushZ1 c).extension where
  __ := i.toLinearMap.prodMap .id
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    refine Prod.ext ?_ rfl
    change i (X.ρ g z.1 + z.2 • c g) = Y.ρ g (i z.1) + z.2 • i (c g)
    rw [map_add, map_smul, i.isIntertwining]

lemma injective_extensionMap {i : X.Hom Y} (h : Function.Injective i) :
    Function.Injective (c.extensionMap i) :=
  fun _ _ he => Prod.ext (h (congrArg Prod.fst he)) (congrArg (fun z : Y × k => z.2) he)

lemma surjective_extensionMap {i : X.Hom Y} (h : Function.Surjective i) :
    Function.Surjective (c.extensionMap i) := by
  intro z
  obtain ⟨x, hx⟩ := h z.1
  exact ⟨(x,z.2), Prod.ext hx rfl⟩

/-- Vanishing iff the inclusion has an equivariant retraction. -/
lemma mkH1_eq_zero_iff_retract :
    X.mkH1 c = 0 ↔ ∃ f : c.extension.Hom X, Function.LeftInverse f c.incl := by
  rw [mkH1_eq_zero]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨c.desc (.id _) x (fun g => ?_), ?_⟩
    · change _ = c g + x
      simp [hx]
    · intro z
      change z + (0:k) • x = z
      simp
  · rintro ⟨f,hf⟩
    refine ⟨f (0,1), fun g => ?_⟩
    rw [← f.isIntertwining, ← map_sub]
    have e : c.extension.ρ g (0,1) - (0,1) = c.incl (c g) := by
      apply Prod.ext
      · change X.ρ g 0 + (1 : k) • c g - 0 = c g
        simp
      · exact sub_self _
    rw [e, hf]

end Z1

namespace Z1

/-- The cocycle extension is equivalent to this short exact sequence. -/
def Represents (c : X.Z1) (i : X.Hom Y) (p : Y.Hom 1) : Prop :=
  ∃ e : c.extension.Equiv Y, (∀ x, e (c.incl x) = i x) ∧ (∀ z, p (e z) = z.2)

lemma represents_self (c : X.Z1) : c.Represents c.incl c.proj :=
  ⟨.refl _, fun _ => rfl, fun _ => rfl⟩

private lemma action_origin (c : X.Z1) (g : G) :
    c.extension.ρ g (0,1) = c.incl (c g) + (0,1) := by
  apply Prod.ext
  · change X.ρ g 0 + (1:k) • c g = c g + 0
    simp
  · exact (zero_add _).symm

lemma represents_iff (c : X.Z1) {i : X.Hom Y} {p : Y.Hom 1} (h : ShortExact i p) :
    c.Represents i p ↔ ∃ y : Y, (p y : k) = 1 ∧ ∀ g, Y.ρ g y = i (c g) + y := by
  constructor
  · rintro ⟨e, ei, ep⟩
    refine ⟨e (0,1), ep _, fun g => ?_⟩
    calc
      _ = e (c.extension.ρ g (0,1)) := (e.toIntertwiningMap.isIntertwining _ _ g _).symm
      _ = _ := by rw [action_origin, map_add, ei]
  · rintro ⟨y, hp, hy⟩
    let f := c.desc i y hy

    have hp_smul (r : k) : (p (r • y) : k) = r := by
      rw [map_smul, hp]
      exact mul_one _
    have ep (z : c.extension) : (p (f z) : k) = z.2 := by
      rw [desc_apply, map_add, h.exact.apply_apply_eq_zero, zero_add, hp_smul]
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨x,r⟩ ⟨x',r'⟩ e
        have er : r = r' := by simpa only [ep] using congrArg p e
        subst r'
        have ex : x = x' := h.injective (add_right_cancel (b := r • y) e)
        subst x'; rfl
      · intro w
        let r : k := p w
        have hz : p (w - r • y) = 0 := by rw [map_sub, hp_smul]; exact sub_self _
        obtain ⟨x,hx⟩ := (h.exact _).1 hz
        exact ⟨(x,r), show i x + r • y = w by rw [hx, sub_add_cancel]⟩
    refine ⟨f.ofBijective bij, ?_, ep⟩
    intro x
    change i x + (0:k) • y = i x
    simp

/-- Two cocycle extensions are equivalent iff the classes coincide. -/
lemma represents_iff_mkH1_eq (c d : X.Z1) :
    c.Represents d.incl d.proj ↔ X.mkH1 c = X.mkH1 d := by
  rw [represents_iff c d.shortExact, mkH1_eq_mkH1]
  constructor
  · rintro ⟨⟨x,r⟩,rfl : r = 1,h⟩
    refine ⟨x, fun g => ?_⟩
    have e : X.ρ g x + (1:k) • d g = c g + x := congrArg Prod.fst (h g)
    rw [one_smul] at e
    exact sub_eq_sub_iff_add_eq_add.mpr e.symm
  · rintro ⟨x,h⟩
    refine ⟨(x,1),rfl,fun g => ?_⟩
    apply Prod.ext
    · change X.ρ g x + (1:k) • d g = c g + x
      rw [one_smul]
      exact (sub_eq_sub_iff_add_eq_add.mp (h g)).symm
    · exact (zero_add _).symm

end Z1

/-- Every continuous extension is represented by a cocycle. -/
lemma ShortExact.exists_represents {i : X.Hom Y} {p : Y.Hom 1}
    (h : ShortExact i p) (hy : Y.IsContinuous) : ∃ c : X.Z1, c.Represents i p := by
  obtain ⟨y,hp⟩ := h.surjective (1:k)
  have hz : p.pushZ1 (coboundary hy y) = 0 := by
    ext g
    rw [p.pushZ1_apply, coboundary_apply, map_sub, p.isIntertwining]
    exact sub_self _
  obtain ⟨c,hc⟩ := (h.exact_pushZ1 _).1 hz

  exact ⟨c,(c.represents_iff h).2 ⟨y,hp,
    fun g => sub_eq_iff_eq_add.mp (congrArg (fun c => c g) hc.symm)⟩⟩

end OAI.NumberTheory.Langlands.FRep
