module

public import OAI.NumberTheory.Langlands.Digit.Direct

/-!
Transmission through Gauss specialization: digit cable interface.
A cable carries certain families of digit states on the canonical slit.
The crucial rule is `grade`: both kernel and image transmit as soon as
image cost is constant along the entire family.

Also elementary product-coordinate notation and the transverse plug law.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Digit
open AddMonoidHom (fst snd inl inr)

variable {p : ℕ} [Fact p.Prime] {Z : Type*} {T : ℝ}
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

namespace Cable

abbrev Box (T : ℝ) (U : DShell p D) :=
  BetweenOn 0 T U (-logP p) 0

def Shared (X : Z → DShell p D) : Prop :=
  ∀ z z', (physical p D).cost (X z) = (physical p D).cost (X z')

variable (p D) in
abbrev base := std p (DA p D)

variable (p D) in
abbrev deep (T u : ℝ) := shift (T * Real.exp (-u)) (base p D)

lemma cost_agree {U V : DShell p D} (e : Set.EqOn U V (slit p)) :
    (physical p D).cost U = (physical p D).cost V := by
  let y : DShell p D := fun _ => base p D
  have r : Set.EqOn y y (slit p) := fun _ _ => rfl
  exact congrArg₂ (· - ·) (gapOn_congr r e) (gapOn_congr e r)

lemma shared_static (V : DShell p D) {X : Z → DShell p D}
    (h : ∀ z, Set.EqOn (X z) V (slit p)) : Shared X :=
  fun z z' => cost_agree ((h z).trans (h z').symm)

end Cable

open Cable in
structure Cable (p : ℕ) [Fact p.Prime] (Z : Type*) (T : ℝ) where
  Good {D : Type} [AddCommGroup D] [Finite D] [PPower p D] : (Z → DShell p D) → Prop
  time : 0 ≤ T
  valid {D : Type} [AddCommGroup D] [Finite D] [PPower p D] {X : Z → DShell p D} :
    Good X → ∀ z, IsShell (X z)
  box {D : Type} [AddCommGroup D] [Finite D] [PPower p D] {X : Z → DShell p D} :
    Good X → ∀ z, Box T (X z)
  congr {D : Type} [AddCommGroup D] [Finite D] [PPower p D] {X Y : Z → DShell p D} :
    Good X → (∀ z, Set.EqOn (X z) (Y z) (slit p)) → Good Y
  fix {D : Type} [AddCommGroup D] [Finite D] [PPower p D] {V : DShell p D} :
    IsShell V → Box T V → Good (fun _ => V)
  prod {D E : Type} [AddCommGroup D] [AddCommGroup E]
      [Finite D] [Finite E] [PPower p D] [PPower p E] {X : Z → DShell p D} {Y : Z → DShell p E} :
    Good X → Good Y → Good (fun z => direct (X z) (Y z))
  turn {D E : Type} [AddCommGroup D] [AddCommGroup E]
      [Finite D] [Finite E] [PPower p D] [PPower p E] {X : Z → DShell p D} (e : D ≃+ E) :
    Good X → Good (fun z => project (e : D →+ E) (X z))
  grade {D E : Type} [AddCommGroup D] [AddCommGroup E]
      [Finite D] [Finite E] [PPower p D] [PPower p E] {X : Z → DShell p (D × E)} :
    Good X → Shared (fun z => right (X z)) →
      Good (fun z => left (X z)) ∧ Good (fun z => right (X z))

namespace Cable

variable (p D E) in
abbrev Mat := DLoc p D →ₗ[AinfC p] DLoc p E

abbrev one : Mat p (D × E) D := DA.loc p (fst _ _)
abbrev two : Mat p (D × E) E := DA.loc p (snd _ _)

/-- Pair of digit vectors. -/
def duo (x : DLoc p D) (y : DLoc p E) :=
  DA.loc p (inl _ E) x + DA.loc p (inr D _) y

@[simp] lemma one_duo (x : DLoc p D) (y : DLoc p E) : one (duo x y) = x := by
  rw [one, duo, map_add, DA.loc_fst_inl, DA.loc_fst_inr, add_zero]

@[simp] lemma two_duo (x : DLoc p D) (y : DLoc p E) : two (duo x y) = y := by
  rw [two, duo, map_add, DA.loc_snd_inl, DA.loc_snd_inr, zero_add]

@[simp] lemma duo_eta (z : DLoc p (D × E)) : duo (one z) (two z) = z := DA.loc_prod z

lemma duo_ext {x y : DLoc p (D × E)} (a : one x = one y) (b : two x = two y) : x = y := by
  rw [← duo_eta x, a, b, duo_eta]

lemma one_loc (f : F →+ D × E) (x : DLoc p F) :
    one (DA.loc p f x) = DA.loc p ((fst _ _).comp f) x := by
  rw [DA.loc_comp]; rfl

lemma two_loc (f : F →+ D × E) (x : DLoc p F) :
    two (DA.loc p f x) = DA.loc p ((snd _ _).comp f) x := by
  rw [DA.loc_comp]; rfl

lemma loc_prod (f : F →+ D) (g : F →+ E) (x : DLoc p F) :
    DA.loc p (f.prod g) x = duo (DA.loc p f x) (DA.loc p g x) := by
  apply duo_ext
  · rw [one_duo, one_loc]; rfl
  · rw [two_duo, two_loc]; rfl

lemma inl_duo (x : DLoc p D) :
    DA.loc p (inl D E) x = duo x 0 := by simp [duo]

def join (f : Mat p F D) (g : Mat p F E) : Mat p F (D × E) :=
  DA.loc p (inl _ _) ∘ₗ f + DA.loc p (inr _ _) ∘ₗ g

lemma join_apply (f : Mat p F D) (g : Mat p F E) (x : DLoc p F) :
    join f g x = duo (f x) (g x) := rfl

@[simp] lemma duo_dprod {x : DLoc p D} {y : DLoc p E} {U V} :
    duo x y ∈ dprod U V ↔ x ∈ U ∧ y ∈ V := by
  rw [mem_dprod]
  change one _ ∈ _ ∧ two _ ∈ _ ↔ _
  rw [one_duo, two_duo]

lemma base_pair {z : DLoc p (D × E)} :
    z ∈ base p _ ↔ one z ∈ base p _ ∧ two z ∈ base p _ := by
  unfold base
  rw [← dprod_std, mem_dprod]

@[simp] lemma duo_base {x : DLoc p D} {y : DLoc p E} :
    duo x y ∈ base p _ ↔ x ∈ base p _ ∧ y ∈ base p _ := by
  rw [base_pair, one_duo, two_duo]

lemma deep_pair {z : DLoc p (D × E)} {u} :
    z ∈ deep p _ T u ↔ one z ∈ deep p _ T u ∧ two z ∈ deep p _ T u := by
  unfold deep base
  rw [← dprod_std, ← dprod_shift, mem_dprod]

@[simp] lemma duo_deep {x : DLoc p D} {y : DLoc p E} {u} :
    duo x y ∈ deep p _ T u ↔ x ∈ deep p _ T u ∧ y ∈ deep p _ T u := by
  rw [deep_pair, one_duo, two_duo]

lemma deep_le (h : 0 ≤ T) {u} : deep p D T u ≤ base p D := calc
  _ ≤ shift 0 (base p D) := shift_anti (mul_nonneg h (Real.exp_pos _).le)
  _ = _ := shift_zero _

def Whole (f : Mat p D E) : Prop :=
  ∀ ⦃x⦄, x ∈ base p D → f x ∈ base p E

lemma Whole.deeply {f : Mat p D E} (h : Whole f) {x u} (hx : x ∈ deep p D T u) :
    f x ∈ deep p E T u := by
  suffices (deep p D T u).map f ≤ deep p E T u from this ⟨x,hx,rfl⟩
  unfold deep
  rw [map_shift]
  apply shift_mono
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

lemma whole_map (f : DA p D →ₗ[AinfC p] DA p E) : Whole (locMap f) := by
  rintro _ ⟨x,rfl⟩
  rw [locMap_inc]; exact ⟨_,rfl⟩

variable (p) in
lemma whole_loc (f : D →+ E) : Whole (DA.loc p f) := whole_map _

lemma whole_id : Whole (LinearMap.id : Mat p D D) := fun _ hx => hx
lemma whole_zero : Whole (0 : Mat p D E) := fun _ _ => (base p E).zero_mem

/-- Horizontal shear producing the defect variable. -/
def slide (f : D →+ E) : D × E ≃+ D × E where
  toFun z := (z.1, z.2 + f z.1)
  invFun z := (z.1, z.2 - f z.1)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' x y := Prod.ext rfl (by simp; abel)

lemma loc_slide (f : D →+ E) (x : DLoc p D) (y : DLoc p E) :
    DA.loc p (slide f : D × E →+ D × E) (duo x y) = duo x (y + DA.loc p f x) := by
  have e : (slide f : D × E →+ D × E) = (fst _ _).prod (snd _ _ + f.comp (fst _ _)) := rfl
  rw [e, loc_prod, DA.loc_add, DA.loc_comp, LinearMap.add_apply, LinearMap.comp_apply]
  change duo (one _) (two _ + DA.loc p f (one _)) = _
  rw [one_duo,two_duo]

lemma duo_slide (f : D →+ E) {U : DRaw p D} {V : DRaw p E}
    {x : DLoc p D} {y : DLoc p E} :
    duo x y ∈ (dprod U V).map (DA.loc p (slide f : D × E →+ D × E)) ↔
      x ∈ U ∧ y - DA.loc p f x ∈ V := by
  constructor
  · rintro ⟨a,ha,e⟩
    rw [← duo_eta a, loc_slide] at e
    have hx := congrArg one e
    have hy := congrArg two e
    rw [one_duo, one_duo] at hx
    rw [two_duo, two_duo] at hy
    rw [← hx, ← hy, add_sub_cancel_right]
    exact mem_dprod.mp ha
  · rintro ⟨hx,hy⟩
    exact ⟨duo x _, duo_dprod.mpr ⟨hx,hy⟩, by rw [loc_slide, sub_add_cancel]⟩


variable [Finite D] [PPower p D] [Finite E] [PPower p E] {C : Cable p Z T}

lemma ceiling {X} (h : C.Good (D := D) X) (z) {u} (hu : u ∈ slit p) : X z u ≤ base p D := by
  have := (C.box h z hu).2
  rwa [zero_mul, shift_zero] at this

variable (C D) in
lemma standard [ShellAPI] : C.Good (fun _ _ => base p D) :=
  C.fix isShellOn_std (betweenOn_std le_rfl C.time)

/-- Impose the transmitted predicate Y on data extracted from X by f,
if equation is fiberwise transverse. Proof uses grade in defect variable. -/
lemma plug (f : D →+ E) {X : Z → DShell p D} {Y : Z → DShell p E}
    (hX : C.Good X) (hY : C.Good Y)
    (onto : ∀ z u, u ∈ slit p → ∀ t ∈ base p E, ∃ x ∈ X z u, t - DA.loc p f x ∈ Y z u) :
    C.Good (fun z u => X z u ⊓ (Y z u).comap (DA.loc p f)) := by
  let W z := project (slide f : D × E →+ D × E) (direct (X z) (Y z))
  have w : C.Good W := C.turn _ (C.prod hX hY)
  have h : Shared (fun z => right (W z)) := by
    apply shared_static (fun _ => base p E)
    intro z u hu
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact (base_pair.mp (ceiling w z hu ha)).2
    intro t ht
    obtain ⟨x,hx,hy⟩ := onto z u hu t ht
    refine ⟨duo x t, ?_, two_duo ..⟩
    exact (duo_slide f (U := X z u) (V := Y z u)).mpr ⟨hx,hy⟩
  apply C.congr (C.grade w h).1
  intro z u _
  ext x
  change DA.loc p (inl _ _) x ∈
    (dprod (X z u) (Y z u)).map (DA.loc p (slide f : D × E →+ D × E)) ↔
    x ∈ X z u ∧ DA.loc p f x ∈ Y z u
  rw [inl_duo, duo_slide, zero_sub, Submodule.neg_mem_iff]

/-- Transverse intersection. -/
lemma meet {X Y : Z → DShell p D} (hX : C.Good X) (hY : C.Good Y)
    (onto : ∀ z u, u ∈ slit p → base p D ≤ X z u ⊔ Y z u) :
    C.Good (fun z u => X z u ⊓ Y z u) := by
  have h := plug (AddMonoidHom.id D) hX hY (by
    intro z u hu t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (onto z u hu ht)
    exact ⟨x, hx, by rwa [DA.loc_id, LinearMap.id_apply, add_sub_cancel_left]⟩)
  simpa only [DA.loc_id, Submodule.comap_id] using h

lemma project_out {X : Z → DShell p (D × E)} (hX : C.Good X)
    {Y : Z → DShell p E}
    (h : ∀ z, Set.EqOn (right (X z)) (Y z) (slit p))
    (hc : Shared Y) : C.Good Y := by
  refine C.congr (C.grade hX ?_).2 h
  intro z z'
  exact (cost_agree (h z)).trans ((hc z z').trans (cost_agree (h z')).symm)

/-- Supposing Validity would imply shared-cost, the projection transmits. -/
lemma project_if [ShellAPI] {X : Z → DShell p (D × E)} (hX : C.Good X)
    {Y : Z → DShell p E} (hc : (∀ z, IsShell (Y z)) → Shared Y)
    (h : ∀ z, Set.EqOn (right (X z)) (Y z) (slit p)) : C.Good Y :=
  project_out hX h (hc fun z => (C.valid hX z).right.congr (h z))

end Cable
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
