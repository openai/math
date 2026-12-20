module
public import OAI.NumberTheory.BSD.C02.Sync.Emp
public import OAI.NumberTheory.BSD.C02.Sync.Deck
public import OAI.NumberTheory.HeckeWeil.G.Mix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync

open HeckeWeil.AR HeckeWeil.G Web Emp Filter
open scoped Topology

variable {F : Frame} [Copies F] {A B : F}

def Test.slide (m : Test A) (t : ℝ) : Test A :=
  .act (F.unitor A) (.ten m (.anchor _ t))

lemma Test.eval_slide (m : Test A) (t : ℝ) (X : Web F) [Lat X] [Blocks X] :
    (m.slide t).eval X = shift (m.eval X) t := by
  simp [slide, HeckeWeil.AR.anchor, ten_shift, Lat.act_shift]

variable {J : Type} [Fintype J] [Nonempty J]
  {W : J → Web F} [∀ i, Lat (W i)] [∀ i, Blocks (W i)]

@[simp] lemma pr_eval (i : J) (m : Test A) :
    pr i (m.eval (prod W)) = m.eval (W i) := by
  induction m <;> simp [*]

structure Attuned (x : prod W A) : Prop where
  tight : Tight x
  agrees (m : Test A) (i j : J) :
    pair (pr i x) (m.eval (W i)) = pair (pr j x) (m.eval (W j))

namespace Attuned
variable {x : prod W A}

lemma longitude (hx : Attuned x) (i : J) : len (pr i x) = len x :=
  (len_eq_of_all x fun j => by simpa using hx.agrees (.anchor _ 1) j i).symm

lemma pr_tight (hx : Attuned x) (i : J) : Tight (pr i x) :=
  (tight_iff _).mp hx.tight i

lemma gate (hx : Attuned x) (g : A ⟶ᵍ B) : Attuned (g ▷ᵍ x) where
  tight := hx.tight.gact g
  agrees m i j := by
    rw [pr_act, pr_act, ← pair_act g⁻¹ᵍ, Web.inv_act]
    conv_rhs => rw [← pair_act g⁻¹ᵍ, Web.inv_act]
    simpa only [Test.eval] using hx.agrees (.act g⁻¹ᵍ m) i j

lemma mixing (I : Slots) (g : I.GLQ) {x : prod W (F.copy I ▣ A)} (hx : Attuned x) :
    Attuned (mix I g x) where
  tight := tight_mix I g hx.tight
  agrees m i j := by
    rw [pr_mix, pr_mix, ← pair_mix I g.symm, mix_symm]
    conv_rhs => rw [← pair_mix I g.symm, mix_symm]
    simpa only [Test.eval] using hx.agrees (.mix I g.symm m) i j

end Attuned

abbrev SetsOf (X : Web F) := ∀ A, Set (X A)

structure RotClosed {X : Web F} [Lat X] [Blocks X] (s : SetsOf X) : Prop where
  gate {A B : F} (g : A ⟶ᵍ B) {x} (hx : x ∈ s A) : g ▷ᵍ x ∈ s B
  mixing {A : F} (I : Slots) (g : I.GLQ) {x} (hx : x ∈ s (F.copy I ▣ A)) :
    mix I g x ∈ s _

variable [∀ i, Conic (W i)]

structure BaseTune (s : SetsOf (prod W)) : Prop where
  attuned {A : F} {x} : x ∈ s A → Attuned x
  test {A : F} (m : Test A) : m.eval (prod W) ∈ s A
  tensor {A B : F} {x y} : x ∈ s A → y ∈ s B → x ⊗ᵍ y ∈ s _
  dilation {A : F} {x} : x ∈ s A → ∀ t : ℝ, dil t x ∈ s A

structure Strong (s : SetsOf (prod W)) : Prop extends BaseTune s where
  centered {A : F} {x} : x ∈ s A → Center (dev x)

structure Book (s : SetsOf (prod W)) : Prop extends BaseTune s, RotClosed s where
  array {A : F} (I : Slots) {x : I → prod W A} (h : ∀ i, x i ∈ s A) : stack I x ∈ s _

variable {s : SetsOf (prod W)}

lemma BaseTune.scalar (h : BaseTune s) (A : F) (t : ℝ) : anchor t ∈ s A :=
  h.test (.anchor A t)

lemma BaseTune.zero (h : BaseTune s) (A : F) : 0 ∈ s A := by simpa using h.scalar A 0

lemma BaseTune.slide (h : BaseTune s) (r : RotClosed s) {x} (hx : x ∈ s A) (t : ℝ) :
    shift x t ∈ s A := by
  simpa [anchor, ten_shift, Lat.act_shift] using
    r.gate (F.unitor A) (h.tensor hx (h.scalar _ t))

private def collect {X : Web F} (c : Set (SetsOf X)) : SetsOf X :=
  fun A => {x | ∃ i : c, x ∈ i.val A}

private lemma base_collect (c : Set (SetsOf (prod W))) (d : IsChain (· ≤ ·) c)
    (b : ∀ i : c, BaseTune i.val) (i : c) :
    BaseTune (collect c) where
  attuned := by rintro _ _ ⟨j,h⟩; exact (b j).attuned h
  test m := ⟨i, (b i).test m⟩
  tensor := by
    rintro _ _ _ _ ⟨j,h⟩ ⟨k,g⟩
    obtain ⟨l,a,e⟩ := d.directedOn.directed_val j k
    exact ⟨l, (b l).tensor (a _ h) (e _ g)⟩
  dilation := by rintro _ _ ⟨j,h⟩ t; exact ⟨j, (b j).dilation h t⟩

lemma Strong.maximal (h : Strong s) : ∃ t, s ≤ t ∧ Maximal Strong t := by
  refine zorn_le_nonempty₀ {t | Strong t} ?_ s h
  intro c b d t ht
  refine ⟨collect c, ?_, fun z hz _ _ hx => ⟨⟨z,hz⟩, hx⟩⟩
  have e (i : c) : Strong i.val := b i.property
  exact { toBaseTune := base_collect c d (fun i => (e i).toBaseTune) ⟨t,ht⟩
          centered := by rintro _ _ ⟨j,hj⟩; exact (e j).centered hj }

lemma Book.maximal (h : Book s) : ∃ t, s ≤ t ∧ Maximal Book t := by
  refine zorn_le_nonempty₀ {t | Book t} ?_ s h
  intro c b d t ht
  refine ⟨collect c, ?_, fun z hz _ _ hx => ⟨⟨z,hz⟩, hx⟩⟩
  have e (i : c) : Book i.val := b i.property
  let : Nonempty c := ⟨⟨t,ht⟩⟩
  exact {
    toBaseTune := base_collect c d (fun i => (e i).toBaseTune) ⟨t,ht⟩
    gate := by rintro _ _ g _ ⟨j,hj⟩; exact ⟨j, (e j).gate g hj⟩
    mixing := by rintro _ I g _ ⟨j,hj⟩; exact ⟨j, (e j).mixing I g hj⟩
    array := by
      intro A I x hx
      choose f hf using show ∀ i, ∃ j : c, x i ∈ j.val A from hx
      obtain ⟨k,hk⟩ := d.directedOn.directed_val.finite_le f
      exact ⟨k, (e k).array I fun i => hk i _ (hf i)⟩
  }

/-! ## Rotational saturation -/

section
variable {X : Web F} [Lat X] [Blocks X]

lemma RotClosed.ungate {s : SetsOf X} (h : RotClosed s)
    (g : A ⟶ᵍ B) {x} (hx : g ▷ᵍ x ∈ s B) : x ∈ s A := by
  simpa only [Web.inv_act] using h.gate g⁻¹ᵍ hx

/-- Membership in the rotational saturation. -/
inductive Orbit (s : SetsOf X) : ∀ {A : F}, X A → Prop
  | start {A : F} {x} (hx : x ∈ s A) : Orbit s x
  | gate {A B : F} (g : A ⟶ᵍ B) {x} : Orbit s x → Orbit s (g ▷ᵍ x)
  | mixing {A : F} (I : Slots) (g : I.GLQ) {x : X (F.copy I ▣ A)} :
    Orbit s x → Orbit s (mix I g x)

def orbits (s : SetsOf X) : SetsOf X := fun _ => {x | Orbit s x}

lemma rotClosed_orbits (s : SetsOf X) : RotClosed (orbits s) :=
  ⟨Orbit.gate, Orbit.mixing⟩

namespace Orbit
variable {s : SetsOf X}

lemma ungate (g : A ⟶ᵍ B) {x} (hx : Orbit s (g ▷ᵍ x)) : Orbit s x :=
  (rotClosed_orbits s).ungate g hx

lemma swap {x : X A} {y : X B} (h : Orbit s (x ⊗ᵍ y)) : Orbit s (y ⊗ᵍ x) := by
  simpa only [act_swap] using h.gate (F.swap _ _)

lemma tensor_left {x : X A} (hx : Orbit s x) (y : X B)
    (h : ∀ {C} {z}, z ∈ s C → Orbit s (z ⊗ᵍ y)) :
    Orbit s (x ⊗ᵍ y) := by
  induction hx with
  | start hz => exact h hz
  | gate g _ ih => simpa only [act_par, act_id] using ih.gate (g ⊠ᵍ F.id B)
  | mixing I g _ ih =>
    apply ungate (F.assoc ..)
    rw [← Blocks.mix_ten]
    exact (ih.gate _).mixing _ _

lemma tensor {x : X A} {y : X B} (hx : Orbit s x) (hy : Orbit s y)
    (h : ∀ {C D} {u v}, u ∈ s C → v ∈ s D → Orbit s (u ⊗ᵍ v)) :
    Orbit s (x ⊗ᵍ y) :=
  hx.tensor_left _ fun hu => (hy.tensor_left _ fun hv => h hv hu).swap

end Orbit

omit [Copies F] [Blocks X] in
lemma gate_dev (g : A ⟶ᵍ B) (x : X A) : g ▷ᵍ dev x = dev (g ▷ᵍ x) := by
  simp [dev, Lat.act_shift]

end

lemma strong_orbits
    (test : ∀ {A : F} (m : Test A), m.eval (prod W) ∈ s A)
    (att : ∀ {A : F} {x}, x ∈ s A → Attuned x)
    (cen : ∀ {A : F} {x}, x ∈ s A → Center (dev x))
    (scale : ∀ {A : F} {x}, x ∈ s A → ∀ t : ℝ, dil t x ∈ s A)
    (ten : ∀ {A B : F} {x y}, x ∈ s A → y ∈ s B → Orbit s (x ⊗ᵍ y)) :
    Strong (orbits s) where
  test m := Orbit.start (test m)
  attuned := by
    intro _ x hx
    induction hx with
    | start h => exact att h
    | gate _ _ ih => exact ih.gate _
    | mixing _ _ _ ih => exact ih.mixing _ _
  centered := by
    intro _ x hx
    induction hx with
    | start h => exact cen h
    | gate _ _ ih => rw [← gate_dev]; exact ih.act _
    | mixing _ _ _ ih => rwa [dev_mix, center_mix]
  dilation := by
    intro _ x hx t
    change Orbit s (dil t x)
    induction hx with
    | start h => exact .start (scale h _)
    | gate _ _ ih => rw [← act_dil]; exact ih.gate _
    | mixing _ _ _ ih => rw [← mix_dil]; exact ih.mixing _ _
  tensor hx hy := Orbit.tensor hx hy ten

lemma strong_rotation (h : Maximal Strong s) : RotClosed s := by
  have e : s ≤ orbits s := fun _ _ hx => Orbit.start hx
  have g : Strong (orbits s) := strong_orbits h.1.test h.1.attuned h.1.centered
    h.1.dilation fun hx hy => .start (h.1.tensor hx hy)
  rw [le_antisymm e (h.2 g e)]
  exact rotClosed_orbits _

/-! ## Saturation of maximal books -/

def stripped {X : Web F} (r : SetsOf X) (B : F) : SetsOf X :=
  fun _ => {x | x ⊗ᵍ (0 : X B) ∈ r _}

def saturate {X : Web F} (r : SetsOf X) : SetsOf X :=
  fun A => {x | ∃ B, x ∈ stripped r B A}

omit [Copies F] in
lemma tight_unpad {X : Web F} [Lat X] {x : X A}
    (h : Tight (x ⊗ᵍ (0 : X B))) : Tight x := by
  have d : Tendsto (fun t => clip x (-t) t) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [← X.dist_ten_r _ x (0 : X B), clip, anchor, Lat.inf_ten,
      Lat.sup_ten, Lat.shift_ten, ten_zero]
    exact tendsto_iff_dist_tendsto_zero.mp h.tendsto_clip
  exact isClosed_tight.mem_of_tendsto d (.of_forall fun _ => (capped_clip ..).tight)

omit [∀ i, Conic (W i)] in
lemma Attuned.unpad {x : prod W A} (h : Attuned (x ⊗ᵍ (0 : prod W B))) :
    Attuned x where
  tight := tight_unpad h.tight
  agrees m i j := by
    simpa [pair] using h.agrees (.ten m (.anchor B 0)) i j

namespace Book

lemma stripped_directed (h : Book s) : Directed (· ≤ ·) (stripped s) := by
  have e (B C) : stripped s B ≤ stripped s (B ▣ C) := by
    intro A x hx
    change x ⊗ᵍ 0 ∈ s (A ▣ (B ▣ C))
    change x ⊗ᵍ 0 ∈ s (A ▣ B) at hx
    simpa using h.gate (F.assoc ..) (h.tensor hx (h.zero C))
  intro B C
  refine ⟨B ▣ C, e B C, (e C B).trans ?_⟩
  intro A x hx
  change x ⊗ᵍ 0 ∈ s (A ▣ (B ▣ C))
  change x ⊗ᵍ 0 ∈ s (A ▣ (C ▣ B)) at hx
  simpa using h.gate (F.id A ⊠ᵍ F.swap C B) hx

lemma le_saturate (h : Book s) : s ≤ saturate s :=
  fun _ _ hx => ⟨F.unit, h.tensor hx (h.zero _)⟩

lemma saturated (h : Book s) : Book (saturate s) where
  test m := h.le_saturate _ (h.test m)
  attuned := by
    rintro A x ⟨B,hx⟩
    exact Attuned.unpad (B := B) (h.attuned hx)
  tensor := by
    rintro A B x y ⟨C,hx⟩ ⟨D,hy⟩
    refine ⟨C ▣ D, ?_⟩
    simp only [stripped, Set.mem_ofPred_eq] at hx hy ⊢
    simpa using h.gate (F.shuffle ..) (h.tensor hx hy)
  dilation := by
    rintro A x ⟨B,hx⟩ t
    refine ⟨B, ?_⟩
    simp only [stripped, Set.mem_ofPred_eq] at hx ⊢
    simpa [← ten_dil] using h.dilation hx t
  gate := by
    rintro A B g x ⟨C,hx⟩
    refine ⟨C, ?_⟩
    simp only [stripped, Set.mem_ofPred_eq] at hx ⊢
    simpa using h.gate (g ⊠ᵍ F.id C) hx
  mixing := by
    rintro A I g x ⟨B,hx⟩
    refine ⟨B, ?_⟩
    simp only [stripped, Set.mem_ofPred_eq] at hx ⊢
    apply h.ungate (F.assoc ..)
    rw [← Blocks.mix_ten]
    exact h.mixing I _ (h.gate _ hx)
  array := by
    intro A I x hx
    choose b hb using show ∀ i, ∃ B, x i ∈ stripped s B A from hx
    let : Nonempty F := ⟨A⟩
    obtain ⟨B,l⟩ := h.stripped_directed.finite_le b
    refine ⟨B, ?_⟩
    simp only [stripped, Set.mem_ofPred_eq]
    apply h.ungate (F.assoc ..)
    rw [Blocks.stack_ten]
    exact h.array I fun i => l i _ (hb i)

lemma unpad (h : Maximal Book s) {x} (hx : x ⊗ᵍ 0 ∈ s (A ▣ B)) : x ∈ s A :=
  h.2 h.1.saturated h.1.le_saturate _ ⟨B, hx⟩

lemma closure_book (h : Book s) : Book (fun A => closure (s A)) where
  test m := subset_closure (h.test m)
  attuned := by
    intro A x hx
    refine ⟨closure_minimal (fun _ hy => (h.attuned hy).tight) isClosed_tight hx, ?_⟩
    intro m i j
    let f (i) (x : prod W A) := pair (pr i x) (m.eval (W i))
    have c (i) : Continuous (f i) := (continuous_pr i).pair continuous_const
    exact closure_minimal (fun _ hy => (h.attuned hy).agrees m i j)
      (isClosed_eq (c i) (c j)) hx
  tensor := by
    intro A B x y hx hy
    exact Set.MapsTo.closure (s := s A ×ˢ s B)
      (fun _ hz => h.tensor hz.1 hz.2) continuous_ten
      (x := (x,y)) (by rw [closure_prod_eq]; exact ⟨hx,hy⟩)
  dilation hx t := Set.MapsTo.closure (f := dil t) (fun _ hy => h.dilation hy _)
    (by fun_prop) hx
  gate g _ hx := Set.MapsTo.closure (fun _ => h.gate g) (continuous_act _ _) hx
  mixing I g _ hx := Set.MapsTo.closure (fun _ => h.mixing I g) (continuous_mix I g) hx
  array := by
    intro A I x hx
    refine Set.MapsTo.closure (s := Set.univ.pi fun _ => s A)
      (fun _ hy => h.array I fun i => hy i trivial) (continuous_stack I) ?_
    rw [closure_pi_set]
    exact fun i _ => hx i

lemma closed (h : Maximal Book s) (A : F) : IsClosed (s A) :=
  isClosed_of_closure_subset
    (h.2 h.1.closure_book (fun _ => subset_closure) A)

end Book

end OAI.NumberTheory.BSD.C02.Sync
