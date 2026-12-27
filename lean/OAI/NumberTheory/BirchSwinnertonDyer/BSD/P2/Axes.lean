module
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

open scoped Classical
open Set

namespace BSD.P2

structure Colors where
  Hue : Type
  Arity : Hue → Type
  [nonempty (c : Hue) : Nonempty (Arity c)]
  [finite (c : Hue) : Finite (Arity c)]

attribute [instance] Colors.nonempty Colors.finite

namespace Colors

variable (C : Colors)

/-- Blocks: ℝ-many copies per color. -/
abbrev Block := C.Hue × ℝ
abbrev Axis := (b : C.Block) × C.Arity b.1
abbrev Patch := Finset C.Block
abbrev Perm := Equiv.Perm C.Axis
abbrev Γ := C.Hue → Equiv.Perm ℝ

variable {C}

def axes (X : C.Patch) : Set C.Axis := {j | j.1 ∈ X}

@[simp] theorem mem_axes {X : C.Patch} {j} : j ∈ axes X ↔ j.1 ∈ X := Iff.rfl

theorem axes_finite (X : C.Patch) : (axes X).Finite := by
  exact (X.finite_toSet.biUnion (fun b _ =>
    finite_range (fun i : C.Arity b.1 => (⟨b,i⟩ : C.Axis)))).subset
    (fun j hj => mem_biUnion hj ⟨j.2,rfl⟩)

/-- Sends one block to another by plain copying. -/
def Copy (g : C.Perm) (c : C.Hue) (x y : ℝ) : Prop :=
  ∀ i, g ⟨(c,x),i⟩ = ⟨(c,y),i⟩

variable {g h : C.Perm} {c : C.Hue} {x y z : ℝ} {X Y Z X' Y' : C.Patch}

theorem Copy.one (c : C.Hue) (x) : Copy 1 c x x := fun _ => rfl

theorem Copy.inv (p : Copy g c x y) : Copy g⁻¹ c y x := fun i => by rw [← p i]; simp

theorem Copy.mul (p : Copy g c y z) (q : Copy h c x y) : Copy (g*h) c x z :=
  fun i => by rw [Equiv.Perm.mul_apply, q i,p i]

/-- Candidate block image: look at one arbitrary axis. -/
def nextBlock (g : C.Perm) (b : C.Block) : C.Block :=
  (g ⟨b,Classical.ofNonempty⟩).1

theorem Copy.nextBlock_eq (p : Copy g c x y) : nextBlock g (c,x) = (c,y) := by
  rw [nextBlock,p]

theorem Copy.unique (p : Copy g c x y) (q : Copy g c x z) : y = z :=
  congrArg Prod.snd (p.nextBlock_eq.symm.trans q.nextBlock_eq)

/-- X,Y are valid exceptional sets for g. -/
structure Good (g : C.Perm) (X Y : C.Patch) : Prop where
  fwd {c : C.Hue} {x : ℝ} : (c,x) ∉ X → ∃ y, (c,y) ∉ Y ∧ Copy g c x y
  bwd {c : C.Hue} {y : ℝ} : (c,y) ∉ Y → ∃ x, (c,x) ∉ X ∧ Copy g c x y

namespace Good

theorem one (X : C.Patch) : Good 1 X X :=
  ⟨fun a => ⟨_,a,Copy.one _ _⟩, fun b => ⟨_,b,Copy.one _ _⟩⟩

theorem inv (p : Good g X Y) : Good g⁻¹ Y X := by
  constructor
  · intro c y hy
    obtain ⟨x,hx,k⟩ := p.bwd hy
    exact ⟨x,hx,k.inv⟩
  · intro c x hx
    obtain ⟨y,hy,k⟩ := p.fwd hx
    exact ⟨y,hy,k.inv⟩

theorem mul (p : Good g Y Z) (q : Good h X Y) : Good (g*h) X Z := by
  constructor
  · intro c x hx
    obtain ⟨y,hy,k⟩ := q.fwd hx
    obtain ⟨z,hz,l⟩ := p.fwd hy
    exact ⟨z,hz,l.mul k⟩
  · intro c z hz
    obtain ⟨y,hy,l⟩ := p.bwd hz
    obtain ⟨x,hx,k⟩ := q.bwd hy
    exact ⟨x,hx,l.mul k⟩

theorem notMem (p : Good g X Y) {j} (a : j.1 ∉ X) : (g j).1 ∉ Y := by
  rcases j with ⟨⟨c,x⟩,i⟩
  obtain ⟨y,b,k⟩ := p.fwd a
  rwa [k]

theorem axes_iff (p : Good g X Y) (j) : (g j).1 ∈ Y ↔ j.1 ∈ X := by
  refine not_iff_not.mp ⟨fun b => ?_,p.notMem⟩
  simpa using p.inv.notMem b

theorem block_iff (p : Good g X Y) (b) : nextBlock g b ∈ Y ↔ b ∈ X :=
  p.axes_iff _

theorem copy_iff (p : Good g X Y) (k : Copy g c x y) : (c,y) ∈ Y ↔ (c,x) ∈ X := by
  rw [← k.nextBlock_eq,p.block_iff]

theorem back (p : Good g X Y) {b} (hb : b ∉ X) : nextBlock g⁻¹ (nextBlock g b) = b := by
  rcases b with ⟨c,x⟩
  obtain ⟨y,-,k⟩ := p.fwd hb
  rw [k.nextBlock_eq,k.inv.nextBlock_eq]

theorem next_fst (p : Good g X Y) {b} (hb : b ∉ X) : (nextBlock g b).1 = b.1 := by
  rcases b with ⟨c,x⟩
  obtain ⟨y,-,k⟩ := p.fwd hb
  rw [k.nextBlock_eq]

theorem mono (p : Good g X Y) (p' : Good g X' Y') (hX : X ⊆ X') : Y ⊆ Y' := by
  intro b hb
  exact (p'.inv.block_iff b).mp (hX ((p.inv.block_iff b).mpr hb))

theorem unique (p : Good g X Y) (p' : Good g X Y') : Y = Y' :=
  Finset.Subset.antisymm (p.mono p' (by rfl)) (p'.mono p (by rfl))

theorem extra (p : Good g X Y) (p' : Good g X' Y') {b} (hb : b ∈ X' \ X) :
    nextBlock g b ∈ Y' \ Y := by
  rwa [Finset.mem_sdiff, p'.block_iff,p.block_iff,← Finset.mem_sdiff]

/-- Enlarge the source exceptional set. -/
theorem enlarge (p : Good g X Y) (h : X ⊆ X') : ∃ Y', Good g X' Y' := by
  let Y' := Y ∪ X'.image (nextBlock g)
  have iff b : nextBlock g b ∈ Y' ↔ b ∈ X' := by
    constructor
    · intro hb
      by_cases a : b ∈ X
      · exact h a
      obtain ⟨d,hd,e⟩ := Finset.mem_image.mp
        ((Finset.mem_union.mp hb).resolve_left ((p.block_iff _).not.mpr a))
      have dX : d ∉ X := by rwa [← p.block_iff,e,p.block_iff]
      rwa [← p.back a,← e,p.back dX]
    · exact fun hb => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
  refine ⟨Y', ?_, ?_⟩
  · intro c x hx
    obtain ⟨y,-,k⟩ := p.fwd (fun h' => hx (h h'))
    exact ⟨y,by rwa [← k.nextBlock_eq,iff],k⟩
  · intro c y hy
    obtain ⟨x,-,k⟩ := p.bwd (fun h' => hy (Finset.mem_union_left _ h'))
    exact ⟨x,by rwa [← iff,k.nextBlock_eq],k⟩

theorem align (p : Good g X Y) (q : Good h X' Y') :
    ∃ A B D, Good g B D ∧ Good h A B := by
  obtain ⟨D,pg⟩ := p.enlarge (Finset.subset_union_left (s₂ := Y'))
  obtain ⟨A,qh⟩ := q.inv.enlarge (Finset.subset_union_right (s₁ := X))
  exact ⟨_,_,_,pg,by simpa using qh.inv⟩

end Good

section

def changes (C : Colors) : Subgroup C.Perm where
  carrier := {g | ∃ X Y, Good g X Y}
  one_mem' := ⟨_,_,Good.one ∅⟩
  inv_mem' := by rintro g ⟨_,_,p⟩; exact ⟨_,_,p.inv⟩
  mul_mem' := by
    rintro g h ⟨_,_,p⟩ ⟨_,_,q⟩
    obtain ⟨_,_,_,r,s⟩ := p.align q
    exact ⟨_,_,r.mul s⟩

abbrev G (C : Colors) := ↥C.changes

theorem exists_good (g : C.G) : ∃ X Y, Good g.val X Y := g.property

theorem align (g h : C.G) :
    ∃ A B D, Good g.val B D ∧ Good h.val A B := by
  obtain ⟨_,_,p⟩ := exists_good g
  obtain ⟨_,_,q⟩ := exists_good h
  exact p.align q

end

/-! Counts of exceptional blocks, per color. -/

def fiber (c : C.Hue) (T : Set C.Block) : Set ℝ := {x | (c,x) ∈ T}

theorem fiber_countable (c : C.Hue) {T : Set C.Block} (hT : T.Countable) :
    (fiber c T).Countable :=
  hT.preimage (fun _ _ e => congrArg Prod.snd e)

theorem fiber_finite (c : C.Hue) (X : C.Patch) : (fiber c X).Finite :=
  X.finite_toSet.preimage (fun _ _ _ _ e => congrArg Prod.snd e)

def count (X : C.Patch) (c : C.Hue) : ℤ := (fiber c X).ncard

theorem Good.bijOn (p : Good g X Y) (p' : Good g X' Y') (c : C.Hue) :
    BijOn (fun x => (nextBlock g (c,x)).2)
      (fiber c X' \ fiber c X) (fiber c Y' \ fiber c Y) := by
  constructor
  · rintro x ⟨hx,hx'⟩
    obtain ⟨y,hy,k⟩ := p.fwd hx'
    beta_reduce
    rw [k.nextBlock_eq]
    exact ⟨(p'.copy_iff k).mpr hx,hy⟩
  constructor
  · rintro x ⟨-,hx⟩ x' ⟨-,hx'⟩ e
    obtain ⟨y,-,k⟩ := p.fwd hx
    obtain ⟨y',-,k'⟩ := p.fwd hx'
    beta_reduce at e
    rw [k.nextBlock_eq,k'.nextBlock_eq] at e
    cases e
    exact k.inv.unique k'.inv
  · rintro y ⟨hy,hy'⟩
    obtain ⟨x,hx,k⟩ := p.bwd hy'
    exact ⟨x, ⟨(p'.copy_iff k).mp hy,hx⟩, congrArg Prod.snd k.nextBlock_eq⟩

theorem Good.sub_eq (p : Good g X Y) (p' : Good g X' Y') (c) :
    count X c - count Y c = count X' c - count Y' c := by
  have aux : ∀ {A B D E : C.Patch}, Good g A B → Good g D E → A ⊆ D →
      count A c - count B c = count D c - count E c := by
    intro A B D E q q' h
    have h₁ : fiber c A ⊆ fiber c D := fun _ hx => h hx
    have h₂ : fiber c B ⊆ fiber c E := fun _ hx => q.mono q' h hx
    have e₁ := ncard_sdiff_add_ncard_of_subset h₁ (fiber_finite ..)
    have e₂ := ncard_sdiff_add_ncard_of_subset h₂ (fiber_finite ..)
    have e := (q.bijOn q' c).ncard_eq
    unfold count
    omega
  obtain ⟨Z,q⟩ := p.enlarge (Finset.subset_union_left (s₂ := X'))
  rw [aux p q Finset.subset_union_left,aux p' q Finset.subset_union_right]

def defect (g : C.G) (c : C.Hue) : ℤ :=
  count (exists_good g).choose c - count (exists_good g).choose_spec.choose c

theorem defect_eq {g : C.G} (p : Good g.val X Y) (c) :
    defect g c = count X c - count Y c :=
  (exists_good g).choose_spec.choose_spec.sub_eq p c

theorem defect_inv (g : C.G) (c) : defect (g⁻¹) c = -defect g c := by
  obtain ⟨X,Y,p⟩ := exists_good g
  rw [defect_eq (g := g⁻¹) p.inv,defect_eq p,neg_sub]

theorem defect_mul (g h : C.G) (c) : defect (g*h) c = defect g c + defect h c := by
  obtain ⟨A,B,D,p,q⟩ := align g h
  rw [defect_eq (g := g*h) (p.mul q),defect_eq p,defect_eq q]
  omega

theorem defect_comm (g h : C.G) (c) : defect ((h*g)⁻¹ * (g*h)) c = 0 := by
  rw [defect_mul,defect_inv,defect_mul,defect_mul]
  omega

/-! Reserving blocks. -/

def Fix (g : C.Perm) (T : Set C.Block) : Prop :=
  ∀ ⦃c x⦄, (c,x) ∈ T → Copy g c x x

def allowed (T : Set C.Block) : Subgroup C.G where
  carrier := {g | Fix g.val T}
  one_mem' := fun _ _ _ => Copy.one _ _
  inv_mem' p := fun _ _ h => (p h).inv
  mul_mem' p q := fun _ _ h => (p h).mul (q h)

variable {T : Set C.Block}

def Away (X : C.Patch) (T : Set C.Block) : Prop := ↑X ⊆ Tᶜ

theorem Away.mono (p : Away X T) (h : Y ⊆ X) : Away Y T :=
  fun _ hy => p (h hy)

theorem Away.union (p : Away X T) (q : Away Y T) : Away (X ∪ Y) T :=
  fun _ h => (Finset.mem_union.mp h).elim (fun hx => p hx) (fun hy => q hy)

theorem Good.away (p : Good g X Y) (hx : Away X T) (hg : Fix g T) : Away Y T :=
  fun (_,_) hy ht => hx ((p.copy_iff (hg ht)).mp hy) ht

theorem allowed_good {g : C.G} (hg : g ∈ allowed T) :
    ∃ X Y, Away X T ∧ Good g.val X Y := by
  obtain ⟨X,Y,p⟩ := exists_good g
  refine ⟨X.filter (· ∉ T), Y.filter (· ∉ T), fun _ h => (Finset.mem_filter.mp h).2, ?_, ?_⟩
  · intro c x hx
    by_cases ht : (c,x) ∈ T
    · exact ⟨x,fun h => (Finset.mem_filter.mp h).2 ht,hg ht⟩
    obtain ⟨y,hy,k⟩ := p.fwd (fun a => hx (Finset.mem_filter.mpr ⟨a,ht⟩))
    exact ⟨y,fun h => hy (Finset.mem_filter.mp h).1,k⟩
  · intro c y hy
    by_cases ht : (c,y) ∈ T
    · exact ⟨y,fun h => (Finset.mem_filter.mp h).2 ht,hg ht⟩
    obtain ⟨x,hx,k⟩ := p.bwd (fun a => hy (Finset.mem_filter.mpr ⟨a,ht⟩))
    exact ⟨x,fun h => hx (Finset.mem_filter.mp h).1,k⟩

/-! Finitary permutations are locally finite. -/

theorem fix_good {g : C.G} (hg : Fix g.val (X : Set C.Block)ᶜ) : Good g.val X X :=
  ⟨fun a => ⟨_,a,hg a⟩, fun b => ⟨_,b,hg b⟩⟩

theorem finite_allowed (X : C.Patch) : Finite (allowed (X : Set C.Block)ᶜ) := by
  have := (axes_finite X).to_subtype
  refine Finite.of_injective (β := axes X → axes X)
    (fun g i => ⟨g.val.val i,((fix_good g.property).axes_iff i).mpr i.property⟩) ?_
  intro g h e
  refine Subtype.ext (Subtype.ext (Equiv.ext ?_))
  rintro ⟨⟨c,x⟩,i⟩
  by_cases hx : (c,x) ∈ X
  · exact congrArg Subtype.val (congrFun e ⟨⟨(c,x),i⟩,hx⟩)
  · exact (g.property hx i).trans (h.property hx i).symm

def finitary (C : Colors) : Set C.G :=
  {g | ∃ X : C.Patch, Fix g.val (X : Set C.Block)ᶜ}

theorem locally_finite (F : Set C.G) (h : F ⊆ C.finitary) (hF : F.Finite) :
    ∃ H : Subgroup C.G, Finite H ∧ F ⊆ H := by
  choose X p using fun g : F => h g.property
  let := hF.fintype
  refine ⟨_, finite_allowed (Finset.univ.biUnion X), fun g hg _ _ hx =>
    p ⟨g,hg⟩ (fun a => hx (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,a⟩))⟩

/-! Ordinary permutations. -/

def perm (γ : C.Γ) : C.Perm where
  toFun := fun ⟨(c,x),i⟩ => ⟨(c,γ c x),i⟩
  invFun := fun ⟨(c,x),i⟩ => ⟨(c,(γ c).symm x),i⟩
  left_inv := by rintro ⟨⟨c,x⟩,i⟩; simp
  right_inv := by rintro ⟨⟨c,x⟩,i⟩; simp

theorem perm_copy (γ : C.Γ) (c x) : Copy (perm γ) c x (γ c x) :=
  fun _ => rfl

theorem perm_good (γ : C.Γ) : Good (perm γ) ∅ ∅ := by
  constructor
  · intro c x _
    exact ⟨_,Finset.notMem_empty _,perm_copy _ _ _⟩
  · intro c y _
    obtain ⟨x,rfl⟩ := (γ c).surjective y
    exact ⟨_,Finset.notMem_empty _,perm_copy _ _ _⟩

def ordinary (C : Colors) : C.Γ →* C.G where
  toFun γ := ⟨perm γ,_,_,perm_good γ⟩
  map_one' := Subtype.ext (Equiv.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ => rfl)

theorem ordinary_copy (γ : C.Γ) (c x) :
    Copy (C.ordinary γ).val c x (γ c x) := perm_copy _ _ _

theorem ordinary_good (γ : C.Γ) :
    Good (C.ordinary γ).val ∅ ∅ := perm_good γ

def Respects (γ : C.Γ) (T : Set C.Block) : Prop :=
  ∀ ⦃c x⦄, (c,x) ∈ T → γ c x = x

theorem ordinary_allowed {γ : C.Γ} :
    C.ordinary γ ∈ allowed T ↔ Respects γ T := by
  constructor
  · exact fun h c x hx => (ordinary_copy γ c x).unique (h hx)
  · intro h c x hx
    simpa [h hx] using ordinary_copy γ c x

end Colors
end BSD.P2
end
end

/-!
## Axis combinatorics: constructing permutations

* extending a finite bijection of axes to a change of reference;
* imitating a zero-defect element by a finitary permutation;
* sandwiching the action on countably many blocks by ordinary permutations.
-/

noncomputable section

open scoped Classical
open Set Cardinal

namespace BSD.P2.Colors

section Glue

variable {α : Type} {s t : Set α}

lemma glue (e : s ≃ t) (f : ↥(sᶜ) ≃ ↥(tᶜ)) :
    ∃ g : Equiv.Perm α, (∀ x : s, g x = e x) ∧ (∀ x : ↥(sᶜ), g x = f x) := by
  refine ⟨(Equiv.Set.sumCompl s).symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.Set.sumCompl t)), ?_, ?_⟩
  · intro x
    rw [Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply]; rfl
  · intro x
    rw [Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_compl]; rfl

lemma splice {r : Set α} (hs : r ⊆ s) (ht : r ⊆ t)
    (card : #↥(s \ r) = #↥(t \ r)) :
    ∃ e : s ≃ t, ∀ x : s, (x:α) ∈ r → (e x : α) = x := by
  obtain ⟨f⟩ := Cardinal.eq.mp card
  refine ⟨(Equiv.Set.sumDiffSubset hs).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) f).trans (Equiv.Set.sumDiffSubset ht)), ?_⟩
  intro x hx
  rw [Equiv.trans_apply,Equiv.Set.sumDiffSubset_symm_apply_of_mem _ hx]
  rfl

lemma card_large [Uncountable α] (hs : s.Countable) : #↥(sᶜ) = #α :=
  mk_compl_of_infinite _ ((mk_le_aleph0_iff.mpr hs).trans_lt aleph0_lt_mk)

lemma card_large' (hs : s.Countable) (ht : ℵ₀ < #↥(tᶜ)) :
    #↥(sᶜ \ t) = #↥(tᶜ) := by
  rw [show sᶜ \ t = tᶜ \ s from inter_comm ..]
  refine le_antisymm (mk_le_mk_of_subset sdiff_subset) (le_of_not_gt ?_)
  exact fun h => (Cardinal.add_lt_of_lt ht.le h (hs.le_aleph0.trans_lt ht)).not_ge
    (le_mk_sdiff_add_mk _ _)

lemma card_rest (hs : (s \ t).Countable) (ht : ℵ₀ < #↥(tᶜ)) (h : t ⊆ s) :
    #↥(sᶜ) = #↥(tᶜ) := by
  rw [← card_large' hs ht]
  congr 2
  exact show sᶜ = (s \ t)ᶜ \ t by
    ext a
    exact ⟨fun ha => ⟨fun h => ha h.1, fun b => ha (h b)⟩, fun p ha => p.1 ⟨ha,p.2⟩⟩

lemma card_small (hs : s.Finite) : #s = s.ncard := by
  let := hs.fintype
  rw [mk_fintype,← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

lemma card_balanced {r : Set α} (hr : rᶜ.Finite)
    (hs : s ⊆ rᶜ) (ht : t ⊆ rᶜ) (e : s.ncard = t.ncard) :
    #↥(sᶜ \ r) = #↥(tᶜ \ r) := by
  have eq (a : Set α) : aᶜ \ r = rᶜ \ a := inter_comm ..
  rw [eq s,eq t,card_small (hr.sdiff),card_small (hr.sdiff)]
  congr 1
  have h₁ := ncard_sdiff_add_ncard_of_subset hs hr
  have h₂ := ncard_sdiff_add_ncard_of_subset ht hr
  omega

end Glue

variable {C : Colors} {X Y : C.Patch} {T : Set C.Block}

/-- Enough axes remain after reservation of T. -/
@[expose] public def Room (T : Set C.Block) : Prop :=
  ∀ c, ℵ₀ < #↥((fiber c T)ᶜ)

public theorem room_countable (hT : T.Countable) : Room T := fun c => by
  rw [card_large (fiber_countable c hT)]
  exact aleph0_lt_mk

public theorem room_empty : Room (∅ : Set C.Block) := room_countable countable_empty

public theorem Room.union_countable (hT : Room T) {D} (hD : D.Countable) : Room (T ∪ D) :=
  fun c => by
    change ℵ₀ < #↥((fiber c T ∪ fiber c D)ᶜ)
    rw [compl_union, inter_comm]
    change ℵ₀ < #↥((fiber c D)ᶜ \ fiber c T)
    rw [card_large' (fiber_countable c hD) (hT c)]
    exact hT c

def outside (e : ∀ c : C.Hue, ↥((fiber c X)ᶜ) ≃ ↥((fiber c Y)ᶜ)) :
    ↥((axes X)ᶜ) ≃ ↥((axes Y)ᶜ) where
  toFun := fun ⟨⟨(c,x),i⟩,hx⟩ =>
    let y := e c ⟨x,hx⟩
    ⟨⟨(c,y),i⟩,y.property⟩
  invFun := fun ⟨⟨(c,y),i⟩,hy⟩ =>
    let x := (e c).symm ⟨y,hy⟩
    ⟨⟨(c,x),i⟩,x.property⟩
  left_inv := by rintro ⟨⟨⟨c,x⟩,i⟩,hx⟩; simp
  right_inv := by rintro ⟨⟨⟨c,y⟩,i⟩,hy⟩; simp

lemma extend_of_card (hX : Away X T) (hY : Away Y T)
    (card : ∀ c : C.Hue, #↥((fiber c X)ᶜ \ fiber c T) = #↥((fiber c Y)ᶜ \ fiber c T))
    (a : axes X ≃ axes Y) :
    ∃ g ∈ allowed T, Good g.val X Y ∧ ∀ i : axes X, g.val i = a i := by
  choose e he using fun (c : C.Hue) =>
    splice (r := fiber c T) (s := (fiber c X)ᶜ) (t := (fiber c Y)ᶜ)
       (fun _ ht hx => hX hx ht) (fun _ ht hy => hY hy ht) (card c)
  obtain ⟨g,hg,hout⟩ := glue a (outside e)
  have cp (c : C.Hue) (x : ↥((fiber c X)ᶜ)) : Copy g c x (e c x) :=
    fun i => hout ⟨⟨(c,x),i⟩,x.property⟩
  have p : Good g X Y := by
    constructor
    · intro c x hx
      exact ⟨_,(e c ⟨x,hx⟩).property,cp c ⟨x,hx⟩⟩
    · intro c y hy
      obtain ⟨x,h⟩ := (e c).surjective ⟨y,hy⟩
      exact ⟨x,x.property,by simpa [h] using cp c x⟩
  refine ⟨⟨g,X,Y,p⟩,?_,p,hg⟩
  intro c x hx
  have hn : (c,x) ∉ X := fun h => hX h hx
  simpa [he c ⟨x,hn⟩ hx] using cp c ⟨x,hn⟩

/-- Any bijection on patches away from reserved blocks
extends to a change of reference, fixing reserved blocks. -/
public theorem extend (hT : Room T) (hX : Away X T) (hY : Away Y T)
    (a : axes X ≃ axes Y) :
    ∃ g ∈ allowed T, Good g.val X Y ∧ ∀ i : axes X, g.val i = a i :=
  extend_of_card hX hY (fun c => by
    rw [card_large' (fiber_finite c X).countable (hT c),
      card_large' (fiber_finite c Y).countable (hT c)]) a

/-- Elements with zero count defect can be imitated by finitary ones
on any exceptional set. -/
public theorem imitate (g : C.G) (hz : ∀ c, defect g c = 0)
    (p : Good g.val X Y) :
    ∃ k ∈ C.finitary, Good k.val X Y ∧ EqOn k.val g.val (axes X) := by
  let Z := X ∪ Y
  let R := (Z : Set C.Block)ᶜ
  have hX : Away X R := fun _ hx ht => ht (Finset.mem_union_left Y hx)
  have hY : Away Y R := fun _ hy ht => ht (Finset.mem_union_right X hy)
  let a : axes X ≃ axes Y := g.val.subtypeEquiv fun i => (p.axes_iff i).symm
  refine (extend_of_card hX hY ?_ a).imp (fun k ⟨hk,q,e⟩ => ⟨⟨Z,hk⟩,q,fun i hi => e ⟨i,hi⟩⟩)
  intro c
  apply card_balanced
  · change ((fiber c Z)ᶜᶜ).Finite
    rw [compl_compl]
    exact fiber_finite ..
  · exact fun _ hx => hX hx
  · exact fun _ hy => hY hy
  · have e := hz c
    rw [defect_eq p,sub_eq_zero,count,count] at e
    exact_mod_cast e

lemma extend_partial {s t : Set ℝ} (hs : (s \ t).Countable) (ht : ℵ₀ < #↥(tᶜ)) (h : t ⊆ s)
    (f : s → ℝ) (hf : Function.Injective f) (fix : ∀ x : s, (x : ℝ) ∈ t → f x = x) :
    ∃ k : Equiv.Perm ℝ, ∀ x : s, k x = f x := by
  have hit : t ⊆ range f := fun x hx => ⟨⟨x,h hx⟩,fix _ hx⟩
  have a : {x : s | (x : ℝ) ∈ s \ t}.Countable := hs.preimage Subtype.val_injective
  have b : (range f \ t).Countable := by
    refine (a.image f).mono ?_
    rintro y ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,⟨x.prop, fun p => hx ((fix x p).symm ▸ p)⟩,rfl⟩
  obtain ⟨e⟩ := Cardinal.eq.mp ((card_rest hs ht h).trans (card_rest b ht hit).symm)
  obtain ⟨k,h,-⟩ := glue (Equiv.ofInjective f hf) e
  exact ⟨k,fun x => by simpa using h x⟩

lemma move_color (c : C.Hue) (g : C.Perm) (p : Good g X Y)
    (hT : Room T) (hX : Away X T) (hg : Fix g T)
    {s : Set ℝ} (hs : (s \ fiber c T).Countable) (ht : fiber c T ⊆ s) :
    ∃ f k : Equiv.Perm ℝ, (∀ x ∈ fiber c T, f x = x ∧ k x = x) ∧
      ∀ x ∈ s, (c,k x) ∉ X ∧ Copy g c (k x) (f x) := by
  have htc := hT c
  obtain ⟨e,he⟩ := splice (r := fiber c T) (s := (∅ : Set ℝ)ᶜ) (t := (fiber c X)ᶜ)
    (by simp) (fun _ ht hx => hX hx ht) (by
      rw [card_large' countable_empty htc, card_large' (fiber_finite c X).countable htc])
  let a (x : s) := e ⟨x,by simp⟩
  obtain ⟨k,hk⟩ := extend_partial hs htc ht (fun x => (a x : ℝ)) (by
    intro x y h
    have hh := congrArg Subtype.val (e.injective (Subtype.ext h))
    exact Subtype.ext hh) (fun x => he ⟨x,by simp⟩)
  have avoid (x : s) : (c,k x) ∉ X := by rw [hk x]; exact (a x).property
  choose b _ hb using fun x => p.fwd (avoid x)
  have kfix (x : s) (hx : (x : ℝ) ∈ fiber c T) : k x = x := (hk x).trans (he _ hx)
  have bfix (x : s) (hx : (x : ℝ) ∈ fiber c T) : b x = x := by
    have q := hb x
    rw [kfix x hx] at q
    exact q.unique (hg hx)
  obtain ⟨f,hf⟩ := extend_partial hs htc ht b (by
    intro x y h
    have q := (hb x).inv
    rw [h] at q
    exact Subtype.ext (k.injective (q.unique (hb y).inv))) bfix
  have cp (x : s) : Copy g c (k x) (f x) := by rw [hf x]; exact hb x
  refine ⟨f,k,?_,fun x hx => ⟨avoid ⟨x,hx⟩,cp ⟨x,hx⟩⟩⟩
  intro x hx
  exact ⟨(hf ⟨x,ht hx⟩).trans (bfix _ hx), kfix ⟨x,ht hx⟩ hx⟩

/-- By pre- and post-composing a change of reference with ordinary
permutations we get a permutation fixing any given countable set. -/
public theorem move (hT : Room T) (g : C.G) (hg : g ∈ allowed T)
    {D : Set C.Block} (hD : D.Countable) :
    ∃ f k : C.Γ, Respects f T ∧ Respects k T ∧
      (C.ordinary f)⁻¹ * (g * C.ordinary k) ∈ allowed D := by
  obtain ⟨X,Y,hX,p⟩ := allowed_good hg
  choose f k h fix using fun c =>
    move_color c g.val p hT hX hg (s := fiber c (D ∪ T))
      ((fiber_countable c hD).mono fun _ h => h.1.resolve_right h.2)
      (fun _ => Or.inr)
  refine ⟨f,k,fun c x hx => (h c x hx).1,fun c x hx => (h c x hx).2,?_⟩
  intro c x hx
  exact (ordinary_copy f c x).inv.mul ((fix c x (Or.inl hx)).2.mul (ordinary_copy k c x))

public theorem fresh (hT : Room T) (c : C.Hue) : ∃ x, (c,x) ∉ T := by
  have := aleph0_lt_mk_iff.mp (hT c)
  let x : ↥((fiber c T)ᶜ) := Classical.ofNonempty
  exact ⟨x,x.prop⟩

end BSD.P2.Colors

end
end OAI.NumberTheory.BirchSwinnertonDyer
