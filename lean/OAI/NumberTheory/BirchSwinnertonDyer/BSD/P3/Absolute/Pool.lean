module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Negative

/-!
# Product over sector tuples

Split the all-sector palette rectangle on a face into its atoms.
In any good degree, this presents the unsplit value of the ledger
as a finite product. This follows by a binary recursion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open scoped FastTower FastRoll
open Mobile


variable {J : Finset ℝ} {s t : Faces J} {i j : ℝ}
variable {W V : Coloring} {a b : ℝ → Tile p W}

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {X Y Z R : 𝒜} {f : X ⟶ Y} {g : X ⟶ Z}

private lemma separate (h : IsCompl (kernelSubobject f) (kernelSubobject g))
    {x y : R ⟶ X} (a : x ≫ f = y ≫ f) (b : x ≫ g = y ≫ g) : x = y := by
  apply sub_eq_zero.mp
  rw [← Subobject.image_eq_bot_iff,← le_bot_iff, ← h.inf_eq_bot,le_inf_iff]
  simp [Subobject.image_le_kernel_iff,Preadditive.sub_comp,a,b]

private lemma split_kernel [Epi f]
    (h : IsCompl (kernelSubobject f) (kernelSubobject g)) (x : R ⟶ Y) :
    ∃ z : R ⟶ X, z ≫ f = x ∧ z ≫ g = 0 := by
  let i := (kernelSubobject g).arrow
  have : Mono (i ≫ f) := by
    rw [← Subobject.kernel_eq_bot_iff, Subobject.kernel_comp,
      ← (Subobject.push_injective i).eq_iff,Subobject.push_pull,Subobject.push_bot,
      Subobject.image_arrow,h.symm.inf_eq_bot]
  have : Epi (i ≫ f) := by
    rw [← Subobject.image_eq_top_iff, Subobject.image_comp,
      ← (Subobject.pull_injective f).eq_iff,Subobject.pull_push,Subobject.pull_top,
      Subobject.image_arrow,h.sup_eq_top]
  have := isIso_of_mono_of_epi (i ≫ f)
  have e : i ≫ g = 0 := Subobject.le_kernel_iff.mp le_rfl
  exact ⟨x ≫ inv (i ≫ f) ≫ i, by simp, by simp [e]⟩

private lemma glue (h : IsCompl (kernelSubobject f) (kernelSubobject g))
    (_ : Epi f) (_ : Epi g) (x : R ⟶ Y) (y : R ⟶ Z) :
    ∃ z : R ⟶ X, z ≫ f = x ∧ z ≫ g = y := by
  obtain ⟨u, hu⟩ := split_kernel h x
  obtain ⟨v, hv⟩ := split_kernel h.symm y
  exact ⟨u+v, by simp [Preadditive.add_comp,hu,hv]⟩

end

structure Fission (J : Finset ℝ) (I : Type) (p : Nat.Primes)
    (C : Type*) [Category* C] [Abelian C] extends Layout J I p where
  K : Ledger I p (Event p) C
  fork {i : I} {P Q R : Runs I p} {D} (h : Fork i P Q R) :
    Good P.active D → IsCompl (kernelSubobject (K.res h.l.le D)) (kernelSubobject (K.res h.r.le D))
  press_epi {P Q : Runs I p} {D} (h : Press P Q) : Good P.active D → Epi (K.res h.le D)

namespace Fission

variable (N : Fission J I p C)

abbrev pool (P : Pool p W s) := N.mask s P.area

variable {P Q R : Pool p W s}

lemma pool_le (h : Q ≤ P) : N.pool P ≤ N.pool Q :=
  N.mask_le le_rfl fun _ hi => by
    rw [Pool.area_eq _ hi,Pool.area_eq _ hi]
    exact Pool.region_mono (h _)

lemma pool_at (P : Pool p W s) (i : s.val) :
    (N.pool P).d (N.axis i) = Pool.region (P i) :=
  (N.mask_at _ i.2).trans (P.area_eq i.2)

lemma pool_narrow {i : s.val} (h : Q ≤ P) (k : ∀ j, j ≠ i → Q j = P j) :
    Narrow (N.axis i) (N.pool P) (N.pool Q) where
  axes := rfl
  depth := (N.pool_le h).2
  here := N.here i.2
  rest := by
    intro _ n hg
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
    rw [show j = (⟨j,hj⟩ : s.val).val from rfl,N.pool_at,N.pool_at,k]
    exact fun e => n (congrArg (N.axis ∘ Subtype.val) e)

lemma pool_fork {i : s.val} (h : Pool.Cut P Q R i) :
    Fork (N.axis i) (N.pool P) (N.pool Q) (N.pool R) where
  l := N.pool_narrow h.left.le h.keepL
  r := N.pool_narrow h.right.le h.keepR
  union := by rw [N.pool_at,N.pool_at,N.pool_at,Pool.region_union,h.union]
  disjoint := by rw [N.pool_at,N.pool_at]; exact Pool.region_disj h.disj

variable {D : T I p}

lemma pool_ext (hd : Good (N.axes s) D) {X : C}
    (h : Pool.Live P) {f g : X ⟶ N.K.obj (N.pool P) D}
    (k : ∀ α : Tag p W s, ∀ e : α.single ≤ P,
      f ≫ N.K.res (N.pool_le e) D = g ≫ N.K.res (N.pool_le e) D) :
    f = g := by
  induction P using WellFoundedLT.induction with
  | ind P ih =>
    rcases h.split with ⟨α,rfl⟩ | ⟨Q,R,i,hQ,hR,c⟩
    · simpa [Ledger.res] using k α le_rfl
    · refine separate (N.fork (N.pool_fork c) hd)
        (ih Q c.left hQ ?_) (ih R c.right hR ?_)
      · intro α e
        rw [Category.assoc,Category.assoc,Ledger.tr_comp]
        exact k α (e.trans c.left.le)
      · intro α e
        rw [Category.assoc,Category.assoc,Ledger.tr_comp]
        exact k α (e.trans c.right.le)

lemma pool_lift (hd : Good (N.axes s) D) {X : C}
    (h : Pool.Live P) (f : ∀ α : Tag p W s, X ⟶ N.K.obj (N.shardRow α) D) :
    ∃ x : X ⟶ N.K.obj (N.pool P) D, ∀ α : Tag p W s, ∀ e : α.single ≤ P,
      x ≫ N.K.res (N.pool_le e) D = f α := by
  induction P using WellFoundedLT.induction with
  | ind P ih =>
    rcases h.split with ⟨α,rfl⟩ | ⟨Q,R,i,hQ,hR,c⟩
    · refine ⟨f α, fun β e => ?_⟩
      cases Pool.eq_of_le e
      simp [Ledger.res]
    · obtain ⟨x,hx⟩ := ih Q c.left hQ
      obtain ⟨y,hy⟩ := ih R c.right hR
      have cf := N.pool_fork c
      obtain ⟨z,rfl,rfl⟩ := glue (N.fork cf hd)
        (N.press_epi cf.l.toPress hd)
        (N.press_epi cf.r.toPress hd) x y
      refine ⟨z, fun α e => ?_⟩
      rcases c.cases e with u|u
      · rw [← hx α u,Category.assoc,Ledger.tr_comp]
      · rw [← hy α u,Category.assoc,Ledger.tr_comp]

lemma pool_top :
    N.pool (⊤ : Pool p W s) = N.full s := by rw [pool,Pool.area_top]

/-- Sector projection. -/
abbrev spot (D) (α : Tag p W s) :
    N.K.obj (N.full s) D ⟶ N.K.obj (N.shardRow α) D :=
  N.K.res (N.full_mask s α.mask) D

lemma spot_ext (hd : Good (N.axes s) D) {X : C}
    {f g : X ⟶ N.K.obj (N.full s) D}
    (k : ∀ α : Tag p W s, f ≫ N.spot D α = g ≫ N.spot D α) : f = g := by
  have e := N.pool_top (W := W) (s := s)
  have := N.K.tr_iso e.ge (le_refl D) e.le le_rfl
  rw [← cancel_mono (N.K.res e.ge D)]
  refine N.pool_ext hd Pool.live_top ?_
  intro α h
  rw [Category.assoc,Category.assoc,Ledger.tr_comp]
  exact k α

lemma spot_lift (hd : Good (N.axes s) D) {X : C}
    (f : ∀ α : Tag p W s, X ⟶ N.K.obj (N.shardRow α) D) :
    ∃ x : X ⟶ N.K.obj (N.full s) D, ∀ α, x ≫ N.spot D α = f α := by
  obtain ⟨x,k⟩ := N.pool_lift hd Pool.live_top f
  refine ⟨x ≫ N.K.res N.pool_top.le D, fun α => ?_⟩
  rw [Category.assoc,Ledger.tr_comp]
  exact k α le_top

/-- Sector inclusion by zero extension. -/
def beam (hd : Good (N.axes s) D) (α : Tag p W s) :
    N.K.obj (N.shardRow α) D ⟶ N.K.obj (N.full s) D :=
  (N.spot_lift hd (fun β => if h : α = β then eqToHom (by rw [h]) else 0)).choose

variable {α β : Tag p W s} (hd : Good (N.axes s) D)

lemma beam_spot (α : Tag p W s) :
    N.beam hd α ≫ N.spot D α = 𝟙 _ := by
  unfold beam
  rw [(N.spot_lift hd _).choose_spec, _root_.dite_eq_left rfl, eqToHom_refl]

lemma beam_zero (h : α ≠ β) :
    N.beam hd α ≫ N.spot D β = 0 := by
  unfold beam
  rw [(N.spot_lift hd _).choose_spec,_root_.dite_eq_right h]

variable {D' : T I p}

lemma aligned (L : Fission J I p C) (hd' : Good (L.axes s) D')
    (f : N.K.obj (N.full s) D ⟶ L.K.obj (L.full s) D')
    (g : ∀ α : Tag p W s, N.K.obj (N.shardRow α) D ⟶ L.K.obj (L.shardRow α) D')
    (h : ∀ α, f ≫ L.spot D' α = N.spot D α ≫ g α) (α) :
    N.beam hd α ≫ f = g α ≫ L.beam hd' α := by
  refine L.spot_ext hd' (W := W) (fun β => ?_)
  rw [Category.assoc,Category.assoc,h,← Category.assoc]
  obtain rfl|d := eq_or_ne α β
  · rw [beam_spot,beam_spot,Category.id_comp,Category.comp_id]
  · rw [beam_zero _ _ d, beam_zero _ _ d, zero_comp,comp_zero]

lemma beam_up (hd' : Good (N.axes s) D') (e : D ≤ D') (α : Tag p W s) :
    N.beam hd α ≫ N.K.up _ e = N.K.up _ e ≫ N.beam hd' α :=
  N.aligned hd N hd' _ (fun _ => N.K.up _ e)
    (fun _ => by rw [Ledger.tr_comp,Ledger.tr_comp]) α

lemma beam_push (α : Tag p W s) {e : Cut (T I p)} (he : Internal (N.axes s) e) :
    (N.K.ideal _ D e).push (N.beam hd α) ≤ N.K.ideal _ D e := by
  rw [← Ledger.image_inc,← Subobject.image_comp,
    ← N.beam_up (hd.lower he)]
  exact imageSubobject_comp_le ..

lemma total_beam [Fintype (Tag p W s)] :
    (∑ α : Tag p W s, N.spot D α ≫ N.beam hd α) = 𝟙 _ := by
  refine N.spot_ext hd (W := W) (fun β => ?_)
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
  · rw [Category.assoc, beam_spot, Category.comp_id, Category.id_comp]
  intro α _ h
  rw [Category.assoc,beam_zero _ _ h,comp_zero]

end Fission

namespace Negative

variable [Fintype I]
variable [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [SubobjectComplete C] [LengthInf C]
variable [LengthInf.Continuous C] [Replete C] [CountableAB4Star C] [AB5OfSize.{0,0} C]
variable {τ : Prop} {Z : C} (N : Negative J I p τ Z)

abbrev split : Fission J I p C where
  toLayout := N.toLayout
  K := N.roll
  fork := N.sound.roll_fork
  press_epi := N.sound.roll_press_epi

abbrev still : Fission J I p C where
  toLayout := N.toLayout
  K := N.B.finish
  fork := N.sound.fork
  press_epi := N.sound.epi_finish

lemma still_split (α : Tag p W s) (n) :
    N.still.beam ((N.base.good _).day τ n) α ≫ N.B.ι τ _ N.D n =
      N.B.ι τ _ N.D n ≫ N.split.beam (N.base.good _) α :=
  N.still.aligned ((N.base.good _).day τ n) N.split (N.base.good _) (N.B.ι τ _ N.D n)
    (fun _ => N.B.ι τ _ N.D n) (fun _ => N.B.ι_tr ..) α

end Negative
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
