module

public import OAI.NumberTheory.Langlands.PeterWeylDual

/-!
# Relations matching characters
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [Group P] [TopologicalSpace P]
variable {r : G → P → Prop}

def Matched (r : G → P → Prop) (X : UDual G) (Y : UDual P) : Prop :=
  ∀ g p, r g p → X.char g = Y.char p

structure Echo (r : G → P → Prop) : Prop where
  left : ∀ g, ∃ p, r g p
  right : ∀ p, ∃ g, r g p
  pow : ∀ g p, r g p → ∀ n : ℕ, r (g^n) (p^n)
  lr : ∀ X, ∃ Y, Matched r X Y
  rl : ∀ Y, ∃ X, Matched r X Y

def Agrees (r : G → P → Prop) (g : G) (p : P) : Prop :=
  ∀ ⦃X Y⦄, Matched r X Y → X.char g = Y.char p

variable {g g' : G} {p p' : P}

theorem agrees (h : r g p) : Agrees r g p :=
  fun _ _ m => m _ _ h

theorem Matched.symm {X Y} (m : Matched r X Y) : Matched (flip r) Y X :=
  fun _ _ h => (m _ _ h).symm

theorem Echo.symm (e : Echo r) : Echo (flip r) where
  left := e.right
  right := e.left
  pow _ _ := e.pow _ _
  lr y := (e.rl y).imp fun _ => Matched.symm
  rl x := (e.lr x).imp fun _ => Matched.symm

theorem Agrees.symm (h : Agrees r g p) : Agrees (flip r) p g :=
  fun _ _ m => (h m.symm).symm

theorem Agrees.conj (h : Agrees r g p) (hg : IsConj g g') (hp : IsConj p p') :
    Agrees r g' p' := by
  obtain ⟨_,rfl⟩ := isConj_iff.mp hg
  obtain ⟨_,rfl⟩ := isConj_iff.mp hp
  intro X Y m
  exact (X.urep.char_conj _ _).trans ((h m).trans (Y.urep.char_conj _ _).symm)

theorem Agrees.inv (h : Agrees r g p) : Agrees r g⁻¹ p⁻¹ := by
  intro X Y m
  exact (X.urep.char_inv _).trans ((congrArg _ (h m)).trans (Y.urep.char_inv _).symm)

theorem Echo.transfer [IsCompactLie P] (e : Echo r)
    (h : Agrees r g p) (h' : Agrees r g' p') (hc : IsConj g g') :
    IsConj p p' := by
  refine isConj_of_char_eq _ _ fun Y => ?_
  obtain ⟨X,m⟩ := e.rl Y
  rw [← (h.conj hc (IsConj.refl _)) m,h' m]

def compactEquiv [CompactSpace G] [T2Space P]
    (f : G →ₜ* P) (hf : Bijective f) : G ≃ₜ* P :=
  let e := MulEquiv.ofBijective f hf
  let h := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) f.continuous
  { h with map_mul' := e.map_mul' }


namespace Echo

variable [IsCompactLie G] [IsCompactLie P] (e : Echo r)
include e
variable {A : Type} [Group A] [TopologicalSpace A] [T2Space A] [CompactSpace A]

omit [IsCompactLie G] [IsCompactLie P] in
theorem one : Agrees r 1 1 := by
  obtain ⟨_,h⟩ := e.left 1
  exact agrees (by simpa using e.pow _ _ h 0)

private theorem extract (ι : A →ₜ* G) (inj : Injective ι) (B : Subgroup (A × P))
    (cl : IsClosed (B : Set (A × P)))
    (onto : Surjective fun z : B => z.val.1)
    (ok : ∀ z ∈ B, Agrees r (ι z.1) z.2) :
    ∃ f : A →ₜ* P, Injective f ∧ (∀ a, (a,f a) ∈ B) ∧ (∀ z ∈ B, f z.1 = z.2) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp cl.isCompact
  let p : B →ₜ* A :=
    ⟨⟨⟨fun z => z.val.1,rfl⟩, fun _ _ => rfl⟩,continuous_subtype_val.fst⟩
  let q : B →ₜ* P :=
    ⟨⟨⟨fun z => z.val.2,rfl⟩, fun _ _ => rfl⟩,continuous_subtype_val.snd⟩
  have hp : Injective p := by
    rw [injective_iff_map_eq_one]
    intro z hz
    refine Subtype.ext (Prod.ext hz (isConj_one_right.mp
      (e.transfer e.one (ok z z.prop) ?_)))
    simpa only [show z.val.1 = 1 from hz,map_one] using IsConj.refl (1 : G)
  have hq : Injective q := by
    rw [injective_iff_map_eq_one]
    intro z hz
    apply hp
    apply inj
    rw [map_one,map_one]
    exact isConj_one_right.mp (e.symm.transfer e.one.symm (ok z z.prop).symm
      (show IsConj 1 (q z) by rw [hz]))
  let E := compactEquiv p ⟨hp,onto⟩
  let f := q.comp (E.symm : A →ₜ* B)
  refine ⟨f,hq.comp E.symm.injective,fun a => ?_,fun z hz =>
    congrArg q (E.symm_apply_apply ⟨z,hz⟩)⟩
  rw [show (a,f a) = (E.symm a).val from Prod.ext (E.apply_symm_apply a).symm rfl]
  exact (E.symm a).prop

/-- Global match from an agreeing compact subdirect product. -/
theorem graph (B : Subgroup (G × P))
    (cl : IsClosed (B : Set (G × P)))
    (onto : Surjective fun z : B => z.val.1)
    (onto' : Surjective fun z : B => z.val.2)
    (ok : ∀ z ∈ B, Agrees r z.1 z.2) :
    ∃ F : G ≃ₜ* P, ∀ g p, r g p → IsConj (F g) p := by
  obtain ⟨f,inj,m,eq⟩ := e.extract (ContinuousMonoidHom.id G) injective_id B cl onto ok
  have surj : Surjective f := by
    intro p
    obtain ⟨z,rfl⟩ := onto' p
    exact ⟨_,eq z z.prop⟩
  exact ⟨compactEquiv f ⟨inj,surj⟩,fun g p h =>
    e.transfer (ok _ (m g)) (agrees h) (.refl _)⟩

omit [IsCompactLie G] [IsCompactLie P] in
theorem zpow (h : r g p) (n : ℤ) : Agrees r (g^n) (p^n) := by
  cases n with
  | ofNat n => simpa using agrees (e.pow _ _ h n)
  | negSucc n => rw [zpow_negSucc,zpow_negSucc]; exact (agrees (e.pow _ _ h (n+1))).inv

/-- On a compact monothetic subgroup, get a matched embedding by powers. -/
theorem embed [IsTopologicalGroup A] (ι : A →ₜ* G) (inj : Injective ι)
    (t : A) (dense : Dense (Subgroup.zpowers t : Set A)) :
    ∃ f : A →ₜ* P, Injective f ∧ ∀ a, Agrees r (ι a) (f a) := by
  obtain ⟨p,h⟩ := e.left (ι t)
  let Z := Subgroup.zpowers (t,p)
  let B := Z.topologicalClosure
  have cl := Z.isClosed_topologicalClosure
  have : CompactSpace B := isCompact_iff_compactSpace.mp cl.isCompact
  have ok (z) (hz : z ∈ B) : Agrees r (ι z.1) z.2 := by
    intro X Y m
    have hcl : IsClosed {z : A × P | X.char (ι z.1) = Y.char z.2} :=
      isClosed_eq (X.urep.continuous_char.comp (ι.continuous.comp continuous_fst))
        (Y.urep.continuous_char.comp continuous_snd)
    apply closure_minimal (s := (Z : Set _)) _ hcl hz
    intro y hy
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    change X.char (ι (t^n)) = Y.char (p^n)
    rw [map_zpow]
    exact e.zpow h n m
  have onto : Surjective fun z : B => z.val.1 := by
    have closed : IsClosed (Set.range fun z : B => z.val.1) :=
      (isCompact_range continuous_subtype_val.fst).isClosed
    intro a
    apply closure_minimal _ closed (dense a)
    intro x hx
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact ⟨⟨(t,p)^n, Z.le_topologicalClosure (Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩)⟩,rfl⟩
  obtain ⟨f,inj,m,_⟩ := e.extract ι inj B cl onto ok
  exact ⟨f,inj,fun a => ok _ (m a)⟩

end Echo
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
