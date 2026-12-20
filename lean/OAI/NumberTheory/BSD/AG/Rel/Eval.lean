module
public import OAI.NumberTheory.BSD.AG.Rel.Sec
public import OAI.NumberTheory.BSD.AG.VB.Pi
public import OAI.NumberTheory.BSD.AG.VB.Triv
import OAI.NumberTheory.BSD.AG.VB.Detect
import OAI.NumberTheory.BSD.AG.Space.OpenMap

/-!
# Direct image criterion via evaluations, preliminaries

* For a VB `V` on `Y ×ₛ X` we define a relative evaluation map
  `φ : E.pull Map.fst.hom ⟶ᵥ V` (with E a VB on Y) to be
  *complete* if it parametrizes sections on fibers.
* `Uniform V` if the sections on fibers are detected uniformly by
  finitely many samples.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


namespace Direct

open Function


section

variable {E F : VB Y.sp}

/-- Evaluation of sections at k points. -/
def ev (y : Y.K) : E.Γ →ₗ[k] Fib E where
  toFun := E.eval (Y.point y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ev_Γ (f : E ⟶ᵥ F) (y : Y.K) (s : E.Γ) :
    ev y (f.Γ s) = fib f y (ev y s) := f.eval_Γ s

theorem ev_ext [Basic] [Good Y] {s t : E.Γ}
    (h : ∀ y, ev y s = ev y t) : s = t :=
  (Basic.tors Y).vb_Γ_ext (by rintro _ ⟨_,rfl⟩; exact h _)

/-- Section of a pullback along a constant with prescribed fiber values. -/
theorem lift_const (y : Y.K) (v : Fib E) :
    ∃ s : (E.pull (Map.const (X := X) y).hom).Γ, ∀ x, ev x s = v := by
  let p : Point (Spec k) := ⟨𝕜,RingHom.id k⟩
  let B := E.pull (Y.inc y)
  have : ∃ s, B.eval p s = v := by
    refine B.fiber_induction p (fun w => ∃ s, B.eval p s = w) ?_ ?_ ?_ v
    · intro s hs
      refine ⟨⟨s,fun q => ?_⟩,rfl⟩
      obtain ⟨a,ha,k'⟩ := point_spec_mem_nhds.mp hs.eventually
      exact k' q ((show IsUnit a from ha).map q.x)
    · rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
      exact ⟨s+t,rfl⟩
    · rintro a _ ⟨s,rfl⟩
      exact ⟨(show k from a) • s,rfl⟩
  obtain ⟨s,hs⟩ := this
  exact ⟨B.Γpull (base k X.sp) s, fun _ => hs⟩

end

@[implicit_reducible] def vert (y : Y.K) : Map X (Y ×ₛ X) :=
  (Map.const y).pair .id

@[implicit_reducible] def horiz (x : X.K) : Map Y (Y ×ₛ X) :=
  Map.id.pair (.const x)

@[simp] theorem vert_apply (y : Y.K) (x : X.K) : vert y x = (y,x) := by simp [vert]
@[simp] theorem horiz_apply (x : X.K) (y : Y.K) : horiz x y = (y,x) := by simp [horiz]

abbrev Vertical (V : VB (Y ×ₛ X).sp) (y : Y.K) :=
  (V.pull (vert y).hom).Γ

def Uniform (V : VB (Y ×ₛ X).sp) : Prop :=
  ∃ A : Finset X.T, ∀ y (s : Vertical V y), (∀ t ∈ A, ev (X.pt t) s = 0) → s = 0

variable {E : VB Y.sp} {V W : VB (Y ×ₛ X).sp}

theorem Uniform.sub (h : Uniform W) {f : V ⟶ᵥ W} (hf : f.Inj) : Uniform V := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,fun y s hs => (hf.pull (vert y).hom).Γ ?_⟩
  rw [map_zero]
  exact hA y _ fun t ht => by rw [ev_Γ, hs t ht, map_zero]

def atX (φ : E.pull Map.fst.hom ⟶ᵥ V) (x : X.K) : E ⟶ᵥ V.pull (horiz x).hom :=
  φ.pull (horiz x).hom

theorem fib_atX (φ : E.pull Map.fst.hom ⟶ᵥ V) (x : X.K) (y : Y.K) :
    fib (atX φ x) y = fib φ (y,x) := by rw [← horiz_apply]; rfl

theorem spec_exists (φ : E.pull Map.fst.hom ⟶ᵥ V) (y : Y.K) (v : Fib E) :
    ∃ s : Vertical V y, ∀ x, ev x s = fib φ (y,x) v := by
  obtain ⟨s,hs⟩ := lift_const (X := X) y v
  change ((E.pull Map.fst.hom).pull (vert (X := X) y).hom).Γ at s
  change ∀ x, ev x s = v at hs
  exact ⟨(φ.pull (vert y).hom).Γ s, fun x => by
    rw [ev_Γ,fib_pull_apply,hs,vert_apply]⟩

variable [Basic] [Good X]

/-- From a relative evaluation, produce sections on the fiber. -/
def spec (φ : E.pull Map.fst.hom ⟶ᵥ V) (y : Y.K) :
    Fib E →ₗ[k] Vertical V y where
  toFun v := (spec_exists φ y v).choose
  map_add' v w := ev_ext fun x => by
    rw [map_add,(spec_exists ..).choose_spec,(spec_exists ..).choose_spec,
      (spec_exists ..).choose_spec,map_add]
  map_smul' c v := ev_ext fun x => by
    rw [RingHom.id_apply,map_smul,(spec_exists ..).choose_spec,
      (spec_exists ..).choose_spec,map_smul]

theorem ev_spec (φ : E.pull Map.fst.hom ⟶ᵥ V) (y : Y.K) (x : X.K) (v : Fib E) :
    ev x (spec φ y v) = fib φ (y,x) v :=
  (spec_exists φ y v).choose_spec x

def Complete (φ : E.pull Map.fst.hom ⟶ᵥ V) : Prop :=
  ∀ y, Bijective (spec φ y)

/-- A complete relative evaluation exists. -/
def OK (V : VB (Y ×ₛ X).sp) : Prop :=
  ∃ (E : VB Y.sp) (φ : E.pull Map.fst.hom ⟶ᵥ V), Complete φ

section line

variable {L : Line (Y ×ₛ X).sp}

def verticalEquiv (L : Line (Y ×ₛ X).sp) (y : Y.K) :
    Vertical L.vb y ≃ₗ[k] Γ' (fiber L y) :=
  ((fiber L y).ΓEquiv.restrictScalars k).trans (Γ'.equiv _)

theorem verticalEquiv_apply (y : Y.K) (s : Vertical L.vb y) (x : X.K) :
    (verticalEquiv L y s).val x = ev x s () := rfl

theorem verticalEquiv_spec (φ : E.pull Map.fst.hom ⟶ᵥ L.vb) (y : Y.K) (v : Fib E) :
    (verticalEquiv L y (spec φ y v)).val = fun x => fib φ (y,x) v () := by
  funext x
  rw [verticalEquiv_apply, ev_spec]

theorem valid_iff (D : SecData L) : D.Valid ↔ Complete D.map := by
  unfold SecData.Valid Complete
  refine forall_congr' fun y => ?_
  let e := verticalEquiv L y
  let j : Vertical L.vb y → X.K → k := fun s => (e s).val
  have hj : Injective j := Subtype.val_injective.comp e.injective
  have he (v) : j (spec D.map y v) = D.row y v := verticalEquiv_spec _ _ _
  have heq (v w) := (show D.row y v = D.row y w ↔ spec D.map y v = spec D.map y w from
    by rw [← he, ← he, hj.eq_iff])
  constructor
  · rintro ⟨hi,hr⟩
    refine ⟨fun _ _ h => hi ((heq ..).mpr h), fun s => ?_⟩
    have h : j s ∈ LinearMap.range (D.row y) := by rw [hr]; exact (e s).property
    obtain ⟨v,hv⟩ := h
    exact ⟨v,hj ((he v).trans hv)⟩
  · rintro ⟨hi,hs⟩
    refine ⟨fun _ _ h => hi ((heq ..).mp h), ?_⟩
    ext f
    constructor
    · rintro ⟨v,rfl⟩
      rw [← he]; exact (e _).property
    · intro hf
      obtain ⟨s,he'⟩ := e.surjective ⟨f,hf⟩
      obtain ⟨v,rfl⟩ := hs s
      exact ⟨v,(he v).symm.trans (congrArg Subtype.val he')⟩

theorem isSec_iff : IsSec L ↔ OK L.vb := by
  constructor
  · rintro ⟨D,h⟩; exact ⟨_,_,(valid_iff D).mp h⟩
  · rintro ⟨E,φ,h⟩; exact ⟨⟨E,φ⟩,(valid_iff _).mpr h⟩

def verticalEquivT (L : Line (Y ×ₛ X).sp) (y : Y.K) :
    Vertical L.vb y ≃ₗ[k] Γ (fiber L y) :=
  ((fiber L y).ΓEquiv.restrictScalars k).trans (Γ.equiv _)

theorem uniform_vb_iff : Uniform L.vb ↔
    ∃ A : Finset X.T, ∀ (y : Y.K) {f}, f ∈ Γ (fiber L y) → (∀ t ∈ A, f t = 0) → f = 0 := by
  unfold Uniform
  refine exists_congr fun A => forall_congr' fun y => ?_
  constructor
  · intro h f hf h0
    let e := verticalEquivT L y
    obtain ⟨s,hs⟩ := e.surjective ⟨f,hf⟩
    have he : (e s).val = f := congrArg Subtype.val hs
    subst f
    rw [h s (fun t ht => funext fun _ => h0 t ht),map_zero]
    rfl
  · intro h s hs
    apply (verticalEquivT L y).injective
    rw [map_zero]
    exact Subtype.ext (h (verticalEquivT L y s).property
      (fun t ht => congrFun (hs t ht) ()))

end line

section copies

variable (ι : Type) [Fintype ι] [DecidableEq ι]

omit [Basic] [Good X] in
theorem Uniform.copies (h : Uniform V) : Uniform (VB.pi (fun _ : ι => V)) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,fun y s hs => ?_⟩
  let e : Vertical (VB.pi fun _ : ι => V) y ≃ₗ[O X.sp] (ι → Vertical V y) :=
     VB.piΓEquiv fun _ : ι => V.pull (vert y).hom
  apply e.injective
  rw [map_zero]
  funext i
  exact hA y _ fun t ht => funext fun j => congrFun (hs t ht) ⟨i,j⟩

theorem OK.copies (h : OK V) : OK (VB.pi (fun _ : ι => V)) := by
  obtain ⟨E,φ,h⟩ := h
  let E' := VB.pi (fun _ : ι => E)
  let V' := VB.pi (fun _ : ι => V)
  let ψ : E'.pull Map.fst.hom ⟶ᵥ V' := VB.piMap (fun _ : ι => φ)
  refine ⟨E',ψ,fun y => ?_⟩
  let e : Fib E' ≃ (ι → Fib E) :=
    (VB.piFiber (fun _ : ι => E) (Y.point y)).toEquiv
  let g : Vertical V' y ≃ (ι → Vertical V y) :=
    (VB.piΓEquiv (fun _ : ι => V.pull (vert y).hom)).toEquiv
  let j := Equiv.piCongrRight fun _ : ι => Equiv.ofBijective _ (h y)
  suffices ⇑(spec ψ y) = ⇑(e.trans (j.trans g.symm)) by rw [this]; exact Equiv.bijective _
  funext v
  apply g.injective
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  funext i
  apply ev_ext
  intro x; funext z
  change ev x (spec ψ y v) ⟨i,z⟩ = ev x (spec φ y (e v i)) z
  rw [ev_spec, ev_spec]
  rfl

end copies

end Direct
end OAI.NumberTheory.BSD.C11.AuxGeom
