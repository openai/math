module

import Mathlib.RingTheory.Flat.TorsionFree
public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Price

/-!
# Extending linearly on irreducible stages
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe
open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y T : Space k} {G : GD O} {H : GD X} {I : GD Y} {J : GD T}
  {f : X ⟶ O} {g : Y ⟶ X} {F : Map I H g} {ls : List H.lineR}
variable {d m n : ℤ} {μ ν : Degree G d} {v w : Values O}
attribute [local instance]
  Kit.toChartDimAPI Kit.toECyAPI Kit.toCycleAPI Kit.toFlatAPI Kit.toEulerAPI
  Kit.toCarrierAPI Kit.toChernAPI Kit.toTotalChowAPI Kit.toEulerOnAPI Kit.toECyEulerAPI
  Kit.toSplitAPI

private lemma extend {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℝ V]
    (s : Set (M × V))
    (add : ∀ a ∈ s, ∀ b ∈ s, a+b ∈ s)
    (unq : ∀ a ∈ s, ∀ b ∈ s, a.1 = b.1 → a.2 = b.2) :
    ∃ F : RealCoeff M →ₗ[ℝ] V, ∀ a ∈ s, F (RealCoeff.of a.1) = a.2 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact ⟨0, by simp⟩
  let g : AddSubgroup (M × V) :=
    { carrier := {x | ∃ a ∈ s, ∃ b ∈ s, x = a-b}
      zero_mem' := ⟨a,ha,a,ha,(sub_self _).symm⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
        exact ⟨_,add _ ha _ hc, _,add _ hb _ hd, by abel⟩
      neg_mem' := by
        rintro _ ⟨a,ha,b,hb,rfl⟩
        exact ⟨_,hb,_,ha,neg_sub _ _⟩ }
  let p := ((AddMonoidHom.fst M V).comp g.subtype).toIntLinearMap
  let q := (AddMonoidHom.snd M V).comp g.subtype
  have i : Function.Injective (p.baseChange ℝ) := by
    apply Module.Flat.lTensor_preserves_injective_linearMap p
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨_,a,ha,b,hb,rfl⟩ e
    have e' : a.1 = b.1 := sub_eq_zero.mp e
    exact Subtype.ext (sub_eq_zero.mpr (Prod.ext e' (unq _ ha _ hb e')))
  obtain ⟨r,e⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr i)
  refine ⟨(RealCoeff.lift q).comp r, ?_⟩
  intro b hb
  let x : g := ⟨b,_,add _ hb _ ha,a,ha,(add_sub_cancel_right b a).symm⟩
  have y : r (RealCoeff.of b.1) = RealCoeff.of x := by
    change r (RealCoeff.of (p x)) = _
    simpa [RealCoeff.of] using LinearMap.congr_fun e (RealCoeff.of x)
  rw [LinearMap.comp_apply,y,RealCoeff.lift_of]
  rfl

/-- Cost on irreducibles. -/
def cell (v : Values O) (f : X ⟶ O) (ls : List H.lineR) :
    H.lineR →ₗ[ℝ] ECy X m →ₗ[ℚ] ℝ :=
  Classical.epsilon fun F ↦ ∀ D : Stroke H, Slim D.zeros (m-1) → F D.cl = price v f ls D

namespace State

variable [Kit k] (h : State μ ν v) (hx : Visit G H f m) (s : Whole X m)
  {x y : H.lineR} {D E : Stroke H}
include h hx s

lemma cell_stroke (hl : Ports ls) (sm : Slim D.zeros (m-1)) :
    cell (m := m) v f ls D.cl = price v f ls D := by
  let S : Set (EPic H × (ECy X m →ₗ[ℚ] ℝ)) :=
    {a | ∃ D : Stroke H, Slim D.zeros (m-1) ∧ a = (D.L.cls,price v f ls D)}
  obtain ⟨f',e⟩ := extend S (by
    rintro _ ⟨D,sd,rfl⟩ _ ⟨E,se,rfl⟩
    exact ⟨D.mul E, by rw [Stroke.zeros_mul]; exact sd.union se,
      Prod.ext rfl (LinearMap.ext fun z ↦ (h.price_mul hx hl sd se z).symm)⟩)
    (by
      rintro _ ⟨D,sd,rfl⟩ _ ⟨E,se,rfl⟩ he
      exact LinearMap.ext (h.price_eq hx s hl sd se he))
  exact Classical.epsilon_spec (p := fun F : H.lineR →ₗ[ℝ] ECy X m →ₗ[ℚ] ℝ ↦
    ∀ D : Stroke H, Slim D.zeros (m-1) → F D.cl = price v f ls D)
    ⟨f',fun D sm ↦ e _ ⟨D,sm,rfl⟩⟩ D sm

lemma cell_perm (px : x ∈ port H) (hl : Ports ls)
    {ls'} (p : ls.Perm ls') :
    cell (m := m) v f ls x = cell v f ls' x := by
  refine hx.port s (P := fun x ↦ cell (m := m) v f ls x = cell v f ls' x) px (by simp)
    (fun _ _ _ _ _ i j ↦ by rw [map_add,map_add,map_smul,map_smul,i,j]) ?_
  intro D _ sm
  rw [h.cell_stroke hx s hl sm, h.cell_stroke hx s (fun _ hy ↦ hl _ (p.mem_iff.mpr hy)) sm]
  exact LinearMap.ext (price_perm p)

lemma cell_tail_zero (px : x ∈ port H) (hl : Ports ls) :
    cell (m := m) v f (0 :: ls) x = 0 := by
  refine hx.port s (P := fun x ↦ cell (m := m) v f (0 :: ls) x = 0) px (by simp)
    (fun _ _ _ _ _ i j ↦ by simp [i,j]) ?_
  intro D _ sm
  rw [h.cell_stroke hx s (hl.cons (port H).zero_mem) sm]
  exact LinearMap.ext price_zero

lemma cell_tail (px : x ∈ port H) (hl : Ports ls)
    {a b} (pa : a ∈ port H) (pb : b ∈ port H) (r : ℝ) :
    cell (m := m) v f ((a+r • b) :: ls) x =
      cell v f (a :: ls) x + r • cell v f (b :: ls) x := by
  refine hx.port s (P := fun x ↦ cell (m := m) v f ((a+r • b) :: ls) x =
    cell v f (a :: ls) x + r • cell v f (b :: ls) x) px (by simp) ?_ ?_
  · intro x y u _ _ i j
    simp only [map_add,map_smul,i,j,smul_add,smul_comm u r]
    abel
  · intro D _ sm
    rw [h.cell_stroke hx s (hl.cons pa) sm,h.cell_stroke hx s (hl.cons pb) sm,
      h.cell_stroke hx s (hl.cons ((port H).add_mem pa ((port H).smul_mem r pb))) sm]
    ext z
    rw [price_add,price_smul]; rfl

lemma cell_swap (px : x ∈ port H) (py : y ∈ port H) (hl : Ports ls) :
    cell (m := m) v f (y :: ls) x = cell v f (x :: ls) y := by
  refine hx.port s (P := fun x ↦ cell (m := m) v f (y :: ls) x = cell v f (x :: ls) y) px
    (by rw [map_zero,h.cell_tail_zero hx s py hl])
    (fun _ _ _ a b i j ↦ by rw [map_add,map_smul,h.cell_tail hx s py hl a b,i,j]) ?_
  intro D pd sd
  refine hx.port s (P := fun y ↦ cell (m := m) v f (y :: ls) D.cl =
    cell v f (D.cl :: ls) y) py
    (by rw [map_zero,h.cell_tail_zero hx s pd hl])
    (fun _ _ _ a b i j ↦ by rw [map_add,map_smul,h.cell_tail hx s pd hl a b,i,j]) ?_
  intro E pe se
  rw [h.cell_stroke hx s (hl.cons pe) sd,h.cell_stroke hx s (hl.cons pd) se]
  exact LinearMap.ext (h.price_swap hx s hl pd pe sd se)

lemma cell_nonneg (wx : ∀ p : X.Pt, HasDim p m → x ∈ H.weakAt p)
    (hl : Ports ls) (hw : Weaks ls) {z : ECy X m} (hz : z.Effective) :
    0 ≤ cell v f ls x z := by
  obtain ⟨p,hd,hp⟩ := s
  let charge : H.lineR →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ cell v f ls a z
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let b : H.Bill :=
    { src := X
      groupoid := H
      f := 𝟙 X
      map := GD.refl _
      reduced := hx.charted.reduced
      generic := p
      principal := by
        intro s c _ i
        exact (hp.mono (Set.singleton_subset_iff.mpr i)).closure_eq ▸ c.closure_eq.symm
      charge := charge
      nonneg := by
        intro L t i a
        let D : Stroke H := ⟨L,t,i⟩
        have sm : Slim D.zeros (m-1) :=
          .of_dense hx.charted (by simpa using hx.dim) D.closed
            (hp.mono (Set.singleton_subset_iff.mpr (D.notMem_zeros.mpr a)))
        change 0 ≤ cell v f ls D.cl z
        rw [h.cell_stroke hx ⟨p,hd,hp⟩ hl sm]
        exact h.price_nonneg hx hl hw sm hz }
  have : 0 ≤ charge (linePull (GD.refl H) x) :=
    wx p hd b (ptMap_id _)
  rw [linePull_refl] at this
  exact this

end State

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
