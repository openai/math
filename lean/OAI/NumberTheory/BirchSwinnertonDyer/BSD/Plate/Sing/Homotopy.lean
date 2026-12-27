module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
public import Mathlib.Topology.Homotopy.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PIDDual

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Homotopy invariance, contractible spaces, H⁰. -/

open scoped unitInterval

namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

private theorem mapCh_homotopy {k : X → Y} (hf : S.Map T f) (hk : S.Map T k)
    (h : X → I → Y) (hh : S.Map T.path h)
    (h₀ : ∀ x, h x 0 = f x) (h₁ : ∀ x, h x 1 = k x) :
    DG.Hom.Homotopic ℤ (mapCh hf) (mapCh hk) := by
  refine (DG.Hom.Homotopic.of_ungraded
    (P.comp (mapCh hh).toAddMonoidHom).toIntLinearMap (fun x => ?_)).symm
  change T.ch.d (P (mapCh hh _)) + P (mapCh hh _) = _
  rw [d_P, DG.Hom.d_apply₀, mapCh_mapCh,mapCh_mapCh]
  rw [mapCh_congr ((Map.eval 1).comp hh) hk h₁, mapCh_congr ((Map.eval 0).comp hh) hf h₀,
    sub_add_cancel]

theorem cPull_H_homotopy [TopologicalSpace X] [TopologicalSpace Y]
    (hT : T.Map (space Y) id)
    {k : X → Y} (hf : S.CMap T f) (hk : S.CMap T k)
    (h : X → I → Y) (hh : S.Map T.path h)
    (h₀ : ∀ x, h x 0 = f x) (h₁ : ∀ x, h x 1 = k x)
    (M : Type) [AddCommGroup M] :
    (cPull hf M).H = (cPull hk M).H := by
  have e : (rPull hf.map M).H = (rPull hk.map M).H :=
    ((mapCh_homotopy hf.map hk.map h hh h₀ h₁).dualMap ℤ M).H
  ext x
  obtain ⟨x,rfl⟩ := (cq_qi M hT).surjective x
  rw [DG.Hom.H_comm (g := cPull hf M) (cPull_cq hf),
    DG.Hom.H_comm (g := cPull hk M) (cPull_cq hk), e]

end Shape

variable {X Y Z : Type} {n : ℕ}
variable {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem shapePath {h : I × X → Y} (hh : Continuous h) :
    (space X).Map (space Y).path (fun x t => h (t,x)) := by
  intro n c hc
  exact hh.comp ((continuous_apply 0).prodMk
    (Continuous.comp hc Blends.tail.continuous))

theorem push_H_homotopy {k : X → Y} (hf : Continuous f) (hk : Continuous k)
    (h : I × X → Y) (hh : Continuous h)
    (h₀ : ∀ x, h (0,x) = f x) (h₁ : ∀ x, h (1,x) = k x) :
    (push hf).H = (push hk).H :=
  (Shape.mapCh_homotopy (space_map hf) (space_map hk) _ (shapePath hh) h₀ h₁).H

theorem bPull_homotopy {k : X → Y} (hf : Continuous f) (hk : Continuous k)
    (h : I × X → Y) (hh : Continuous h)
    (h₀ : ∀ x, h (0,x) = f x) (h₁ : ∀ x, h (1,x) = k x)
    (M : Type) [AddCommGroup M] :
    bPull hf M = bPull hk M :=
  Shape.cPull_H_homotopy .id (space_cMap hf) (space_cMap hk) _
    (shapePath hh) h₀ h₁ M

theorem push_H_homotopic {f k : C(X,Y)} (h : f.Homotopic k) :
    (push f.continuous).H = (push k.continuous).H :=
  let ⟨p⟩ := h
  push_H_homotopy _ _ p p.continuous (by simp) (by simp)

theorem bPull_homotopic {f k : C(X,Y)} (h : f.Homotopic k)
    (M : Type) [AddCommGroup M] :
    bPull f.continuous M = bPull k.continuous M :=
  let ⟨p⟩ := h
  bPull_homotopy _ _ p p.continuous (by simp) (by simp) M

theorem push_H_retract {f : C(X,Y)} {g : C(Y,X)}
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    Function.LeftInverse (push g.continuous).H (push f.continuous).H := by
  have this := push_H_homotopic h
  change (push (g.continuous.comp f.continuous)).H = (push continuous_id).H at this
  rw [push_comp,push_id,DG.Hom.H_comp,DG.Hom.H_id] at this
  exact DFunLike.congr_fun this

theorem bPull_retract {f : C(X,Y)} {g : C(Y,X)}
    (h : (g.comp f).Homotopic (ContinuousMap.id X))
    (M : Type) [AddCommGroup M] :
    Function.LeftInverse (bPull f.continuous M) (bPull g.continuous M) := by
  have this := bPull_homotopic h M
  change bPull (g.continuous.comp f.continuous) M = bPull continuous_id M at this
  rw [bPull_comp,bPull_id] at this
  exact DFunLike.congr_fun this

open scoped ContinuousMap

theorem push_qi_homotopyEquiv (f : X ≃ₕ Y) : (push f.continuous).QI :=
  ⟨(push_H_retract f.left_inv).injective,(push_H_retract f.right_inv).surjective⟩

theorem pull_qi_homotopyEquiv (f : X ≃ₕ Y)
    (M : Type) [AddCommGroup M] : (pull f.continuous M).QI :=
  pull_qi_of_push _ (push_qi_homotopyEquiv f) M

theorem push_qi_homeomorph (f : X ≃ₜ Y) : (push f.continuous).QI :=
  push_qi_homotopyEquiv f.toHomotopyEquiv

theorem pull_qi_homeomorph (f : X ≃ₜ Y)
    (M : Type) [AddCommGroup M] : (pull f.continuous M).QI :=
  pull_qi_of_push _ (push_qi_homeomorph f) M

theorem bPull_nullhomotopic {f : C(X,Y)} (h : f.Nullhomotopic) :
    ∃ y, ∀ b : Betti Y M, bPull f.continuous M b = bCnst X M (bAtPt y b) := by
  obtain ⟨y,p⟩ := h
  exact ⟨y, fun b => by rw [bPull_homotopic p]; exact bPull_const X y b⟩

section
variable (X Y M)

theorem push_qi_fst [ContractibleSpace Y] :
    (push (f := Prod.fst (α := X) (β := Y)) continuous_fst).QI := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  exact push_qi_homotopyEquiv ((ContinuousMap.HomotopyEquiv.prodCongr (.refl X) e).trans
    (Homeomorph.prodUnique X Unit).toHomotopyEquiv)

theorem pull_qi_fst [ContractibleSpace Y] :
    (pull (f := Prod.fst (α := X) (β := Y)) continuous_fst M).QI :=
  pull_qi_of_push _ (push_qi_fst X Y) M

theorem push_qi_snd [ContractibleSpace X] :
    (push (f := Prod.snd (α := X) (β := Y)) continuous_snd).QI := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact push_qi_homotopyEquiv ((e.prodCongr (.refl Y)).trans
    (Homeomorph.uniqueProd Unit Y).toHomotopyEquiv)

theorem pull_qi_snd [ContractibleSpace X] :
    (pull (f := Prod.snd (α := X) (β := Y)) continuous_snd M).QI :=
  pull_qi_of_push _ (push_qi_snd X Y) M

variable [ContractibleSpace X]

theorem bCnst_bijective : Function.Bijective (bCnst X M) := by
  refine ⟨bCnst_injective _ _, fun b => ?_⟩
  obtain ⟨x,h⟩ := bPull_nullhomotopic (M := M) (id_nullhomotopic X)
  refine ⟨_, (h b).symm.trans ?_⟩
  change bPull continuous_id M b = _
  simp

theorem Betti_single_contractible : (Betti X M).Single 0 :=
  (bCnst_bijective X M).surjective.forall.mpr (deg_bCnst X)

theorem bAtPt_bijective (x : X) : Function.Bijective (bAtPt (M := M) x) := by
  have h := (bCnst_bijective X M)
  refine ⟨?_, fun _ => ⟨_,bAtPt_bCnst _ _⟩⟩
  intro a b e
  obtain ⟨a,rfl⟩ := h.surjective a
  obtain ⟨b,rfl⟩ := h.surjective b
  rw [bAtPt_bCnst,bAtPt_bCnst] at e
  rw [e]

variable {X Y}

theorem pull_qi_contractible [ContractibleSpace Y] (hf : Continuous f) :
    (pull hf M).QI := by
  have : bPull hf M ∘ bCnst Y M = bCnst X M := funext (bPull_bCnst hf)
  exact (Function.Bijective.of_comp_iff _ (bCnst_bijective Y M)).mp
    (this.symm ▸ bCnst_bijective X M)
end

/-- Local helper for unit interval, to avoid additional imports. -/
theorem contractible_I : ContractibleSpace I := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨0, .symm ⟨⟨⟨fun p => p.1 * p.2, ?_⟩, ?_, ?_⟩⟩⟩
  · exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  · simp
  · simp

/-- Homology class of a point. -/
def ptClass (x : X) : (Ch X).H :=
  (Ch X).cl (point x) (d_point x)

@[simp] theorem push_H_ptClass (hf : Continuous f) (x) :
    (push hf).H (ptClass x) = ptClass (f x) := by
  simp [ptClass]

@[simp] theorem bEval_ptClass (x : X) (b : Betti X M) :
    bEval X M b (ptClass x) = bAtPt x b := by
  obtain ⟨_,_,rfl⟩ := exists_bQ_cl b
  simp [ptClass, bEval_cl_q, *]

theorem ptClass_eq {x y : X} (h : Joined x y) : ptClass x = ptClass y := by
  obtain ⟨p⟩ := h
  exact Eq.symm ((DG.cl_eq _ _).mpr ⟨edge p.continuous, by simp⟩)

theorem bAtPt_eq {x y : X} (h : Joined x y) (b : Betti X M) :
    bAtPt x b = bAtPt y b := by
  rw [← bEval_ptClass,← bEval_ptClass,ptClass_eq h]

theorem push_const (y : Y) (z : Ch X) :
    push (f := fun _ => y) continuous_const z = Shape.aug z • point y :=
  Shape.mapCh_const (T := space Y) ⟨fun _ => y,continuous_const⟩ z

theorem cl_contractible [ContractibleSpace X] (x : X) (z hz) :
    (Ch X).cl z hz = Shape.aug z • ptClass x := by
  obtain ⟨y,p⟩ := id_nullhomotopic X
  have e := push_H_homotopic p
  change (push continuous_id).H = (push (f := fun _ : X => y) continuous_const).H at e
  replace e := DFunLike.congr_fun e ((Ch X).cl z hz)
  rw [ptClass_eq (PathConnectedSpace.joined x y), ptClass, ← DG.cl_smul]
  simpa [push_const] using e

instance [IsEmpty X] : Subsingleton (Ch X) := by
  have h (z : Ch X) : z = 0 := by
    induction z using Shape.chain_ind with
    | gen n c => exact isEmptyElim (c 0)
    | _ => simp [*]
  exact ⟨fun _ _ => (h _).trans (h _).symm⟩

instance [IsEmpty X] : Subsingleton (Ch X).H := by
  constructor
  intro x y
  induction x using DG.H_induction
  induction y using DG.H_induction
  exact DG.cl_congr (Subsingleton.elim ..)

namespace FiniteType

theorem contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    FiniteType X := by
  let x : X := Classical.ofNonempty
  apply Module.Finite.of_surjective (LinearMap.toSpanSingleton ℤ _ (ptClass x))
  intro z
  obtain ⟨z,hz,rfl⟩ := (Ch X).exists_cl z
  exact ⟨_, (cl_contractible x z hz).symm⟩

theorem subsingleton (X : Type) [TopologicalSpace X] [Subsingleton X] :
    FiniteType X := by
  rcases isEmpty_or_nonempty X with _ | _
  · unfold FiniteType; infer_instance
  exact contractible X

theorem of_surjective (hf : Continuous f) (h : Function.Surjective (push hf).H)
    (hX : FiniteType X) : FiniteType Y := by
  unfold FiniteType at *
  exact Module.Finite.of_surjective (push hf).H.linear_int.map h

theorem of_retract {f : C(X,Y)} {g : C(Y,X)}
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) (hY : FiniteType Y) : FiniteType X :=
  of_surjective _ (push_H_retract h).surjective hY

theorem homotopyEquiv (e : X ≃ₕ Y) (hX : FiniteType X) : FiniteType Y :=
  of_retract e.right_inv hX

theorem homeomorph (e : X ≃ₜ Y) (hX : FiniteType X) : FiniteType Y :=
  homotopyEquiv e.toHomotopyEquiv hX

end FiniteType

/-! H⁰. -/

theorem edge_of_cube {c : Box 1 → X} (hc : Continuous c) :
    ∃ (γ : I → X) (h : Continuous γ), edge h = cube hc := by
  refine ⟨_, hc.comp (continuous_pi (fun _ => continuous_id)), ?_⟩
  apply cube_congr
  intro x
  exact congrArg c (funext fun i => congrArg x (Subsingleton.elim ..))

theorem cycle_mkRaw₀ (p : X → M) (h : ∀ x y, Joined x y → p x = p y) :
    (Raw X M).Cycle (mkRaw₀ p) := by
  refine raw_ext_cube (fun n c hc => ?_)
  by_cases hn : n = 1
  · subst n
    obtain ⟨γ,hγ,e⟩ := edge_of_cube hc
    simp [← e, h (γ 0) (γ 1) ⟨⟨⟨_,hγ⟩,rfl,rfl⟩⟩]
  · exact (deg_mkRaw₀ p).d.dual_zero (deg_cube hc) (by omega)

theorem cycle_co₀ (p : X → M) :
    (Co X M).Cycle (co₀ p) ↔ ∀ x y, Joined x y → p x = p y := by
  constructor
  · intro h x y hj
    simpa using bAtPt_eq hj ((Co X M).cl _ h)
  exact fun h => (q X M).cycle (cycle_mkRaw₀ p h)

theorem exists_bAtPt (p : X → M) (h : ∀ x y, Joined x y → p x = p y) :
    ∃ a, (Betti X M).Deg 0 a ∧ ∀ x, bAtPt x a = p x :=
  ⟨_,(deg_co₀ p).cl ((cycle_co₀ p).mpr h),by simp⟩

theorem bAtPt_const [PathConnectedSpace X] (x : X) (b : Betti X M) :
    (Betti X M).part 0 b = bCnst X M (bAtPt x b) := by
  refine bAtPt_ext (DG.deg_part ..) (deg_bCnst ..) (fun y => ?_)
  simpa using bAtPt_eq (PathConnectedSpace.joined y x) b

theorem ptClass_eq_iff (x y : X) : ptClass x = ptClass y ↔ Joined x y := by
  classical
  refine ⟨fun e => ?_,ptClass_eq⟩
  obtain ⟨a,_,p⟩ := exists_bAtPt (fun z => if Joined x z then (1:ℤ) else 0)
    (fun u v huv => by
      have : Joined x u ↔ Joined x v := ⟨(·.trans huv),(·.trans huv.symm)⟩
      simp [this])
  by_contra h
  simpa [p,h,Joined.refl] using congrArg (bEval X ℤ a) e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
