module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineAct

/-!
# Internal limits of states

Also used with symmetry groups increasing to the group of all finite
permutations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter

variable {ι : Type} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
  {C : Controls E} {U : Ultrafilter ι} {d : ι → State W P E}
  {H : ι → Set FPerm} {A : HMat ℕ} {v : QRow ℕ}

/-- Input at factor one. -/
structure Admissible (C : Controls E) (U : Ultrafilter ι)
    (d : ι → State W P E) (H : ι → Set FPerm) : Prop where
  symm (i) : (d i).Symmetric 1 (H i)
  contains (σ : FPerm) : ∀ᶠ i in U, σ ∈ H i
  bdd {s r} : r ∈ C.tests s → ∃ t, ∀ᶠ i in U, ((d i).window s).price s r ≤ t

/-- An arrow typed eventually, with both ends fitting. -/
structure FitsOn (U : Ultrafilter ι) (f : ι → (W.R P).Arr) (X Y : ι → (W.R P).Ob) : Prop where
  src : UP.Fits U X
  tgt : UP.Fits U Y
  on : ∀ᶠ i in U, f i :ₒ X i ⟶ Y i

theorem FitsOn.fits {f : ι → (W.R P).Arr} {X Y} (h : FitsOn U f X Y) :
    UP.FitsArr U f := .of_on h.src h.tgt h.on

namespace Admissible

variable (h : Admissible C U d H)
include h

theorem respects (σ) : ∀ᶠ i in U, (d i).Respects σ :=
  (h.contains σ).mono fun i hi => (h.symm i).respects hi

theorem controlled (s) : Controlled C U s (fun i => (d i).window s) (fun _ => 1) 1 :=
  ⟨.of_forall (fun i => (h.symm i).basic s), tendsto_const_nhds, fun _ hr => h.bdd hr⟩

theorem fits (hA : Width A) : UP.Fits U (fun i => (d i).ob A) :=
  by
    obtain ⟨s,X,hX,rfl⟩ := hA.occurs.exists
    exact (h.controlled s).fits hX

theorem perm (hA : Width A) (σ) :
    FitsOn U (fun i => (d i).perm σ A) (fun i => (d i).ob A)
      (fun i => (d i).ob (A.ren σ)) :=
  ⟨h.fits hA, h.fits (hA.ren σ), (h.respects σ).mono fun _ hi => hi.on hA⟩

theorem wall (hA : Width A) {p} (hp : Allowed p) :
    FitsOn U (fun i => (d i).packets.d p A) (fun i => (d i).ob A)
      (fun i => (d i).ob (A + p.wt)) :=
  ⟨h.fits hA, h.fits (hA.add hp.wt), .of_forall fun i => (h.symm i).on_wall hp hA⟩

theorem fitCut (hA : Width A) (hv : Row v) (B w g b) :
    UP.FitsCut U (fun i => (d i).cut A B w v g b) := by
  obtain ⟨s,⟨X,hX,rfl⟩,hvs⟩ := (hA.occurs.and hv.large).exists
  exact (h.controlled s).fitsCut hX hvs B w g b

end Admissible

namespace Machine

variable [UPTheory] (M : Machine W P U)

/-- Limit on raw data. -/
def state (d : ι → State W P E) : State W P E where
  ob A := M.ob (fun i => (d i).ob A)
  arrow u A := M.arr (fun i => (d i).arrow u A)
  cut := (M.run (fun i => (d i).packets)).cut

theorem window_state (d : ι → State W P E) (s) :
    (M.state d).window s = M.run (fun i => (d i).window s) := rfl

section
variable {X Y Z : ι → (W.R P).Ob} {f g : ι → (W.R P).Arr}

theorem arr_id (hx : UP.Fits U X) : M.arr (fun i => (X i).id) = (M.ob X).id :=
  (congrArg M.F.arr (UP.arr_id hx)).trans (M.F.arr_idT _)

theorem comp_arr (hf : FitsOn U f X Y) (hg : FitsOn U g Y Z) :
    M.arr g ⊚ M.arr f = M.arr (fun i => g i ⊚ f i) := by
  symm
  exact (congrArg M.F.arr (UP.arr_comp hg.fits hf.fits)).trans
    (M.F.arr_compT ((UP.arr_on hf.on).tgt.trans (UP.arr_on hg.on).src.symm))

end

namespace Laws

variable {M} {pins : Set W.N.Arr}
  (l : M.Laws C pins) (h : Admissible C U d H)
include l h

theorem good (hA : Width A) (hv : Row v) (B w g b) :
    M.Good (.slot B w) (fun i => (d i).ob A)
      (fun i => (d i).cut A B w v g b) := by
  obtain ⟨s,⟨X,hX,rfl⟩,hvs⟩ := (hA.occurs.and hv.large).exists
  exact (l.result (h.controlled s)).qualified hX hvs B w g b

theorem respects (σ : FPerm) : (M.state d).Respects σ where
  on hA := M.F.arr_on (UP.arr_on (h.perm hA σ).on)
  wall hp hA :=
    (M.comp_arr (h.wall hA hp) (h.perm (hA.add hp.wt) σ)).trans
      ((M.arr_congr ((h.respects σ).mono fun _ hi => hi.wall hp hA)).trans
        (M.comp_arr (h.perm hA σ) (h.wall (hA.ren σ) (hp.ren σ.inj))).symm)
  cut hA hv B w g b :=
    l.send (l.good h hA hv B w g b)
      (l.good h (hA.ren σ) (hv.ren σ.inj) B w g b)
      (UP.arr_on (h.perm hA σ).on)
      (ugv_arr_map_le (h.perm hA σ).fits (h.fitCut hA hv B w g b)
        (h.fitCut (hA.ren σ) (hv.ren σ.inj) B w g b)
        ((h.respects σ).mono fun _ hi => hi.cut hA hv B w g b))

theorem state_valid : (M.state d).Valid 1 where
  nonneg := zero_le_one
  basic s := (l.result (h.controlled s)).basic
  triangle s := (l.result (h.controlled s)).triangle
    (.of_forall fun i => (h.symm i).triangle s)
  respects _ := l.respects h _
  one hA :=
    (M.arr_congr (.of_forall fun i => (h.symm i).one hA)).trans (M.arr_id (h.fits hA))
  mul := by
    intro A hA σ τ _ _
    exact (M.comp_arr (h.perm hA τ) (h.perm (hA.ren τ) σ)).trans
      (M.arr_congr (((h.contains σ).and (h.contains τ)).mono
        fun i hi => (h.symm i).mul hA hi.1 hi.2))

end Laws
end Machine

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
