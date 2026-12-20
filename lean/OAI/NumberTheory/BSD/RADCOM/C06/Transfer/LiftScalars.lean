module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Coefficients
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor

/-!
# Scalar lifting

In a tensor PP synthetic category, lift scalars from the realization
using representative edges at the unit.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open PP Sheet

variable {Q : Shape} {R B : Sheet}

/-- Each scalar can be represented by an edge at the unit, also
representing the scalar on whiskering. -/
@[expose] public def ScalarEdges (K : Type) [Field K] [Monoid Q.Lane]
    (M : Braid Q) [R.Linear K] (v : Rep Q R) : Prop :=
  ∀ k : K, ∃ e : Q.Edge 1 1,
    v.arr e = (v.ob 1).sca k ∧ ∀ x, v.arr (M.right e x) = (v.ob x).sca k

variable {K : Type} [Field K]

private theorem linear_of_lanes [R.Length] [B.Length] [B.Linear K] [R.Linear K]
    {v : Rep Q R} {b : Rep Q B} (free : Free v b)
    (F : B.Map R) [F.Total] [F.PP]
    (h : ∀ x (k : K), F.arr ((b.ob x).sca k) = (F.ob (b.ob x)).sca k) :
    F.Linear K := by
  constructor
  intro X _ k
  let t : F.Trans F :=
    { dom := fun _ => F.dom_all _
      app := fun Y => F.arr (Y.sca k)
      on := fun _ => by wt
      natural' := by
        intro f _ _
        rwₒ [← F.arr_comp, ← F.arr_comp]
        exact congrArg F.arr ((B.scalar K k).natural _) }
  let u : F.Trans F :=
    { dom := fun _ => F.dom_all _
      app := fun Y => (F.ob Y).sca k
      on := fun _ => by wt
      natural' := fun f _ _ => (R.scalar K k).natural_on (by wt) }
  have eq : t = u := free.trans_ext fun x => h x k
  exact congrArg (·.app X) eq

variable [Monoid Q.Lane] [R.Linear K]

/-- Lift the scalar action through realization as a compatible scalar action. -/
public theorem lift_scalars {M : Braid Q} {v : Rep Q R}
    [R.Length] [B.Length] [B.Ab] [B.Tensor] {b : Rep Q B}
    (free : Free v b) (strict : M.Strict b) (edges : ScalarEdges K M v)
    (F : B.Map R) [F.Total] [F.PP] [F.Reflects] (eval : b.map F = v) :
    ∃ _ : B.Linear K, B.Compatible K ∧ F.Linear K := by
  subst v
  choose e h0 hr using edges
  let f (k : K) : (1 : B.Ob).End :=
    ⟨b.arr (e k), by simpa only [strict.one] using free.valid (e k)⟩
  let m := F.mapEnd (F.dom_all 1)
  have inj : Function.Injective m := F.mapEnd_injective _
  let n := algebraMap K (F.ob 1).End
  have h (k : K) : m (f k) = n k := by
    apply Ob.Hom.ext
    change F.arr (b.arr (e k)) = (F.ob 1).sca k
    have hh : F.arr (b.arr (e k)) = (F.ob (b.ob 1)).sca k := h0 k
    rw [hh, strict.one]
  let s : K →+* (1 : B.Ob).End :=
    { toFun := f
      map_one' := inj (by rw [map_one, h, map_one])
      map_zero' := inj (by rw [map_zero, h, map_zero])
      map_add' := fun _ _ => inj (by rw [map_add, h, h, h, map_add])
      map_mul' := fun _ _ => inj (by rw [map_mul, h, h, h, map_mul]) }
  let := B.linearOfUnit s
  refine ⟨inferInstance,B.compatible_linearOfUnit _,linear_of_lanes free F fun x k => ?_⟩
  rw [B.sca_linearOfUnit]
  change F.arr (b.arr (e k) * _) = _
  rw [← strict.right]
  exact hr k x

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
