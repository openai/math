module

public import OAI.NumberTheory.BSD.C06.Transfer.State.Consistent
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.Cat.Arrow.More
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# Calibration and regular models

A dimension function on the shape will be our fixed normalization
throughout transfer. Regular models are consistent with this dimension
and satisfy the cover and triangle conditions and the expected
coefficient ranks (thus they are also good).

Here we show how to start with an initial good normalized model, and
that in any regular model with positive mass the coefficient condition
persists on conditioning.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Biproduct

open Stage.Obj

variable {S : AddSeed} {X Y : S.Obj} {ι : Type} [Fintype ι]
  {A B : ι → S.Obj} {C : Stage}
  (b : S.Biproduct X A) (b' : S.Biproduct Y B) (M : S.Model C)

theorem rk_sum (f : X ⟶ₚ Y) (g : ∀ i, A i ⟶ₚ B i)
    (h : ∀ i, b'.proj i ∘ₚ f = g i ∘ₚ b.proj i) :
    (M.map f).rk = ∑ i, (M.map (g i)).rk := by
  have sq :
      (b'.piIso M).hom ∘ₒ M.map f =
        Hom.piMap (fun i => M.map (g i)) ∘ₒ (b.piIso M).hom := by
    ext x; funext i
    exact DFunLike.congr_fun (by simpa using congrArg M.map (h i)) x
  rw [← (b'.piIso M).rk_post, sq, (b.piIso M).rk_pre, Hom.rk_piMap]


include b in
theorem rk_append [S.Tensor] {d e : S.Obj} (f : d ⟶ₚ e) :
    (M.map (f ⊗ₘₚ S.id X)).rk = ∑ i, (M.map (f ⊗ₘₚ S.id (A i))).rk := by
  refine rk_sum (b.map (S.tensLeft d)) (b.map (S.tensLeft e)) M _ _ ?_
  intro i
  change S.id _ ⊗ₘₚ b.proj i ∘ₚ _ = _ ∘ₚ S.id _ ⊗ₘₚ b.proj i
  simp [← S.tens_comp]

theorem injective_mapHom [C.Strict] (g : ∀ i, A i ⟶ₚ B i)
    (h : ∀ i, Function.Injective (M.map (g i))) :
    Function.Injective (M.map (b.mapHom b' g)) := by
  rw [← Hom.rk_eq_src, b.rk_sum b' M _ g (b.proj_mapHom _ g), b.vol]
  exact Finset.sum_congr rfl (fun i _ => Hom.rk_of_injective (h i))

end OAI.NumberTheory.ShaFiniteness.AddSeed.Biproduct

namespace OAI.NumberTheory.BSD.Transfer

open AddSeed Stage.Obj

variable {N : Stage} [N.Tensor] {P : Shape N} {C : Stage}

@[implicit_reducible]
def coeffIn (P : Shape N) (M : P.S.Model C) : Stage.AddFun N C :=
  P.realizeCoeff M (Tile.unit ℚ)


/-- Prescribed dimension function. -/
structure Calibration (P : Shape N) where
  dim : P.S.Obj → ℝ
  nonneg (d) : 0 ≤ dim d
  unit : dim P.S.unit = 1
  tens (d e) : dim (d ⊗ₚ e) = dim d * dim e
  atom (a X) : dim (P.atom a X) = atomVol a X
  gen (a : Tile ℚ) : dim (P.gen a) = algebraMap ℚ ℝ a.A.delta
  coeff (X : N.Obj) : dim (P.atom (Tile.unit ℚ) X) = X.vol


/-- A state, up to normalization. -/
structure Regular (D : Calibration P) (M : P.S.Model C) : Prop
    extends Model.Consistent M D.dim where
  cover (ι : Type) [Finite ι] : ((P.rep M).wall ι).Cover
  triangle : (P.rep M).Triangle
  coeff_rank {X Y : N.Obj} (φ : X ⟶ₒ Y) :
    (M.map (P.map (Tile.unit ℚ).id φ)).rk = M.mass * φ.rk

namespace Calibration

variable {D : Calibration P} {M : P.S.Model C} (h : M.Consistent D.dim)
include h

theorem valid (hc : ∀ (ι : Type) [Finite ι], ((P.rep M).wall ι).Cover) :
    (P.rep M).Valid M.mass where
  cover := hc
  vol a := (h.vol _).trans (by rw [D.gen])

theorem scales : (coeffIn P M).Scales M.mass where
  nonneg := M.mass_nonneg
  vol_obj X := (h.vol _).trans (congrArg (M.mass * ·) (D.coeff X))

end Calibration


namespace Regular

variable {D : Calibration P} {M : P.S.Model C} (h : Regular D M)
include h

theorem valid : (P.rep M).Valid M.mass :=
  Calibration.valid h.toConsistent h.cover

theorem good : Good P M M.mass where
  valid := h.valid
  triangle := h.triangle
  coeff_rank := h.coeff_rank
  append f a X := by rw [← D.atom]; exact (h.right _).rk f

theorem scales : (coeffIn P M).Scales M.mass :=
  Calibration.scales h.toConsistent

variable [C.Strict]

theorem exact : (coeffIn P M).Exact :=
  h.scales.exact_of_rank (fun f => h.coeff_rank f)

theorem coeff_rank_window (hp : 0 < M.mass)
    {d : P.S.Obj} {A : Cell d} {L : P.S.Model C} (w : A.Window M L)
    {X Y : N.Obj} (φ : X ⟶ₒ Y) :
    (L.map (P.map (Tile.unit ℚ).id φ)).rk = L.mass * φ.rk := by
  have := h.exact
  have : (coeffIn P L).Exact :=
    Stage.AddFun.Exact.of_short (fun hx => h.short hp w ((coeffIn P M).map_short hx))
  exact (Calibration.scales (h.window w)).rank φ

end Regular


namespace Good

variable {M : P.S.Model C} (h : Good P M 1)
include h

private theorem vol_coeff (X : N.Obj) :
    (M.obj (P.atom (Tile.unit ℚ) X)).vol = X.vol := by
  simpa using h.coeff_rank X.id

variable [N.TensorVol]

theorem mass_one : M.mass = 1 :=
  (M.mapIso P.unit).vol_eq.symm.trans ((h.vol_coeff N.unit).trans (by simp))

private theorem vol_atom (a : Tile ℚ) (X : N.Obj) :
    (M.obj (P.atom a X)).vol = atomVol a X := by
  have hv := h.append (P.S.id P.S.unit) a X
  rw [P.S.id_tens_id, M.map_id, Hom.rk_id, M.map_id, Hom.rk_id,
    ← Model.mass, h.mass_one, one_mul] at hv
  exact (M.mapIso (P.S.unitLeft _)).vol_eq.symm.trans hv

private theorem consistent (hp : P.Free) :
    M.Consistent (fun d => (M.obj d).vol) where
  right x := by
    obtain ⟨s⟩ := hp.sheet x
    constructor
    intro d e f
    rw [rear_map, s.bip.rk_append, s.bip.vol, Finset.mul_sum]
    simp only [h.append, h.vol_atom]

/-- Initial calibration. -/
theorem regular (hp : P.Free) : ∃ D : Calibration P, Regular D M := by
  have hc := h.consistent hp
  let D : Calibration P := {
    dim := fun d => (M.obj d).vol
    nonneg := fun _ => vol_nonneg _
    unit := h.mass_one
    tens := fun d e => (hc.right e).vol d
    atom := h.vol_atom
    gen := fun a => (h.valid.vol a).trans (one_mul _)
    coeff := h.vol_coeff
  }

  exact ⟨D,hc,h.valid.cover,h.triangle,fun φ => by rw [h.mass_one]; exact h.coeff_rank φ⟩

end Good


/-! ## Spectators -/

namespace Shape

variable {d e : P.S.Obj}

def Sheet.tens (a : P.Sheet d) (b : P.Sheet e) : P.Sheet (d ⊗ₚ e) where
  I := a.I × b.I
  a ij := (a.a ij.1).block (b.a ij.2)
  X ij := a.X ij.1 ⊗ₒ b.X ij.2
  bip := (a.bip.map (P.S.tensRight e)).flatten (fun i =>
    (b.bip.map (P.S.tensLeft (P.atom (a.a i) (a.X i)))).via (fun j =>
      (P.tens (a.a i) (b.a j) (a.X i) (b.X j)).symm))

theorem Diagonal.unit : P.Diagonal P.S.unit :=
  ⟨⟨Unit, fun _ => Tile.unit ℚ, fun _ => N.unit, .one P.unit.symm⟩,
    fun _ => ⟨fun _ => 1, fun _ => one_pos, Herm.ext fun i => Empty.elim i⟩⟩

private theorem diag_pair {ι κ : Type} (r : ι → ℚ) (s : κ → ℚ) :
    (Herm.diag r).block (Herm.diag s) = Herm.diag (Sum.elim r s) := by
  ext i j
  classical
  cases i <;> cases j <;> simp [Herm.diag_apply, Matrix.diagonal_apply]


theorem Diagonal.tens (hd : P.Diagonal d) (he : P.Diagonal e) :
    P.Diagonal (d ⊗ₚ e) := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  refine ⟨a.tens b, ?_⟩
  rintro ⟨i,j⟩
  obtain ⟨r,hpr,hr⟩ := ha i
  obtain ⟨s,hps,hs⟩ := hb j
  refine ⟨Sum.elim r s, Sum.rec hpr hps, (congrArg₂ Herm.block hr hs).trans (diag_pair r s)⟩

end Shape

namespace Calibration

/-- A spectator generator, as allowed in Bellman strategies. -/
structure Spectator (D : Calibration P) (d : P.S.Obj) : Prop where
  diag : P.Diagonal d
  pos : 0 < D.dim d

variable {D : Calibration P} {d e : P.S.Obj}

theorem Spectator.unit : D.Spectator P.S.unit := ⟨.unit, D.unit.symm ▸ one_pos⟩

theorem Spectator.tens (hd : D.Spectator d) (he : D.Spectator e) : D.Spectator (d ⊗ₚ e) :=
  ⟨hd.diag.tens he.diag, (D.tens d e).symm ▸ mul_pos hd.pos he.pos⟩

end Calibration

end OAI.NumberTheory.BSD.Transfer
