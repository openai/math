module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Coupled
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Whisker
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Unfubini
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-!
# Diagonal transfer to spectator form

Preparation and conclusion of the application after coupling:
scale by tensoring on the left, flatten the iterated ultrapower.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open C05 Sheet

noncomputable section

variable {T : Tower} {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]
local notation "R" => WallDom.rat

section Scale

private theorem factor (g : Chart) {Y : TensorWalls C} {W : Padded T C}
    (h : W.IsExtension g.l g.env Y) (i) : ∃ L : C.Ob, L.rk = scale g.l i := by
  let width := (eps i)⁻¹ • HMat.diagId g.l
  have v : (R g.l).Valid width := (WallDom.valid_diagId ..).smul (eps_rat i).inv
  refine ⟨W.X ∅ width, ?_⟩
  rw [h.rk (Finset.empty_subset _) (v.mono Finset.subset_union_left), Finset.union_empty]
  unfold width
  rw [HMat.smul_restr, HMat.restr_diagId,
    HMat.detP_smul (inv_pos_of_pos (eps_pos i)).le]
  simp [scale]

private theorem stages [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
    (g : Chart) {Y : TensorWalls C} {W : Padded T C}
    (hy : Y.IsStd g.env false) (h : W.IsExtension g.l g.env Y) :
    Nonempty (Stages T g Y) := by
  have tr : Padded.Trailing Y g.env R :=
    ⟨fun hp => (hy.std hp).laws.on, hy.coherent.on, hy.coherent.unit⟩
  choose L rk using factor g h
  have laws := fun i => h.toLaws.whisker (L i) (.extension _) tr
  refine ⟨⟨fun i => W.whisker (L i), hy, laws, ?_, ?_⟩⟩
  · exact fun i _ hp => (h.markCover hp).map (L i).tensorLeft
  · intro i p hp
    refine ⟨(laws i).laws hp, (h.cover hp).map (L i).tensorLeft, ?_⟩
    intro A ha
    change (L i * W.X p A).rk = _
    rw [Ob.rk_mul, rk, h.rk hp ha]

end Scale

section Map

variable {D : Sheet} [D.Length] [D.Tensor] [D.Linear KB]
    (F : C.Map D) [F.Total] [F.Sym] [F.StrictMul]

variable [F.PP] [F.Linear KB] {r t : Finset ℕ} {Y : TensorWalls C} {S : C.Ob}
  {m n : MarkMap T C}

omit [C.Length] [D.Length] in
private theorem actions (hi : Function.Injective F.ob) {p}
    (h : Acts p r (tensor S (Y.wall p)) m) :
    Acts p r (tensor (F.ob S) ((Y.map F).wall p)) (m.map F) := by
  have e : (tensor S (Y.wall p)).map F = tensor (F.ob S) ((Y.map F).wall p) := by
    apply WallRep.ext
    · funext A
      exact F.ob_mulT ..
    · funext w A
      change F.arr (S.id * Y.d p w A) = _
      rw [F.arr_mulT, F.arr_idT]; rfl
  rw [← e]
  exact ⟨h.laws.map_of_injective F hi, h.linear.map F, h.cover.map F⟩

private theorem mapped [F.LengthPreserving] (hi : Function.Injective F.ob)
    (sp : Spectator r t Y S m n) :
    Spectator r t (Y.map F) (F.ob S) (m.map F) (n.map F) where
  rk := by rw [F.rk_ob (Map.Total.all ..), sp.rk]
  short := actions F hi sp.short
  long := actions F hi sp.long
  split ha hb h hu := by
    have e := congrArg F.arr (sp.split ha hb h hu)
    simp only [F.arr_comp_of_injective hi, F.arr_mulT, F.arr_idT] at e
    exact e

end Map

private theorem flatten [C.Rectangle] [C.ProductLength] [C.Ab] [C.Biexact] [UPTheory]
    {r t} {Y : TensorWalls C} (U V : Ultrafilter ℕ) [FreeUl V]
    (h : ∃ S m n, Spectator (T := T) r t
      ((Y.map (UP.diag U C)).map (UP.diag V (Limit U C))) S m n) :
    HasSpectator T r t Y := by
  have : Fact (fubiniOn.Inj (@Prod.mk ℕ ℕ)) := ⟨fubiniOn.inj_prod⟩
  let Ω := fubiniOn V (fun _ => U) Prod.mk
  let F := UP.unfubini V (fun _ => U) Prod.mk (fun _ => C)
  have eq : ((Y.map (UP.diag U C)).map (UP.diag V (Limit U C))).map F =
      Y.map (UP.diag Ω C) := by
    rw [TensorWalls.map_map, TensorWalls.map_map]
    exact Y.map_congr (fun X => UP.unfubini_ob (.const Ω X))
      (fun f => UP.unfubini_arr (.const Ω f))
  obtain ⟨_,_,_,sp⟩ := h
  have h' := mapped F F.ob_bijective.injective sp
  rw [eq] at h'
  exact ⟨Ω, fubiniOn.free fubiniOn.inj_prod, _, _, _, h'⟩

end

public theorem first [UPTheory] [WallFreezeTheory] : First where
  transfer := by
    intro T _ C _ _ _ _ _ _ _ _ _ l r t Y pool U W pair lt rt sub hy h
    obtain ⟨g, rfl, rfl, e⟩ := pair.chart Finset.subset_union_left
      (Finset.disjoint_union_right.mpr ⟨pair.disj, lt⟩)
    rw [← e] at sub h
    obtain ⟨s⟩ := stages g
      ((hy.mono sub).map (UP.diag U C) (UP.injective_diag_ob U)) h
    have ht : t ⊆ g.env := by rw [e]; exact Finset.subset_union_right
    exact flatten U (Filter.hyperfilter ℕ) (s.spectator _ ht rt)

end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
