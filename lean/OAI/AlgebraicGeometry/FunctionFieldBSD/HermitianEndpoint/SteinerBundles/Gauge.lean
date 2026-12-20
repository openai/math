module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top

/-! Construct module sheaves by specifying compatible local gauge transformations. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

open Filter

structure Gauges {ι : Type} (U : ι → X.Opens) (M : X.Mod) where
  chart : ι → ∀ x, M x ≃ₗ[X.𝒪 x] M x
  cover (x : X) : ∃ i, x ∈ U i
  overlap {x : X} (i j : ι) (s : M.Raw) : x ∈ U i → x ∈ U j →
    M.RegAt x (fun y ↦ chart i y (s y)) → M.RegAt x (fun y ↦ chart j y (s y))

namespace Gauges

variable {ι : Type} {U : ι → X.Opens} {M : X.Mod} (g : Gauges U M)

def act (i : ι) : M.Raw ≃ₗ[X.Raw] M.Raw where
  toFun s y := g.chart i y (s y)
  invFun s y := (g.chart i y).symm (s y)
  left_inv _ := funext fun _ ↦ LinearEquiv.symm_apply_apply ..
  right_inv _ := funext fun _ ↦ LinearEquiv.apply_symm_apply ..
  map_add' _ _ := funext fun _ ↦ map_add ..
  map_smul' _ _ := funext fun y ↦ map_smul (g.chart i y) _ _

def reg (x : X) (s : M.Raw) : Prop :=
  ∀ i, x ∈ U i → M.RegAt x (g.act i s)

lemma reg_iff {x i} {s : M.Raw} (h : x ∈ U i) : g.reg x s ↔ M.RegAt x (g.act i s) :=
  ⟨fun r ↦ r i h, fun r j hj ↦ g.overlap i j s h hj r⟩

def data : ModSh.GermData X.𝒪 M.stalk where
  RegAt := g.reg
  congr h e i hx := (h i hx).congr (e.mono fun y ↦ congrArg (g.chart i y))
  eventually {x s} h := by
    obtain ⟨i, hi⟩ := g.cover x
    filter_upwards [(U i).isOpen.mem_nhds hi, (h i hi).eventually] with y hy r
    exact (g.reg_iff hy).mpr r
  exists_regAt {x} v := by
    obtain ⟨i, hi⟩ := g.cover x
    obtain ⟨s, r, e⟩ := M.sheets.exists_regAt (g.chart i x v)
    refine ⟨(g.act i).symm s, by rwa [g.reg_iff hi, LinearEquiv.apply_symm_apply], ?_⟩
    exact (g.chart i x).symm_apply_eq.mpr e
  local_eq {x} _ _ r t e := by
    obtain ⟨i, hi⟩ := g.cover x
    exact ((r i hi).eventuallyEq (t i hi) (congrArg (g.chart i x) e)).mono
      fun y h ↦ (g.chart i y).injective h
  zero i _ := by rw [map_zero]; exact M.regAt_zero _
  add r t i hi := by rw [map_add]; exact (r i hi).add (t i hi)
  neg r i hi := by rw [map_neg]; exact (r i hi).neg
  smul r t i hi := by rw [map_smul]; exact r.smul (t i hi)

@[implicit_reducible] def realize : X.Mod := g.data.modSh

lemma regAt {x i} {s : M.Raw} (h : x ∈ U i) :
    g.realize.RegAt x s ↔ M.RegAt x (g.act i s) :=
  g.data.regAt_modSh.trans (g.reg_iff h)

end Gauges

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
