module

public import OAI.AlgebraicGeometry.Langlands.Betti.Analytic
public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Diamond
public import OAI.AlgebraicGeometry.Langlands.Betti.An.CAPI
public import OAI.AlgebraicGeometry.Langlands.Betti.UAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI
public import OAI.NumberTheory.Langlands.AG.Cartier
import OAI.AlgebraicGeometry.Langlands.Betti.L.Lit.Image
import OAI.AlgebraicGeometry.Langlands.Betti.Z.Slices
import OAI.NumberTheory.Langlands.AG.Noetherian

/-!
# Polishing the diamond

We can now apply the seal (diagonal) argument to analytic comparison.
First relate curvature in the frame-space model to `Aurora`: given a
potential on frame space realizing curvature ω on base (`Realizes`),
simply pull back the potential via any test frame. Thus by `Spectra.curl`
the curvature represents the normalized image of the line class; we
have `Lit`. This gives the point test; support follows by restriction
to opens via functoriality on schemes. So we have `Sharp`; apply
`Z.output`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.L
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space HTheory

variable {X : Over (spec ℂ)} {Y : Spc} {v : Y ⟶ X.left}
open Aurora

namespace Lantern
variable (t : Lantern X)

def raiseWindow (e : Gm.Window t.M v) : test X v ⟶ t.roof :=
  Over.homMk {
    app y := ⟨_, e.get y rfl⟩
    naturality φ y :=
      ((t.M.frames.map_eq _ _ _ (v.naturality φ y).symm).mpr
        (e.natural φ rfl rfl rfl _)).symm
  } rfl

lemma lux_factor (e e' : Gm.Window t.M v) :
    An.lux (test X v) (e.factor e') = fun z =>
      t.r (An.map (t.raiseWindow e) z) (An.map (t.raiseWindow e') z) := by
  funext z
  exact (t.r_eq (An.map (via X v) z) (e.get z.val rfl) (e'.get z.val rfl)).symm

def aurora {θ ω} (h : Realizes t.p t.r θ ω) : Aurora X t.M ω where
  theta e := Form.pull (An.holo (t.raiseWindow e)) θ
  grade _ := Form.pull_mem_grade _ h.degree
  natural _ _ := (Form.pull_comp ..).symm
  ratio e e' := by
    have j := h.law (An.holo (t.raiseWindow e)) (An.holo (t.raiseWindow e')) rfl
    dsimp only [An.beam]
    rw [Form.c_congr _ j.smooth (t.lux_factor e e')]
    exact j.eq
  diff e := by
    refine (Form.pull_comp (An.holo t.π) (An.holo (t.raiseWindow e)) ω).trans ?_
    rw [h.pull, pull_curl]
    rfl

end Lantern

variable (s : Spectra)

def arrow : Z.Map (DR.theory s.c) Bt.theory :=
  fun {_} h => s.f (SS.of_sp h)

lemma lit : Lit (Z.normalized (arrow s)) :=
  fun {_} h t _ _ w => s.curl (SS.of_sp h) _ (t.aurora w)

lemma ss_open {U : Over (spec ℂ)} (h : SS X) (u : U ⟶ X) (hu : OpenImm u.left) : SS U := by
  have := h.finiteType.noetherian
  have := hu.noetherian
  exact h.of_open_qc u hu (isQuasiCompact _)

variable [CartierAPI] (g : GeoAPI ℂ) (a : AnalyticClaim) (c : An.Claims)
include g a c

lemma sharp : Z.Sharp (Z.normalized (arrow s)) where
  support h u hu l hl := by
    have hx := SS.of_sp h
    have k := ss_open hx u hu
    have := hx.scheme
    have := k.scheme
    rw [Z.scaled_apply, map_smul]
    change -Complex.I • Bt.pull u 2 (s.f hx 2 (s.c _ l)) = 0
    rw [← s.natural k, s.encore.pull_c, hl, map_zero, map_zero, smul_zero]
  point := (@lit s).point c g a

public lemma polish (hs : Z.Sink Bt.theory) (ht : Z.Thin _ Bt.fil) :
    ∃ f : Z.Map (DR.theory s.c) Bt.theory, Z.Diamond DR.Fil f := by
  have n : Z.Natural (arrow s) := fun _ _ _ _ _ _ _ => s.natural ..
  have p : Z.Preserves (arrow s) DR.Fil Bt.fil := fun _ _ _ _ _ => s.fil _
  have o := Z.output (Z.scope g) hs n (Z.ticketPlus g s.encore) (sharp s g a c) ht p
  exact ⟨_, {
    toOutput := o
    natural := n
    real := (@lit s).real c o.measure
    fil := fun h l => Submodule.smul_mem _ _ (p h (s.encore.laws.filtered.c h l))
    fs := fun h => (@lit s).fs c h.toSP }⟩

end OAI.AlgebraicGeometry.Langlands.Betti.L
