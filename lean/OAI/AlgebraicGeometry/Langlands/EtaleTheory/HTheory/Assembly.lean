module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Comparison
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Marked
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.FixedHit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.PDCompare
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Scale

/-! # Assembly under the geometric inputs -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {X Y : Over (spec K)} {d : ℕ}

namespace EtaleLaws

private def marking : T.Marking
  | _, 0, _, z => z = (T.H _).one
  | _, d+1, S, z => ∃ (ρ : Resolution (d+1) S.diag) (r : T.Residue ρ), z = r.z

private abbrev fixedZero (S : Square X 0) (g : X ⟶ X) : Unique (FixedPts g) := by
  have := S.zero rfl
  have e (x y : basePt K ⟶ X) : x = y := (cancel_mono (toBase X)).mp (by simp)
  exact ⟨⟨⟨S.pt, e _ _⟩⟩, fun _ => Subtype.ext (e _ _)⟩

variable [TestChartAPI] [CartierAPI] [IsAlgClosed K] {T}
variable (G : Geometry K) (h : T.EtaleLaws)
include G h

private lemma marked (res : HasResolutions K) : Marked (marking T) where
  exists_mark hx := by
    obtain ⟨d, ⟨S⟩⟩ := G.square hx
    refine ⟨d, S, ?_⟩
    cases d with
    | zero => exact ⟨_, rfl⟩
    | succ d =>
      obtain ⟨ρ⟩ := res (S.diagonal (Nat.zero_lt_succ _))
      have r := h.residue G.toForms G.toCones (Nat.zero_lt_succ _) ρ
      exact ⟨_, ρ, r, rfl⟩
  pd {X d S z} hz := by
    cases d with
    | zero =>
      obtain rfl : z = (T.H _).one := hz
      exact h.basic.pd_zero S
    | succ =>
      obtain ⟨ρ, r, rfl⟩ := hz
      exact h.residue_pd G r
  graph {X d S z} hz _ _ _ hp _ hn f k hf := by
    cases d with
    | zero =>
      obtain rfl : z = (T.H _).one := hz
      have := fixedZero S f
      refine ⟨inferInstance, ?_⟩
      simp [pointClass]
    | succ =>
      obtain ⟨ρ, r, rfl⟩ := hz
      obtain ⟨hfin, L⟩ := G.graph S ρ.I ρ.defines hp hn f k hf
      exact ⟨hfin, h.locus_eq G r _ L⟩
  scale {X Y d S S' z z'} hz hz' _ _ _ hp _ hn f k _ hf := by
    cases d with
    | zero =>
      obtain rfl : z = (T.H _).one := hz
      obtain rfl : z' = (T.H _).one := hz'
      simp [pointClass]
    | succ =>
      obtain ⟨ρ, r, rfl⟩ := hz
      obtain ⟨ρ', r', rfl⟩ := hz'
      exact h.scale_point G S.csp S'.csp r.pos S.dim_eq
        (h.residue_point G r) (h.residue_point G r') f S.pt
        (G.power S.spX S'.spX hp hn f k hf S.pt)

public lemma lefschetz [CharZero R] (res : HasResolutions K) (hx : SP X) :
    T.Lefschetz X :=
  (h.marked G res).lefschetz h.basic (G.components hx).some

public lemma exists_marking (res : HasResolutions K) : ∃ P : T.Marking, Marked P :=
  ⟨_, h.marked G res⟩

end EtaleLaws

variable {T}
variable [TestChartAPI] [CartierAPI] [IsAlgClosed K]

public lemma compared {B : Type} [Field B] [Algebra K B] [Algebra R B]
    {D : HTheory K K} {F : D.Filtration} {U : ℤ → AddSubgroup B} {cmp : PeriodMap D T B}
    (G : Geometry K) (hd : D.DRLaws F) (he : T.EtaleLaws)
    (hp : PeriodLaws D T F U cmp) (hx : SP X) :
    Compared D T F U cmp hx := by
  obtain ⟨τ, hs⟩ := hp.exists_scales hd.basic he G.toForms G.toCones
  obtain ⟨C⟩ := G.components hx
  refine hp.compared_components C hd he.basic fun a => ?_
  obtain ⟨d, ⟨S⟩⟩ := G.square (C.csp a)
  refine hp.compared_sq S hd he.basic ?_ hs
  exact fun pos ρ =>
    ⟨he.residue G.toForms G.toCones pos ρ, he.residue_pd G _⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
