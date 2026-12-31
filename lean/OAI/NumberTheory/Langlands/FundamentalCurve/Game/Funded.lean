module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.SeedClock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! # Funding from seed clocks -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open CategoryTheory Context Forms Shadow

variable {k : Type} [Field k] {G : Ground} {A : Arena G} (g : Game G k) (s : Scores A g.R)
variable {c c' c'' : Context G.Z} {B B' : CommAlgCat.{0} k}

/-- A decorated chart funded by fresh unary seed masks. -/
structure Funded (cut : g.Chart c →ₐ[k] B) (d : Deco B) : Prop where
  noUnit : ¬ d.unitBills
  seed (I : Finset g.pool.I) :
    ∃ (C : (g.stage (free G.Z 1)).ClockSeed) (u : c ⟶ free G.Z 1) (r : g.Plan u),
      r C.row ∉ I ∧ g.Packs s C ∧
      d.Trusted (C.clock.mask.map (cut.comp (g.map r)).toRingHom)

/-- A decorated unary chart whose original masks are trusted. -/
def Sponsored (d : Deco (.of k (g.Chart (free G.Z 1)))) : Prop :=
  (¬ d.unitBills) ∧ ∃ C, g.Packs s C ∧ d.Trusted C.clock.mask

namespace Funded

variable {g s} {cut : g.Chart c →ₐ[k] B} {d : Deco B}

theorem packs (h : g.Funded s cut d) (I : Finset g.pool.I)
    {x : ℕ → g.Chart c} {e : ℕ → ℝ}
    (hx : ∀ i, x i ∈ (g.stage c).word I)
    (he : ∀ i, 1 ≤ e i) (hu : g.Uniform s c x e) :
    ∃ m, d.Trusted m ∧ m.Packs (fun i => cut (x i)) e := by
  obtain ⟨C,u,r,hi,hc,ht⟩ := h.seed I
  exact ⟨_,ht,(hc u r I hi x e hx he hu).map cut.toRingHom⟩

/-- Transfer through a record. -/
theorem map (h : g.Funded s cut d) {cut' : g.Chart c' →ₐ[k] B'} {d' : Deco B'}
    {f : B ⟶ B'} (hf : d.Hom d' f)
    {u : c' ⟶ c} (r : g.Plan u) (hr : cut'.comp (g.map r) = f.hom.comp cut) :
    g.Funded s cut' d' where
  noUnit h' := h.noUnit (hf.unitBills h')
  seed I := by
    obtain ⟨C,v,t,hi,hc,ht⟩ := h.seed (I.preimage r r.emb.injective.injOn)
    refine ⟨C,u ≫ v,?_⟩
    unfold Plan Game.map
    rw [g.subst_comp]
    rw [Finset.mem_preimage] at hi
    refine ⟨(g.subst u).thenRecord r t, hi, hc, ?_⟩
    rw [show cut'.comp _ = f.hom.comp (cut.comp (g.map t)) from ?_]
    · exact hf.trusted ht
    · rw [← AlgHom.comp_assoc, ← hr]
      ext x
      exact congrArg cut' (Stage.Subst.map_thenRecord ..)

end Funded

variable {g s}

theorem Sponsored.funded {d} (h : g.Sponsored s d)
    (hrow : ∀ r, d.Hom d (CommAlgCat.ofHom ((g.stage _).rowMap r))) :
    g.Funded s (AlgHom.id _ _) d where
  noUnit := h.1
  seed I := by
    obtain ⟨C,hc,ht⟩ := h.2
    obtain ⟨r,hr⟩ := (g.stage (free G.Z 1)).row_avoiding I (Pool.finite_small I)
    refine ⟨C,𝟙 _,?_⟩
    unfold Plan Game.map
    rw [g.subst_id]
    exact ⟨r,hr _,hc,(hrow r).trusted ht⟩

theorem Sponsored.mono {d d'} (h : g.Sponsored s d) (hd : d.Hom d' (𝟙 _)) :
    g.Sponsored s d' :=
  let ⟨hn,C,hc,ht⟩ := h
  ⟨fun h' => hn (hd.unitBills h'), C,hc,hd.trust (𝟙 _) _ ht⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
