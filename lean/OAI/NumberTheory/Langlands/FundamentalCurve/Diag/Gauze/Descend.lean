module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze.Cool
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Loom

/-!
# Spectral descent of spools

Suppose a spool for invariant endpoints, but its internal pieces aren't
invariant. Average after appending a spectral spectator on the passive side.
This gives a spool in the invariant wire system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze

open scoped Ac
open LatticeModifications.Slot WireSys

variable {N : Ac} [Tensor N] {L R S : WireSys N} {X : N}

/-- Transfer a spool to R by rank-hom expansion on the passive side. -/
lemma transfer {x : L.pred X} {r} {ε} (s : Spool x r ε)
    (e : R.Emb S) (y : R.pred X) (t : ℕ → R.pred X) (rk_y : rk y = rk x)
    {W : N} (f : RankHom (L.pred s.W) (S.pred W))
    (g : RankHom (L.pred (X ⊗ₒ s.W)) (S.pred (X ⊗ₒ W)))
    (pos : 0 < f.scale) (scale : g.scale = f.scale)
    (hf : ∀ a, ∃ b, e b = f a) (hg : ∀ a, ∃ b, e b = g a)
    (pair : ∀ a, g (L.ten.lcyl X a) = S.ten.lcyl X (f a))
    (left : g (L.ten.cyl _ x) = S.ten.cyl _ (e y))
    (right : ∀ i, g (L.ten.cyl _ (r i)) = S.ten.cyl _ (e (t i))) :
    Nonempty (Spool y t ε) := by
  have p a b z : g (strip a b z) = strip (f a) (f b) (g z) := by
    simp only [strip, grCut, map_sup, map_inf, pair]
  apply has_spool_lift e y t ε s.n_pos (mul_pos pos s.m_pos)
    (fun i => f (s.k i)) (fun i => f (s.a i)) (g s.u)
    (fun _ => hf _) (fun _ => hf _) (hg _)
  · rw [s.k_top, map_top]
  · exact fun _ _ h => f.monotone (s.k_anti h)
  · rw [s.k_bot, map_bot]
  · intro i hi
    rw [f.rk_apply, f.rk_apply, ← mul_sub, s.k_step i hi]
  · intro i hi
    rw [← map_top f.toBoundedLatticeHom, f.rk_apply, f.rk_apply, ← mul_sub, s.a_mass i hi]
  · have h := map_finset_inf f.toBoundedLatticeHom (Finset.range s.n) s.a
    rw [s.a_inf, map_bot] at h
    exact h.symm
  · rw [e.rk_app, rk_y, g.rk_apply, scale, mul_left_comm _ f.scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left s.tall pos.le
  · intro i hi
    rw [stitch, ← left, ← p, ← p, g.gap_apply, scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.near i hi) pos.le
  · intro i hi
    rw [stitch, ← right, ← map_top f.toBoundedLatticeHom, ← p, g.gap_apply, scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.far i hi) pos.le

variable [S.Independent] [S.Complete]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {a : S.RightAct G} {V : N} (P : Gauze a V)

include P

/-- Descend a spool through averaging + passive spectator expansion. -/
theorem descend_spool (ha : a.IsContinuous) (j : L.Emb S) (e : R.Emb S)
    (range : ∀ {Z} (z : S.pred Z), (∃ b, e b = z) ↔ ∀ h, a.act h z = z)
    {x : L.pred X} {r} {ε} (s : Spool x r ε)
    (y : R.pred X) (t : ℕ → R.pred X)
    (hx : e y = j x) (hr : ∀ i, e (t i) = j (r i)) :
    Nonempty (Spool y t ε) := by
  let f {Z} := (P.fuse ha).comp (j.rankHom Z)
  let g := (S.rankIso (tAssoc X s.W V)).comp f
  have cyl {u : L.pred X} {z : R.pred X} (eq : e z = j u) :
      g (L.ten.cyl _ u) = S.ten.cyl _ (e z) := by
    change S.rankIso (tAssoc ..) (P.cool (j _)) = _
    rw [j.app_cyl, ← eq, P.cool_fixed ha]
    · exact S.ten.cyl_assoc ..
    · apply (range _).mp
      exact ⟨_, e.app_cyl _ z⟩
  have rk_y : rk y = rk x := by rw [← e.rk_app, hx, j.rk_app]
  refine transfer s e y t rk_y f g ?_ ?_ ?_ ?_ ?_ (cyl hx) (fun i => cyl (hr i))
  · simp only [f, RankHom.comp_scale, Emb.rankHom_scale, mul_one]
    exact P.positive
  · simp only [g, f, RankHom.comp_scale, RankPP.rankIso_scale, one_mul]
    rfl
  · intro u; exact (range _).mpr (P.cool_invariant ha _)
  · intro u
    change ∃ b, e b = S.rankIso (tAssoc ..) (P.cool (j u))
    apply (range _).mpr
    intro h
    rw [RankPP.rankIso_apply, RawPP.Hom.app_map, P.cool_invariant ha]
  · intro u
    change S.rankIso (tAssoc ..) (P.cool (j _)) = _
    rw [j.app_lcyl, P.cool_lcyl ha]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze
