module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.MarchWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Flock

/-!
# Era flock for parade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open Travel

variable {n : ℕ} {x : Palette g.clock U} {y : ∀ k, Palette g.clock (V k)}

lemma Parade.opens (p : H.Parade D q d e f)
    (m : (H.march d e n f).Match x y) :
    ∀ᶠ k in X.f, (H.bureau.patch (e k) (y k).toRamp).Opens
      ((H.bureau.patch d x.toRamp).pull (f.piece k)) (⊤ : TempoBand (V k)) (y k).shape := by
  have w : read f x y := m.weld
  unfold read at w
  filter_upwards [p.rows, p.peek, m.right, w] with k b peek hy wk
  exact Theme.Patch.Up.opens (peek.ok b.toNoon wk (District.Pal.eligible (i := n) hy) (m.shape k))

lemma Parade.flock (p : H.Parade D q d e f) (n) :
    D.Flock (H.years I) f ⊤ (fun _ => ⊤) (H.coupon I) g.dimensions
      (H.bureau.farm U d n) (fun k => H.bureau.farm (V k) (e k) n) (read f) id where
  ci := p.ci
  bij := p.bij
  left := p.bright.toMatinee.proud p.bright.plus n
  right := p.rows.mono fun _ b => b.toMatinee.proud b.plus n
  opens := p.opens
  window {s z m s' z' m' i i' j j'} h _ v a b le u := by
    refine p.window (n := n) b.pal a.pal le (.of_forall v.shape) v.weld ?_
    have eq := (Theme.gather_iff p.bij m' m).mp h.merge
    filter_upwards [h.right, u, p.rows] with k t v r
    rw [← eq k] at t
    exact r.sunlit t v.2.1

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
