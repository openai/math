module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.BuildSkeleton
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.MonodromyTheory
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Upgrade
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine

/-!
# Cells theorem

Assemble finite trace (SkeletonTrace) and geometric skeleton.
-/
noncomputable section
open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open La Sel Sea
open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

variable {p ℓ : ℕ} [Fact p.Prime]

private lemma trivial_free {S : Site} (D : Obs S) {A}
    (h : LocalFree 1 A) : ZFree 1 (D.obj A) := by
  have t : AbSh.Hom.id A = 0 := by
    ext x y
    exact (one_smul ℕ y).symm.trans (h.mod.kill x y)
  have z (x : D.obj A) : x = 0 :=
    DFunLike.congr_fun (D.id.symm.trans ((congrArg (D.map) t).trans (map_zero _))) x
  exact (zfree_pi 1 Empty).of_bijective (f := 0)
    ⟨injective_of_subsingleton _, fun x => ⟨0,(z x).symm⟩⟩

private lemma cell_free [Fact ℓ.Prime] (D : Obs (EtSite (Sp (G p)))) (k : ℕ)
    (good : D.Good (ℓ^k)) {A} (h : LocalFree (ℓ^k) A) : ZFree (ℓ^k) (D.obj A) := by
  rcases eq_or_ne k 0 with rfl|hk
  · rw [pow_zero] at h ⊢
    exact trivial_free D h
  have := (line (ZMod p)).connected
  obtain ⟨x,_⟩ := OverPoint.center_surjective (Classical.arbitrary (Sp (G p)))
  exact D.free (EtSite.preconnected _) x (Nat.pos_of_ne_zero hk) good h


private lemma transport
    {A B X Y V W : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup V] [AddCommGroup W]
    {e : X →+ A} {q : B →+ Y} {d : A →+ B}
    (row : Injective e ∧ Exact e d ∧ Exact d q ∧ Function.Surjective q)
    {F : X → X} {G : Y → Y} {S : V → V} {T : W → W} {a : A → A} {b : B → B}
    (ef : ∀ x, e (F x) = a (e x)) (qf : ∀ x, q (b x) = G (q x))
    {i : V →+ X} {j : W →+ Y} (hi : Bijective i) (hj : Bijective j)
    (si : ∀ x, i (S x) = F (i x)) (tj : ∀ x, j (T x) = G (j x)) :
    ∃ (u : V →+ A) (v : B →+ W),
      Injective u ∧ Exact u d ∧ Exact d v ∧ Function.Surjective v ∧
      (∀ x, u (S x) = a (u x)) ∧ (∀ x, v (b x) = T (v x)) := by
  obtain ⟨ie,le,ri,sq⟩ := row
  let g := AddEquiv.ofBijective j hj
  refine ⟨e.comp i, g.symm.toAddMonoidHom.comp q,
    ie.comp hi.1, fun x => (le x).trans hi.2.exists,
    fun x => g.symm.map_eq_zero_iff.trans (ri x), g.symm.surjective.comp sq, ?_, ?_⟩
  · intro x; change e (i (S x)) = _
    rw [si,ef]; rfl

  · intro x; change g.symm (q (b x)) = T (g.symm (q x))
    apply g.injective
    change ∀ x, g (T x) = G (g x) at tj
    rw [qf,tj,g.apply_symm_apply,g.apply_symm_apply]

attribute [local irreducible] Pocket.bank Cx.fiber Cx.H Cx.Hom.H Cx.Hom.comp

private lemma iter_one {S : Site} (D : Obs S) (A) : D.iter 1 A = D.phi A :=
  @pow_one (AddMonoid.End (D.obj A)) inferInstance (D.phi A)

public instance [BridgeTheory] [EtaleRealization.Finiteness] [EtaleRealization.AffineVanishing]
    [EtLocalBC.{0}] [EtLocalBC.{1}] [SkeletonTrace] : CellTheory where
  cells {p ℓ} _ _ ne := by
    obtain ⟨s⟩ := skeleton ne
    have b := BoundsTheory.bounds ne
    refine ⟨{
      s with
      free1 := fun k => cell_free s.C1 k (s.good1 k)
      free2 := fun k => cell_free s.C2 k (s.good2 k)
      present := ?_
      vanish := ?_
      finite := ?_
      fixed_finite := SkeletonTrace.fixed_finite
      trace := SkeletonTrace.trace ne s
    }⟩
    · intro k A B F i h m
      obtain ⟨w, -, -, -, eq, qi⟩ := m.upgrade
      have ef := s.e_iter A 1
      have qf := s.q_iter A 1
      rw [pow_one, iter_one] at ef qf
      have commute (l : ℤ) (x) : w.C.H l (F.C.H l x) =
          (act (φk p) A).C.H l (w.C.H l x) := by
        rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
          ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, ← Pocket.Arrow.comp_C, ← Pocket.Arrow.comp_C, eq]
      exact transport (s.row k h) ef qf (qi 1) (qi 2) (commute 1) (commute 2)
    · intro k A B F i h m j n t
      obtain ⟨_, -, -, -, -, qi⟩ := m.upgrade
      have : Subsingleton ((sea A).C.H j) := b.compact_zero k (h.pull _) j n t
      exact (qi j).1.subsingleton
    · intro k A B F i h m j
      obtain ⟨_, -, -, -, -, qi⟩ := m.upgrade
      have : Finite ((sea A).C.H j) := b.compact_finite k (h.pull _) j
      exact Finite.of_injective _ (qi j).1

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
