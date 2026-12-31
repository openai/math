module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UISimple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passing epics whose kernels are lines
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

namespace Bridge

theorem mor_epic_line {p : Passage U R S} {A B : ∀ i, (R i).Bundle} {C D : S.Bundle}
    (a : Bridge p A C) (b : Bridge p B D) (f : ∀ i, Mor (A i).obj (B i).obj)
    (he : ∀ᶠ i in U.f, (f i).Epic)
    (hl : ∀ᶠ i in U.f,
      Nonempty (IsoA ((R i).η (f i).ker.obj) (tUnit (R i).G))) :
    (a.mor b f).Epic := by
  let K (i) := subBundle (A i) (f i).ker
  let g (i) : Mor (K i).obj (A i).obj := (f i).ker.incl
  have s : ∀ᶠ i in U.f, ShortExactA (g i) (f i) :=
    he.mono fun i h => ⟨(f i).ker.incl_monic, (f i).exact_ker, h⟩
  have u : UI U K := by
    have := p.coherent_src
    apply UI.of_line (|C.deg - D.deg| + 1) hl
    have hd := (a.tendsto_deg.sub b.tendsto_deg).abs
    filter_upwards [s, hd.eventually_le_const (lt_add_one _)] with i hi bd
    have e : (K i).deg = (A i).deg - (B i).deg :=
      (sub_eq_of_eq_add ((R i).deg_exact hi)).symm
    rwa [e]
  exact ((p.bridge u).mor_short a b s).epic

end Bridge

open bip

private theorem proj_monic {C : Ac} [Abel C] {X Y Z : C}
    (f : Mor X Z) (g : Mor Y Z) (hg : g.Monic) :
    ((desc f g).ker.incl ≫ₐ fst).Monic := by
  let K := (desc f g).ker
  apply Mor.monic_of_cancel
  intro W a b h
  have zero (a : Mor W K.obj) :
      ((a ≫ₐ K.incl) ≫ₐ fst) ≫ₐ f + ((a ≫ₐ K.incl) ≫ₐ snd) ≫ₐ g = 0 := by
    rw [← lift_desc, lift_eta, Mor.seq_assoc, (desc f g).ker_incl_seq, Mor.seq_zero]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc] at h
  refine K.incl_monic.cancel.mp (ext_in h (hg.cancel.mp ?_))
  have t := (zero a).trans (zero b).symm
  rw [h] at t
  exact add_left_cancel t

theorem desc_kernel_gen (A B C : S.Bundle)
    (f : Mor A.obj C.obj) (g : Mor B.obj C.obj) (he : (desc f g).Epic)
    (hg : g.Monic) (hr : B.rank = C.rank) :
    Nonempty (IsoA (S.η (desc f g).ker.obj) A.gen) := by
  let k := (desc f g).ker
  let K := Bridge.subBundle (A.bip B) k
  have eq : K.rank = A.rank := by
    rw [K.rank_eq_rk, A.rank_eq_rk]
    have s : ShortExactA k.incl (desc f g) := ⟨k.incl_monic, Mor.exact_ker _, he⟩
    have t := S.rk_exact s
    rw [B.rank_eq_rk, C.rank_eq_rk] at hr
    rw [S.rk_bip, hr] at t
    exact add_right_cancel t.symm
  let h := K.map A (k.incl ≫ₐ fst)
  have m : h.Monic := (K.monic_map_iff A _).mpr (proj_monic _ _ hg)
  have z := (len S.G).rk_monic m
  have iso := (len_faithful S.G).isIso_iff.mpr ⟨z,z.trans eq⟩
  exact ⟨iso.iso⟩
