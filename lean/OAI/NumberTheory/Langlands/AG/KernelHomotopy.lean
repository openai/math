module

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import OAI.NumberTheory.Langlands.AG.GD.LinearKernel
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.FpqcTools

/-! # Affine fibers for groupoids with linear kernel -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space QC

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X U : Space k} {A : CommAlgCat.{0} k}

namespace Offset
variable {c : U ⟶ X} {N : QC X}

structure Principal (d : Offset p c N) : Prop where
  surj {A : CommAlgCat.{0} k} [PerfectRing A p] : Function.Surjective (c.app (A := A))
  reach {A : CommAlgCat.{0} k} [PerfectRing A p] (u : U A) (w : N.obj (c.app u)) :
    ∃ v, ∃ e, d.δ v u e = w
  free {A : CommAlgCat.{0} k} [PerfectRing A p] (u v : U A) (e) : d.δ u v e = 0 → u = v

private def one (X : Space k) : X ⟶ (unit X).total where
  app {A} x := ⟨x,(1 : A)⟩
  naturality φ _ := total_ext rfl (map_one φ.hom).symm

variable [PerfectLocal p X] [PerfectLocal p U] {d : Offset p c N}
namespace Hull
variable (h : d.Hull)

private abbrev plane := pb (totalMap h.q) (one X)

private def embed : U ⟶ h.plane where
  app u := ⟨(⟨_, h.chart u (0,1)⟩, c.app u),total_ext rfl (h.q_chart ..)⟩
  naturality φ u := by
    refine Subtype.ext (Prod.ext ?_ (c.naturality ..))
    exact (total_ext (c.naturality φ u).symm (by
      change h.D.N.move _ (h.D.N.map φ rfl _) = _
      rw [move_map, map_chart,N.map_zero', map_one])).symm


private lemma send [PerfectRing A p] (u v : U A) (e) :
    h.D.N.move e (h.chart u (0,1)) = h.chart v (d.δ u v e,1) := by
  rw [h.move_chart]
  have r : N.move e 0 + (1:A) • d.δ u v e = d.δ u v e := by simp
  exact congrArg (h.chart v) (Prod.ext r rfl)

private lemma perfect (hd : d.Principal) : PerfectEquiv p h.embed := by
  intro A _
  constructor
  · intro u v E
    have e : c.app u = c.app v := congrArg (fun z => z.val.2) E
    apply hd.free u v e
    have H : h.D.N.move e (h.chart u (0,1)) = h.chart v (0,1) := by
      suffices ∀ (z z' : h.D.N.total A) (ez : z.1 = z'.1), z = z' →
          h.D.N.move ez z.2 = z'.2 from
        this _ _ _ (congrArg (fun z => z.val.1) E)
      rintro _ _ _ rfl
      rfl
    rw [send] at H
    exact congrArg Prod.fst ((h.chart v).injective H)
  · rintro ⟨⟨⟨x,m⟩,y⟩,e⟩
    obtain rfl : x = y := congrArg Sigma.fst e
    obtain ⟨u,rfl⟩ := hd.surj x
    obtain ⟨⟨v,t⟩,rfl⟩ := (h.chart u).surjective m
    obtain rfl : t = 1 := (h.q_chart u _).symm.trans (Sigma.mk.inj e).2.eq
    obtain ⟨w,i,rfl⟩ := hd.reach u v
    exact ⟨w,Subtype.ext (Prod.ext (total_ext i (h.send ..)) i)⟩


end Hull

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k]

lemma homotopy [Zariski X] [Zariski U] (hc : ZarSurj c) (hd : d.Principal)
    {n} (hr : N.HasRank n) :
    ∃ α : Op c, α.Homotopy (-n : ℤ) := by
  obtain ⟨h⟩ := Hull.exists d hc
  have hu : (QC.unit X).HasRank 1 := fun _ _ => HasRank.self _
  have a := homotopy_totalMap (h.rank hc hr) hu h.q (h.surjective hc)
  have b := a.base (pb.isPullback _ (one X))
  have g := b.thenAs (h.perfect hd).homotopy (h := c) rfl
  rw [Nat.add_sub_cancel,add_zero] at g
  exact ⟨_,g⟩

end Offset

namespace GD.LinearKernel
variable {G H : GD X} {q : Map G H (𝟙 _)} {N : QC X} (L : LinearKernel p q N)

private def d : Offset p q.arr ((pull H.tgt).obj N) where
  δ _ _ e := L.diff e (q.tgt _).symm
  add u v w e e' := by
    rw [pull_move]
    exact (congrArg (· + _) (L.diff_move ..)).trans (L.diff_add ..)
  map φ _ _ _ := L.diff_map _ _ _ _ φ _ rfl rfl


variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k]

public lemma homotopy [Zariski G.arr] [Zariski H.arr]
    [PerfectLocal p G.arr] [PerfectLocal p H.arr]
    (L : LinearKernel p q N) (hc : ZarSurj q.arr)
    (hs : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p],
      Function.Surjective (q.arr.app (A := A)))
    {n} (hr : N.HasRank n) :
    ∃ α : Op q.arr, α.Homotopy (-n : ℤ) := by
  have hd : L.d.Principal := {
    surj := hs _
    reach := fun u w => L.diff_surj (q.tgt _).symm w
    free := fun u v e he =>
      L.diff_inj e rfl (q.tgt _).symm (he.trans (L.d.self v).symm) }
  exact Offset.homotopy hc hd (hr.pull _)

end OAI.NumberTheory.Langlands.AG.GD.LinearKernel
