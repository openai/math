module

public import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongPixel
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-! # Curve degree is a bill -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space QC

namespace OAI.AlgebraicGeometry.Langlands.CFF.Song

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k}
  {X Y : Space k} {G : GD X} {H : GD Y}

variable (x : Song D G) (L : ELine G) (s : L.val.sheaf.Sec)

theorem order_section (hs : L.sheaf.InvariantSec s) (w) (e : L.val.Frame (x.loc w)) :
    x.order L w (s.eval x.gen) =
      D.ord w (D.locGen w (e.coeff (s.eval (x.loc w)))) := by
  rw [x.order_eq L w e, hs, ← s.naturality (x := x.loc w) (D.locGen w) rfl,
    e.coeff_map]

theorem order_section_nonneg (hs : L.sheaf.InvariantSec s) (w) :
    0 ≤ x.order L w (s.eval x.gen) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  rw [x.order_section L s hs w e]
  exact (D.mem_localRing w).mp (e.coeff _).property

theorem section_ne_zero (h : point x.gen ⊥ ∈ s.nonvanishing) :
    s.eval x.gen ≠ 0 := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x.gen
  apply (Net.coeff_ne e).mp
  exact (s.point_mem_nonvanishing_frame e ⊥).mp h

theorem section_degree_nonneg (hs : L.sheaf.InvariantSec s)
    (h : point x.gen ⊥ ∈ s.nonvanishing) :
    0 ≤ x.degreeR (EPicR.cls L) := by
  rw [degreeR_cls, x.deg_cls L (x.section_ne_zero L s h),Rat.cast_nonneg]
  exact finsum_nonneg (x.order_section_nonneg L s hs)

def testBill : G.Bill where
  src := (X.red x.audible).space
  groupoid := G.restrict (X.red x.audible).ι
  f := (X.red x.audible).ι
  map := G.restrictMap _
  reduced := reduced_red _
  generic := point x.mic.gen ⊥
  principal := x.mic_principal
  charge := x.mic.degreeR
  nonneg := x.mic.section_degree_nonneg

theorem testBill_eval (a : EPicR G) : x.testBill.eval a = x.degreeR a := by
  exact x.mic.degreeR_pull (G.restrictMap _) a

theorem degreeR_nonneg {a : EPicR G} (ha : a ∈ G.weak) : 0 ≤ x.degreeR a := by
  rw [← x.testBill_eval]
  exact ha x.testBill

theorem section_degree_pos (hs : L.sheaf.InvariantSec s)
    (h : point x.gen ⊥ ∈ s.nonvanishing) (w) (p : PrimeSpectrum (D.Loc w))
    (hp : point (x.loc w) p ∉ s.nonvanishing) :
    0 < x.degreeR (EPicR.cls L) := by
  have pos : 0 < x.order L w (s.eval x.gen) := by
    refine (x.order_section_nonneg L s hs w).lt_of_ne ?_
    obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
    rw [x.order_section L s hs w e]
    intro hz
    apply hp
    rw [s.point_mem_nonvanishing_frame e p]
    have hn : s.eval (x.loc w) ≠ 0 := by
      intro he
      apply x.section_ne_zero L s h
      apply (L.sheaf.act_bij (x.edge w)).injective
      rw [hs, map_zero, ← s.naturality (x := x.loc w) _ rfl, he]
      simp
    have u : IsUnit (e.coeff (s.eval (x.loc w))) :=
      (D.isUnit_iff w _).mpr ⟨(Net.coeff_ne e).mpr hn,hz.symm⟩
    exact fun hu => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hu u)
  rw [degreeR_cls, x.deg_cls L (x.section_ne_zero L s h), Rat.cast_pos]
  exact finsum_pos (x.order_section_nonneg L s hs) ⟨w,pos⟩ (x.order_finite L _)

end OAI.AlgebraicGeometry.Langlands.CFF.Song
