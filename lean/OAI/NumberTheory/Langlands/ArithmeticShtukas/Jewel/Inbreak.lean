module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Cove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Tow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Gangway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Law
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Calm.Still

/-! # The safe entry theorem -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {x : Plan s} {z : Chart x} {h : x.Helm} {a : x.Flag} {q : Budget}

private theorem snared (v : q.Valid) (P : K) {l : z.Live a} {u : z.slow.Rate}
    (hu : IsCharge (C := z.slow.C.triCat) u) (tow : Tow (cox l))
    (calm : ∀ Y, u ((z.thin h).obj Y) = 0)
    (cap : q.k * s.D.W.rank (s.root P) ≤ q.M)
    {B : (cove z).Wire} {Z : z.slow.C.Obj} {t : (cox l).seat B ⟶ Z}
    (lit : Lit z Z) (capture : Captured h l t)
    (storm : Storm (squall v) P (cox l) u t) :
    ∃ (g : z.Gust h) (p A : x.Cargo), Nonempty (Chart.Alarm q g l u p A) := by
  obtain ⟨g, A, Y, w, i, j, chain, square⟩ := capture
  rcases (Storm.hitch tow hu chain (squall v) P t).mpr storm with buzz | ⟨n, hn, f, bad⟩
  · have pos : 0 < (squall v).gap := mul_pos v.res.2.2.1 v.res.1
    rw [← hu.iso j, calm, abs_zero] at buzz
    exact (not_lt_of_ge buzz pos).elim
  let p : x.Cargo :=
    ⟨fun _ => P, ⟨_, .of_forall fun _ => le_rfl⟩, ⟨_, .of_forall fun _ => le_rfl⟩,
      ⟨_, .of_forall fun _ => le_rfl⟩⟩
  refine ⟨g, p, A, ⟨⟨.of_forall fun _ => cap, Y, w, ?_, f.1, f.2, n.1, n.2, ?_, ?_⟩⟩⟩
  · obtain ⟨b, small, hZ⟩ := lit
    exact ⟨b, small, z.slow.price.high_iso hZ.1 j.symm, z.slow.price.low_iso hZ.2 j.symm⟩
  · exact hn.mono fun _ h => h.range _
  · intro b hb
    have eq : ((cox l).drive n ≫ (cox l).drive f ≫ g.launch l A w) ≫ j.hom =
        (Iso.refl _).hom ≫ ((cox l).drive n ≫ (cox l).drive f ≫ i.hom ≫ t) := by
      rw [Category.assoc, Category.assoc, square, Iso.refl_hom, Category.id_comp]
    exact Eq.trans_le (z.slow.price.readIm_iso hu b _ _ eq) (bad b hb)

/-- The safe entry theorem: clearance for captured carriers. -/
theorem shelter [Brew] {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C} {ac : Active H}
    {r : s.Repeat} {D : Stored S ac} {b : s.Floor H}
    {j : x.Battery} {f : z.Fees}
    (caravel : Caravel.Law) (echo : z.depot.EchoLaw)
    (v : q.Valid) (P : K)
    (cap : q.k * s.D.W.rank (s.root P) ≤ q.M)
    (L : z.Licensed h f a)
    (F : Fuel q j r D b)
    (e : h.Engine r D b)
    (dock : Dock L.live f q.k)
    (hu : z.slow.Valid f.slow)
    (tow : Tow (cox L.live)) :
    Shelter h L.live f.slow (squall v) P := by
  intro _ _ _ lit capture storm
  obtain ⟨_, _, _, ⟨A⟩⟩ := snared v P hu tow
    (L.priced.calm.still_thin L.cohort e.chains echo) cap lit capture storm
  exact caravel.hush v L F e dock A

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
