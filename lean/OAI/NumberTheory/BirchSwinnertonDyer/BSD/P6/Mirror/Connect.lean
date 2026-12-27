module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Optic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Afterglow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face

/-!
# Connecting the short system

Reduces comparison of the two systems on short stars to a static comparison,
using locality and doubling in `Optic`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
open _root_.CategoryTheory CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth SharedCat P4 Slice P3.Stars Epoch

variable {s : Finset ℝ} {M : Type} {w : M → Window}

/-- A static comparison at all log cutoffs ≥0.

Here `X` is to be the static Pond at cutoff zero. For cutoffs >0
the `optic` should already incorporate the rise isomorphism, so
that `raw` says every admissible raw switch reads the fixed
static arrow.
-/
structure Connector (e : Epoch) (hs : e.Zone s)
    (X : Pond (short s) w (PropCat (Ban ℝ e.R.P.up))) where
  optic {q : ℝ} (hq : 0 ≤ q) (A : Short s) : Optic (e.y hs none q A) (X.obj A)
  raw {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) {A B : Short s} {d} (k : Adm d q r A B) :
    (optic hq A).Reads (optic hr B) (e.pointRaw hs none k) (X.arr k.le)

namespace Connector

variable {e : Epoch} {hs : e.Zone s}
    {X : Pond (short s) w (PropCat (Ban ℝ e.R.P.up))}
    (c : Connector e hs X)

lemma shrink {q : ℝ} (hq : 0 ≤ q) (A B : Test (short s))
    (r : A.Shrink B) :
    (c.optic hq A).Reads (c.optic hq B) (e.pointMap hs none q q r.le) (X.arr r.le) := by
  rw [e.pointMap_eq_pointRaw_mono hs none r.le r.center le_rfl]
  exact c.raw ..

variable (h : X.KeepsTime)
    (free : ∀ A, (h.proj A).FreeFrom (X.obj A))
include free

lemma matches_adm {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) {A B : Short s}
    {d} (k : Adm d q r A B) :
    (c.optic hq A).Matches (c.optic hr B)
      (e.pointMap hs none q r k.le) (h.twist.arr k.le) := by
  by_cases root : A.val.root = B.val.root
  · rw [e.pointMap_eq_pointRaw hs none k root, h.twist_arr_same k.le root]
    exact c.raw ..
  obtain ⟨φ,hφ,tr⟩ := e.exists_tracks hs none k root
  rw [hφ, h.twist_arr]
  refine Optic.Matches.comp (c.raw hq hr k) ?_
  exact tr.matches horizon_lt_one.le ⟨k.le.1 A.val.root_mem,root⟩ h (free B)
    (c.optic hr) (fun z r => c.shrink hr B z r) _ rfl

lemma matches_point {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) {A B : Short s}
    (le : A ≤ B) :
    (c.optic hq A).Matches (c.optic hr B)
      (e.pointMap hs none q r le) (h.twist.arr le) := by
  obtain ⟨t,ht,g⟩ := Short.existsCan le q r
  obtain ⟨_,k⟩ := Short.adm le g
  have rise := c.matches_adm h free hr (hr.trans ht) (A := B) (B := B)
    (Adm.same le_rfl rfl ht)
  change (c.optic hr B).Matches _ (e.pointMap hs none r t (le_refl B))
    (h.twist.arr (le_refl B)) at rise
  have riseView : (c.optic hr B).view (c.optic (hr.trans ht) B)
      (e.pointMap hs none r t (le_refl B)) = 𝟙 _ := by
    rw [h.twist_laws.arr_refl] at rise
    exact Eq.trans rise ((develop _).map_id _)
  have v := (c.optic hq A).view_comp (c.optic hr B) (c.optic (hr.trans ht) B)
    (e.pointMap hs none q r le) (e.pointMap hs none r t (le_refl B))
  rw [e.pointMap_comp, riseView, Category.comp_id] at v
  exact v.symm.trans (c.matches_adm h free hq (hr.trans ht) k)

end Connector

def connectorIso {e : Epoch} {hs : e.Zone s} {p : Aster ℝ Unit → Prop}
    (r : short s ≤ p)
    {X : Pond p w (PropCat (Ban ℝ e.R.P.up))} (h : X.KeepsTime)
    (free : ∀ A, (h.proj A).FreeFrom (X.obj A))
    (c : Connector e hs (X.restrict r)) :
    (e.spark hs none 0 ⋙ PCat.evalEntire _ ()) ≅
    ((P3.Stars.restrict r).obj (h.twist_laws.system ⋙ PMCat.entire _) ⋙ FKar.of _) :=
  NatIso.ofComponents (c.optic (q := 0) le_rfl)
    (fun {_ _} f => (Optic.matches_iff ..).mp
      (c.matches_point (h.restrict r) (fun z => free (Test.incl r z))
        le_rfl le_rfl (leOfHom f)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
