module

public import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
public import OAI.NumberTheory.Langlands.AG.Wing.Match
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-! # Projective descent on generators -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open Space.prod (fst snd)
open ProjSpace

variable {k : Type} [CommRing k] {X B G H : Space k} {ι : Type} {L : Line X}

namespace Glove

lemma read_gen {M : Line B} (x : Glove L M) {s : ι → M.sheaf.Sec}
    (hs : Generates s) : Generates (fun j => x.read (s j)) :=
  (hs.pull x.point).map (Surjective.of_isIso _)

lemma of_read_gen {M : Line B} (x : Glove L M) {s : ι → M.sheaf.Sec}
    (hx : Function.Surjective (ptMap x.point))
    (hs : Generates (fun j => x.read (s j))) : Generates s := by
  rw [Line.generates_iff] at *
  intro p
  obtain ⟨t, rfl⟩ := hx p
  obtain ⟨j, hj⟩ := hs t
  rw [read, Sec.nonvanishing_map_iso, Sec.nonvanishing_pull _ M.isLine.isBundle] at hj
  exact ⟨j, hj⟩

lemma ext_space {x y : Glove L (O1 B ι)}
    (hb : x.point ≫ π B ι = y.point ≫ π B ι)
    (h : ∀ j, x.read (coord B j) = y.read (coord B j)) : x = y := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  have e (j) : ((coord B j).pull p).map a.hom = ((coord B j).pull q).map b.hom := h j
  obtain rfl : p = q := hom_ext hb (a ≪≫ b.symm) (by
    intro j
    rw [Iso.trans_hom, Iso.symm_hom, Sec.map_comp, e, Sec.map_inv_hom])
  have : a = b := by
    refine Iso.ext (QC.hom_ext fun A x => LinearMap.congr_fun (?_ : a.hom.appL x = b.hom.appL x))
    have h : Generates (fun j : ι => (coord B j).pull p) := fun _ x => span_coord _
    refine LinearMap.ext_on (h x) ?_
    rintro _ ⟨j, rfl⟩
    exact congrArg (fun t => Sec.eval t x) (e j)
  rw [this]

lemma space (f : X ⟶ B) {s : ι → L.sheaf.Sec} (hs : Generates s) :
    ∃ x : Glove L (O1 B ι), x.point ≫ π B ι = f ∧ ∀ j, x.read (coord B j) = s j :=
  ⟨⟨lift f L s hs, liftIso f L s hs⟩, rfl, liftIso_hom_coord f L s hs⟩

end Glove

namespace Mitt

def arrow {M : Line B} (i : Glove L M) (φ : G ⟶ H) :
    Glove (L.pull (snd : G ×ₛ X ⟶ X)) (M.pull (snd : H ×ₛ B ⟶ B)) :=
  pair (fst ≫ φ) ((Glove.pullback snd L).comp i)

/-- If the readings of all coordinates at target, in the source trivialization,
descend, so does the action with its linearization (use `Match.law` to descend laws). -/
lemma space {p : ℕ} [Fact p.Prime] [ZeroCast k p]
    (m : Mitt G L) {φ : G ⟶ H} (i : Glove L (O1 B ι))
    (hi : PerfectEquiv p i.point) (hf : PerfectEquiv p φ)
    (b : H ×ₛ ProjSpace B ι ⟶ B)
    (e : (m.universal.comp i).point ≫ π B ι = (arrow i φ).point ≫ b)
    (h : ∀ j, ∃ t, m.universal.read (i.read (coord B j)) = (arrow i φ).read t) :
    ∃ n : Mitt H (O1 B ι), m.Match n φ i := by
  choose t ht using h
  have surj : PerfectEquiv p (arrow i φ).point := fun A _ => (hf A).prodMap (hi A)
  have gt : Generates t := by
    refine (arrow i φ).of_read_gen surj.isHomeomorph.surjective ?_
    simp_rw [← ht]
    exact m.universal.read_gen (i.read_gen (fun _ x => span_coord _))
  obtain ⟨x, w, k⟩ := Glove.space b gt
  refine ⟨⟨x⟩, Glove.ext_space ?_ ?_⟩
  · exact e.trans (congrArg ((arrow i φ).point ≫ ·) w.symm)
  · exact fun j => (ht j).trans (congrArg (arrow i φ).read (k j).symm)

end Mitt
end OAI.NumberTheory.Langlands.AG.Wing
