module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Bend
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.IntegralFrame


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory _root_.AlgebraicGeometry

variable {k : Type} [CommRing k]
  {X Y X' Y' : AGp (Sp k)}
variable {R S : Type} [CommRing R] [CommRing S]
  [IsLocalRing R] [IsLocalRing S]
  {s : (Sp k).pt R} {t : (Sp k).pt S}

namespace Depot.Skein

variable {B : Biext X Y} {x : X.ratPt} (D : Skein B x)

section
variable {C : Biext X' Y'} {x' : X'.ratPt}
  {f : X ⟶ X'} {g : Y' ⟶ Y} (E : Skein C x')

/-- Along an adjoint pair, with x and x' compatible. -/
structure Back (σ : SBend B C f g) (l : E.G ⟶ D.G) : Prop where
  comm : l ≫ D.p = E.p ≫ g
  ink {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
    (a : E.G.pt s) :
    D.ink (l.pt s a) = E.ink a - σ.val (X.ratMap s x) (E.p.pt s a)

lemma exists_back [IsLocallyNoetherian (Sp k)] (σ : SBend B C f g) (hx : f.pt _ x = x') : ∃ l, D.Back E σ l := by
  subst x'
  obtain ⟨l,hl⟩ := exists_hom_of_local
    (fun s a => D.pt (g.pt s (E.p.pt s a)) (E.ink a - σ.val (X.ratMap s x) (E.p.pt s a)))
    (fun φ a => D.ext_pt (by simp) (by
      simp [ink_map]
      rw [← map_ratMap φ rfl, σ.move]
      simp; abel))
    (fun _ _ _ => D.ext_pt (by simp) (by simp [ink_add,σ.right]; abel))
  exact ⟨l,Hom.ext_local (by intros; simp [hl]),by intros; simp [hl]⟩

namespace Back
variable {D E} {σ : SBend B C f g} {l : E.G ⟶ D.G} (h : D.Back E σ l)
include h

omit [IsLocalRing R] in
lemma p (a : E.G.pt s) : D.p.pt s (l.pt s a) = g.pt s (E.p.pt s a) :=
  congr_pt h.comm a


lemma i : E.i ≫ l = D.i := Hom.ext_local (fun s z => D.ext_pt
  (by simp [h.p, E.seq.zero_pt,D.seq.zero_pt])
  (by simp [h.ink, E.seq.zero_pt]))

lemma isPullback : IsPullback E.p l g D.p :=
  E.seq.isPullback_of_iso D.seq (a := 𝟙 _) (by rw [h.i, Category.id_comp]) h.comm.symm

end Back
end

section
variable {x' z : X.ratPt}
  (E : Skein B x') (F : Skein B z)
  {H : AGp (Sp k)} (f : H ⟶ D.G) (g : H ⟶ E.G)

/-- Add rows, on any test group H over Y. -/
structure Join (l : H ⟶ F.G) : Prop where
  one : l ≫ F.p = f ≫ D.p
  two : l ≫ F.p = g ≫ E.p
  ink {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (a : H.pt s) :
    F.ink (l.pt s a) =
      B.l (X.ratMap s x) (X.ratMap s x') (D.p.pt s (f.pt s a))
        + D.ink (f.pt s a) + E.ink (g.pt s a)

lemma exists_join [IsLocallyNoetherian (Sp k)] (hx : x + x' = z) (h : f ≫ D.p = g ≫ E.p) : ∃ l, D.Join E F f g l := by
  subst z
  have eq {R : Type} [CommRing R] {s : (Sp k).pt R} (a : H.pt s) :
      E.p.pt s (g.pt s a) = D.p.pt s (f.pt s a) := congr_pt h.symm a
  obtain ⟨l,hl⟩ := exists_hom_of_local
    (fun s a => F.pt (D.p.pt s (f.pt s a))
      (B.l (X.ratMap s x) (X.ratMap s x') (D.p.pt s (f.pt s a)) +
        D.ink (f.pt s a) + E.ink (g.pt s a)))
    (fun φ a => F.ext_pt (by simp) (by
      simp [ink_map,eq]
      rw [← map_ratMap φ rfl, ← map_ratMap φ rfl x', B.move_l]; abel))
    (fun _ a b => F.ext_pt (by simp) (by
      simp [ink_add,eq]
      rw [eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr (B.quad ..))]
      abel))
  have e : l ≫ F.p = f ≫ D.p := Hom.ext_local (by intros; simp [hl])
  exact ⟨l,e,e.trans h,by intros; simp [hl]⟩

namespace Join
variable {D E F f g} {l : H ⟶ F.G} (h : D.Join E F f g l)
include h

lemma i {I : AGp (Sp k)} (a : I ⟶ H) (b c : I ⟶ GmGroup k)
    (hb : a ≫ f = b ≫ D.i) (hc : a ≫ g = c ≫ E.i) :
    a ≫ l = (b + c) ≫ F.i := by
  refine Hom.ext_local (fun s u => F.ext_pt ?_ ?_)
  · simpa using congr_pt
      (show (a ≫ l) ≫ F.p = ((b + c) ≫ F.i) ≫ F.p by
        rw [Category.assoc,h.one, ← Category.assoc,hb,Category.assoc,Category.assoc,
          D.seq.zero,F.seq.zero]; simp) u
  · have bb : f.pt s (a.pt s u) = _ := congr_pt hb u
    have cc : g.pt s (a.pt s u) = _ := congr_pt hc u
    simp [h.ink,bb,cc,D.seq.zero_pt,F.seq.zero_pt,ink_add]

end Join
end

/-- Canonical splitting at zero. -/
structure Split (l : Y ⟶ D.G) : Prop where
  comm : l ≫ D.p = 𝟙 _
  ink {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
    (y : Y.pt s) : D.ink (l.pt s y) = 0

lemma exists_split [IsLocallyNoetherian (Sp k)] (hx : x = 0) :
    ∃ l, D.Split l := by
  subst x
  obtain ⟨l,hl⟩ := exists_hom_of_local (fun _ y => D.pt y 0)
    (by intros; exact D.ext_pt (by simp) (by simp [ink_map]))
    (by intros; exact D.ext_pt (by simp) (by simp [ink_add]))
  exact ⟨l,Hom.ext_local (by intros; simp [hl]),by intros; simp [hl]⟩

lemma ink_neg (z : D.G.pt s) : D.ink (-z) =
    -D.ink z - B.r (X.ratMap s x) (D.p.pt s z) (-D.p.pt s z) := by
  apply eq_sub_iff_add_eq'.mpr
  apply eq_neg_of_add_eq_zero_right
  simpa [add_comm,add_left_comm,add_assoc] using (D.ink_add z (-z)).symm

lemma ink_sub (z z' : D.G.pt s) : D.ink (z-z') =
    D.ink z - D.ink z' - B.r (X.ratMap s x) (D.p.pt s z - D.p.pt s z') (D.p.pt s z') := by
  apply eq_sub_iff_add_eq'.mpr
  apply eq_sub_iff_add_eq.mpr
  simpa using (D.ink_add (z-z') z').symm

end Depot.Skein
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
