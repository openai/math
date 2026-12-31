module

public import OAI.NumberTheory.Langlands.AG.Interpolate
public import OAI.NumberTheory.Langlands.AG.QC.Move

/-!
# Comparing vertical lines on overlaps
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

open QC

namespace ThinPatch

section
variable {r : Param U} (L : VLine r)

abbrev sheaf := L.line.val.sheaf

def Match {A} (x y : U A) (m : (sheaf L).obj x) (n : (sheaf L).obj y) : Prop :=
  (∃ e, (sheaf L).move e m = n) ∨
  ∃ hx hy, (L.frame x hx).coeff m = (L.frame y hy).coeff n

variable {L} {x y z : U A} {m : (sheaf L).obj x} {n n' : (sheaf L).obj y}

lemma Match.coeff (h : Match L x y m n) (hx hy) :
    (L.frame x hx).coeff m = (L.frame y hy).coeff n := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, _, e⟩
  · simp
  exact e

lemma Match.refl (m : (sheaf L).obj x) : Match L x x m m := Or.inl ⟨rfl, by simp⟩

lemma Match.uniq (h : Match L x y m n) (h' : Match L x y m n') : n = n' := by
  by_cases d : IsUnit (r.val x) ∧ IsUnit (r.val y)
  · exact (L.frame y d.2).coeff_injective ((h.coeff d.1 _).symm.trans (h'.coeff _ _))
  obtain ⟨e, h⟩ := h.resolve_right (by rintro ⟨a, b, _⟩; exact d ⟨a, b⟩)
  obtain ⟨_, h'⟩ := h'.resolve_right (by rintro ⟨a, b, _⟩; exact d ⟨a, b⟩)
  exact h.symm.trans h'

lemma Match.smul (h : Match L x y m n) (a : A) : Match L x y (a • m) (a • n) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨b, c, e⟩
  · simpa using Match.refl (a • m)
  exact Or.inr ⟨b, c, by simp [e]⟩

lemma frame_map (φ : A ⟶ B) {u} (e : U.map φ x = u) (a b) :
    (L.frame x a).map φ e = L.frame u b :=
  Line.Frame.ext _ _ (by rw [Line.Frame.vec_map]; exact L.map ..)

lemma Match.map (h : Match L x y m n) (φ : A ⟶ B) {u v}
    (e : U.map φ x = u) (d : U.map φ y = v) :
    Match L u v ((sheaf L).map φ e m) ((sheaf L).map φ d n) := by
  subst u v
  rcases h with ⟨rfl, rfl⟩ | ⟨b, c, h⟩
  · simp
    exact .refl _
  refine Or.inr ⟨by rw [← r.map]; exact b.map φ.hom, by rw [← r.map]; exact c.map φ.hom, ?_⟩
  rw [← frame_map φ rfl b, ← frame_map φ rfl c,
    Line.Frame.coeff_map, Line.Frame.coeff_map, h]

lemma Match.trans (h : Match L x y m n) {p} (d : Match L y z n p) :
    Match L x z m p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, e⟩
  · simpa using d
  rcases d with ⟨rfl, rfl⟩ | ⟨_, c, d⟩
  · exact Or.inr ⟨a, b, by simpa using e⟩
  exact Or.inr ⟨a, c, e.trans d⟩

lemma match_unit (hx : IsUnit (r.val x)) (hy : IsUnit (r.val y)) (m) :
    ∃ n, Match L x y m n := by
  obtain ⟨n, e⟩ := (L.frame y hy).coeffL.surjective ((L.frame x hx).coeff m)
  exact ⟨n, Or.inr ⟨hx, hy, e.symm⟩⟩

lemma match_eq (e : x = y) (m) : ∃ n, Match L x y m n :=
  ⟨_, Or.inl ⟨e, rfl⟩⟩
end

variable {t : Param X} {f : U ⟶ X} (L : VLine (t.over f))

def overlapTrace (hf : Thin t f) :
    Trace ((t.over f).over (pb.fst f f))
      (L.line.val.pull (pb.fst f f)) (L.line.val.pull (pb.snd f f)) where
  rel z := Match L z.1.1 z.1.2
  map := by
    rintro A B φ z _ rfl m n
    exact fun h => h.map φ rfl rfl
  smul a h := h.smul a
  uniq h g := h.uniq g
  endTotal := by
    intro A z h
    rcases h with h | h
    · exact match_unit h (by change IsUnit (t.val (f.app z.1.2)); rw [← z.2]; exact h)
    exact match_eq (hf.zero z.2 h)
  cutTotal := by
    intro A z
    exact match_eq (hf _ _ _ z.2
      (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr ((tail_mem ..).mpr h)))

structure Twist where
  map : (QC.pull (pb.fst f f)).obj (sheaf L) ⟶ (QC.pull (pb.snd f f)).obj (sheaf L)
  matches' : ∀ ⦃A⦄ (z : pb f f A), EitherEnd (t.val (f.app z.1.1)) →
    ∀ m, Match L z.1.1 z.1.2 m (map.app z m)

lemma twist_exists {l : ℕ} [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]
    (hp : PlotPerfect l (pb f f)) (hf : Thin t f) : Nonempty (Twist L) :=
  let ⟨g, h⟩ := (overlapTrace L hf).interpolate hp; ⟨⟨g, h⟩⟩

namespace Twist

variable {L} (g : Twist L)

lemma diag (hu : Reduced U) (x : U A) (m) :
    g.map.app ⟨⟨x, x⟩, rfl⟩ m = m := by
  let h := (QC.pull (Space.diagonal f)).map g.map
  have : h = 𝟙 (sheaf L) :=
    qc_eq_on_fields hu L.line.val L.line.val (fun _ ha z n =>
      (g.matches' ⟨⟨z, z⟩, rfl⟩ (.field ha _) n).uniq (.refl n))
  exact congrArg (fun u => QC.Hom.app u x m) this

abbrev Triple (f : U ⟶ X) := pb (pb.snd f f ≫ f) f

private def last : Triple f ⟶ pb f f where
  app z := ⟨⟨z.1.1.1.2, z.1.2⟩, z.2⟩
  naturality _ _ := rfl

private def skip : Triple f ⟶ pb f f where
  app z := ⟨⟨z.1.1.1.1, z.1.2⟩, z.1.1.2.trans z.2⟩
  naturality _ _ := rfl

lemma comp (hr : Reduced (Triple f)) {x y z : U A}
    (e : f.app x = f.app y) (d : f.app y = f.app z) (m) :
    g.map.app ⟨⟨y, z⟩, d⟩ (g.map.app ⟨⟨x, y⟩, e⟩ m) =
      g.map.app ⟨⟨x, z⟩, e.trans d⟩ m := by
  have eq : (QC.pull (pb.fst _ f)).map g.map ≫ (QC.pull last).map g.map =
      (QC.pull skip).map g.map :=
    qc_eq_on_fields hr (L.line.val.pull (skip ≫ pb.fst f f))
      (L.line.val.pull (skip ≫ pb.snd f f)) (fun _ ha w n =>
      ((g.matches' w.1.1 (.field ha _) n).trans
          (g.matches' (last.app w) (.field ha _) _)).uniq
        (g.matches' (skip.app w) (.field ha _) _))
  let w : Triple f A := ⟨⟨⟨⟨x, y⟩, e⟩, z⟩, d⟩
  exact congrArg (fun u => QC.Hom.app u w m) eq

lemma frame {x y : U A} (e : f.app x = f.app y) (hx hy) :
    g.map.app ⟨⟨x, y⟩, e⟩ (L.frame x hx).vec = (L.frame y hy).vec :=
  (g.matches' ⟨⟨x, y⟩, e⟩ (Or.inl hx) _).uniq (Or.inr ⟨hx, hy, by simp⟩)

end Twist
end ThinPatch
end OAI.NumberTheory.Langlands.AG
