module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Rate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap

/-!
# Quote mechanisms: straps and inverse equivalences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply Galley Laureate

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}
    {z : Galley.Bow x} {w : Galley.Bow y}
    {F : Face} {L : Layout S}
    {r : Derby z w F L}

omit [Serre.Available] in
lemma cancel_pass {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
    {p : Price A.triCat} {q : Price B.triCat} {r : Price C.triCat}
    {e : Enh A B} {f : Enh B C} {k : ℝ}
    (he : Pace p q 1 e) (iso : IsIso (DMap.mk e))
    (h : Pace p r k (f.comp e)) : Pace q r k f := by
  let g := (inv (DMap.mk e)).rep
  have c : DMap.mk (e.comp g) = 𝟙 B := by
    rw [DMap.mk_comp,DMap.mk_rep,IsIso.inv_hom_id]
  have i : Pace q p 1 g := by
    apply he.reflect
    exact (Pace.refl q).iso (DMap.mk_eq.mp c.symm).some
  have j := i.trans h
  rw [one_mul] at j
  refine j.iso (DMap.mk_eq.mp ?_).some
  rw [DMap.mk_comp,DMap.mk_comp,← Category.assoc,← DMap.mk_comp,c,Category.id_comp]

variable {L₀ L' : Layout S} {r₀ : Derby z w F L₀} {r' : Derby z w F L'}

lemma Quote.upgrade {e : Leg r₀.pier r.pier} {f : Leg r.pier r'.pier}
    {g : Leg r₀.pier r'.pier} {a o} {k t}
    (h : Quote g k t)
    (fuel : Quote e 1 0)
    (iso : IsIso (DMap.mk e.o))
    (comparison : (f.comp e).Compares g a o) :
    Quote f k t := by
  intro u
  have ew := fuel (plus u t)
  rw [plus_zero] at ew
  exact cancel_pass ew iso ((h u).iso comparison.right.iso.symm)

lemma pulley {A : Dock z F L} {D : Dock z F L'}
    {w : Winch z F L L'}
    (t : w.Tight A D) (u v : Zone F)
    (eq : w.forward u.val = v.val) :
    Pace (A.price u.val) (D.price v.val) w.weight (w.send A D) := by
  rcases w.weight_nonneg.eq_or_lt with e|e
  · rw [← e]
    exact Pace.zero (t.zero e.symm)
  · rw [← eq]
    exact Pace.of_shows (t.shows e (zone_tube u))

variable {g : SSP.Gate x.W y.W} {b : U.Branch V} {H : Galley.Flight z w b g}
    {W : Wake H r.a r.o r.η} {T : Wake H r'.a r'.o r'.η}

lemma strap_quote {s : Strap z g F L L'} (h : s.Ready W T)
    {u : F → ℝ} (move : ∀ t : Zone F, s.left.forward (plus t u).val = t.val) :
    Quote (r := r) (r' := r') (s.leg W T) s.left.weight u := by
  intro t
  rw [s.weight T]
  exact pulley h.right _ _ (by rw [← s.forward T,move])

lemma strap_boost {k : Wind L L'} (h : (Strap.boost k).Ready W T) :
    Quote (r := r) (r' := r') ((Strap.boost k).leg W T) 1 0 :=
  strap_quote h (fun t => by rw [plus_zero]; rfl)

lemma strap_hidden {s : Strap z g F L L'} (h : s.Ready W T)
    (move : ∀ x, s.left.forward x = x) :
    Quote (r := r) (r' := r') (s.leg W T) s.left.weight 0 :=
  strap_quote h (fun t => by rw [plus_zero,move])

structure Outfit (g : SSP.Gate x.W y.W) where
  payload : x.Spool
  pique : y.Spool
  cover : Cover g payload pique

namespace Outfit

variable (o : Outfit g)

abbrev cost := x.Ws.rank o.payload

lemma choose (H : Galley.Flight z w b g) {k : ℝ} (pos : 0 ≤ k) :
    ∃ o : Outfit g, cost o = k := by
  obtain ⟨P,p⟩ := Stock.Sound.avail (W := x.Ws) k pos
  obtain ⟨Q,⟨c⟩⟩ := H.k.exists_cover P
  exact ⟨⟨P,Q,c⟩,p⟩

abbrev strap : Strap z g F L L := .lay (Wind.id L) o.cover

abbrev leg (W : Wake H r.a r.o r.η) : Leg r.pier r.pier :=
  o.strap.leg W W

lemma clear {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    (W : Wake H r.a r.o r.η)
    (A : Antenna H a a')
    (h : a.Opens r.a) (h' : a'.Opens r.o) :
    o.strap.Clear W W :=
  ⟨le_rfl,le_rfl,σ, inferInstance, d, a, a', ⟨A⟩, h,h',h,h'⟩

lemma free (h : o.strap.Ready W W) :
    Quote (r := r) (r' := r) (o.leg W) o.cost 0 :=
  strap_hidden h (fun _ => rfl)

lemma fees (h : o.strap.Ready W W) (v : w.Y F L) (X : y.Spool) :
    ∃ Y, Nonempty ((o.leg W).o.ob (r.o.cell v X) ≅ r.o.cell v Y) := by
  have := h.right.iso v X
  exact ⟨_,⟨@asIso _ _ _ _ _ this⟩⟩

lemma weight (W : Wake H r.a r.o r.η) :
    (o.strap.right W).weight = o.cost := (o.strap.weight W).symm

lemma shows (h : o.strap.Ready W W) (pos : 0 < o.cost)
    {z} (hz : z ∈ (Lab.orthant F).tube) :
    (DMap.mk (A := r.o.D) (B := r.o.D) (o.leg W).o).Shows (r.o.price z) (r.o.price z) o.cost := by
  rw [← o.weight W] at pos ⊢
  exact h.right.shows pos hz

end Outfit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
