module
public import OAI.NumberTheory.EllipticRank.Oscillator.Projector
public import OAI.NumberTheory.RankCircuits.Crystal.Cymbal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Tunnel Playbill Crystal.Deck
set_option linter.unusedSectionVars false

variable [PlaceAPI] [Rails] {z : Archive} [z.Ukulele] [z.Printer] [z.Weld] [z.PrinterOK]
  {s : Slot} {l : Low s} {I : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ I} {strong : Hy Bool}
  {x y : z.Cast} {u v : z.LaneFilm}
  {a : (z.Pool s).Aut} {f : z.k.Iris → HPerm (Actor z.E)}

/-- Sticker action by rowwise recodings. P need not be internal. -/
lemma Sticker.film (b : z.Filmed l X strong x u)
    (recY : z.Records y v) (ey : z.Exposed l (z.enact y)) (h : z.Sticker a f)
    (P : HPerm (Packet z.E) → Prop)
    (move : ∀ q, Terse q → P q → z.Coincides u v q)
    (div : ∀ p q, P p → P q → Preserves X strong (p⁻¹ * q))
    (same : ∀ i : z.k.Iris, z.Stop s i.p → ∀ j, u (ifst (f i j)) = u (ifst j))
    (route : ∀ i : z.k.Iris, z.Stop s i.p → Relays (f i) P) :
    a (z.onto l (z.enact x)) = z.onto l (z.enact y) := by
  by_cases hits : ∃ i : z.k.Iris, z.Stop s i.p
  swap
  · exact h.cast b.exposed ey (fun i hp => (hits ⟨i,hp⟩).elim)
  obtain ⟨i,e⟩ := hits
  obtain ⟨q,t,m,_⟩ := route i e (Classical.ofNonempty) (Classical.ofNonempty)
  refine h.badge.film b recY ey (fun i _ => sleek_pm _) (move q t m) ?_
  intro j hp
  let C := z.songbook.catalog
  have legalLeft (p) (tp : Terse p) (a : P p) :
      p⁻¹ * q ∈ C ∧ Preserves X strong (p⁻¹ * q) :=
    ⟨z.songbook.capture _ (by brief),div _ _ a m⟩
  have piece (d r) : ∃ A, (A ∈ C ∧ Preserves X strong A) ∧
      ∀ i, ifst i = d → ifst (isnd i) = r →
        (hitEar q)⁻¹ (seen (f j i)) = (hitEar A)⁻¹ (seen i) := by
    obtain ⟨p,tp,a,k⟩ := route j hp d r
    refine ⟨_,legalLeft p tp a,fun i ed er => ?_⟩
    rw [k i ed er,hitEar_mul,hitEar_inv]
    standardize; simp
  obtain ⟨p,g⟩ : ∃ p : Chart z.E, ∀ d r, (p d r ∈ C ∧ Preserves X strong (p d r)) ∧
      ∀ i, ifst i = d → ifst (isnd i) = r →
        (hitEar q)⁻¹ (seen (f j i)) = (hitEar (p d r))⁻¹ (seen i) := by
    revert piece
    standardize
    intro h
    choose p h using h
    exact ⟨p,h⟩
  let r0 : Chart z.E := opack fun _ => opack fun _ => 1
  have e0 d r : r0 d r = 1 := by unfold r0; standardize; rfl
  refine ⟨p,r0,fun d r => (g d r).1,fun d r => ?_,fun i k ne => ?_⟩
  · rw [e0, ← inv_mul_cancel q]
    exact legalLeft q t m
  · classical
    rw [NF.pm_apply,ite_ne_right_iff] at ne
    rw [ne.1]
    refine ⟨?_,same j hp k⟩
    unfold Filmsame
    rw [e0,mul_one]
    exact (g _ _).2 k rfl rfl

variable {J : NSA.Obj.{0}} {Y : Packet z.E ⟶ᵢ J}

lemma preserve_sends (p q) (m : Sends p X Y) (n : Sends q X Y) :
    Preserves X (std false) (p⁻¹*q) := by
  standardize with m n
  refine ⟨?_, by simp⟩
  intro i j
  rw [← m]
  simpa using n i j

lemma preserve_exact (p q : HPerm (Packet z.E))
    (m : ∀ i, X (p i) = X i) (n : ∀ i, X (q i) = X i) :
    Preserves X (std true) (p⁻¹*q) := by
  standardize with m n
  have e (i) : X ((q.trans p.symm) i) = X i := by rw [← m]; simp [n]
  exact ⟨fun i j => by rw [e,e],fun _ => e⟩

abbrev shortFilm (z : Archive) [z.Printer] (p : Ear z.E ⟶ᵢ z.Ink) : z.LaneFilm := opack fun _ => p

lemma shortFilm_eq (p) (d) : z.shortFilm p d = p := by standardize; rfl

lemma recordsRay (X : Packet z.E ⟶ᵢ I) :
    z.Records (z.rayCast X) (z.shortFilm (z.penRay X)) :=
  fun i => by rw [shortFilm_eq,rayCast_apply]

lemma coincidesRay (x : ThinArrow X) (y : ThinArrow Y)
    (p) (hp : Brief z.songbook.budget p) (e : Sends p X Y) :
    z.Coincides (z.shortFilm (z.penRay X)) (z.shortFilm (z.penRay Y)) p := by
  intro t; simp only [shortFilm_eq]; exact z.songbook.ray e hp x y

lemma filmedRay (x : ThinArrow X) (ex : z.Exposed l (z.ray X)) :
    z.Filmed l X (std false) (z.rayCast X) (z.shortFilm (z.penRay X)) :=
  ⟨x,recordsRay _,ex,fun p s hp => coincidesRay x x p hp s.1⟩

lemma Sticker.filmRay (h : z.Sticker a f)
    (route : ∀ i : z.k.Iris, z.Stop s i.p → Swaps (f i) X Y)
    (x : ThinArrow X) (y : ThinArrow Y)
    (ex : z.Exposed l (z.ray X)) (ey : z.Exposed l (z.ray Y)) :
    a (z.onto l (z.ray X)) = z.onto l (z.ray Y) :=
  h.film (filmedRay x ex) (recordsRay _) ey (fun p => Sends p X Y)
    (fun p t => coincidesRay x y p (t.mono z.songbook.includes)) preserve_sends
    (fun _ _ _ => by simp only [shortFilm_eq]) route

lemma recordsBack (X : Packet z.E ⟶ᵢ I) :
    z.Records (z.backCast X) (z.shortFilm (z.penBack X)) :=
  fun i => by rw [shortFilm_eq,backCast_apply]

lemma coincidesBack (x : ThinArrow X) (y : ThinArrow Y)
    (p) (hp : Brief z.songbook.budget p) (e : Sends p X Y) :
    z.Coincides (z.shortFilm (z.penBack X)) (z.shortFilm (z.penBack Y)) p := by
  intro t; simp only [shortFilm_eq]; exact z.songbook.back e hp x y

lemma filmedBack (x : ThinArrow X) (ex : z.Exposed l (z.back X)) :
    z.Filmed l X (std false) (z.backCast X) (z.shortFilm (z.penBack X)) :=
  ⟨x,recordsBack _,ex,fun p s hp => coincidesBack x x p hp s.1⟩

lemma Sticker.filmBack (h : z.Sticker a f)
    (route : ∀ i : z.k.Iris, z.Stop s i.p → Swaps (f i) X Y)
    (x : ThinArrow X) (y : ThinArrow Y)
    (ex : z.Exposed l (z.back X)) (ey : z.Exposed l (z.back Y)) :
    a (z.onto l (z.back X)) = z.onto l (z.back Y) :=
  h.film (filmedBack x ex) (recordsBack _) ey (fun p => Sends p X Y)
    (fun p t => coincidesBack x y p (t.mono z.songbook.includes)) preserve_sends
    (fun _ _ _ => by simp only [shortFilm_eq]) route

lemma recordsMT : z.Records z.mtCast Printer.beacon := z.mtCast_apply

lemma filmedMT (ex : z.Exposed l z.mt) :
    z.Filmed l (codon z.E) (std true) z.mtCast Printer.beacon :=
  ⟨by brief,recordsMT,ex,fun _ s hp t => z.songbook.mt t (s.2 rfl) hp⟩

lemma Sticker.filmMT (h : z.Sticker a f)
    (route : ∀ i : z.k.Iris, z.Stop s i.p → KeepsMT (f i))
    (ex : z.Exposed l z.mt) :
    a (z.onto l z.mt) = z.onto l z.mt :=
  h.film (filmedMT ex) recordsMT ex (fun p => ∀ i, codon z.E (p i) = codon z.E i)
    (fun _ b e t => z.songbook.mt t e (b.mono z.songbook.includes)) preserve_exact
    (fun i hp j => by rw [(route i hp).1]) (fun i hp => (route i hp).2)

end OAI.NumberTheory.RankCircuits.Archive
