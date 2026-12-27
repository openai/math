module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows

/-!
# Packing actual matrices in families

`Align` is for concrete families and says that both families and
patches have required supports and tameness. Under readiness at
an ordinary budget we can then pack a family of arrows.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log CategoryTheory

variable {R S : Type*} [Ring R] [Ring S]

private lemma map_rs {m n : Type*} (r : R →+* S)
    (a : m → R) (M : Matrix m n R) :
    (rs a M).map r = rs (fun i => r (a i)) (M.map r) := by
  ext; simp

/-- Change of rings. -/
@[instance_reducible]
def Patch.map {W : Window R} {x : ℕ → Raw R} {X : Raw R}
    (p : Patch W x X) (r : R →+* S) :
    Patch (W.map r) (fun i => (Raw.baseChange r).obj (x i)) ((Raw.baseChange r).obj X) where
  tint := p.tint
  enc i := (Raw.baseChange r).map (p.enc i)
  dec i := (Raw.baseChange r).map (p.dec i)
  loc i := (p.loc i).map r
  glob i := (p.glob i).map r
  enc_slide i := (p.enc_slide i).map r
  dec_slide i := (p.dec_slide i).map r
  enc_dec i := by
    have := congrArg (fun M => Matrix.map M r) (p.enc_dec i)
    rw [map_rs, Matrix.map_mul, map_rs] at this
    exact this
  dec_enc i := by
    have := congrArg (fun M => Matrix.map M r) (p.dec_enc i)
    rw [map_rs, Matrix.map_mul, map_rs] at this
    exact this

lemma Patch.Has.map {W : Window R} {x y : ℕ → Raw R} {X Y : Raw R}
    {p : Patch W x X} {q : Patch W y Y} {f : ∀ i, x i ⟶ y i} {F : X ⟶ Y}
    (h : p.Has q f F) (r : R →+* S) :
    (p.map r).Has (q.map r) (fun i => (Raw.baseChange r).map (f i))
      ((Raw.baseChange r).map F) where
  loc i := (h.loc i).map r
  glob i := (h.glob i).map r
  square i := by
    have := congrArg (fun M => Matrix.map M r) (h.square i)
    rw [map_rs, Matrix.map_mul, map_rs, Matrix.map_mul] at this
    exact this

variable {I : Type}

abbrev Patching (W : I → Window R) (x : I × ℕ → Raw R) (X : I → Raw R) :=
  ∀ i, Patch (W i) (fun n => x (i,n)) (X i)

/-- Alignment of concrete raw families. -/
structure Align (L : Plot R) (b : Budget I) (s : I × ℕ → Subring R) (t : I → Subring R)
    (x : I × ℕ → Raw R) (X : I → Raw R)
    {W : I → Window R} (p : Patching W x X) : Prop where
  loc : L.ShowsObj (b.comp Prod.fst) s x
  glob : L.ShowsObj b t X
  enc : L.Shows (b.comp Prod.fst) (fun j => t j.1) (fun j => (p j.1).enc j.2)
  dec : L.Shows (b.comp Prod.fst) (fun j => t j.1) (fun j => (p j.1).dec j.2)

variable {L : Plot R} {b : Budget I} {W : I → Window R}
    {s : I × ℕ → Subring R} {t : I → Subring R}
    {x : I × ℕ → Raw R} {X : I → Raw R} {p : Patching W x X}

namespace Align

variable (hp : Align L b s t x X p)
include hp

lemma over (i : I) : (p i).over (t i) :=
  ⟨fun n => hp.enc.over (i,n), fun n => hp.dec.over (i,n)⟩

lemma pull {J : Type} (r : J → I) {c : Budget J} (le : (b.comp r).Le c)
    {s' : J × ℕ → Subring R} {t' : J → Subring R}
    (hs : ∀ j, s (r j.1, j.2) ≤ s' j) (ht : ∀ j, t (r j) ≤ t' j) :
    Align L c s' t' (fun j => x (r j.1,j.2)) (fun j => X (r j))
      (W := fun j => W (r j)) (fun j => p (r j)) where
  loc := hp.loc.pull (fun j : J × ℕ => (r j.1, j.2)) (le.comp Prod.fst) hs
  glob := hp.glob.pull r le ht
  enc := hp.enc.pull (fun j : J × ℕ => (r j.1, j.2)) (le.comp Prod.fst) fun j => ht j.1
  dec := hp.dec.pull (fun j : J × ℕ => (r j.1, j.2)) (le.comp Prod.fst) fun j => ht j.1

lemma map {L' : Plot S} (r : PlotHom L L')
    {s' : I × ℕ → Subring S} {t' : I → Subring S}
    (hs : ∀ j x, x ∈ s j → r.f x ∈ s' j) (ht : ∀ i x, x ∈ t i → r.f x ∈ t' i) :
    Align L' b s' t'
      (fun j => (Raw.baseChange r.f).obj (x j))
      (fun i => (Raw.baseChange r.f).obj (X i))
      (W := fun i => (W i).map r.f) (fun i => (p i).map r.f) :=
  ⟨hp.loc.map r hs, hp.glob.map r ht, hp.enc.map r (fun j => ht j.1),
    hp.dec.map r (fun j => ht j.1)⟩

lemma fits (le : s ≤ fun j => t j.1) :
    Fits hp.loc.vp hp.glob.vp p where
  le := le
  over := hp.over
  enc := by rw [VP.good_iff_concrete] <;> try rfl
            exact hp.enc.good
  dec := by rw [VP.good_iff_concrete] <;> try rfl
            exact hp.dec.good
  chart := ⟨_, hp.glob.concrete, fun i => ⟨(p i).tint, fun n => ⟨(p i).glob n, (p i).glob n⟩⟩⟩

end Align

namespace Ready

variable {y : I × ℕ → Raw R} {Y : I → Raw R}
    {q : Patching W y Y}
    (h : Ready L W s t) (hb : Ordinary b)
    (hp : Align L b s t x X p) (hq : Align L b s t y Y q)
    {f : ∀ j, x j ⟶ y j}
    (hf : L.Shows (b.comp Prod.fst) s f)
include h hb hp hq hf

theorem shows :
    L.Shows b t (fun i => (p i).pack (q i) (fun n => f (i,n))) :=
  (h.map hb (hp.fits h.le) (hq.fits h.le) (hf.hom hp.loc hq.loc)).shows
    hp.glob.concrete hq.glob.concrete

theorem has (i : I) :
    (p i).Has (q i) (fun n => f (i,n)) ((p i).pack (q i) (fun n => f (i,n))) :=
  h.has_map hb (hp.fits h.le) (hq.fits h.le) (hf.hom hp.loc hq.loc) i

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
