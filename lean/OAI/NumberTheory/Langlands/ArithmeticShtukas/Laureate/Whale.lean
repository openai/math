module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tavern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap

/-!
# Throwing a winch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

variable {N : Layout S} {D : Dock z F N} {E : Dock w F N}
  {θ : Enh D.D E.D} (T : Wake H D E θ)
variable (s : Strap z g F L N)


@[instance_reducible] def ballast (l : Winch z F L N) (f : (rainbow p).arr X Y) :
    (rainbow p).arr (l.wire X) (l.wire Y) :=
  match l with
  | .boost _ => f
  | .lay _ Z | .insert _ _ Z => (rainbow p).A.wr f Z

abbrev whale (A : Dock z F L) (D : Dock z F N)
    (l : Winch z F L N) (n : S.Move) : Throw (rainbow p) (z.Y F L) D.cell :=
  ⟨l.word, fun _ => l.wire,
    fun _ _ _ f => ballast p l ((expand p n).map f),
    fun v X => trail (l.line A D v X)⟩

variable (i : DyeIndex) (c : Cover g X X') (d : Cover g Y Y')

lemma beach_ballast (f : (rainbow p).arr X Y) :
    beach p i (s.extend T c) (s.extend T d) (ballast p s.left f) =
      (s.right T).append (beach p i c d f) := by
  cases s with
  | boost => rfl
  | lay _ e | insert _ _ e => exact beach_wr p i c d e f


lemma press_mul (m n : S.Move) (f : y.Ws.arr X' Y') :
    pressIn (m*n) f = pressIn m (pressIn n f) :=
  y.Ws.stored.move_mul (V.std m) (V.std n) f

lemma press_append (l : Winch w F L N) (m : S.Move) (f : y.Ws.arr X' Y') :
    pressIn m (l.append f) = l.append (pressIn m f) := by
  cases l with
  | boost => rfl
  | lay _ Z | insert _ _ Z => exact Stored.move_wr ..

variable {m n : S.Move} (g0 : S.Agree core n 1) (sq : s.left.wind.ν * m = m * n)

include g0 sq in
lemma beach_whale (v) (f : (rainbow p).arr X Y) :
    pressIn m (beach p i (s.extend T c) (s.extend T d)
      ((whale p A D s.left n).send v f)) =
      (s.right T).take (pressIn m (beach p i c d f)) := by
  have e : s.left.wind = (s.right T).wind := by cases s <;> rfl
  dsimp only [whale]
  rw [beach_ballast, press_append, beach_expand p i c d g0]
  erw [← press_mul, ← sq, e, press_mul]; rfl


omit [Serre.Available] in
lemma hitch {A D : Pier} (f : Leg A D)
    (X : A.A.Obj) {X' Y Z}
    (a : A.η.ob X ⟶ X') (l : f.a.ob X ⟶ Y) (b : D.η.ob Y ⟶ Z)
    (r : f.o.ob X' ⟶ Z)
    (ha : IsIso a) (hl : IsIso l) (hb : IsIso b) (hr : IsIso r)
    (h : f.Fits)
    (sq : atV h.iso.hom X ≫ f.o.h.map a ≫ r = D.η.h.map l ≫ b) :
    ((vertex X f.tag)⁻¹ * push D.η (trail l)) * trail b = push f.o (trail a) * trail r := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, trail_eq, trail_eq, trail_eq, trail_eq]
  rw [← h.sig_iso, ← sig_vertex, push, push, ← sig_map, ← sig_map,
    ← sig_trans, ← sig_trans, ← sig_trans]
  refine congrArg sig (Iso.ext ?_)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    asIso_hom, asIso_hom, asIso_hom, asIso_hom]
  exact sq.symm


variable [Db.Law] [S.Pulls] [U.CI] [V.CI] [WakeLaw]

lemma jump_iso (v) : IsIso (s.jump W T v c) := by
  unfold Strap.jump
  generalize_proofs e
  -- cast via word equality
  cases s <;> exact T.iso _ _

lemma whale_join (h : s.Ready W T) (n) (v) :
    (whale p A D s.left n).path A.cell (s.leg W T) v X *
      trail (s.jump W T v c) =
    push (s.leg W T).o (surf W v c) *
      trail ((s.right T).line B E (W.echo v) X') :=
  hitch (s.leg W T) (A.cell v X) _ (s.left.line A D v X) _ _
    (W.iso v c) (h.left.iso _ _) (jump_iso W T s c v) (h.right.iso _ _) h.fits (h.step v c)


variable [Probe.PricingAPI] [PrismLaw] [InkLaw] [PIT.Rollout.Tools]
  (hm : Snug L m) (hm' : Snug N m)
include hm'

private lemma jump_beaches (v)
    (f : (rainbow p).arr (s.left.wire X) (s.left.wire Y)) :
    Across (trail (s.jump W T v c)) (trail (s.jump W T v d))
      (lake p T m i (s.left.word v) f)
      (E.parcel ((s.right T).word (W.echo v))
        (pressIn m (beach p i (s.extend T c) (s.extend T d) f))) := by
  cases s <;> exact beaches p T i _ hm' f _ _


include g0 sq hm

theorem whale_lands (h : s.Ready W T) :
    (whale p A D s.left n).Lands (lakes p A W m) (s.leg W T) (lakes p D T m) := by
  refine ⟨fun v X => trail_fits _ (h.left.iso _ _),?_⟩
  intro i v X Y f
  obtain ⟨X',⟨c⟩⟩ := H.k.exists_cover X
  obtain ⟨Y',⟨d⟩⟩ := H.k.exists_cover Y
  have e := jump_beaches p W T s i c d hm' v ((whale p A D s.left n).send v f)
  rw [beach_whale p T s i c d g0 sq] at e
  have g := Across.push (beaches p W i v hm f c d) (s.leg W T).o
  have z : Across (trail ((s.right T).line B E (W.echo v) X'))
      (trail ((s.right T).line B E (W.echo v) Y'))
      ((s.leg W T).o.h.map (B.parcel (W.echo v) (pressIn m (beach p i c d f))))
      (E.parcel ((s.right T).word (W.echo v)) ((s.right T).take (pressIn m (beach p i c d f)))) := by
    have := h.right.iso (W.echo v) X'
    have := h.right.iso (W.echo v) Y'
    rw [trail_eq,trail_eq,across]
    exact h.right.takes (W.echo v) (press_store hm _)
  have t := g.trans z
  rw [← whale_join p _ _ _ _ h n, ← whale_join p _ _ _ _ h n] at t
  have y := t.trans e.symm
  rw [mul_inv_cancel_right,mul_inv_cancel_right] at y
  exact y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
