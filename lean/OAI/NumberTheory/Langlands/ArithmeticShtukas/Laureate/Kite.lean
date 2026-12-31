module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Whale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sings.Songbird
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Yard

/-!
# Luff throw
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


variable (l : Luff z F L) (n : S.Move)

abbrev kite (A : Dock z F L) (l : Luff z F L) (n : S.Move) : Throw (rainbow p) Unit A.cell :=
  ⟨fun _ => l.v, fun _ X => l.V ⊗ₒ X,
    fun _ _ _ f => (rainbow p).A.wl l.V ((expand p n).map f),
    fun _ X => trail (l.line A X)⟩

variable (j : Cover g l.V Z')
variable (i : DyeIndex) (c : Cover g X X') (d : Cover g Y Y')
variable {n} {m : S.Move} (eq : l.μ = m*n) (h : S.Agree core n 1)


variable [Db.Law]

include eq h in
omit [Db.Law] in
lemma beach_kite (f : (rainbow p).arr X Y) :
    pressIn m (beach p i (j.zip c) (j.zip d)
      ((kite p A l n).send () f)) =
      (l.shadow W Z').take (beach p i c d f) := by
  dsimp only [kite]
  rw [beach_wl,beach_expand p i c d h,pressIn,Stored.move_wl]
  change y.Ws.A.wl Z' (pressIn m (pressIn n (beach p i c d f))) = _
  erw [← press_mul m n (beach p i c d f), ← eq]; rfl

lemma ear_step (f : (rainbow p).arr X Y) :
    Across (trail c.step.hom) (trail d.step.hom) ((ear p i).act () f)
      (Brine.dye (beach p i c d f)) := by
  rw [trail_eq, trail_eq, show asIso c.step.hom = c.step from Iso.ext (asIso_hom _),
    show asIso d.step.hom = d.step from Iso.ext (asIso_hom _)]
  erw [Cover.step,Cover.step,sig_trans,sig_trans,sig_symm,sig_symm]
  exact (hears p i f).symm.trans (beach_walk p i c d f)


variable [S.Pulls] [U.CI] [V.CI] [WakeLaw]

lemma kite_join (n) (s : l.Ready W j) :
    (kite p A l n).path (stem x.Ws) (l.leg W j) () X * surf W l.v (j.zip c) =
      push (l.leg W j).o (trail c.step.hom) *
        trail ((l.shadow W Z').line B X') :=
  hitch (l.leg W j) (x.Ws.wearing X) _ (l.line A X) _ _
    (Iso.isIso_hom c.step) (s.left.iso X) (W.iso l.v (j.zip c)) (s.right.iso X')
    s.fits (s.step c)

variable [Probe.PricingAPI] [PrismLaw] [InkLaw] [PIT.Rollout.Tools]
include eq h

theorem kite_sings (s : l.Ready W j) (hm : Snug L m) :
    Sings (kite p A l n) (l.leg W j) (lakes p A W m) := by
  refine ⟨fun _ X => trail_fits _ (s.left.iso _),?_⟩
  intro i _ X Y f
  obtain ⟨X',⟨c⟩⟩ := H.k.exists_cover X
  obtain ⟨Y',⟨d⟩⟩ := H.k.exists_cover Y
  have e := beaches p W i l.v hm ((kite p A l n).send () f) (j.zip c) (j.zip d)
  unfold Seas at e
  rw [beach_kite p W l j _ _ _ eq h] at e
  have g := Across.push (ear_step p i c d f) (l.leg W j).o
  let r := l.shadow W Z'
  have z : Across (trail (r.line B X')) (trail (r.line B Y'))
      ((l.leg W j).o.h.map (Brine.dye (beach p i c d f)))
      (B.parcel (W.echo l.v) (r.take (beach p i c d f))) := by
    have := s.right.iso X'
    have := s.right.iso Y'
    dsimp only [r]
    rw [trail_eq,trail_eq,across]
    exact s.right.takes _
  have t := g.trans z
  dsimp only [r] at t
  rw [← kite_join p _ _ _ _ n s, ← kite_join p _ _ _ _ n s] at t
  have y := t.trans e.symm
  rw [mul_inv_cancel_right,mul_inv_cancel_right] at y
  exact y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
