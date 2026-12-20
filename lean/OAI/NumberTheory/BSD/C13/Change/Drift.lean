module

public import OAI.NumberTheory.BSD.C13.Change.Trail
public import OAI.NumberTheory.BSD.C13.Placement
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
import OAI.NumberTheory.BSD.C13.Change.Rule
import OAI.NumberTheory.BSD.Central.Arith.Selector

/-!
# Fixed-width transfer

The vertical slot specialization extends to the sequence of waves.
Naturality of the waves at positive duration, even for purely local
crossing maps, is essential to the transported crossing law.
Horizontal matching with spectators uses Echo and doesn't have to
address changing ambient bundle.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C13

variable {A : AC} [A.Tensor] [A.TorsionComplete] [AC.BarePlace.EvalGap]
variable {pr : Set Nat.Primes} {d : ℕ}

/-- Vertical drift: a matching between the original vertical system of
packets and the placed one. -/
structure Drift (V : PlaceEnv A pr) (R : RDiag A pr) (p q : PacketData (Fin d) R) where
  wave (B : Box) (w : ℝ) (n : ℕ) : PWave (R.slot B w) (R.slot B w)
  res {B C} (h : C ≤ B) (w n) :
    Sq (wave B w n).gen.hom (wave C w n).gen.hom (R.res h w).fiber (R.res h w).fiber
  rad (B : Box) (p : pr) {u w : ℝ} (h : u ≤ w) (n) :
    Sq (wave B u n).gen.hom (wave B w n).gen.hom (R.srad B p h).fiber (R.srad B p h).fiber
  cross (p : pr) {i : ℤ} {t : ℝ} (ht : 0 < t) {B C : Box}
    (hc : CrossAt p i t B C) (w n) :
    let v := V.place p
    let f := v.wrapRKHom t _ _ (R.cross v t B C w)
    Sq ((wave B w n).map (v.point t ht)).hom ((wave C w n).map (v.point t ht)).hom f f
  pkt (B w i g r) : Follows (fun n => (wave B w n).gen) (ofDual (p B w i g r)) (ofDual (q B w i g r))

namespace Drift

variable {V : PlaceEnv A pr} {R : RDiag A pr} {p q : PacketData (Fin d) R}
variable (s : Drift V R p q)

def echo (s : Drift V R p q) (B w) : Echo (R.slot B w) (R.slot B w) :=
  PWave.echo (s.wave B w)

theorem ep (B w i g r) : (s.echo B w).gen (p B w i g r) (q B w i g r) :=
  s.pkt B w i g r

theorem es (B w) (C : Box) (h : C ≤ B) :
    (s.echo B w).gen (R.slotCut B w C) (R.slotCut B w C) := by
  rw [R.slotCut_eq h]
  exact follows_ker (s.res h w)

omit [AC.BarePlace.EvalGap] in
private theorem push {S : Stage} [S.Full] {X Y : S.Obj}
    {e : ℕ → X ≅ₒ X} {e' : ℕ → Y ≅ₒ Y}
    {a b : X.Cut} {a' b' : Y.Cut} {f : X ⟶ₒ Y}
    (w : ∀ n, Sq (e n).hom (e' n).hom f f)
    (h : Follows e a b) (h' : Follows e' a' b')
    (k : f.map a ≤ a') :
    f.map b ≤ b' :=
  (followsRel e').le (h.map w) h' k

theorem on_point (P : A.Point) (B w i g r) :
    Follows (fun n => (s.wave B w n).map P)
      (P.spec _ (ofDual (p B w i g r))) (P.spec _ (ofDual (q B w i g r))) :=
  (s.echo B w).spec (s.ep B w i g r) P

omit [A.TorsionComplete] [AC.BarePlace.EvalGap] in
private theorem sel_sq {v : A.Place} {x : A.BarePlace} (h : v.Branch x)
    (t : ℝ) (Z : A.Bundle) (f : v.RK t Z ⟶ₒ v.RK t Z) :
    Sq f f (v.wrapRKHom t Z Z (x.sel _)) (v.wrapRKHom t Z Z (x.sel _)) := by
  let e := v.wrapRKHom t Z Z
  obtain ⟨f, rfl⟩ := e.surjective f
  constructor
  exact congrArg e
    (h.sel_natural (v.isLocal_red t Z.obj) (v.isLocal_red t Z.obj) f)

private theorem unwrap (v : A.Place) {t : ℝ} (ht : 0 < t) (Z : A.Bundle)
    (S : Finset Dyad) (r : Dyad → Z.DCut) :
    ((S.sup fun g => toDual (v.spec t Z (ofDual (r g)))) = ⊤) ↔
    ((S.sup fun g => (v.point t ht).dspec Z (r g)) = ⊤) := by
  rw [← (v.wrapRK t Z).dual.injective.eq_iff, map_top, map_finset_sup]
  rfl

private theorem wrap_le (v : A.Place) {t : ℝ} (ht : 0 < t) {X Y : A.Bundle}
    {f : v.R t X ⟶ₒ v.R t Y} {a : X.Cut} {b : Y.Cut} :
    f.map (v.spec t X a) ≤ v.spec t Y b ↔
    (v.wrapRKHom t X Y f).map ((v.point t ht).spec X a) ≤ (v.point t ht).spec Y b := by
  rw [← (v.wrapRK t Y).le_iff_le, ← v.wrapRKHom_map]
  rfl

include s

theorem law {rel : Relabel V} (branch : ∀ ⦃p i x g g'⦄, rel p i x g g' → (V.place p).Branch x)
    {a : Fin d → ℝ} (h : PacketLaw V rel _ R a p)
    (good : ∀ B w i g r, (R.slot B w).DGood (q B w i g r)) :
    PacketLaw V rel _ R a q where
  pair B w _ _ ne g g' r r' := by
    rw [(s.echo B w).len_eq ((s.echo B w).gen.inf (s.ep ..) (s.ep ..))]
    exact h.pair B w ne g g' r r'
  one i := {
    law := fun B w => {
      pos := h.pos i
      mono := fun g _ _ m => (s.echo B w).gen.le (s.ep ..) (s.ep ..) (h.mono B w i g m)
      good := good B w i
      law := fun S f => by
        rw [(s.echo B w).len_eq ((s.echo B w).gen.finsetSup S fun _ _ => s.ep ..)]
        exact (h.law B w i).law S f
      spread := fun l _ ht S f eq => by
        have h₀ := (h.law B w i).spread l ht S f eq
        rw [unwrap _ ht] at h₀ ⊢
        let r := (s.echo B w).rel ((V.place l).point _ ht)
        exact r.eq (r.finsetSup S fun _ _ => (s.echo B w).spec (s.ep ..) _) r.top h₀
    }
    res := fun le w g r => push (s.res le w) (s.pkt ..) (s.pkt ..) ((h.one i).res le w g r)
    rad := fun B l _ _ le g r => push (s.rad B l le) (s.pkt ..) (s.pkt ..) ((h.one i).rad B l le g r)
    cross := fun l j t ht B C hc w x g g' k r => by
      let v := V.place l
      let P := v.point t ht
      let f := x.sel _ ∘ₒ R.cross v t B C w
      rw [wrap_le _ ht]
      exact push (f := v.wrapRKHom t _ _ f)
        (fun n => (s.cross l ht hc w n).horiz (sel_sq (branch k) t _ _))
        (s.on_point P B w i g' r) (s.on_point P C w i g r)
        ((wrap_le v ht).mp ((h.one i).cross l ht hc w k r))
  }

end Drift

namespace Arena

variable {G G' : Arena A pr d} {B : Box} {w : ℝ} {σ : Fin d → Dyad} {a c : ℚ} {l e : ℝ}

omit [A.TorsionComplete] [AC.BarePlace.EvalGap] in
private theorem transfer (t : Trail (G.obj B w) (G'.obj B w))
    (s : ∀ b ≤ B, t.gen (G.slot B w b) (G'.slot B w b))
    (v : ∀ i g r, t.gen (G.v B w i g r) (G'.v B w i g r))
    (h : ∀ i g r, t.gen (G.h B w i g r) (G'.h B w i g r))
    {P : A.Point} (k : G.RulesAt P a c B w σ l e) :
    G'.RulesAt P a c B w σ l e := by
  let R := t.rel P
  have ss b hb := t.spec (s b hb) P
  have vv i g r := t.spec (v i g r) P
  have hh i g r := t.spec (h i (g + σ i) r) P
  have cone : t.gen (G.cone B w σ l e) (G'.cone B w σ l e) :=
    t.gen.coneCut s fun _ _ _ _ => t.gen.inf (v ..) (h ..)
  have atCone : R (G.coneAt P B w σ l e) (G'.coneAt P B w σ l e) :=
    R.coneCut ss fun _ g _ _ => R.inf (vv ..) (hh _ g _)
  exact {
    spec := t.transfer_spec cone atCone k.spec
    many := R.coneRules ss vv hh atCone k.many
    single := fun hd i => R.diagRules ss (vv i) (hh i) atCone (k.single hd i)
  }

end Arena

theorem Drift.rules {V : PlaceEnv A pr} {R : RDiag A pr} {p q : PacketData (Fin d) R}
    (s : Drift V R p q)
    {H H' : A.Bundle} {m : Fin d → Dyad → ℝ → H.DCut} {m' : Fin d → Dyad → ℝ → H'.DCut}
    (t : Echo H H') (ht : ∀ i g r, t.gen (m i g r) (m' i g r))
    {a c : ℚ} (h : Arena.Rules ⟨⟨R, p⟩, H, m⟩ V a c) :
    Arena.Rules ⟨⟨R, q⟩, H', m'⟩ V a c := by
  intro B w σ l e hl he hs P hp
  let x := s.echo B w
  exact Arena.transfer (G := ⟨⟨R, p⟩, H, m⟩) (G' := ⟨⟨R, q⟩, H', m'⟩) (x.both t)
    (fun b hb => x.follows_both t (s.es B w b hb) t.gen.top)
    (fun _ _ _ => x.follows_both t (s.ep ..) t.gen.top)
    (fun _ _ _ => x.follows_both t x.gen.top (ht ..))
    (h B w σ hl he hs hp)

end OAI.NumberTheory.BSD.C13
