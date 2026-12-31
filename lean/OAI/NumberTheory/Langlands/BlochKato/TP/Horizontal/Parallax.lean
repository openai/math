module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Lien.Move
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shift

/-!
# Detecting holds by tests

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

variable {F : Fabric R D} {K : Set D} {s t u : D}

/-- Looking through several (cut, twist) tests jointly detects enough
of upper twist t back down at lower twist s. -/
structure Parallax (F : Fabric R D) (K : Set D) (s t : D) (test : D → D → Prop) : Prop where
  le : s ≤ t
  inj : Injective (F.up K le).f
  focus (x : F.slot K t) :
    (∀ c u, test c u → ∀ h : t ≤ u, (F.cut K c u).f ((F.up K h).f x) = 0) →
    x ∈ Set.range (F.up K le).f

open Scale

/-- Kill a degree-one class by sampling its lien at many ports.

Use the window at denominator d. We're given a global raw cycle g.
View g at each test. Need at the test twist a raw cochain v agreeing with
g after cutting, representing z which agrees with the lien cochain after cutting.
-/
lemma Lien.clear {b : Dust F} (ok : b.Good K)
    {st : s ≤ t} {x : b.X.slot K t} {a : (b.X.slot K s).H 1}
    (l : Lien (b.X.up K st) x a)
    {d} (hd : Den d)
    (cold : ((b.fog (d.intReal * topCut)).slot K s).Van 0)
    {test} (p : Parallax (b.fog d.intReal) K s t test)
    {g} (dg : (F.slot K t).d g = 0)
    (see : ∀ c u, test c u → ∀ h : t ≤ u,
      ∃ v z,
        (F.cut K c u).f ((F.up K h).f g) = (F.cut K c u).f v ∧
        (b.X.cut K c u).f ((b.X.up K h).f x) = (b.X.cut K c u).f z ∧
        (ok.win u).Rep d v z) :
    a = 0 := by
  let h := ok.toOK
  let k := h.shift_goes hd
  let G := b.fog d.intReal
  let f (K : Set D) (u : D) := (h.fade d.intReal K).diag u
  apply ok.shift_mono hd s 1 cold
  have leg := l.goes k
  have leg' := leg.sub (.cycle ((f K t).cycle dg))
  rw [sub_zero] at leg'
  rw [map_zero]
  apply leg'.release p.inj
  apply p.focus
  intro c u tst tu
  obtain ⟨v,z,vs,zs,r⟩ := see c u tst tu
  rw [map_sub, map_sub, sub_eq_zero]
  have fade_up :
      (G.up K tu).f ((f K t).f g) = (f K u).f ((F.up K tu).f g) := by
    let j := h.fade d.intReal K
    exact (j.post_apply (add_zero t).le tu _).trans (j.pre_apply tu (add_zero u).le _).symm
  have fade_cut (y) :
      (G.cut K c u).f ((f K u).f y) =
        (f (insert c K) u).f ((F.cut K c u).f y) := by
    obtain ⟨y,rfl⟩ := F.rf_surj _ _ y
    simp only [f, G, Dust.OK.fade_rf, Fabric.cut_rf]
  rw [fade_up, fade_cut, vs, ← fade_cut, ← k.map_up, ← k.map_cut, zs, k.map_cut]
  exact congrArg _ (((ok.shift_win hd ..).mp r).symm)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
