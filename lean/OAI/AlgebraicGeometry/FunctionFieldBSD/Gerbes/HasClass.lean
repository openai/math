module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.AbsClass
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPair
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Gerbes and pair classes

`g.HasPairClass z x` for x an étale class relative to a closed subset:
some representative reads out exactly g after exponentiation by z.
Restriction of g to the boundary is strictly trivial.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Et

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {P Q : SchPair} {n : ℕ}

abbrev forget (P : SchPair) (n : ℕ) :=
  (P.bangSub (coeff (ZMod n) P.X)).ι.rg

abbrev pair (P : SchPair) (z : KummerRoot.On n P.X) :=
  (inc z).comp (forget P n)

lemma pair_inj (z : KummerRoot.On n P.X) (i : ℤ) :
    Function.Injective ((pair P z).f i) :=
  ((ses z).inj i).comp ((P.bangSub _).shortExact.rg.inj i)

lemma pair_pull (z : KummerRoot.On n P.X) (f : Q.Hom P) :
    (pair Q (z.pull f.map)).comp (f.arrow (ZMod n)).rg =
      (uPull f.map).comp (pair P z) := by
  rw [pair,pair,Cx.Hom.comp_assoc,← Cx.Hom.comp_assoc (uPull _),← inc_pull,Cx.Hom.comp_assoc]
  simp only [forget,Et.pull,← CxSh.Hom.rg_arrow,← CxSh.Arrow.rg_comp,
    SchPair.Hom.arrow, CxSh.Arrow.ι_restrict]

/-- Pull to any scheme with image in the boundary is zero already on cochains.
As `SchPair.pull_ι_zero` in the seed. -/
lemma pair_boundary (z : KummerRoot.On n P.X) {Y : Scheme.{0}} (f : Y ⟶ P.X)
    (h : Set.range f ⊆ P.boundary) (i) (x) :
    (uPull f).f i ((pair P z).f i x) = 0 := by
  let S := P.bangSub (coeff (ZMod n) P.X)
  let k := S.descArrow (U := coeff (ZMod n) Y) (.const (EtSite.map f) (.id _))
    (fun p _ _ m => m (not_not.mpr (h (Set.mem_range_self p.center))))
  have t : k.comp S.π.arrow = _ := S.descArrow_π ..
  suffices (uPull f).comp (pair P z) = 0 by
    change ((uPull f).comp (pair P z)).f i x = _
    rw [this]
    rfl
  rw [pair, ← Cx.Hom.comp_assoc, ← inc_pull, Et.pull, ← t, CxSh.Arrow.rg_comp,
    CxSh.Hom.rg_arrow, Cx.Hom.comp_assoc, Cx.Hom.comp_assoc, forget,
    ← CxSh.Hom.rg_comp, S.π_ι, CxSh.Hom.rg_zero,Cx.Hom.comp_zero,Cx.Hom.comp_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

namespace AlgebraicGeometry.Scheme.Gerb

open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge OAI.NumberTheory.Transcendence CategoryTheory Mu

open KummerRoot Et

variable {P Q : SchPair} {n : ℕ}

def HasPairClass (g : P.X.Gerb) (z : On n P.X) (x : P.H (ZMod n) 2) : Prop :=
  Carries (pair P z) g x

lemma exists_hasPairClass (z : On n P.X) (x : P.H (ZMod n) 2) :
    ∃ g : P.X.Gerb, g.HasPairClass z x :=
  Carries.exists_gerb _ _

namespace HasPairClass

variable {g g' : P.X.Gerb} {z : On n P.X} {x x' : P.H (ZMod n) 2}

lemma hasClass (h : g.HasPairClass z x) :
    g.HasClass z (P.π (ZMod n) 2 x) :=
  Carries.map h (GerbBridge.forget P n) rfl

lemma killed (h : g.HasPairClass z x) : g^n = 1 :=
  h.hasClass.killed

lemma unique (h : g.HasPairClass z x) (h' : g.HasPairClass z x') : x = x' :=
  Carries.unique (pair_inj _ _) h h'

lemma one : (1 : P.X.Gerb).HasPairClass z 0 :=
  Carries.one

lemma mul (h : g.HasPairClass z x) (h' : g'.HasPairClass z x') :
    (g*g').HasPairClass z (x+x') :=
  Carries.mul h h'

lemma inv (h : g.HasPairClass z x) : (g⁻¹).HasPairClass z (-x) :=
  Carries.inv h

lemma div (h : g.HasPairClass z x) (h' : g'.HasPairClass z x') :
    (g/g').HasPairClass z (x-x') :=
  Carries.div h h'

lemma pow (h : g.HasPairClass z x) (m : ℕ) :
    (g^m).HasPairClass z (m • x) :=
  Carries.pow h m

lemma zpow (h : g.HasPairClass z x) (m : ℤ) :
    (g^m).HasPairClass z (m • x) := by
  cases m with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa using (h.pow (n+1)).inv

lemma pull (h : g.HasPairClass z x) (f : Q.Hom P) :
    (f.map.gerbMap g).HasPairClass (z.pull f.map) (f.pull (ZMod n) 2 x) :=
  Carries.pull h f.map _ (pair_pull z f)

lemma boundary (h : g.HasPairClass z x) {Y : Scheme.{0}} (f : Y ⟶ P.X)
    (hf : Set.range f ⊆ P.boundary) : f.gerbMap g = 1 := by
  obtain ⟨c,-,-,w⟩ := h
  apply Subtype.ext
  change Units.map f.r2.toMonoidHom g.unit = 1
  rw [← w, ← trace2_pull, pair_boundary z f hf, trace2_zero]

lemma of_zero (h : g.HasPairClass z 0) :
    ∃ T : P.X.TL, T.curv = g ∧ T^n = 1 ∧
      ∀ {Y : Scheme.{0}} (f : Y ⟶ P.X), Set.range f ⊆ P.boundary → f.tlMap T = 1 := by
  obtain ⟨c,w⟩ := Carries.of_zero h
  refine ⟨_,w,killed_trace1 z ((GerbBridge.forget P n).f 1 c),?_⟩
  intro Y f hf
  rw [← trace1_pull,pair_boundary z f hf,trace1_zero]

end HasPairClass

end AlgebraicGeometry.Scheme.Gerb
