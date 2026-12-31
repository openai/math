module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Whisper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.EP
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart
public import OAI.NumberTheory.Langlands.GenericCylinder

/-!
# Displaying an interpolating film

A Wind condition: each disk family through any positive window is
approximable by images of polynomial idempotents; "good" cuts even
have exact, thin, all-width such presentations. Consequently:

1. In the double scene, the constant-across-core-index-row
   realization through any window is displayed. Its washes are
   the given single realizations.
2. For good cuts, the slot specialization is close to the static
   cylinder of endpoint, for thin slots uniformly over bands and
   widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open Display Showroom Filter

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {N : Ac.{0}} [Tensor N] {J : WireSys N}
variable {B : Cloud} [B.Central] {p : ℕ} [Fact p.Prime]
variable (R : Stage B) (G : TFun N B.N) (f : Film p J (G.seq R.F))

namespace Film

def billow {d : ℝ} (hd : 0 < d) {X} (x : J.pred X) : Sail (chart p) B d (G X) :=
  fun z => R.door.cut hd (f.cut z.val d x)

variable [Serre.Available.{0}] [Brew] {L : Type} {V : UFrame L}

structure Wind (P : Pod B (chart p)) (S : Slots B (chart p) V)
    (good : ∀ {X}, J.pred X → Prop) : Prop where
  breeze {X} (x : J.pred X) {d : ℝ} (hd : 0 < d) : (f.billow R G hd x).Breeze P
  thin {X} (x : J.pred X) : good x → ∃ m, Sail.Split P m ∧ S.GoodThin m ∧
    ∀ {d : ℝ} (hd : 0 < d), f.billow R G hd x = Sail.sail m d

variable [Blend] {I : Type} {U : UFrame I} {P : Pod B (chart p)}
variable {S : Slots B (chart p) V} {a : Band (chart p)} {D : Rig S a U}
variable {good : ∀ {X}, J.pred X → Prop}
variable {X : N} {d : ℝ}

def spinD (T : Scene D R) (d : ℝ) (x : J.pred X) :
    T.act.Cut d (U.bconst B (G X)) :=
  T.double.stitch (fun i => f.cut i.2.val d x)

def spinEP (T : Scene D R) (z : a.Ends I) (d : ℝ) (x : J.pred X) :
    T.ends.Cut d (U.bconst B (G X)) :=
  T.single.stitch (fun i => f.cut (z i).val.val d x)

namespace Wind

variable {R G f}
variable (w : f.Wind R G P S good)
include w

theorem lift (T : Scene D R) (h : D.Holds P) (hd : 0 < d) (x : J.pred X) :
    T.act.door.On hd (f.spinD R G T d x) ∧
    (f.billow R G hd x).Lift D (T.act.door.cut hd (f.spinD R G T d x)) := by
  obtain ⟨u, hu⟩ := (w.breeze x hd).lift h
  have pair : T.act.door.Pair hd (f.spinD R G T d x) u :=
    (T.double_pair hd _ _).mpr hu.1
  exact ⟨pair.on, pair.cut.symm ▸ hu⟩

theorem wash (T : Scene D R) (h : D.Holds P) (hd : 0 < d) (x : J.pred X) (z : a.Ends I) :
    (T.ep h z).wash hd (f.spinD R G T d x) = f.spinEP R G T z d x := by
  obtain ⟨hu, hv⟩ := w.lift T h hd x
  exact (((T.ep h z).pair hu.pair).eq (T.single_pair hd _)).mp (hv.2 z)

theorem whisper (hv : S.Regular) (x : J.pred X) (hx : good x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ),
      ∀ {a : Band (chart p)} {d : ℝ} (hd : 0 < d),
      ∀ {I : Type} {U : UFrame I} {D : Rig S a U} (T : Scene D R), D.Holds P →
      ∀ {K} (s : Shot S a U K),
        (∀ᶠ i in U.f, s.t i < r ∧ a.c * s.t i < r*d) →
        let u := T.act.door.cut hd (f.spinD R G T d x)
        dist ((D.slot s).sp u) ((D.slot s).sp (D.static.sub ((D.ep s.z).sp u))) ≤
          ε*d*s.scale := by
  obtain ⟨m, hm, ht, he⟩ := w.thin x hx
  obtain ⟨r, hr, k⟩ := hm.thin ht hv hε
  refine ⟨r, hr, ?_⟩
  intro a d hd I U D T h K s hs
  have v := (w.lift T h hd x).2
  rw [he hd] at v
  exact k hd h v s hs

end Wind
end Film
end OAI.NumberTheory.Langlands.ArithmeticShtukas
