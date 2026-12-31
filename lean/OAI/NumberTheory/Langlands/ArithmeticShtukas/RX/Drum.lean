module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Generic
public import OAI.NumberTheory.Langlands.Low.Door.Spec
public import OAI.NumberTheory.Langlands.WireSys.Spec.SpecOnTF
public import OAI.NumberTheory.Langlands.WireSys.Echo

/-!
Casting an echo in the scene. By double generic stitch we always get a
specialization into the scene's full generic system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open Filter Topology WireSys Display Showroom Low

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {P : Pod B D}
variable {r : Stage B} (T : Scene R r)
variable {K : Ac.{0}} [Tensor K] (G : TFun K B.N)
variable {d : ℝ}

variable (r) in
/-- Full passive system. -/
abbrev Drum (G : TFun K B.N) := (genPort r.F).sys.pull G

abbrev diag (U : UFrame I) (G : TFun K B.N) := G.seq (U.bconst B)
local notation "DG" => diag U G
local notation "Here" => Drum r G
local notation "There" => Drum T.act DG

variable {X Y : K}

def box (p : I × D.Pt → (Here).pred X) : (There).pred X :=
  T.double.genStitch p

theorem box_congr {p q : I × D.Pt → (Here).pred X} (h : p =ᶠ[(U.prod a.g).f] q) :
    box T G p = box T G q :=
  le_antisymm (T.double.mono_genStitch h.le) (T.double.mono_genStitch h.ge)

omit [Serre.Available] [Brew] [Blend] in
private theorem drum_rank (p : (Here).pred X) :
    rk p = rk (show r.Gen (G X) from p) / 1 := rfl

theorem rk_box (p : I × D.Pt → (Here).pred X) :
    Tendsto (fun j => rk (p j)) (U.prod a.g).f (𝓝 (rk (box T G p))) := by
  simp only [drum_rank]
  exact (T.double.tendsto_rank_genStitch (X := DG X) p).div_const 1

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend] [B.Central] in
private theorem diag_mul (X Y : K) :
    ((DG).mul X Y).hom = (U.bconst B).map (G.mul X Y).hom := by
  change aid _ ≫ₐ (U.bconst B).map (G.mul X Y).hom = _
  simp


theorem cyl_box (p : I × D.Pt → (Here).pred X) (Y : K) :
    (There).ten.cyl Y (box T G p) ≤ box T G (fun j => (Here).ten.cyl Y (p j)) := by
  have e :
      T.double.genStitch (X := DG X ⊗ₒ DG Y) (fun j => (genPort r.F).cyl (G Y) (p j)) =
      (genPort T.act.F).cyl (DG Y) (box T G p) := by
    refine Eq.trans ?_ (T.double.genStitch_cyl (X := DG X) p (DG Y))
    refine congrArg T.double.genStitch (funext fun j => ?_)
    exact ((genPort r.F).sys.map_aid _).symm
  rw [pull_cyl, diag_mul]
  change (genPort T.act.F).sys.map _ ((genPort T.act.F).cyl _ (box T G p)) ≤ _
  rw [← e]
  exact T.double.inc_genStitch _ (Eventually.of_forall fun j => le_refl _)


section

variable {J Z : Type} {β : Filter Z}

structure Mixer (F₁ F₂ : WireSys K) (W : UFrame J) where
  run {X : K} : (J → F₁.pred X) → F₂.pred X
  congr {X : K} {p q : J → F₁.pred X} : p =ᶠ[W.f] q → run p = run q
  rank {X : K} (p : J → F₁.pred X) : Tendsto (fun j => rk (p j)) W.f (𝓝 (rk (run p)))
  cyl {X : K} (p : J → F₁.pred X) (Y : K) :
    F₂.ten.cyl Y (run p) ≤ run (fun j => F₁.ten.cyl Y (p j))
  top {X : K} : run (X := X) ⊤ = ⊤
  bot {X : K} : run (X := X) ⊥ = ⊥
  inc {X Y : K} (f : Mor X Y) (p q) :
    (∀ᶠ j in W.f, F₁.map f (p j) ≤ q j) → F₂.map f (run p) ≤ run q

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend]

namespace Mixer
variable {F F₁ F₂ : WireSys K} {W : UFrame J}
variable (m : Mixer F₁ F₂ W) (edge : J → Z) (h : Tendsto edge W.f β)
variable (e : F.Echo F₁ β)

def echoRun (x : F.pred X) : F₂.pred X :=
  m.run (fun j => e.rep x (edge j))

include h in
theorem rk_echoRun (x : F.pred X) : rk (m.echoRun edge e x) = rk x :=
  tendsto_nhds_unique (m.rank _) (tendsto_const_nhds.congr'
    (EventuallyEq.symm (h.eventually ((e.cut X).rank x))))

include h in
theorem top_echoRun (X : K) : m.echoRun edge e (⊤ : F.pred X) = ⊤ := by
  unfold echoRun
  exact Eq.trans (m.congr (h.eventually (e.cut X).top)) m.top

def snare : F.Spec F₂ where
  sp := m.echoRun edge e
  sp_top := m.top_echoRun edge h e _
  sp_bot := Eq.trans (m.congr (h.eventually (e.cut _).bot)) m.bot
  rk_sp := m.rk_echoRun edge h e
  sp_cyl Y _ x := by
    symm
    apply eq_of_le_of_rk_ge
    · exact (m.cyl _ Y).trans_eq (m.congr (h.eventually (e.cyl Y x))).symm
    · have he := m.rk_echoRun edge h e (⊤ : F.pred Y)
      rw [top_echoRun _ _ h] at he
      rw [rk_cyl, rk_echoRun _ _ h, rk_echoRun _ _ h, rk_cyl]
      exact (congrArg (_ * ·) he).ge
  inc f x y hxy := by
    apply m.inc
    filter_upwards [h.eventually (e.map f x), h.eventually ((e.cut _).le_iff (F.map f x) y)] with j h₁ h₂
    exact h₁.symm.trans_le (h₂.mpr hxy)

end Mixer
end

def mixer : Mixer Here There (U.prod a.g) where
  run := box T G
  congr := box_congr T G
  rank := rk_box T G
  cyl := cyl_box T G
  top := T.double.genStitch_top _
  bot := T.double.genStitch_bot _
  inc f _ _ h := T.double.inc_genStitch ((DG).map f) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
