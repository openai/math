module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prices
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpatialAndObservationOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume

/-!
# Horizontal local operators

The reduced divergence `divT` and observation `watch` are purely local
and horizontal, in contrast to `tr` and the gates. Linearity, joint
regularity, support preservation, commutation with totals: see the
`.duct_` theorems in spacetime and `.hose_` spatially.

Estimates in spacetime: see the `Tab`, `PairTab`, `PlusTab` versions.

We also supply the qualitative calculus for the instantaneous plane
attack (`Shot.lead`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Spatial partial derivative on spacetime fields
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def partialSpace (v : AsymptoticVector3) (f : FieldOn E) (p : Event) : E :=
  dirDerivWithin univ v (slice f p.1) p.2

variable {E₀ : ℕ → Type} [Model E E₀]

theorem partialSpace_eq_dirDerivWithin {p} {f : FieldOn E} (hf : RegularAt f p) (v) :
    partialSpace v f p = dirDerivWithin univ (0, v) f p :=
  hf.dirDerivWithin_right v

theorem Duct.partialSpace [ModelVectorSpace E E₀] {b : Board} (ho : IsOpen b.dom) (v) :
    Duct b (partialSpace (E := E) v) :=
  Canal.of_local ho continuous_snd
    (fun e => cds_congr_nhds (MovingDomain.eventually_freeze e) [v])
    (fun _ hf hg => hf.holdLeft.cdr.dirDerivWithin_add hg.holdLeft.cdr v)
    (fun _ hf c => hf.holdLeft.cdr.dirDerivWithin_const_smul c v)
    (fun hf => (hf.cd ho (0, v)).congr fun i _ hp =>
      partialSpace_eq_dirDerivWithin ((hf.slice i).regAt (ho.mem_nhds hp)) v)

end

section

/-! ## Instantaneous attack -/

theorem Staff.Has.attack {I X : Type} {s : Staff I X} {L : I → X → Lamp}
    {u : I → X → AsymptoticVector3} {f : I → X → Duo} {k m}
    (h : s.Has .coef 1 L) (j : s.Has .coef 1 u) (hf : s.Has k m f) :
    s.Has k (m + 10) (fun i x => (L i x).attack (u i x) (f i x)) :=
  h.lead (h.birth j hf)

namespace Lamp

variable (l : Lamp) (u : AsymptoticVector3)

theorem attack_add (x y) : l.attack u (x + y) = l.attack u x + l.attack u y := by
  simp only [attack, birth_add, lead_add]

theorem attack_smul (c : 𝓡) (x) : l.attack u (c • x) = c • l.attack u x := by
  simp only [attack, birth_smul, lead_smul]

end Lamp

theorem canal_attack
    {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {U : Set X} {loc : X → AsymptoticVector3} {L : X → Lamp} {u : X → AsymptoticVector3}
    (ho : IsOpen U) (hL : RegularOn L U) (hu : RegularOn u U) :
    Canal U loc (fun f x => (L x).attack (u x) (f x)) := by
  refine Canal.pointwise (L := fun x => (L x).attack (u x)) ho
    (fun _ _ _ => Lamp.attack_add ..) (fun _ _ _ => Lamp.attack_smul ..) ?_
  exact reg_lead hL.liftLeft (reg_birth hL.liftLeft hu.liftLeft RegularOn.id.snd)

/-! ## Qualitative properties -/

variable {b : Board} {g : Vie} {W : FieldOn AsymptoticMatrix3} {z : FieldOn AsymptoticVector3}

namespace Vie

/-- Common coefficient in `watch` and `divT`. -/
def fluxCol (g : Vie) (i : Fin 3) (W : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticVector3 :=
  (W p * (g.L p).G).col i

theorem duct_fluxCol (ho : IsOpen b.dom) (hL : RegularOn g.L b.dom) (i) :
    Duct b (g.fluxCol i) := by
  have hG := hL.fst.fst.adjugate.transpose
  apply Canal.pointwise (L := fun p w => (w * (g.L p).G).col i) ho
  · intros; rw [Matrix.add_mul]; rfl
  · intros; rw [Matrix.smul_mul]; rfl
  · exact (RegularOn.id.snd.matMul hG.liftLeft).col i

private theorem scale (ho : IsOpen b.dom) {r : FieldOn 𝓡} (h : RegularOn r b.dom) :
    Duct b (fun (f : FieldOn AsymptoticVector3) p => r p • f p) :=
  Canal.pointwise (L := fun p v => r p • v) ho
    (fun _ _ _ => smul_add ..) (fun _ _ _ => smul_comm ..)
    (h.liftLeft.smul RegularOn.id.snd)

theorem duct_divT (ho : IsOpen b.dom) (hL : RegularOn g.L b.dom)
    (hd : RegularOn g.density b.dom) (hi : RegularOn g.density⁻¹ b.dom) :
    Duct b g.divT := by
  have term i := (Duct.partialSpace ho (asymptoticUnitVec i)).comp
    ((scale ho hd).comp (duct_fluxCol ho hL i))
  exact (scale ho hi).comp ((term 0).plus (term 1))

theorem duct_watch (ho : IsOpen b.dom) (hL : RegularOn g.L b.dom) (hW : RegularOn W b.dom) :
    Duct b (g.watch W) := by
  have term i :=
    (Duct.partialSpace ho (asymptoticUnitVec i)).map (fun p v => g.fluxCol i W p ⬝ᵥ v)
      (fun _ _ _ => dotProduct_add ..) (fun _ _ _ => dotProduct_smul ..)
      (((duct_fluxCol ho hL i).reg hW).liftLeft.dot RegularOn.id.snd)
  exact (term 0).plus (term 1)

theorem duct_watch_left (ho : IsOpen b.dom) (hL : RegularOn g.L b.dom) (hz : RegularOn z b.dom) :
    Duct b (fun W => g.watch W z) := by
  have term i :=
    (duct_fluxCol ho hL i).map (fun p v => v ⬝ᵥ partialSpace (asymptoticUnitVec i) z p)
      (fun _ _ _ => add_dotProduct ..) (fun _ _ _ => smul_dotProduct ..)
      (RegularOn.id.snd.dot ((Duct.partialSpace ho _).reg hz).liftLeft)
  exact (term 0).plus (term 1)

namespace OK

variable (hg : g.OK b)
include hg

theorem duct_divT (hb : b.OK) : Duct b g.divT := by
  have hd : RegularOn g.density b.dom := hg.regF.det
  exact Vie.duct_divT hb.isOpen hg.regL hd (hd.inv (fun _ hp => (hg.spot _ hp).det.ne'))

theorem duct_watch (hb : b.OK) (hW : RegularOn W b.dom) : Duct b (g.watch W) :=
  Vie.duct_watch hb.isOpen hg.regL hW

theorem duct_watch_left (hb : b.OK) (hz : RegularOn z b.dom) : Duct b (fun W => g.watch W z) :=
  Vie.duct_watch_left hb.isOpen hg.regL hz

end OK
end Vie

namespace Shot.OK

variable {s : Shot} {Ω : Set AsymptoticVector3}

-- Lift to constant-in-time geometry.
private def freeze (s : Shot) : Vie := fun p => s p.2

private abbrev cylinder (Ω : Set AsymptoticVector3) : Board := ⟨univ, Ω⟩

private theorem cyl_open (ho : OpenRep Ω) : IsOpen (cylinder Ω).dom :=
  isOpen_univ.prod ho.isOpen

variable (hs : s.OK Ω)
include hs

private theorem cyl_lamp : RegularOn (freeze s).L (cylinder Ω).dom :=
  hs.regL.liftRight

theorem hose_divT (ho : OpenRep Ω) : Hose Ω s.divT := by
  have hd : RegularOn (freeze s).density (cylinder Ω).dom :=
    (hs.regDensity ho).liftRight
  have h := Vie.duct_divT (cyl_open ho) hs.cyl_lamp hd
    (hd.inv (fun _ hp => (hs.density_pos hp.2).ne'))
  exact h.static (t := 0) trivial

theorem hose_watch (ho : OpenRep Ω) {W : AsymptoticVector3 → AsymptoticMatrix3} (hW : RegularOn W Ω) :
    Hose Ω (s.watch W) := by
  have h := Vie.duct_watch (cyl_open ho) hs.cyl_lamp hW.liftRight
  exact h.static (t := 0) trivial

theorem hose_watch_left (ho : OpenRep Ω)
    {z : AsymptoticVector3 → AsymptoticVector3} (hz : RegularOn z Ω) :
    Hose Ω (fun W => s.watch W z) := by
  have h := Vie.duct_watch_left (cyl_open ho) hs.cyl_lamp hz.liftRight
  exact h.static (t := 0) trivial

theorem hose_lead (ho : OpenRep Ω) {u : AsymptoticVector3 → AsymptoticVector3} (hu : RegularOn u Ω) :
    Hose Ω (s.lead u) :=
  canal_attack ho.isOpen hs.regL hu

end Shot.OK

/-! ## Estimates

`bid : d.Bid k R` to pay for each horizontal derivative by lowering
to grade k and charging R. The Lamp and density costs are P.
In watch we only need W and Lamp at grade k (only z differentiated).
-/

variable {d : Drum} {k : ℕ} {R P A B : ℝ}

omit [Scale] in
private theorem div_price :
    let t := R * (P * (A * P^2))
    P * (max t t) = R * P^4 * A := by
  simp only [max_self, show P^4 = P^2 * P * P by
    rw [pow_succ P 3, pow_succ P 2]]
  ac_rfl

omit [Scale] in
private theorem watch_price :
    let t := A * P^2 * (R * B)
    max t t = R * P^2 * A * B := by
  simp only [max_self]
  ac_rfl

namespace PlusTab

variable {J : Set Event} {w : Event}

private theorem horiz (h : PlusTab (d.box b) J w z B) (bid : d.Bid k R)
    {i : Fin 3} (hi : i ≠ 2) :
    PlusTab ((d.box b).level k) J w (partialSpace (asymptoticUnitVec i) z) (R * B) :=
  (h.charge (bid.box hi)).congr fun _ hx =>
    partialSpace_eq_dirDerivWithin (h.tab.reg.regAt (h.isOpen.mem_nhds hx)) _

theorem divT (hW : PlusTab (d.box b) J w W A) (bid : d.Bid k R)
    (hL : PlusTab (d.box b) J w g.L P)
    (hd : PlusTab (d.box b) J w g.density P)
    (hi : PlusTab (d.box b) J w g.density⁻¹ P) :
    PlusTab ((d.box b).level k) J w (g.divT W) (R * P^4 * A) := by
  have h := hW.matMul hL.fst.fst.adjugate.transpose
  have term i (e : i ≠ 2) := (hd.smul (h.col i)).horiz bid e
  rw [← div_price]
  exact (hi.level bid.level).smul ((term 0 (by decide)).add (term 1 (by decide)))

theorem watch (hz : PlusTab (d.box b) J w z B) (bid : d.Bid k R)
    (hW : PlusTab ((d.box b).level k) J w W A)
    (hL : PlusTab ((d.box b).level k) J w g.L P) :
    PlusTab ((d.box b).level k) J w (g.watch W z) (R * P^2 * A * B) := by
  have h := hW.matMul hL.fst.fst.adjugate.transpose
  have term i (e : i ≠ 2) := (h.col i).dot (hz.horiz bid e)
  rw [← watch_price]
  exact (term 0 (by decide)).add (term 1 (by decide))

end PlusTab

namespace PairTab

variable {δ : ℝ} {g' : Vie} {W' : FieldOn AsymptoticMatrix3} {z' : FieldOn AsymptoticVector3}

private theorem horiz (h : PairTab (d.box b) z z' δ B) (ho : IsOpen b.dom)
    (bid : d.Bid k R) {i : Fin 3} (hi : i ≠ 2) :
    PairTab ((d.box b).level k) (partialSpace (asymptoticUnitVec i) z)
      (partialSpace (asymptoticUnitVec i) z') δ (R * B) :=
  (h.charge ho (bid.box hi)).congr ho
    (fun _ hx => partialSpace_eq_dirDerivWithin (h.left.reg.regAt (ho.mem_nhds hx)) _)
    (fun _ hx => partialSpace_eq_dirDerivWithin (h.right.reg.regAt (ho.mem_nhds hx)) _)

theorem divT (hW : PairTab (d.box b) W W' δ A) (ho : IsOpen b.dom) (bid : d.Bid k R)
    (hL : PairTab (d.box b) g.L g'.L δ P)
    (hd : PairTab (d.box b) g.density g'.density δ P)
    (hi : PairTab (d.box b) g.density⁻¹ g'.density⁻¹ δ P) :
    PairTab ((d.box b).level k) (g.divT W) (g'.divT W') δ (R * P^4 * A) := by
  have h := hW.matMul hL.fst.fst.adjugate.transpose
  have term i (e : i ≠ 2) := (hd.smul (h.col i)).horiz ho bid e
  rw [← div_price]
  exact (hi.restrict (.level bid.level)).smul ((term 0 (by decide)).add (term 1 (by decide)))

theorem watch (hz : PairTab (d.box b) z z' δ B) (ho : IsOpen b.dom) (bid : d.Bid k R)
    (hW : PairTab ((d.box b).level k) W W' δ A)
    (hL : PairTab ((d.box b).level k) g.L g'.L δ P) :
    PairTab ((d.box b).level k) (g.watch W z) (g'.watch W' z') δ (R * P^2 * A * B) := by
  have h := hW.matMul hL.fst.fst.adjugate.transpose
  have term i (e : i ≠ 2) := (h.col i).dot (hz.horiz ho bid e)
  rw [← watch_price]
  exact (term 0 (by decide)).add (term 1 (by decide))

end PairTab

theorem Tab.divT (hW : Tab (d.box b) W A) (ho : IsOpen b.dom) (bid : d.Bid k R)
    (hL : Tab (d.box b) g.L P)
    (hd : Tab (d.box b) g.density P)
    (hi : Tab (d.box b) g.density⁻¹ P) :
    Tab ((d.box b).level k) (g.divT W) (R * P^4 * A) :=
  ((PairTab.same le_rfl hW).divT ho bid (.same le_rfl hL) (.same le_rfl hd) (.same le_rfl hi)).left

theorem Tab.watch (hz : Tab (d.box b) z B) (ho : IsOpen b.dom) (bid : d.Bid k R)
    (hW : Tab ((d.box b).level k) W A)
    (hL : Tab ((d.box b).level k) g.L P) :
    Tab ((d.box b).level k) (g.watch W z) (R * P^2 * A * B) :=
  ((PairTab.same le_rfl hz).watch ho bid (.same le_rfl hW) (.same le_rfl hL)).left

end

/-!
## Splitting a passive response
-/

/-- Vorticity force. -/
def Vie.eddy (g : Vie) (f : FieldOn AsymptoticVector3) (p : Event) := g.B p *ᵥ f p

lemma Vie.force_eq (g : Vie) (v W) : g.force v W = g.eddy v - g.divT W := rfl

variable {b : Board} {g : Vie} {f : FieldOn AsymptoticVector3}

lemma Board.Holds.eddy {K} (h : b.Holds K g.B) (f) :
    b.Holds K (g.eddy f) :=
  .of_zero fun _ hp n => by rw [Vie.eddy, h.zero_at hp n, Matrix.zero_mulVec]

lemma Vie.OK.reg_eddy (h : g.OK b) (r : RegularOn f b.dom) :
    RegularOn (g.eddy f) b.dom :=
  h.regB.mulVec r

variable [Params]

/-- Passive response to the vorticity force. -/
def Vie.swirl (g : Vie) (x : FieldOn AsymptoticVector3) := g.L.passive start (g.eddy x)

/-- Passive response to reduced stress (before the minus sign). -/
def Vie.kick (g : Vie) (W : FieldOn AsymptoticMatrix3) := g.L.passive start (g.divT W)

lemma Vie.OK.force_split (h : g.OK b) (hb : b.OK) (s : start ∈ b.U)
    (hf : RegularOn f b.dom) {W} (hw : RegularOn W b.dom) :
    EqOn (g.L.passive start (g.force f W)) (g.swirl f - g.kick W) b.dom := by
  rw [Vie.force_eq]
  exact (Performs.passive.natural hb s h.regL).sub (h.reg_eddy hf)
    ((h.duct_divT hb).reg hw)

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
