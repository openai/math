module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentLine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs

/-!
# Print patch estimates

Bounds, arc regularity and shift covariance of centered base geometry.
The chart change has linear estimates even in dirty variations. On
clean inputs get also the very accurate geometric estimates in
`Canon.Clean`.

For a local version of the estimates on the
chart change see Pencil.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

variable [Epoch]

class PrintKit : Prop where
  clean_nom (a : ℋ Bool) :
    Canon.Clean (nom a) 0 0
  regular (a : ℋ Bool) (i : ℋ ℤ) {l : ℋ LF} (hl : LFGood z 1.008 l) :
    Base.Regular (printBase a i l)
  close (a : ℋ Bool) (i : ℋ ℤ) {l : ℋ LF} (hl : LFGood z 1.008 l)
      {x : ℋ (X 4)} (hx : World x) :
    K.Bd (-1.008) ((printBase a i l).g x - (nom a).g x)
  zero : Ev (∀ a i, printBase a i 0 = nom a)
  plot (a : ℋ Bool) (i : ℋ ℤ) {l : ℋ (ℝ → LF)}
      (hl : ∀ t : ℋ ℝ, K.Bd 0 t → LFGood z 1.008 (l t)) (hp : lfView.Plot .arc l)
      {x : ℋ (X 4)} (hx : World x) :
    K.Plot .arc (fun t => (printBase a i (l t)).pack x)
  agrees (a : ℋ Bool) {τ : RefTime} {l l' : ℋ LF}
      (hl : LFGood z 1.008 l) (hl' : LFGood z 1.008 l')
      (he : τ.Agrees lfView l l') {i : ℋ ℤ} (hi : τ.has (mark i))
      {x : ℋ (X 4)} (hx : World x) :
    K.Negl ((printBase a i l).pack x - (printBase a (i + τ.epochs) l').pack x)
  -- Linear variations
  gain : K.Mag 10 printGain
  line {l : ℋ LF} (hl : PrintDir l) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    LFGood z 1.008 (printLine l t)
  line_plot {l : ℋ LF} (hl : PrintDir l) : lfView.Plot .arc (printLine l)
  coeff : Ev (∀ a i v x, printVar v (fun f => (printBase a i f).pack x) = (dPrint a i v).pack x)
  sized (a : ℋ Bool) (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) :
    Base.Sized (dPrint a i l) 0.001
  fix (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) : GFix.Sized (printFix i l) 0.001
  change_sym (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {x : ℋ (X 4)} (hx : World x) :
    K.Sym z 0.001 (printChange i l) x
  change_sync {τ : RefTime} {l l' : ℋ LF} (hl : PrintDir l) (hl' : PrintDir l')
      (he : τ.Agrees lfView l l') {i : ℋ ℤ} (hi : τ.has (mark i))
      {x : ℋ (X 4)} (hx : World x) :
    K.Negl (printChange i l x - printChange (i + τ.epochs) l' x)
  change_add (i : ℋ ℤ) {l l' : ℋ LF} (hl : PrintDir l) (hl' : PrintDir l')
      {x : ℋ (X 4)} (hx : World x) :
    Ev (printChange i (l + l') x = printChange i l x + printChange i l' x)
  change_smul (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l)
      {x : ℋ (X 4)} (hx : World x) :
    Ev (∀ r : ℝ, printChange i (r • l) x = r • printChange i l x)
  change_plot (i : ℋ ℤ) {l : ℋ (ℝ → LF)}
      (hl : ∀ t : ℋ ℝ, K.Bd 0 t → PrintDir (l t)) (hp : lfView.Plot .arc l)
      {x : ℋ (X 4)} (hx : World x) :
    K.Plot .arc (fun t => printChange i (l t) x)
  phys (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {x : ℋ (X 4)} (hx : World x) :
    K.Sym z 0.001 (dPhys i l) x
  canon (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {x : ℋ (X 4)} (hx : World x) :
    K.Sym z 0.001 (canonPhys i l) x
  metric_sym (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {x : ℋ (X 4)} (hx : World x) :
    K.Sym z 0.001 ((printFix i l).metric (nom false) (dPrint false i l)) x
  canon_eq (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {x : ℋ (X 4)} (hx : World x) :
    K.Negl (canonPhys i l x - printScale x •
      ER.tensor ((printFix i l).metric (nom false) (dPrint false i l)) x)
  -- Cleanliness
  clean_dir {h : ℋ ER.TenF} (hh : Clean h) : PrintDir (linLowLF h)
  clean (i : ℋ ℤ) {h : ℋ ER.TenF} (hh : Clean h) :
    Canon.Clean (nom false) (dPrint false i (linLowLF h)) (printFix i (linLowLF h))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
