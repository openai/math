module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.ResinGoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.Opening
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Resin.ResinRow

/-!
# Resin

At the hot inputs in
`Hit`, given a lease, use its isomorphism
identifying the observed row with the image of the row
assembled on the joint batch.

* That row is bright after going up to observation coefficients:
  we transfer the joint generation property to that metal's heart
  (`bright_map`, via `carry_assembly`).
* A raw arrow between seeds with matching word and width
  gives a tape between joint batches.
  Again thanks to positivity we're in range of recipe laws.
  Thus that tape, since matching labels even yearwise,
  acts on assembled rows (`acts`).
  The source component of this morphism indeed stands for
  the raw action after observation. This uses the lease
  clause on sources and a naturality of the cube tape
  (`cube_square`, `Freight.cube_v`); eligibility for
  composition of meal maps comes from the joint and slot
  calculations (`Market`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Resin

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine Stereo DG Cache Pane

section

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
  {t : Twin} {m : L.Records} {h : Perch x U t.fx t.fy m}
  {M : Type}
  {c : Trolley h M} {σ : Tide.Strait t} {fee : Qty → M → ℝ}
  {v w : h.seed} {q : h.tY.Packet} {p : h.tX.Packet}
  {b : x.Buttons} {s : ℕ → ℕ}

local notation "pay" => mealMap U (x.lamp m)

private abbrev tape (c : Trolley h M) (v w : h.seed) (p : h.tX.Packet) (q : h.tY.Packet)
    (f : Shoot (x.machine m) v.grain w.grain) :
    Tape (x.machine m) (c.joint v p q) (c.joint w p q) :=
  Freight.dyn true (c.wy q)
    ((f.tape.wl h.billX.stamp.batch).wr p.val.box)

open scoped Ac in
private theorem cube_square (k : Market b s σ c)
    (hv : c.HotX v p) (hw : c.HotX w p) (hq : c.HotY q)
    (bw : c.HereX w q)
    (f : Shoot (x.machine m) v.grain w.grain) :
    pay (c.cubeX v p q) ≫ₐ pay (tape c v w p q f) =
      pay (lace h p (Freight.haul (c.wy q) f)) ≫ₐ pay (c.cubeX w p q) := by
  rw [← mealMap_seq, ← mealMap_seq]
  · exact congrArg pay (Freight.cube_v true f _ _ _)
  · exact k.staffX.fits
      (k.staffX.stack_wave k.staffX.canon bw p.ok.toParcel (k.left hw).1.1)
  · exact k.staff.fits (k.wave hv hq)

variable [GeneralizedBooleanAlgebra M]

private theorem acts (d : Fiscal σ c fee) (fr : Free σ c fee)
    (hv : c.HotX v p) (hw : c.HotX w p) (hq : c.HotY q)
    (ew : v.grain.w = w.grain.w) (ed : v.grain.width = w.grain.width)
    (f : Tape (x.machine m) (c.joint v p q) (c.joint w p q)) :
    ∃ g : prize c v p q ⟶ prize c w p q, g.src = pay f := by
  have pv := d.purse v p q hv hq
  have pw := d.purse w p q hw hq
  have label : c.label v p q = c.label w p q := by rw [Trolley.label, Trolley.label, ed]
  have y : v.grain.year = w.grain.year := by
    funext i
    unfold Grain.year
    rw [ew]
  have tm : turn c v p q = turn c w p q := by rw [turn, turn, y]
  have hker (i : M) : (pay f).push (slice c v p q i) ≤ slice c w p q i :=
    fr.sends pv.wide pv.swell pw.wide pw.swell label.le
      (tm ▸ Filter.Eventually.of_forall (fun _ => le_rfl)) f i
  let := d.complete
  exact ⟨⟨pay f, _, pv.funds.comm pw.funds hker⟩,rfl⟩

-- To save on defeq in specializing `carriage` (many projections).
set_option backward.isDefEq.lazyProjDelta false in
private theorem clears (k : Market b s σ c) (fr : Free σ c fee)
    (d : Fiscal σ c fee) :
    Holds c := by
  intro q hq D hd e p
  constructor
  · intro v R hv a
    obtain ⟨_,j⟩ := a.earns p hv
    obtain ⟨i,-⟩ := j D hd e
    let := d.complete
    exact bright_iso i (bright_map hd (d.purse _ _ _ hv hq).funds)
  · intro v w R S hv hw a b' la lb f ew ed
    obtain ⟨_,j⟩ := a.earns p hv
    obtain ⟨i,hi⟩ := j D hd e
    obtain ⟨_,j'⟩ := b'.earns p hw
    obtain ⟨i',hi'⟩ := j' D hd e
    obtain ⟨g,hg⟩ := acts d fr hv hw hq ew ed (tape c v w p q f)
    let E := Stand.see h.ex U t.fx m D p
    exact carriage D.up (E.mapIso a.iso) (E.mapIso b'.iso) i i' g hi hi'
      (hg.symm ▸ cube_square k hv hw hq b'.here f)

end

public theorem activation [Cache.PlusLaw] : ResinLaw where
  holds k lm := by
    obtain ⟨fee, fr, -⟩ := k.live
    exact clears (Cache.PlusLaw.opens k lm _).market fr
      ((Cache.PlusLaw.opens k lm _).fiscal fr)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Resin
