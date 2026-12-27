module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Draught
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Through
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.Sandwich

/-!
# The stage-independent fare and bounded Lie-wire tilt
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Tilt

open Probe Rec Landing Local Parity Adic

variable {P : Probe.{0}} [P.Saturated] {p : Nat.Primes}
  {D : Type*} [Category D] [Preadditive D]
  {K : Keel P.RAb D p} {R : Stack D}
  {H : CochainComplex P.RAb ℤ} {U : ∀ i, Slot p (H.X i)}
  {r : Reactor R} {a l : ℝ}
  {I : Type} [Finite I] {T : P.RAb}

variable (w : Wharf H U (r.image K.rev) a l) (z : I → (T ⟶ (R.image K.rev).J)) (s : ℝ)

abbrev money :=
  pad ((R.image K.rev).slot s).sum (w.lat s) (biproduct.desc (shoe (R.image K.rev) s z))

def amount : ℝ := altSum p (money w z s) (plate w.ref s)

structure Treasury : Prop extends Caution w where
  ref_rapid {s : ℝ} (ls : l ≤ s) : Rapid p (w.ref s)
  spun : Spun p z
  hilt : Hilt K (X := R.J) (imageSubobject (biproduct.desc z))
  band : Band K

variable {w z s}
variable (h : Treasury w z)

namespace Treasury
include h

lemma neighbors (ls : l ≤ s) : Neighbors p (money w z s) (plate w.ref s) :=
  let g := h.spun.shoe s
  neighbors_split (h.ref_rapid ls) g.adm g.mono g.span
    ((h.bed ls).close.trans (h.close_slipper (w.al.trans ls)).symm)

lemma amount_eq (ls : l ≤ s) : amount w z s = amount w z l := by
  let S := R.image K.rev
  refine padded_through (h.neighbors le_rfl) (h.neighbors ls)
    (fun i => ⟨mono_of_mono_fac (S.slide_ret ls i),
     w.ref_pull w.al ls i, w.lat_pull ls i, w.shadow le_rfl ls i⟩) ?_ ?_
  · rw [← isIso_comp_left_iff (S.foot l).hom, S.foot_slide]
    infer_instance
  · rw [desc_post]
    simp [S, shoe, Stack.foot_slide]
    rfl

section
omit [P.Saturated]

omit h in
private lemma extend_cost {X : ℤ → P.RAb} {U V : ∀ i, Subobject (X i)}
    {u v : Subobject (X 0)} (t : Touch p u v)
    (c : Lighter p bill U V) :
    Lighter p bill (Function.update U 0 u) (Function.update V 0 v) := by
  obtain ⟨k, e⟩ := t
  have b : Bound.Big bill (fun _ n => scale p n u ≤ v) :=
    .of_poly (a := fun _ => k) (.const ..) fun _ n hn =>
      (scale_anti _ (Int.ofNat_le.mpr hn) _).trans e
  refine b.join c.big fun i n hi hn => ?_
  by_cases x : i = 0
  · subst i
    simpa using hi
  · simpa [x] using hn

lemma close_money (ls : l ≤ s) : Close p bill (money w z s) (plate w.ref s) := by
  refine Close.trans ?_ (h.close_plate (w.al.trans ls)).symm
  have e := h.hilt.move h.band (R.foot s).hom
  rw [show K.rev.map (R.foot s).hom = _ from congrArg Iso.hom (R.map_foot K.rev s)] at e
  erw [← image_comp, desc_post] at e
  let B := K.wt ((R.slot s).term 0)
  have t : Close p bill (money w z s) (Function.update (K.bunk R s) 0 B) :=
    ⟨extend_cost e.1 (h.upper ls), extend_cost e.2 (h.lower ls)⟩
  simpa [Keel.bunk, Keel.wtVec, B] using t

/-- Allow room for the Lie columns, on enlarging the reference lattice. -/
lemma admit_columns (ls : l ≤ s) :
    ∃ k : ℕ, imageSubobject (biproduct.desc z ≫ (r.image K.rev).zeta s) ≤
      scale p (-k) (plate w.ref s 1) := by
  obtain ⟨d, -, hd⟩ := (h.close_plate (w.al.trans ls)).2.big.choose_poly
  obtain ⟨k, hk⟩ := ((h.hilt.1.push _).trans (h.band (r.zeta s))).trans
    (show Touch p _ (plate w.ref s 1) from ⟨_, hd 1⟩)
  exact ⟨k, by rw [image_comp, ← scale_nat_gc]; exact hk⟩

end
open P3.Vol

lemma braced_block : Braced p (block I T) := by
  have ls := le_refl l
  have g := (h.close_money ls).trans (h.close_plate w.al)
  have r := (h.neighbors ls).left
  have b : Braced p (money w z l 0 : P.RAb) :=
    ⟨.of_red (g.symm.complete 0 (K.tf _) (K.complete _)) (r.adm 0).finite_cokernel,
      .of_tf (r.tf 0)⟩
  have := (h.spun.shoe l).mono
  rw [money, pad, Function.update_self, imageSubobject_mono] at b
  exact b.iso (underlyingIso _)

lemma pc (ls : l ≤ s) (i : ℤ) : PCompact p (w.lat s i : P.RAb) := by
  refine .of_red ((h.bed ls).complete _) ?_
  by_cases z₀ : i = 0
  · subst i
    refine .of_isZero ((Red.functor p).map_isZero ?_)
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (w.lat s 0).arrow, zero_comp, id_comp, (h.bed ls).blank]
    simp
  · rw [show w.lat s i = money w z s i from (Function.update_of_ne z₀ ..).symm]
    exact ((h.neighbors ls).left.adm i).finite_cokernel

end Treasury

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
