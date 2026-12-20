module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Lift
public import OAI.NumberTheory.BSD.C07.Pair.Rooting.API
import OAI.NumberTheory.BSD.C07.Pair.Rooting.Unary
import OAI.NumberTheory.BSD.C07.Pair.Plus.Cap
import OAI.NumberTheory.BSD.C07.Pair.Mass

/-!
# Shading a root by a cone

For a coupled system in two variables (one each), at a Point and
with a Rooting on the vertical side, construct a Lex cut evaluating to
the root cylinder optionally intersected (dually) with a diagonal cone.
This works throughout the cone's legal range. Gives both goodness and
the length formula.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OrderDual OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07

public class ShadeAPI [RFClosed] [AmbientAPI] [LexRedAPI] : Prop where
  shade {S : ArithSys} {E G : Geo} {cv ch : Color} {κ : Type} [Finite κ] {y : Axis}
    {Z J : Scope} {C : Coupled S E G cv ch κ Unit {y} Z J} (h : C.Valid)
    {P : S.A.Point} {a : κ → ℚ} {i : κ} {F : RootFamily C.pkt P C.B C.w}
    (hp : P.Good (S.goodEnv G).place) (ha : C.view.Fit a)
    (hi : i ∈ Set.range C.view.e) (hf : C.marks.Rooting P C.B C.w i a F)
    (τ : Dyad) (l : ℝ) (e : Option ℝ) :
    ∃ X : (C.F.red P).Cut, ∀ {b : κ → ℚ} {c : Unit → ℚ} (hb : C.Fit b c),
      (∀ t, e = some t → C.B.band.upper ≤ l ∧ t ≤ C.cap b c i ()) →
      X.Good (C.wt b c) ∧
      toDual (X.eval (C.wt b c)) =
        (h.splitAt P hb).hom.dmap
          (P.dbox (C.board b c).vert (C.board b c).horiz (F b) ⊤ ⊓
            e.elim ⊤ ((C.board b c).diagAt P (.axis i) () τ l)) ∧
      len (toDual (X.eval (C.wt b c))) =
        ((b i : ℝ) / a i * c ()) *
          ∫ z, e.elim (fun _ => 1) (diagFrac (b i) (c ()) l) z ∂(rootMass F a)

public section
alias Coupled.Valid.shade := ShadeAPI.shade
end

namespace Shade

variable [RFClosed] {S : ArithSys} {E G : Geo} {cv ch : Color} {κ : Type} [Finite κ]
  {y : Axis} {Z J : Scope} {C : Coupled S E G cv ch κ Unit {y} Z J}
  (h : C.Valid) {P : S.A.Point} {a b : κ → ℚ} {c : Unit → ℚ} {i : κ}
  {F : RootFamily C.pkt P C.B C.w}
  (hp : P.Good (S.goodEnv G).place) (ha : C.view.Fit a)
  (hi : i ∈ Set.range C.view.e) (hf : C.marks.Rooting P C.B C.w i a F)

include hi in
lemma axis (z) : C.view.e z = i := by
  obtain ⟨_,rfl⟩ := hi
  exact congrArg _ (Subsingleton.elim _ _)

include ha hi in
lemma live (hb : C.view.Fit b) : RootLive i a b := by
  refine ⟨fun j hj => ?_, hb.pos i⟩
  have ne : j ∉ Set.range C.view.e := by
    rintro ⟨z,rfl⟩
    exact hj (axis hi z)
  rw [ha.frozen j ne, hb.frozen j ne]

include h ha hi hf in
lemma reflects [AG.EncodeAPI] [AG.stage.GradeAPI] [MarkAPI] [VerticalAPI] :
    C.Reflects P F where
  step {_ _} hb hc {z} _ {_} _ := by
    rw [axis hi z]
    exact hf.coherent (live ha hi hb) (live ha hi hc) _
  basic {_ _} hb hc {z} _ he := by
    obtain ⟨_,_,_,hv⟩ := h.packet
    dsimp only
    rw [axis hi z] at he ⊢
    refine le_sup_of_le_left (hf.reflect hv.toBase h.marker ha.pos
      (h.view.uni.fits z.2) (live ha hi hb) (live ha hi hc)
      (by norm_num) he ?_ ?_ ((markZX_noBase E z).pow_left 2)).ge
    · rw [Axis.w_two]
      exact pow_mem_sections (markZ_mem ..) _
    · rw [Axis.w_two]
      exact markX_mem ..

abbrev legal (C : Coupled S E G cv ch κ Unit {y} Z J)
    (i : κ) (l : ℝ) (e : Option ℝ) (b : κ → ℚ) (c : Unit → ℚ) :=
  ∀ t, e = some t → C.B.band.upper ≤ l ∧ t ≤ C.cap b c i ()

abbrev value (C : Coupled S E G cv ch κ Unit {y} Z J)
    (a : κ → ℚ) (i : κ) (F : RootFamily C.pkt P C.B C.w)
    (l : ℝ) (e : Option ℝ) (b : κ → ℚ) (c : Unit → ℚ) :=
  ((b i : ℝ) / a i * c ()) *
    ∫ z, e.elim (fun _ => 1) (diagFrac (b i) (c ()) l) z ∂(rootMass F a)

section

include hp ha hi hf
variable [SlotAPI]

lemma affine (l : ℝ) (e : Option ℝ) :
    C.AffineOn C.Fit (value C a i F l e) := by
  have hmass := ((C.pkt.pre _).boxLaw_dspec hp C.B C.w).mass
    (hf.band (.refl (ha.pos i)))
  have := hmass.finite
  obtain ⟨k,r,s,eq⟩ := biaffine_integral_diagFrac (integrable_cont_box hmass.ae) l e
  have eval {b c} (hb : C.Fit b c) :
      value C a i F l e b c =
        ((b i : ℝ) * c () * k + (b i : ℝ) * r + (c () : ℝ) * s) / a i := by
    rw [← eq (hb.vert_pos i) (hb.horiz_pos ()), value, div_mul_eq_mul_div,
      div_mul_eq_mul_div]
  constructor
  · intro b c _ z
    rw [axis hi z]
    exact ⟨((c () : ℝ) * k + r) / a i, (c () : ℝ) * s / a i,
      fun _ hb _ => (eval hb).trans (by ring)⟩
  · rintro b c _ ⟨⟩
    exact ⟨((b i : ℝ) * k + s) / a i, (b i : ℝ) * r / a i,
      fun _ hb _ => (eval hb).trans (by ring)⟩

end

variable [AmbientAPI] [LexRedAPI]

abbrev target (i : κ) (F : RootFamily C.pkt P C.B C.w)
    (τ : Dyad) (l : ℝ) (e : Option ℝ) (hb : C.Fit b c) :=
  (h.splitAt P hb).hom.dmap
    (P.dbox (C.board b c).vert (C.board b c).horiz (F b) ⊤ ⊓
      e.elim ⊤ ((C.board b c).diagAt P (.axis i) () τ l))

variable [BoardAPI] {l t : ℝ}

include hp in
lemma diag [CoupledCutsAPI] (i : κ) (τ : Dyad) (hb : C.Fit b c)
    (hl : C.B.band.upper ≤ l) (ht : t ≤ C.cap b c i ()) :
    let X := C.F.specCut P (C.diag i () τ l t)
    X.Good (C.wt b c) ∧
    toDual (X.eval (C.wt b c)) =
      (h.splitAt P hb).hom.dmap ((C.board b c).diagAt P (.axis i) () τ l t) := by
  obtain ⟨m,_,_,hv⟩ := h.packet
  have hT : (C.board b c).Valid m := ⟨⟨_,_,hv⟩, pdDiag m hb.vert.pos, hb.horiz⟩
  have hd := (h.cuts hb).diag i () τ hl ht
  refine ⟨hd.redGood hp, ?_⟩
  rw [← hT.dspec_diag hp (m.column_axis i) () τ hl (by rwa [hb.crit])]
  exact (hd.red_dmap hp).symm

include hp ha hi hf
variable [RootRatioAPI] [SlotAPI]

lemma length (τ : Dyad) {e : Option ℝ} (hb : C.Fit b c) (he : legal C i l e b c) :
    len (target h i F τ l e hb) = value C a i F l e b c := by
  obtain ⟨_,_,_,hv⟩ := h.packet
  rw [target, Obj.Iso.len_dmap]
  exact hf.len_dleft_diag hv h.marker ha.pos hp (live ha hi hb.vert) hb.horiz τ l e he

variable [AG.EncodeAPI] [AG.stage.GradeAPI] [MarkAPI] [VerticalAPI]
  [CoupledLiftAPI] [CoupledCutsAPI]

lemma lift (τ : Dyad) (l : ℝ) (e : Option ℝ) :
    ∃ X : (C.F.red P).Cut, ∀ {b c} (hb : C.Fit b c), legal C i l e b c →
      X.Good (C.wt b c) ∧ toDual (X.eval (C.wt b c)) = target h i F τ l e hb := by
  have law := h.liftLaw P
  obtain ⟨X,hX⟩ := law.lift F (reflects h ha hi hf)
  have ev0 {b c} (hb : C.Fit b c) :
      toDual (X.eval (C.wt b c)) = target h i F τ l none hb := by
    rw [hX hb, target, Option.elim_none, inf_top_eq]
  have good0 {b c} : C.Fit b c → X.Good (C.wt b c) :=
    law.good h.fit_isTail X ((affine hp ha hi hf l none).congr
      (fun b c hb => by rw [ev0 hb, length h hp ha hi hf τ hb (by simp [legal])]))
  cases e with
  | none => exact ⟨X,fun hb _ => ⟨good0 hb, ev0 hb⟩⟩
  | some t =>
    let Y := C.F.specCut P (C.diag i () τ l t)
    refine ⟨X ⊔ Y, fun {b c} hb he => ?_⟩
    obtain ⟨hl,ht⟩ := he t rfl
    let p := fun b c => C.Fit b c ∧ t ≤ C.cap b c i ()
    have ev {b c} (hb : p b c) :
        toDual (X.eval (C.wt b c) ⊔ Y.eval (C.wt b c)) = target h i F τ l t hb.1 := by
      rw [toDual_sup, hX hb.1, (diag h hp i τ hb.1 hl hb.2).2]
      exact ((h.splitAt P hb.1).dmapIso.map_inf _ _).symm
    obtain ⟨hg,eq⟩ := law.sup (p := p) (hb.cap_isTail ht) (X₂ := Y)
      (fun hb => good0 hb.1) (fun hb => (diag h hp i τ hb.1 hl hb.2).1)
      (((affine hp ha hi hf l t).mono (fun _ _ hb => hb.1)).congr
        (fun b c hb => by
          rw [ev hb, length h hp ha hi hf τ hb.1 (by rintro _ ⟨⟩; exact ⟨hl,hb.2⟩)]))
      ⟨hb,ht⟩
    exact ⟨hg, by rw [eq]; exact ev ⟨hb,ht⟩⟩

end Shade

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.BoardAPI]
  [_root_.OAI.NumberTheory.BSD.C07.RootRatioAPI] [_root_.OAI.NumberTheory.BSD.SlotAPI]
  [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI] [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.MarkAPI] [_root_.OAI.NumberTheory.BSD.C07.VerticalAPI]
  [_root_.OAI.NumberTheory.BSD.C07.AmbientAPI] [_root_.OAI.NumberTheory.BSD.LexRedAPI]
  [_root_.OAI.NumberTheory.BSD.C07.CoupledLiftAPI]
  [_root_.OAI.NumberTheory.BSD.C07.CoupledCutsAPI]

public theorem shadeAPI : ShadeAPI where
  shade h _ _ _ _ hp ha hi hf τ l e := by
    obtain ⟨X,hX⟩ := Shade.lift h hp ha hi hf τ l e
    refine ⟨X,fun hb he => ?_⟩
    obtain ⟨hg,hev⟩ := hX hb he
    exact ⟨hg, hev, (congrArg len hev).trans (Shade.length h hp ha hi hf τ hb he)⟩

end OAI.NumberTheory.BSD.C07
