module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.KiteGem

/-!
# Issuing special caps

Applying to tagged sparks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter NumberField MeasureTheory
open Real (log exp)
open scoped Topology RealInnerProductSpace Classical

set_option autoImplicit false

namespace Literal

open Ridge

variable [VerticalSystem] {V : Venue}

section
variable {I X : Type} [Finite X] [Nonempty X] [Fintype I]

def Approved (g : Gem V I X) : Prop :=
  ∀ (ap : Apt V.N) (p : Kite.Slots), g.kite.Cleared g.hood p {V with ap} g.fee

variable [SaveAPI] {g : Gem V I X}

lemma Approved.funded (h : Approved g) : Funded g.file :=
  g.funded (h g.ap)

/-- Ignition right at zero, for a special in designated cone. -/
lemma Approved.ignite (h : Approved g) (T : Teller V) (C : Cone) (r' : Lengths)
    (acc : T.P g.file)
    (ap : g.ap = V.ap) (hood : g.hood = C.hood r') :
    ∃ (A : Stack V X) (e : ℝ), Purse T A {⟨hub g.o,sparkCode X,e⟩} g.fee ∧
      g.kite.gain (C.hood r') ≤ e ∧
      (∀ w : View V, w.Typed (focus A 0) g.o C (sparkCode X)) ∧
      ∀ i (w : View V), w.Tag (focus A 0) g.P g.o (g.band i).a (g.band i).b 1 (g.y i) := by
  obtain ⟨A,r,e,j,b,t,rest⟩ := g.fired C r' ap hood (h V.ap _)
  have gen : Generated T.P g.file := .special _ acc
  let x := Load.one T g.bundle gen
  let p : Past x 3 :=
    ⟨fun _ _ => Fin.val,fun _ _ _ _ => id,fun _ _ c => c.isLt⟩
  have k : p.Complete := by
    intro ρ hρ
    have m : StrictMono (fun c : Fin 3 => ρ ⟨(),c⟩) :=
      fun _ _ u => hρ _ _ (.earlier _ u)
    exact ⟨0,fun _ _ => m.lt_iff_lt.symm⟩
  exact ⟨A,e,Purse.direct
    ⟨Root.made_zero p j (b.cost (le_add_of_nonneg_right
      (sub_nonneg.mpr (T.h_phi (u:=g.bundle) gen)))),k⟩ t
    (Usable.empty.cons ⟨TailClock.zero,(Root.one_code ..).ge⟩),rest⟩

end


lemma spark_approved [SaveAPI] (h : Hilt V) (B : Band) {N : ℕ} (hn : 0 < N) :
    letI := h.P.toGrid.die_nonempty hn
    Approved (h.spark B N) := by
  let g := h.P.toGrid
  let W : Unit → ℝ := fun _ => log N + spread g
  let := g.die_nonempty hn
  have sm : (h.spark B N).kite.Small W :=
    ⟨fun _ => add_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (spread_nonneg g),
      fun _ x σ => die_small g hn x (σ.comp h.P.color.toAlgHom.toRingHom)⟩
  intro ap p
  refine ⟨0,_,le_rfl,(h.spark B N).kite.fee sm,.inl rfl,?_⟩
  simp [Kite.levy,Kite.smallFee,Hilt.spark]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  dsimp only [W,g,Band.breadth,Gem.kite,seedFee]
  linear_combination mul_nonneg (one_div_nonneg.mpr B.hb.le) (spread_nonneg h.P.toGrid)

end Literal

namespace Desk

open Ridge

variable [VerticalSystem] [SaveAPI] {V : Venue}

/-- Aperture-weighted spark on a die alphabet. -/
lemma Teller.seed (T : Teller V) (P : Palette) (o : Pole)
    (land : P.F ∈ V.fields) (acc : T.Access P) (C : Cone)
    (B : Band) {N : ℕ} (hn : 0 < N) :
    ∃ Y, (Leaf.mk P o C 1 B.a B.b N).Has T Y ∧
      P.d * log N - B.toll ≤ Y.entropy ∧
      Y.height ≤ B.breadth * log N + seedFee P.toGrid / B.a := by
  let g := P.toGrid
  let x : g.Die N → 𝓞 P.F := Subtype.val
  let := g.die_nonempty hn
  obtain ⟨r',h⟩ := acc.spark land o C B N hn
  let f : Hilt V := ⟨V.ap,o,C.hood r',P,land⟩
  obtain ⟨A,e,h,he,ty,tg⟩ := (spark_approved f B hn).ignite T C r' h rfl rfl
  have hx : sparkCode _ = info x :=
    le_antisymm ((info_le ..).mpr (fun _ _ => Subtype.ext))
      ((info_le ..).mpr (fun _ _ => congrArg x))
  rw [hx] at h ty
  let r := Leaf.mk P o C 1 B.a B.b N
  have hx : r.Writes (focus A 0) x :=
    ⟨(g.die_base N).box,ty,tg ()⟩
  obtain ⟨hy,cost⟩ := Leaf.earned h (hx.on e)
  refine ⟨_,hy,?_,?_⟩
  · apply (le_div_iff₀' C.arch_pos).mpr
    rwa [Kite.gain,Kite.loss,C.hood_arch,g.die_log,Fintype.sum_unique,← mul_sub] at he
  · apply le_of_mul_le_mul_right _ C.arch_pos
    rw [mul_comm (_ + _)]
    rw [Nat.cast_one,one_mul] at cost
    apply cost.trans
    simp [Hilt.spark,f,Band.breadth,C.hood_arch]


lemma Teller.init (T : Teller V) (P : Palette) (o : Pole)
    (land : P.F ∈ V.fields) (acc : T.Access P)
    {C : ℝ} (h : seedFee P.toGrid ≤ C) {l a b : ℝ} {N : ℕ}
    (hv : Valid l (2*l) 1 a b N) :
    ∃ Y, T.pack P o l (2*l) 1 a b N Y ∧
      P.d * log N - log (b/a) ≤ Y.entropy ∧
      Y.height ≤ (1/a - 1/b) * log N + C/a := by
  obtain ⟨_,hy,h₁,h₂⟩ := T.seed P o land acc ⟨l,2*l,hv.sector⟩ ⟨a,b,hv.start,hv.band⟩ hv.side
  exact ⟨_,fun _ => hy,h₁,h₂.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right h hv.start.le))⟩



end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
