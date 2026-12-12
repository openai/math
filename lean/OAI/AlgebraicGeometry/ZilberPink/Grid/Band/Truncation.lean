module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Wire
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RibbonGates

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

section
variable [M : World]

@[implicit_reducible] def rise (i : Ix) (J K : Band) : Hom (J.wire i) (K.wire i) :=
  ☆(DigitWindows.rise _ J K)
@[implicit_reducible] def fall (i : Ix) (J K : Band) : Hom (J.wire i) (K.wire i) :=
  ☆(DigitWindows.fall _ J K)

end

class DropKit (M : World) [Arith M] : Prop extends BandWireKit M where
  rise_self (i : Ix) (J : Band) : rise i J J = .id _
  fall_self (i : Ix) (J : Band) : fall i J J = .id _
  rise_inj (i : Ix) {J K : Band} : J.len ≤ K.len → (rise i J K).Inj
  fall_surj (i : Ix) {J K : Band} : K.len ≤ J.len → (fall i J K).Surj
  rise_comp (i : Ix) {J K L : Band} : J.len ≤ K.len → K.len ≤ L.len →
    (rise i K L).comp (rise i J K) = rise i J L
  fall_comp (i : Ix) {J K L : Band} : K.len ≤ J.len → L.len ≤ K.len →
    (fall i K L).comp (fall i J K) = fall i J L
  drop_ses (i : Ix) {J K L : Band} : J.len = K.len + L.len →
    Hom.SES (rise i K J) (fall i J L)
  drop_quad (i : Ix) {J K L H : Band} :
    K.len ≤ J.len → L.len ≤ K.len → J.len + L.len = H.len + K.len →
    Hom.Exact ((rise i H J).prod (fall i H L)) ((fall i J K).coprod (-rise i L K))

open DigitBand in
theorem DropKit.event : ∀ᵂ M, DropKit M := by
  eventually M =>
  refine' { toBandWireKit := ‡BandWireKit.event, .. }
  all_goals transfer
  · exact fun _ _ => DigitWindows.up_self _
  · exact fun _ _ => DigitWindows.down_self _
  · intros i J K h; exact Shorter.inj (fun _ => h)
  · intros i J K h; exact Shorter.surj (fun _ => h)
  · intros i J K L h g; exact Shorter.up_up (fun _ => g) (fun _ => h)
  · intros i J K L h g; exact Shorter.down_down (fun _ => h) (fun _ => g)
  · intros i J K L h
    have p : (J.all (i.α × Bool)).Widths (L.all _) (K.all _) :=
      fun _ => h.trans (Nat.add_comm ..)
    exact ⟨p.hi.inj, p.exact, p.lo.surj⟩
  · intros i J K L H h g e; exact Quad.exact ⟨fun _ => h,fun _ => g,fun _ => e⟩

export DropKit (
  rise_self fall_self rise_inj fall_surj rise_comp fall_comp drop_ses drop_quad)

attribute [simp] rise_self fall_self

variable [M : World] [Arith M] [DropKit M] (i : Ix) {J K L H : Band}

theorem drop_square (h : K.len ≤ J.len) (g : L.len ≤ K.len)
    (e : J.len + L.len = H.len + K.len) :
    Hom.Square (fall i J K) (rise i L K) (rise i H J) (fall i H L) :=
  Hom.square_iff.mpr (drop_quad i h g e)

theorem rise_eq_fall (h : J.len = K.len) : rise i J K = fall i J K := by
  have p := drop_square i h.ge h.le (H:=J) (by rw [h])
  rw [rise_self,fall_self] at p
  ext x
  exact ((p _ _).mpr ⟨x,by simp⟩).symm

theorem rise_bij (h : J.len = K.len) : (rise i J K).Bij :=
  ⟨rise_inj i h.le,by rw [rise_eq_fall i h]; exact fall_surj i h.ge⟩

theorem fall_bij (h : J.len = K.len) : (fall i J K).Bij :=
  rise_eq_fall i h ▸ rise_bij i h

theorem Split.ses (h : J.Split K L) :
    Hom.SES (rise i K J) (fall i J L) :=
  drop_ses i h.len

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
