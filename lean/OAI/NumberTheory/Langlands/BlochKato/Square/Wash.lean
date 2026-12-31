module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Tint

/-!
# External pigment as a natural section
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]

variable (u : Pigment S)

theorem shear_wash (hc : Admit c) :
    shear hc (wash A u) = wash A u ⊓ shear hc ⊤ := by
  refine fronds_ext fun {P} i => ?_
  obtain ⟨_,_,j,s,k⟩ := hc.out i
  have h := image_tint (token_has u) s.hom s.ran (token_apart _ i.box) (token_apart _ j.box) (token_apart _ k)
  rw [s.ev_shear _ k _ i j,ev_inf,ev_shear_top,ev_wash,ev_wash, ← h,
    s.hom.rev_image_image (tint_has (token_has u) _),s.ker]

namespace Couple

variable (p : Couple P Q)

private theorem wash_line {b : Cut S} (hb : (Q.box A).Has b)
    (i : Inside b) (d : Apart P b) :
    (P.box A).corect (Q.box A) (ev (wash A u) p.left) b =
      (P.box A).corect (Q.box A) (ev (⊤ : Fronds A) p.left) b ⊔ tint (P.box A ⊗ᵥ Q.box A) (token u) := by
  have t := (((p.apart.boxP (A:=A) bs).prod d).symm.boxP (A:=A) bs)
  have h := mix_tint (token_has u) (P.box A).has_lo hb (P.bare_box A)
    (token_apart _ (p.left.box.prod p.left.box.lo)) (token_apart _ (p.right.box.prod i)) ((t.prod t.loK).symm)
  rw [ev_wash,ev_top, ← h,sup_of_le_right (tint_has (token_has _) _).1]

private theorem wash_flap (F) :
    flap A P Q (std (ev (wash A u) p.left)) (zTab A Q F).lo ≤
      flap A P Q (std (ev (⊤ : Fronds A) p.left)) (zTab A Q F).lo ⊔
      std (tint (P.box A ⊗ᵥ Q.box A) (token u)) := by
  have h (x : Fronds A) :=
    (zRep_hi_delta (A:=A) bs p.apart).inf ((zRep_zBox A P).corect (zRep_zBox A Q)
      (Cut.ZRep.std 2 (ev x p.left)) (zRep_zTab A Q F).lo)
  refine (h _).le ((h _).sup (Cut.ZRep.std ..)) (Filter.Eventually.of_forall fun j => ?_)
  have i : Inside (band A P Q j) :=
    (p.left.prod p.right).map (fun a => band A a.1 a.2 j) (fun g => (smul_band _ _ bs _ _).symm)
  have k := (p.right.map (fun Q => tab A Q F j) (fun g => (smul_tab _ bs ..).symm)).lo
  have m : (Q.box A).Has (tab A Q F j).lo := Q.has_kernel bs _
  rw [p.wash_line u m k (p.apart.kernelP bs _),ev_top]
  have a := token_apart u (p.left.box (A:=A))
  have b := token_apart u (p.right.box (A:=A))
  exact inf_tint (token_has u) (has_band bs p.apart j) ((P.box A).has_lo.corect m)
    ((a.tensorI b).prod ((token_apart _ i).prod (a.corectK b a.loK (token_apart _ k))))

private theorem shell_tint :
    tint (P.box A ⊗ᵥ Q.box A) (token u) ≤ p.shell (wash A u) ⊤ := by
  rw [shell,ev_top,p.wash_line u (Q.box A).has_lo p.right.box.lo (p.apart.boxP bs).loK]
  exact le_sup_right

theorem dance_wash : p.Dance (wash A u) ⊤ (wash A u) := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  have t : p.Dance (⊤ : Fronds A) ⊤ ⊤ := by rw [Dance,sew_top]; exact shell_low ..
  rw [h.dance] at t ⊢
  rw [shear_wash,shell,ev_inf]
  exact (h.src.wash_flap ..).trans (sup_le
    (t.trans (Cut.map_mono _ (Ivl.corect_mono _ _ le_sup_right le_rfl)))
    (Cut.map_mono _ ((h.src.shell_tint u).trans (Ivl.corect_mono _ _ le_sup_left le_rfl))))

end Couple

theorem Book.natural_wash (b : Book A) : b.reader.Natural (wash A u) :=
  b.action.natural _ (fun _ _ _ _ _ _ p => p.dance_wash u) (fun _ => shear_wash _ (b.ok _))

theorem Knob.turn_wash (k : Knob S) (v) (h : k.run (token u) = token v) :
    k.turn (wash A u) = wash A v := by
  refine fronds_ext fun {P} i => ?_
  have j : Inside (chip S) := Inside.fixed fun _ => by simp [chip]
  rw [k.ev_turn,ev_wash,ev_wash,tint,tint,
    ← Ivl.corect_lo_left _ (token_has u), ← Ivl.corect_lo_left _ (token_has v),
    k.corect i.box j,h,k.fixed i.box.lo]

end OAI.NumberTheory.Langlands.BlochKato.Square
