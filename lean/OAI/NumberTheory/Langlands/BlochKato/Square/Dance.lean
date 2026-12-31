module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Movement

/-!
# On-seam assay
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
variable {u v : Width} {x y z : Fronds A}

namespace Couple

variable (p : Couple P Q)

def shell (x y : Fronds A) :=
  (P.box A).corect (Q.box A) (ev x p.left) (ev y p.right)

theorem shell_has (x y : Fronds A) : (P.box A ⊗ᵥ Q.box A).Has (p.shell x y) :=
  (ev_has ..).corect (ev_has ..)

theorem std_shell (x y : Fronds A) :
    std (p.shell x y) = (zBox A P).corect (zBox A Q)
      (std (ev x p.left)) (std (ev y p.right)) := Cut.map_corect ..

theorem shell_low (x y : Fronds A) : (delta A P Q).lo ≤ std (p.shell x y) := by
  rw [std_shell]
  exact (((ev_has ..).map _).corect ((ev_has ..).map _)).1

/-- The product of two inputs lies under the target (section orientation). -/
def Dance (x y z : Fronds A) := p.sew z ≤ std (p.shell x y)

theorem dance_flap : p.Dance x y z ↔
    p.sew z ≤ flap A P Q (std (ev x p.left)) (std (ev y p.right)) := by
  rw [Dance,std_shell,flap,le_inf_iff,and_iff_right (p.sew_has _).2]

theorem dance_flip : p.Dance x y z ↔ p.flip.Dance y x z := by
  rw [dance_flap,dance_flap,sew_flip,flap_comm]

theorem dance_mono {s t r : Fronds A} (hx : s P.w ≤ x P.w) (hy : t Q.w ≤ y Q.w)
    (hz : z (P.w+Q.w) ≤ r (P.w+Q.w)) (h : p.Dance x y z) : p.Dance s t r :=
  le_trans ((p.sew_le ..).mpr hz) (le_trans h (Cut.map_mono _ (Ivl.corect_mono _ _
    ((ev_le ..).mpr hx) ((ev_le ..).mpr hy))))

theorem dance_inf {κ : Type} {z : κ → Fronds A} (h : ∀ i, p.Dance x y (z i)) :
    p.Dance x y (⨅ i, z i) :=
  p.sew_iInf_le (p.shell_low ..) h

theorem dance_bot (hx : x P.w = ⊥) : p.Dance x y z := by
  have e : ev x p.left = (P.box A).hi := (ev_inj x ⊥ _).mpr hx
  rw [Dance,std_shell,e]
  change _ ≤ (zBox A P).corect _ (zBox A P).hi _
  rw [Ivl.corect_hi_left _ ((ev_has ..).map _)]
  exact (p.sew_has z).2.trans (has_delta ..).2


theorem dance_sup {s : Fronds A} (h : p.Dance x y z) (k : p.Dance s y z)
    (d : Apart x y) (d' : Apart s y) : p.Dance (x ⊔ s) y z := by
  have u : Apart P (Q.box A,ev y p.right) :=
    (p.apart.boxP bs).prod (p.flip.apart_ev y).symm
  have v {x : Fronds A} (d : Apart x y) : Apart (ev x p.left) (Q.box A,ev y p.right) :=
    ((p.apart_ev x).boxP bs).prod (ev_ev_apart d p.apart ..)
  rw [Dance,std,shell,ev_sup,Ivl.corect_inf_left (ev_has ..) (ev_has ..) (ev_has ..)
    (Q.bare_box A) ((u.symm.boxP bs).prod ((v d).symm.prod (v d').symm)),Cut.map_inf]
  exact le_inf h k

theorem prize_le (h : p.Dance x ⊤ z) (e : weight F = Q.w) :
    shear (.tickets F) x (P.w+Q.w) ≤ z (P.w+Q.w) :=
  (p.prize _ _ e).mp (le_trans ((p.dance_flap).mp h)
    (inf_le_inf_left _ (Ivl.corect_mono _ _ le_rfl tab_lo_has.1)))

end Couple

theorem Tow.dance_pre (s : Tow Q c P R a) (hc : Admit c) :
    s.src.Dance (shear hc x) y (shear hc z) ↔ s.dst.Dance x y z := by
  rw [Couple.dance_flap,Couple.dance_flap,s.ev_shear _ s.inner _ _ s.dst.left, ← std_pre]
  exact s.move hc _ ((ev_has ..).map _) ((ev_has ..).map _)
    (s.src.flip.apart_ev y).symm.std (s.dst.flip.apart_ev y).symm.std
    (ev_apart s.inner s.fresh y _).std (s.dst.apart_ev x).symm.std.symm

/-- Rebase along the guide. -/
theorem Guide.dance (h : Guide Q A F P R a) :
    h.dst.Dance x y z ↔
      flap A P Q (std (ev z h.src.left)) (zTab A Q F).lo ≤
        std (h.src.shell (shear (.tickets F) x) y) := by
  rw [Couple.dance_flap,
    ← pre_le h.epic (h.dst.sew_has _) (has_flap ((ev_has ..).map _) ((ev_has ..).map _)),
    h.pre_sew,h.row.pre_flap ((ev_has ..).map _) ((ev_has ..).map _)
      (h.src.flip.apart_ev y).symm.std (h.dst.flip.apart_ev y).symm.std
      (ev_apart h.inner h.fresh y _).std (h.dst.apart_ev x).symm.std.symm,
    Couple.std_shell,h.ev_shear _ h.inner x _ h.dst.left,std_pre]
  exact le_inf_iff.trans (and_iff_right inf_le_left)


namespace Couple

variable (p : Couple P Q) (k : Knob S)

private theorem run_inf (a b : Cut S) : k.run (a ⊓ b) = k.run a ⊓ k.run b := by
  have l := (k.le _ _).mpr (inf_le_left (a := a) (b := b))
  apply eq_of_le_of_rk_ge (le_inf l ((k.le _ _).mpr inf_le_right))
  have e := k.run_gap a (a ⊓ b)
  rw [Cut.gap_of_ge l,Cut.gap_of_ge inf_le_left, ← Cut.gap_def,
    ← k.run_gap a b,Cut.gap_def, sub_right_inj] at e
  exact e.symm.le

theorem run_shell (x y : Fronds A) :
    k.run (p.shell x y) = p.shell (k.turn x) (k.turn y) :=
  k.corect p.left.box p.right.box ..

private def veilCut (F : Packets G ι) (x : Fronds A) (j) :=
  band A P Q j ⊓ (P.box A).corect (Q.box A) (ev x p.left) (tab A Q F j).lo

private theorem run_veilCut (F) (x : Fronds A) (j) :
    k.run (veilCut p F x j) = veilCut p F (k.turn x) j := by
  have i : Inside (band A P Q j) :=
    (p.left.prod p.right).map (fun a => band A a.1 a.2 j) (fun g => (smul_band _ _ bs _ _).symm)
  have u : Inside (tab A Q F j) :=
    p.right.map (fun Q => tab A Q F j) (fun g => (smul_tab _ bs ..).symm)
  unfold veilCut
  rw [run_inf,k.fixed i,k.corect p.left.box p.right.box,k.fixed u.lo,k.ev_turn]


private theorem gap_veilCut (F) (x y z : Fronds A) :
    (flap A P Q (std (ev z p.left)) (zTab A Q F).lo).gap (std (p.shell x y)) =
      ZRank.cls 2 (fun j => (veilCut p F z j).gap (p.shell x y)) :=
  ((zRep_hi_delta bs p.apart).inf ((zRep_zBox A P).corect (zRep_zBox A Q)
    (Cut.ZRep.std ..) (zRep_zTab ..).lo)).gap (Cut.ZRep.std ..)

theorem dance_turn : p.Dance (k.turn x) (k.turn y) (k.turn z) ↔ p.Dance x y z := by
  obtain ⟨_,_,_,h⟩ := p.some_guide (A:=A)
  rw [h.dance,h.dance, ← k.turn_shear]
  simp only [← Cut.gap_eq_zero,gap_veilCut]
  simp only [← run_shell, ← run_veilCut,k.run_gap]

end Couple

end OAI.NumberTheory.Langlands.BlochKato.Square
