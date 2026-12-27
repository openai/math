module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailCoherence

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Melt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessVia


set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 BSD.Bound Log Epoch

variable {e : Epoch} {s t z : Finset ℝ} {I : Type}
variable {u : I → ℝ} {k l : I → Docking}
variable {q r : ℝ → ℝ} {p : I → End e.R.W.arch}

/-- Context for an exterior endpoint. -/
structure Byte (u : I → ℝ)
    (g : e.Grows s k q z l r p) (D : SplitZone s t z) (A : Short s) : Prop where
  hk : (Bgt.basic u).Orb k
  hl : (Bgt.basic u).Orb l

namespace Byte

variable {g : e.Grows s k q z l r p} {D : SplitZone s t z} {A : Short s}
variable (b : Byte u g D A)

abbrev X := Roster.fixed e g.source b.hk (q A.val.root) A

abbrev Z := Roster.fixed e g.zone b.hl (r A.val.root) (g.lift A)

abbrev ht (_b : Byte u g D A) := D.zoneR g.zone

abbrev port := e.port b.hk b.hl g A


private lemma sp : Splice b.X b.Z p :=
  Make.splice e b.hk b.hl g A

private lemma port_eq : b.port = b.sp.pass := by
  exact congrArg (fun P : Porter e => (P.bound b.hk b.hl g A).gather) (e.porter_eq)

variable {d h : Rise u}

lemma static : b.port.hom.Static := by rw [b.port_eq]; exact b.sp.static

lemma respects (hx : b.X.head ≤ d) (hz : b.Z.head ≤ d) :
    b.port.hom.floor.Respects d.level d.level := by
  rw [b.port_eq]
  exact b.sp.respects _ (sup_le hx hz)

lemma hat (d h : Rise u) (m) :
    D.tm g.zone u (b.X.hat d h m) (b.ht.mark u l) =
      b.Z.hat d h m :=
  b.sp.hat D d h m

lemma hat_swap (d h : Rise u) (m) :
    D.symm.tm g.zone u (b.ht.mark u l) (b.X.hat d h m) =
      b.Z.hat d h m := by
  rw [← D.tm_flip]
  exact b.hat d h m

/-- Spelling of the needed unit (right spectator), exact prefix layer. -/
abbrev unit (d : PLevel u) :=
  (g.adds u D).unit b.X.y d

/-- Unit at soft precision. -/
abbrev unitPM (S : Spend (Bgt.basic u)) (d : PLevel u) :=
  (g.adds u D).unitPM (S.atZone e s) (S.atZone e t) (S.atZone e z)
    (S.rail.kron g.zone D) b.X.y d


abbrev cutPM (S : Spend (Bgt.basic u)) (d : PLevel u) :=
  (S.atZone e z).cut d d b.port.hom
    (fun _ => (e.port_forward ..).del)

abbrev Right := D.Stitch g.zone u b.X.tray ((b.ht.wx u).unitTray) b.Z.tray
abbrev Left := D.symm.Stitch g.zone u ((b.ht.wx u).unitTray) b.X.tray b.Z.tray

abbrev RightPair (w : b.Right) : Prop := ∀ i a b, HEq (w.pair i (a,b)) a
abbrev LeftPair (w : b.Left) : Prop := ∀ i a b, HEq (w.pair i (a,b)) b

variable (x : b.X.Gate d h) (z' : b.Z.Gate d h)

/-- Exact stack isomorphism at the double-high corner. -/
abbrev badge (w : b.Right) :=
  ((g.zone.inkPair D u).stack w).repIsoTo (b.hat d h Finset.univ)
    (b.X.badge x Finset.univ_nonempty) (b.ht.pose u l) (b.Z.badge z' Finset.univ_nonempty)

/-- Soft stack isomorphism at the double-high corner. -/
abbrev softBadge (P : Rail u) (w : b.Right) :=
  ((P.pair g.zone D).stack w).repIsoTo (b.hat d h Finset.univ)
    (b.X.softBadge P x Finset.univ_nonempty) (P.lighten b.ht (b.ht.pose u l))
    (b.Z.softBadge P z' Finset.univ_nonempty)


lemma badge_pin (w : b.Right) (hp : b.RightPair w) :
    (b.badge x z' w).hom ≫ b.Z.ready.pin z' =
      (g.zone.exactTensor D u).map (b.X.ready.pin x) (𝟙 _) ≫
        (b.unit d).hom ≫ b.port.hom.cut d d := by
  rw [b.port_eq,b.sp.stitch_eq hp]
  exact ((b.sp.allows D).pins_pass x z').square.symm

private lemma cutPM_eq (S : Spend (Bgt.basic u)) (d : PLevel u) :
    b.cutPM S d = (S.atZone e z).cut d d b.sp.pass.hom (fun _ => b.sp.forward.del) := by
  rw [cutPM,Precision.cut_static _ _ b.static,b.port_eq, Precision.cut_static _ _ b.sp.static]

lemma softBadge_pin (S : Spend (Bgt.basic u)) (w : b.Right) (hp : b.RightPair w) :
    (b.softBadge x z' S.rail w).hom ≫ (S.rail.soft e.toContext z).map (b.Z.ready.pin z') =
      (S.rail.tensor g.zone D).map ((S.rail.soft e.toContext s).map (b.X.ready.pin x)) (𝟙 _) ≫
        (b.unitPM S d).hom ≫ b.cutPM S d := by
  rw [b.cutPM_eq,b.sp.stitch_eq hp]
  exact ((b.sp.allows D).soft_pins_pass S x z').square.symm

/-! ### Spectator on the left -/

abbrev badgeLeft (w : b.Left) :=
  ((g.zone.inkPair D.symm u).stack w).repIsoTo (b.hat_swap d h Finset.univ)
    (b.ht.pose u l) (b.X.badge x Finset.univ_nonempty) (b.Z.badge z' Finset.univ_nonempty)


abbrev softBadgeLeft (P : Rail u) (w : b.Left) :=
  ((P.pair g.zone D.symm).stack w).repIsoTo (b.hat_swap d h Finset.univ)
    (P.lighten b.ht (b.ht.pose u l)) (b.X.softBadge P x Finset.univ_nonempty)
    (b.Z.softBadge P z' Finset.univ_nonempty)

abbrev braid (_b : Byte u g D A) :=
  (g.zone.exactKron D.symm u).braid (g.zone.exactKron D u)

abbrev softBraid (_b : Byte u g D A) (P : Rail u) :=
  (P.kron g.zone D.symm).braid (P.kron g.zone D)

lemma badge_swap (w : b.Left) :
    (b.braid _ _).hom ≫ (b.badge x z' w.swap).hom = (b.badgeLeft x z' w).hom :=
  (Match.iso_symm
    (d := D.symm)
    (X := poseStamp b.ht u l)
    (Y := badgeStamp _ x Finset.univ_nonempty)
    (Z := badgeStamp _ z' Finset.univ_nonempty)
    ⟨w,b.hat_swap ..⟩)

set_option maxHeartbeats 80000 in
lemma softBadge_swap (P : Rail u) (w : b.Left) :
    (b.softBraid P _ _).hom ≫ (b.softBadge x z' P w.swap).hom =
      (b.softBadgeLeft x z' P w).hom :=
  (Match.molten_symm
    (D := D.symm)
    (X := poseStamp b.ht u l)
    (Y := badgeStamp _ x Finset.univ_nonempty)
    (Z := badgeStamp _ z' Finset.univ_nonempty)
    ⟨w,b.hat_swap ..⟩ P)


lemma rightPair_swap {w : b.Left} (hp : b.LeftPair w) : b.RightPair w.swap :=
  fun i a b => hp i b a

lemma badgeLeft_pin (w : b.Left) (hp : b.LeftPair w) :
    (b.badgeLeft x z' w).hom ≫ b.Z.ready.pin z' =
      (g.zone.exactTensor D.symm u).map (𝟙 _) (b.X.ready.pin x) ≫
      (b.braid _ _).hom ≫ (b.unit d).hom ≫ b.port.hom.cut d d := by
  rw [← b.badge_swap, Category.assoc, b.badge_pin _ _ _ (b.rightPair_swap hp)]
  exact (Kronecker.braid_natural_assoc ..).symm

lemma softBadgeLeft_pin (S : Spend (Bgt.basic u)) (w : b.Left) (hp : b.LeftPair w) :
    (b.softBadgeLeft x z' S.rail w).hom ≫ (S.rail.soft e.toContext z).map (b.Z.ready.pin z') =
      (S.rail.tensor g.zone D.symm).map (𝟙 _) ((S.rail.soft e.toContext s).map (b.X.ready.pin x)) ≫
        (b.softBraid S.rail _ _).hom ≫ (b.unitPM S d).hom ≫ b.cutPM S d := by
  rw [← b.softBadge_swap, Category.assoc, b.softBadge_pin _ _ _ _ (b.rightPair_swap hp)]
  exact ((S.rail.kron g.zone D.symm).braid_natural_assoc (S.rail.kron g.zone D)
    (𝟙 _) ((S.rail.soft e.toContext s).map (b.X.ready.pin x)) _).symm

end Byte
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior
