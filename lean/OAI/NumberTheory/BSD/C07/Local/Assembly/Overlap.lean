module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Attach
public import OAI.NumberTheory.BSD.C07.Local.Assembly.Skew
import OAI.NumberTheory.BSD.Cat.TensPiCut
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Same trench

The two links exhibit the same cut on the ambient sheet, with
ray skewed on the right.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj

section

variable {C : Stage} [C.Tensor] {X X' Y L R : C.Obj}
variable {ι : Type} [Finite ι]

private theorem cross_pi (U : X.Cut) {T : ι → C.Obj} (V : ∀ i, (T i).Cut) :
    (tensPi X T).hom.map (U.cross (Cut.pi V)) = Cut.pi fun i => U.cross (V i) := by
  unfold Cut.cross
  rw [Hom.map_sup, map_tensPi_tens_top, map_tensPi_tens]
  exact (Cut.pi_sup ..).symm

private theorem pull (l : Y ≅ₒ C.pi (fun _ : ι => L)) (r : Y ≅ₒ R) (e : X ≅ₒ X')
    {U : X.Cut} {U' : X'.Cut} (hu : e.hom.map U = U')
    {V : L.Cut} {V' : R.Cut}
    (hv : l.symm.hom.map (Cut.pi fun _ => V) = r.symm.hom.map V') :
    (((Iso.refl X).tens l).trans (tensPi X _)).hom.comap
        (Cut.pi (fun _ => U.cross V)) =
      (e.tens r).hom.comap (U'.cross V') := by
  let W := l.symm.hom.map (Cut.pi fun _ => V)
  have hl : l.hom.map W = Cut.pi fun _ => V := Iso.hom_symm_map ..
  have hr : r.hom.map W = V' := r.hom_map_eq_iff.mpr hv
  rw [Iso.hom_comap_eq, Iso.hom_comap_eq]
  symm
  refine Eq.trans (b := U.cross W) ?_ ?_
  · symm
    rw [← Iso.hom_map_eq_iff]
    change (e.hom ⊗ₕ r.hom).map _ = _
    rw [Hom.map_cross_of_surjective e.surjective r.surjective, hu, hr]
  · rw [← Iso.hom_map_eq_iff]
    change ((tensPi X _).hom ∘ₒ (X.id ⊗ₕ l.hom)).map _ = _
    rw [Hom.comp_map, Hom.map_cross_of_surjective (show Function.Surjective X.id from (Iso.refl X).surjective) l.surjective,
      Hom.id_map, hl]
    exact cross_pi ..

end

section

variable {C : Stage} [C.Full] {X Y Z : C.Obj} {ι : Type} [Finite ι]

private theorem many {l : X ⟶ₒ C.pi (fun _ : ι => Y)} {r : X ⟶ₒ Z}
    {α β δ : Type} {u : α → Y.Cut} {v : β → Z.Cut}
    {i : δ → α} {j : δ → β} (hi : Function.Surjective i) (hj : Function.Surjective j)
    (h : ∀ k, l.comap (Cut.pi fun _ => u (i k)) = r.comap (v (j k))) :
    l.comap (Cut.pi fun _ => ⨅ a, u a) = r.comap (⨅ b, v b) := by
  rw [Cut.pi_iInf (fun a _ => u a), l.gc.u_iInf, r.gc.u_iInf]
  rw [← hi.iInf_comp, ← hj.iInf_comp]
  exact iInf_congr h

end

open ShaFiniteness Stage Obj Sheet OrderDual
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}
variable [RFClosed] {κ : Type} [Finite κ]
variable (b : Beacon S E p ω) (D : Kit S E ⊤ κ) (v : Veil κ)

namespace Beacon

open scoped Classical in
def moat (r : Ray) : (b.room D v).Part :=
  fun a => if ha : Hot a then
    (b.linkL D v ha).hom.comap (Cut.pi fun _ => b.kernel D v (a ay) (loftL p a) r)
  else ⊥

theorem linkL_moat {a} (ha : Hot a) (r) :
    (b.linkL D v ha).hom.comap (Cut.pi fun _ => b.kernel D v (a ay) (loftL p a) r) =
      b.moat D v r a := by
  rw [moat, dite_eq_left ha]

variable [SlotAPI] {K : ℝ} (h : D.Valid K)
include h

private theorem common {a} (ha : Hot a) (r) (g) (k : Ray.tri r v.B) :
    (b.linkL D v ha).hom.comap
        (Cut.pi fun _ => b.stone D v (a ay) (loftL p a) r (b.lowerLabel g) k) =
      (b.linkR D v ha).hom.comap
        (b.stone D (v.shift p) (a ay) (loftR p a) (b.skew r) g (triLift p k)) := by
  unfold stone
  refine pull (b.left ha) (b.right ha) (v.step b D _) ?_ ?_
  · rw [Hom.map_sup, b.step_box D v _ k.sub, b.step_vertical D v h (ha _)]
    rfl
  · rw [← b.lowerLabel_offset]
    exact b.twin.packet (ha ax) (ha az) (g + (b.skew r).τ) k.k

theorem linkR_moat {a} (ha : Hot a) (r) :
    (b.linkR D v ha).hom.comap
      (b.kernel D (v.shift p) (a ay) (loftR p a) (b.skew r)) =
        b.moat D v r a := by
  rw [← b.linkL_moat D v ha]
  symm
  unfold kernel
  refine many b.lowerLabel.surjective Function.surjective_id (fun g => ?_)
  refine many Function.surjective_id (surj_triLift p) ?_
  exact b.common D v h ha r g

end Beacon
end OAI.NumberTheory.BSD.C07.Local
