module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Grants
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Delve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stream

/-!
# Two readings of an ignition at a finite place

Test against a horizontal row. On the blank-activation side
the packed tangent column pairs against it to give a scalar
restriction times a functional evaluation. On the step-slot
side this is the slot column formula.
-/
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Nominal
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Seat P2 SharedCat P3.Stars
open scoped ObjLinear
open P3.Raw (Sheet)

variable {C : Context}

attribute [local instance_reducible] Plate.single Aster.single Sheet.rect Sheet.base
attribute [local instance_reducible] dial plumb Stem.hold

section
variable {P : Pool C} (Y : Primary) (p : Nat.Primes) (v : Y.dR p)
variable {j : ℕ} (hj : 0 < j) (l : j ≤ Y.height)
variable {g : Module.Dual ℚ_[p] (Y.dR p)} (u : Y.Silent p (j-1) g)

def kindle (P : Pool C) :=
  (Sheet.flame C).hom.finite p ≫ (P.jetJ Y p).col (Y.tan p v)

include hj u

lemma blank_row (P : Pool C) :
    kindle Y p v P ≫ ((brace P Y).e.hom).toFinite p ≫
      ((nominal C).seatStem blank).row P Y p j g =
    g v • 𝟙 _ := by
  rw [kindle,Category.assoc]
  change _ ≫ _ ≫ ((flame_kindle C).boot P Y).hom.toFinite p ≫
    (Stem.hold _).row P Y p j g = _
  rw [(flame_kindle C).row P Y p hj u v,Linear.comp_smul,
    ← Proj.Hom.finite_comp,Iso.hom_inv_id,Proj.Hom.finite_id]

lemma point_tone {A} (o : (nominal C).Aloft P (placed A)) :
    kindle Y p v P ≫ ((truss P Y).point A).toFinite p ≫
      (nominal C).tone Y (p := .cell A) o.here p j g =
    g v • ((Sheet.base C).lampDress.res ((nominal C).baseFloor j (.cell A))).finite p := by
  have k : (truss P Y).point A ≫
      ((nominal C).tether Y (p := .cell A) o.here o.free).hom =
    (brace P Y).e.hom ≫ (nominal C).ascent P Y blank (placed A) := by
      rw [truss_eq]; exact (brace P Y).up_tether _ o
  rw [← tether_row _ _ _ o.free hj u,← Category.assoc _ _ (Stem.row ..),
    ← Proj.Hom.toFinite_comp,k,Proj.Hom.toFinite_comp,Category.assoc]
  change _ ≫ _ ≫ _ ≫ ((nominal C).seatStem (placed A)).row P Y p j g = _
  rw [ascent_row Y (blank_le _) o, ← Category.assoc _ (Stem.row ..),
    ← Category.assoc, blank_row Y p v hj u,Linear.smul_comp,Category.id_comp]
  rfl

include l

lemma ignite_tone {i I} (o : (nominal C).Aloft P (placed (.single i I))) :
    kindle Y p v P ≫ (ignite P Y i I).toFinite p ≫
      (nominal C).tone Y (p := .step (Aster.single i) I) o.here p j g =
    g v • ((Sheet.base C).lampDress.res
      ((nominal C).baseFloor j (.step (Aster.single i) I))).finite p := by
  let a := Packet.cell (.single i I)
  let b := Packet.step (Aster.single i) I
  let D := nominal C
  rw [← point_skim Y i I o, Proj.Hom.toFinite_comp,Category.assoc]
  change _ ≫ _ ≫ (D.go Y (.skim (gen_single i I))).toFinite p ≫ _ = _
  rw [go,fly_tone _ _ _ o.here _ hj l u, ← Category.assoc _ (tone ..),
    ← Category.assoc, point_tone Y p v hj u o,Linear.smul_comp]
  change _ • (_ ≫ ((D.baseFloor j a).res (D.baseFloor j b)).finite p) = _
  rw [← Proj.Hom.finite_comp, (Sheet.base C).valid_lampDress.res_comp
    (D.base_valid j (p := a) o.here) (D.base_valid j (p := b) o.here)
    (.of_subset rfl le_rfl (Multiset.zero_subset _)) ?_]
  refine .of_subset rfl le_rfl ?_
  change a.cuts j ⊆ b.cuts j
  rw [Packet.cell_cuts,Plate.single_cuts,Packet.step_cuts]
  exact Multiset.singleton_subset.mpr (Multiset.mem_cons_self ..)

end

public theorem ignite_jet (P : Pool C) (Y : Primary) {i : ℝ}
    (hi : i ∈ C.model.axes) (fresh : i ∉ P.active)
    (I : Slab) {c : ℝ} (hc : I.hi ≤ c)
    (p : Nat.Primes) (v : Y.dR p)
    {W : WX C} [Subsingleton W.α] {u : W.α} {ps : List (Cut W.T)} {d : W.T} {x : W.I}
    (place : W.k u x = i)
    (h : W.Ward ps x c)
    (s : ((W.shelf ps 1).box d).SeesG (.towerPlus _ p) u
      ((Backdrop.nominal C).legging_zero Y.height (Aster.single i) I))
    (t : ((W.shelf ps (W.voice Y x c)).box d).SeesG (.towerPlus _ p) u
      ((Backdrop.nominal C).legging Y (Aster.single i) I c 0)) :
    ((Sheet.base C).lampDress.res
        ((Backdrop.nominal C).legging_zero Y.height (Aster.single i) I)).finite p ≫
      s.send t ((Γmap ((h.jet Y p).col v)).app d) ≫
      ((Backdrop.nominal C).stepMap Y (Aster.single i) I c 0).toFinite p =
      (Sheet.flame C).hom.finite p ≫
      (P.jetJ Y p).col (Y.tan p v) ≫
      (ignite P Y i I).toFinite p := by
  let b := Packet.step (Aster.single i) I
  let D := nominal C
  have o : D.Aloft P (placed (.single i I)) := by
    constructor
    · change Here C {i}
      simpa [Here]
    · rw [nominal_foot]
      change Disjoint P.active (↑({i} : Finset ℝ))
      simpa
  rw [← Category.assoc _ ((P.jetJ Y p).col _)]
  change _ ≫ _ ≫ (D.vent Y b c 0).toFinite p =
    kindle Y p v P ≫ _
  apply D.tone_ext Y (p := b) o.here
  intro j hj l g gj
  rw [Category.assoc,Category.assoc,Category.assoc,
    ignite_tone Y p v hj l gj o, vent_eq]
  erw [nozzle_column (p := b) D Y o.here hc v place h s t hj l gj]
  rw [Linear.comp_smul,← Proj.Hom.finite_comp,(Sheet.base C).valid_lampDress.res_comp
      (D.pocket_valid _ (p := b) o.here _) (D.base_valid j (p := b) o.here)
      (nominal_refines_legging_zero C Y.height _ _) _]
  rw [D.pocket_zero]
  refine .of_le rfl le_rfl ?_
  change ∀ r ∈ b.cuts Y.height, ∃ _ ∈ b.cuts j, _
  rw [Packet.step_cuts,Packet.step_cuts]
  intro r hr
  rcases Multiset.mem_cons.mp hr with rfl | h
  · exact ⟨_,Multiset.mem_cons_self ..,nsmul_le_nsmul_left (I.cut i).prop l⟩
  · exact ⟨_,Multiset.mem_cons.mpr (.inr h),le_rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Nominal
