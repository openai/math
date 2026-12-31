module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalF
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Restricting integral local arrows to a sector

`u.resF v` on arrows between formal completions restricts from a place
`u` to a sector `v` of `u`. The trivializations are allowed to be
independent: we construct on tail quotients only, not intertwining
the trivializations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith}

abbrev tailOut (u v : R.Place) (d : ℝ) (X : R.C) :
    Mor (u.tail d X) (v.tail d X) :=
  u.partOut v (-d) 0 X

abbrev tailIn (u v : R.Place) (d : ℝ) (X : R.C) :
    Mor (v.tail d X) (u.tail d X) :=
  u.partIn v (-d) 0 X

namespace SectorOf

variable [Grouping R] {u v : R.Place} (h : v.SectorOf u)
include h

theorem cut_tailOut (d : ℝ) (X : R.C) :
    u.cutTail d X ≫ₐ u.tailOut v d X = v.cutTail d X := by
  have h₀ := h.api.iff_sectorProj.mpr (rfl (a := u.sectorProj v (-d) 0))
    R.unit u.lineUnit.inv v.lineUnit.inv (u.map_lineUnit_inv.trans v.map_lineUnit_inv.symm)
  rw [cutTail, cutTail, shiftUnit_inv, shiftUnit_inv,
    Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc]
  refine congrArg ((tRUnit X).inv ≫ₐ ·) ?_
  unfold tailOut partOut proj
  rw [← wl_seq, ← wl_seq, h₀, ← wl_seq]

theorem tailOut_epic (d : ℝ) (X : R.C) :
    (u.tailOut v d X).Epic := by
  intro x
  obtain ⟨y,rfl⟩ := v.cutTail_epic d X x
  rw [← h.cut_tailOut, Mor.seq_apply]
  exact ⟨_, rfl⟩

theorem tailIn_out (d : ℝ) (X : R.C) :
    u.tailIn v d X ≫ₐ u.tailOut v d X = aid _ :=
  h.api.in_out ..

theorem tailOut_in (d : ℝ) (X : R.C) :
    u.tailOut v d X ≫ₐ u.tailIn v d X = v.partProj _ :=
  h.api.out_in ..

theorem factor_tailOut {d : ℝ} {X Y : R.C} (hy : v.IsLocal Y)
    (f : Mor (u.tail d X) Y) :
    u.tailOut v d X ≫ₐ u.tailIn v d X ≫ₐ f = f := by
  rw [← Mor.seq_assoc, h.tailOut_in]
  exact (h.api.part (u.isLocal_reduce ..)).proj_out hy f

theorem factor_tailIn {d : ℝ} {X Y : R.C} (hy : v.IsLocal Y)
    (f : Mor Y (u.tail d X)) :
    f ≫ₐ u.tailOut v d X ≫ₐ u.tailIn v d X = f := by
  rw [h.tailOut_in]
  exact (h.api.part (u.isLocal_reduce ..)).in_proj hy f

theorem tailOut_drop {d e : ℝ} (k : d ≤ e) (X : R.C) :
    u.tailOut v e X ≫ₐ v.tailDrop k X =
      u.tailDrop k X ≫ₐ u.tailOut v d X := by
  apply (u.cutTail_epic _ _).cancel.mp
  rw [← Mor.seq_assoc, h.cut_tailOut, cut_tailDrop,
    ← Mor.seq_assoc, cut_tailDrop, h.cut_tailOut]

theorem tailIn_drop {d e : ℝ} (k : d ≤ e) (X : R.C) :
    u.tailIn v e X ≫ₐ u.tailDrop k X =
      v.tailDrop k X ≫ₐ u.tailIn v d X := by
  refine (h.factor_tailIn (v.isLocal_reduce ..) _).symm.trans ?_
  rw [Mor.seq_assoc, ← Mor.seq_assoc (u.tailDrop ..), ← h.tailOut_drop,
    Mor.seq_assoc, ← Mor.seq_assoc, h.tailIn_out, Mor.aid_seq]

theorem tailOut_trans {w : R.Place} (k : w.SectorOf v) (l : w.SectorOf u)
    (d : ℝ) (X : R.C) :
    u.tailOut v d X ≫ₐ v.tailOut w d X = u.tailOut w d X :=
  (u.cutTail_epic _ _).cancel.mp (by
    rw [← Mor.seq_assoc, h.cut_tailOut, k.cut_tailOut, l.cut_tailOut])

theorem tailOut_nat (d : ℝ) {X Y : R.C} (f : Mor X Y) :
    u.tailOut v d X ≫ₐ (v.tail d).map f =
      (u.tail d).map f ≫ₐ u.tailOut v d Y :=
  (u.cutTail_epic _ _).cancel.mp (by
    rw [← Mor.seq_assoc, h.cut_tailOut, ← cutTail_nat, ← Mor.seq_assoc,
      ← cutTail_nat, Mor.seq_assoc, h.cut_tailOut])

end SectorOf

section
variable (u : R.Place) [u.Central] {X Y Z : R.B}

/-- Window component of an integral local arrow, viewed on tail quotients. -/
@[instance_reducible] def onTail (d : ℝ) (f : Mor (u.formalF X) (u.formalF Y)) :
    Mor (u.tail d (R.obj X)) (u.tail d (R.obj Y)) :=
  (win d).map f

theorem onTail_ext {f g : Mor (u.formalF X) (u.formalF Y)}
    (h : ∀ d, u.onTail d f = u.onTail d g) : f = g :=
  FB.ext h

theorem onTail_drop {d e} (k : d ≤ e)
    (f : Mor (u.formalF X) (u.formalF Y)) :
    u.onTail e f ≫ₐ u.tailDrop k (R.obj Y) =
      u.tailDrop k (R.obj X) ≫ₐ u.onTail d f :=
  (down_nat f k).symm

theorem onTail_aid (d) (X : R.B) :
    u.onTail d (aid (u.formalF X)) = aid _ := rfl

theorem onTail_seq (d) (f : Mor (u.formalF X) (u.formalF Y))
    (g : Mor (u.formalF Y) (u.formalF Z)) :
    u.onTail d (f ≫ₐ g) = u.onTail d f ≫ₐ u.onTail d g := rfl

theorem onTail_add (d) (f g : Mor (u.formalF X) (u.formalF Y)) :
    u.onTail d (f + g) = u.onTail d f + u.onTail d g := rfl

theorem onTail_zero (d) (X Y : R.B) :
    u.onTail d (0 : Mor (u.formalF X) (u.formalF Y)) = 0 := rfl

theorem onTail_map (d) (f : Mor X Y) :
    u.onTail d (u.formalF.map f) = (u.tail d).map (R.obj.map f) := rfl

variable (v : R.Place) [v.Central]

/-- Restrict an integral local arrow to a sector. -/
def resF (f : Mor (u.formalF X) (u.formalF Y)) :
    Mor (v.formalF X) (v.formalF Y) :=
  Classical.epsilon fun g => ∀ d,
    v.onTail d g = u.tailIn v d (R.obj X) ≫ₐ u.onTail d f ≫ₐ u.tailOut v d (R.obj Y)

end

namespace SectorOf

variable [Grouping R] {u v : R.Place} [u.Central] [v.Central] (h : v.SectorOf u)
variable {X Y Z : R.B}
include h

theorem onTail_resF (d) (f : Mor (u.formalF X) (u.formalF Y)) :
    v.onTail d (u.resF v f) =
      u.tailIn v d (R.obj X) ≫ₐ u.onTail d f ≫ₐ u.tailOut v d (R.obj Y) := by
  unfold resF
  let a (d) := u.tailIn v d (R.obj X) ≫ₐ u.onTail d f ≫ₐ u.tailOut v d (R.obj Y)
  have nat {r s} (k : r ≤ s) :
      v.tailDrop k (R.obj X) ≫ₐ a r = a s ≫ₐ v.tailDrop k (R.obj Y) := by
    unfold a
    rw [Mor.seq_assoc, Mor.seq_assoc, h.tailOut_drop,
      ← Mor.seq_assoc (u.onTail s _), u.onTail_drop, Mor.seq_assoc,
      ← Mor.seq_assoc, ← h.tailIn_drop, Mor.seq_assoc]
  let g : Mor (v.formalF X) (v.formalF Y) := FB.mkMor a nat
  exact Classical.epsilon_spec
    (show ∃ g : Mor (v.formalF X) (v.formalF Y), ∀ d, v.onTail d g = a d from
      ⟨g, fun _ => rfl⟩) d

theorem tailOut_resF (d) (f : Mor (u.formalF X) (u.formalF Y)) :
    u.tailOut v d (R.obj X) ≫ₐ v.onTail d (u.resF v f) =
      u.onTail d f ≫ₐ u.tailOut v d (R.obj Y) := by
  rw [h.onTail_resF]
  exact h.factor_tailOut (v.isLocal_reduce ..) _

theorem eq_resF_iff (g : Mor (v.formalF X) (v.formalF Y))
    (f : Mor (u.formalF X) (u.formalF Y)) :
    g = u.resF v f ↔ ∀ d,
      u.tailOut v d (R.obj X) ≫ₐ v.onTail d g =
        u.onTail d f ≫ₐ u.tailOut v d (R.obj Y) := by
  refine ⟨fun he d => he.symm ▸ h.tailOut_resF d f, fun h' => ?_⟩
  exact v.onTail_ext (fun d =>
    (h.tailOut_epic d _).cancel.mp ((h' d).trans (h.tailOut_resF d f).symm))

theorem resF_add (f g : Mor (u.formalF X) (u.formalF Y)) :
    u.resF v (f + g) = u.resF v f + u.resF v g :=
  v.onTail_ext (fun _ => by
    rw [onTail_add, h.onTail_resF, h.onTail_resF, h.onTail_resF, onTail_add,
      Mor.add_seq, Mor.seq_add])

theorem resF_zero (X Y : R.B) :
    u.resF v (0 : Mor (u.formalF X) (u.formalF Y)) = 0 :=
  v.onTail_ext (fun _ => by
    rw [h.onTail_resF, onTail_zero, onTail_zero, Mor.zero_seq, Mor.seq_zero])

theorem resF_map (f : Mor X Y) :
    u.resF v (u.formalF.map f) = v.formalF.map f :=
  ((h.eq_resF_iff ..).mpr (fun _ => h.tailOut_nat _ (R.obj.map f))).symm

theorem resF_aid (X : R.B) :
    u.resF v (aid (u.formalF X)) = aid _ := by
  rw [← u.formalF.map_aid, h.resF_map, AF.map_aid]

theorem resF_seq (f : Mor (u.formalF X) (u.formalF Y))
    (g : Mor (u.formalF Y) (u.formalF Z)) :
    u.resF v (f ≫ₐ g) = u.resF v f ≫ₐ u.resF v g :=
  ((h.eq_resF_iff ..).mpr (fun _ => by
    rw [onTail_seq, ← Mor.seq_assoc, h.tailOut_resF, Mor.seq_assoc,
      h.tailOut_resF, onTail_seq, Mor.seq_assoc])).symm

theorem resF_trans {w : R.Place} [w.Central]
    (k : w.SectorOf v) (l : w.SectorOf u)
    (f : Mor (u.formalF X) (u.formalF Y)) :
    v.resF w (u.resF v f) = u.resF w f :=
  (l.eq_resF_iff ..).mpr fun _ => by
    rw [← h.tailOut_trans k l, Mor.seq_assoc, k.tailOut_resF,
      ← Mor.seq_assoc, h.tailOut_resF, Mor.seq_assoc, h.tailOut_trans k l]

end SectorOf

variable (u : R.Place) [Grouping R]

theorem tailOut_self (d) (X : R.C) :
    u.tailOut u d X = aid _ :=
  (u.cutTail_epic _ _).cancel.mp (by rw [u.sector_self.cut_tailOut, Mor.seq_aid])

theorem resF_self [u.Central] {X Y : R.B}
    (f : Mor (u.formalF X) (u.formalF Y)) :
    u.resF u f = f :=
  ((u.sector_self.eq_resF_iff ..).mpr (fun _ => by
    rw [u.tailOut_self, u.tailOut_self, Mor.aid_seq, Mor.seq_aid])).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

end
end

/-!
# Assembling integral local arrows from sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [Grouping R] {u : R.Place} [u.Central] {X Y : R.B}

namespace SectorOf

variable {v : R.Place} [v.Central] (h : v.SectorOf u)

/-- Extension by zero, for integral local arrows. -/
def extendF (h : v.SectorOf u) (g : Mor (v.formalF X) (v.formalF Y)) :
    Mor (u.formalF X) (u.formalF Y) :=
  FB.mkMor
    (fun d => (u.tailOut v d (R.obj X) ≫ₐ v.onTail d g ≫ₐ u.tailIn v d (R.obj Y) :
      Mor (u.tail d (R.obj X)) (u.tail d (R.obj Y))))
    (by
      intro r s k
      change u.tailDrop k (R.obj X) ≫ₐ
          u.tailOut v r (R.obj X) ≫ₐ v.onTail r g ≫ₐ u.tailIn v r (R.obj Y) =
        (u.tailOut v s (R.obj X) ≫ₐ v.onTail s g ≫ₐ u.tailIn v s (R.obj Y)) ≫ₐ
          u.tailDrop k (R.obj Y)
      rw [Mor.seq_assoc, Mor.seq_assoc, h.tailIn_drop,
        ← Mor.seq_assoc (v.onTail s _), v.onTail_drop, Mor.seq_assoc,
        ← Mor.seq_assoc, ← h.tailOut_drop, Mor.seq_assoc])

include h

theorem onTail_extendF (d) (g : Mor (v.formalF X) (v.formalF Y)) :
    u.onTail d (h.extendF g) =
      u.tailOut v d (R.obj X) ≫ₐ v.onTail d g ≫ₐ u.tailIn v d (R.obj Y) := rfl

theorem resF_extendF (g : Mor (v.formalF X) (v.formalF Y)) :
    u.resF v (h.extendF g) = g :=
  ((h.eq_resF_iff ..).mpr (fun _ => by
    rw [onTail_extendF, Mor.seq_assoc, Mor.seq_assoc, h.tailIn_out, Mor.seq_aid])).symm

theorem resF_surjective (X Y : R.B) : Function.Surjective (u.resF v (X := X) (Y := Y)) :=
  fun g => ⟨_, h.resF_extendF g⟩

theorem onTail_zero_resF {d} {f : Mor (u.formalF X) (u.formalF Y)}
    (p : u.onTail d f = 0) : v.onTail d (u.resF v f) = 0 := by
  rw [h.onTail_resF, p, Mor.zero_seq, Mor.seq_zero]

theorem onTail_zero_extendF {d} {g : Mor (v.formalF X) (v.formalF Y)}
    (p : v.onTail d g = 0) : u.onTail d (h.extendF g) = 0 := by
  rw [onTail_extendF, p, Mor.zero_seq, Mor.seq_zero]

theorem resF_extendF_of_coprime {w : R.Place} [w.Central]
    (k : w.SectorOf u) (c : v.Coprime w)
    (g : Mor (v.formalF X) (v.formalF Y)) :
    u.resF w (h.extendF g) = 0 :=
  ((k.eq_resF_iff ..).mpr (fun d => by
    have hp : u.tailIn v d (R.obj Y) ≫ₐ u.tailOut w d (R.obj Y) = 0 :=
      c.eq_zero (v.isLocal_reduce ..) (w.isLocal_reduce ..) _
    rw [onTail_extendF, Mor.seq_assoc, Mor.seq_assoc, hp, onTail_zero,
      Mor.seq_zero, Mor.seq_zero, Mor.seq_zero])).symm

theorem resF_sum {ι : Type} [Fintype ι] (f : ι → Mor (u.formalF X) (u.formalF Y)) :
    u.resF v (∑ i, f i) = ∑ i, u.resF v (f i) :=
  let e : Mor (u.formalF X) (u.formalF Y) →+ Mor (v.formalF X) (v.formalF Y) :=
    ⟨⟨_, h.resF_zero ..⟩, h.resF_add⟩
  map_sum e ..

end SectorOf

namespace Groups

variable {ι : Type} {v : ι → R.Place} (H : u.Groups v)
include H

omit [u.Central] in
theorem tailOut_ext {d} {A B : R.C} {f g : Mor A (u.tail d B)}
    (p : ∀ i, f ≫ₐ u.tailOut (v i) d B = g ≫ₐ u.tailOut (v i) d B) : f = g := by
  have := H.finite
  let := Fintype.ofFinite ι
  rw [← Mor.seq_aid f, ← Mor.seq_aid g, ← H.api.sum_proj (u.isLocal_reduce ..),
    Mor.seq_sum, Mor.seq_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [← (H.sector i).tailOut_in, ← Mor.seq_assoc, p, Mor.seq_assoc])

variable [∀ i, (v i).Central]

theorem onTail_resF_ext {d} {f g : Mor (u.formalF X) (u.formalF Y)}
    (p : ∀ i, (v i).onTail d (u.resF (v i) f) = (v i).onTail d (u.resF (v i) g)) :
    u.onTail d f = u.onTail d g :=
  H.tailOut_ext fun i => by
    rw [← (H.sector i).tailOut_resF, p, (H.sector i).tailOut_resF]

theorem resF_ext {f g : Mor (u.formalF X) (u.formalF Y)}
    (p : ∀ i, u.resF (v i) f = u.resF (v i) g) : f = g :=
  u.onTail_ext (fun _ => H.onTail_resF_ext fun i => by rw [p])

theorem exists_resF (g : ∀ i, Mor ((v i).formalF X) ((v i).formalF Y)) :
    ∃ f : Mor (u.formalF X) (u.formalF Y), ∀ i, u.resF (v i) f = g i := by
  have := H.finite
  let := Fintype.ofFinite ι
  refine ⟨∑ i, (H.sector i).extendF (g i), fun i => ?_⟩
  rw [(H.sector i).resF_sum, Finset.sum_eq_single i, SectorOf.resF_extendF]
  · exact fun j _ h => (H.sector j).resF_extendF_of_coprime (H.sector i) (H.coprime h) _
  · simp

end Groups
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
