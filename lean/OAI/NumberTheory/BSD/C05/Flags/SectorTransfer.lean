module

public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import OAI.NumberTheory.BSD.C05.Sep.Pooled
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.C05.Sep.Sectors
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Sector statistics transfer

Functoriality of width, pooled width and bit permutation cost under
additive functors, provided exact and scaling (right exact + scaling suffices).
Includes the specializations to isomorphic sectors and to tensoring with a
spectator.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C D : Stage} {S P : Type}

namespace AddFun.Link

variable {F : AddFun C D} {X : S → C.Obj} {Y : S → D.Obj}
  (k : ∀ s, F.Link (X s) (Y s))

@[xfer] theorem rel_ctrlReindex [Finite S] {I J : Type} [Finite I] [Finite J]
    (e : S → I ≃ J) :
    (pi (fun _ => pi k)).relIso (pi (fun _ => pi k))
      (ctrlReindex X e) (ctrlReindex Y e) :=
  rel_pi fun j => rel_pi fun s => (rel_eval k s).comp (rel_eval _ ((e s).symm j))

@[xfer] theorem rel_bitPerm [Finite S] [Finite P] (π : S → Equiv.Perm P) :
    (pi (fun _ => pi k)).relIso (pi (fun _ => pi k)) (bitPerm X π) (bitPerm Y π) :=
  rel_ctrlReindex _ _

end AddFun.Link

theorem AddFun.piIso_maskHom [Finite S] (F : AddFun C D) (X : S → C.Obj) (s : Set S) :
    (F.piIso X).hom ∘ₒ F.map (maskHom X s) =
      maskHom (fun i => F.obj (X i)) s ∘ₒ (F.piIso X).hom :=
  (Link.relHom_iff _ _).mp (Link.rel_maskHom (fun i => F.root (X i)) s)

theorem Obj.piTens_maskHom [Finite S] [C.Tensor] (X : S → C.Obj) (Y : C.Obj) (s : Set S) :
    (piTens X Y).hom ∘ₒ maskHom X s ⊗ₕ Y.id =
      maskHom (fun i => X i ⊗ₒ Y) s ∘ₒ (piTens X Y).hom :=
  Y.tensRight.piIso_maskHom X s

end OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.ShaFiniteness.Blocks.Transfers
open HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M] {f : L → M} {c : ℝ}
  {S P : Type*} [Fintype S]
  {b : Blocks L S} {d : Blocks M S}

theorem width (h : b.Transfers f d) (hf : Embed c f) (x : F L) (a : S → ℝ) :
    d.width (pushF f x) a = c * b.width x a := by
  unfold Blocks.width
  simp only [← h.flag hf, hf.pair_pushF, mul_sub, mul_neg]

theorem pooled [Fintype P] (h : b.Transfers f d) (hf : Embed c f) (x : F L)
    (n : ℕ) (π : S → Equiv.Perm P) :
    d.pooled n π (pushF f x) = c * b.pooled n π x := by
  unfold Blocks.pooled
  simp only [h.width hf, Finset.mul_expect]

end OAI.NumberTheory.ShaFiniteness.Blocks.Transfers

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C D : Stage} {S P : Type} [C.Full] [D.Full]

namespace AddFun.Link

variable {F : AddFun C D} [F.RExact] {c : ℝ}

section Cost
variable [Finite S] {X : S → C.Obj} {Y : S → D.Obj}
  {k : ∀ s, F.Link (X s) (Y s)}
  {x : (C.pi X).Flt} {y : (D.pi Y).Flt}

theorem relFlag.permCost [Finite P] (h : (pi k).relFlag x y)
    (hc : F.Scales c) (π : S → Equiv.Perm P) :
    permCost π y = c * permCost π x := by
  unfold Obj.permCost
  have hr := h.copies (Bits P)
  have hr' := (rel_bitPerm k π).mapF hr
  rw [hr.dist_sq_of_scales hr' hc, mul_div_assoc]

end Cost

section Width
variable [Fintype S] {X : S → C.Obj} {Y : S → D.Obj}
  {k : ∀ s, F.Link (X s) (Y s)}
  {x : (C.pi X).Flt} {y : (D.pi Y).Flt}

theorem relFlag.width (h : (pi k).relFlag x y)
    (hc : F.Scales c) (a : S → ℝ) :
    (sectors Y).width y a = c * (sectors X).width x a := by
  rw [← h.eq]
  exact (transfers_sectors k).width ((pi k).embed_of_scales hc) x _

theorem relFlag.pooled [Fintype P] (h : (pi k).relFlag x y)
    (hc : F.Scales c) (n : ℕ) (π : S → Equiv.Perm P) :
    (sectors Y).pooled n π y = c * (sectors X).pooled n π x := by
  rw [← h.eq]
  exact (transfers_sectors k).pooled ((pi k).embed_of_scales hc) x _ _

end Width

end AddFun.Link

namespace AddFun.Link

variable [Finite S] {X : S → C.Obj}

theorem relFlag_id_pi {Z : S → C.Obj} (e : ∀ i, X i ≅ₒ Z i) (x : (C.pi X).Flt) :
    (pi (F := AddFun.id C) (fun i => ⟨e i⟩)).relFlag x ((Iso.pi e).mapF x) := by
  intro t
  rw [Iso.cut_mapF]
  change (Iso.pi e).hom.map ((AddFun.id C).cut _) = _
  have e' (U : (C.pi X).Cut) : (AddFun.id C).cut U = U := U.range_incl
  rw [e']

theorem relFlag_piIso (F : AddFun C D) [F.RExact] [F.Scaling] (x : (C.pi X).Flt) :
    (pi (fun i => F.root (X i))).relFlag x ((F.piIso X).mapF (F.mapF x)) := by
  intro t
  rw [Iso.cut_mapF, F.cut_mapF]
  rfl

theorem relFlag_piTens [C.Tensor] [C.TensorVol] (Y : C.Obj) (x : (C.pi X).Flt) :
    (pi (fun i => Y.tensRight.root (X i))).relFlag x
      ((piTens X Y).mapF (Y.tensRight.mapF x)) :=
  relFlag_piIso Y.tensRight x

end AddFun.Link

namespace Obj

variable {X : S → C.Obj}

section Iso
variable {Z : S → C.Obj}

theorem width_pi_mapF [Fintype S] (e : ∀ i, X i ≅ₒ Z i)
    (x : (C.pi X).Flt) (c : S → ℝ) :
    (sectors Z).width ((Iso.pi e).mapF x) c = (sectors X).width x c :=
  ((AddFun.Link.relFlag_id_pi e x).width (AddFun.scales_id _) c).trans (one_mul _)

theorem pooled_pi_mapF [Fintype S] [Fintype P] (e : ∀ i, X i ≅ₒ Z i)
    (x : (C.pi X).Flt) (n : ℕ) (π : S → Equiv.Perm P) :
    (sectors Z).pooled n π ((Iso.pi e).mapF x) = (sectors X).pooled n π x :=
  ((AddFun.Link.relFlag_id_pi e x).pooled (AddFun.scales_id _) n π).trans (one_mul _)

theorem permCost_pi_mapF [Finite S] [Finite P] (e : ∀ i, X i ≅ₒ Z i)
    (x : (C.pi X).Flt) (π : S → Equiv.Perm P) :
    permCost π ((Iso.pi e).mapF x) = permCost π x :=
  ((AddFun.Link.relFlag_id_pi e x).permCost (AddFun.scales_id _) π).trans (one_mul _)

end Iso

variable [C.Tensor] [C.TensorVol]

theorem width_piTens [Fintype S] (Y : C.Obj) (x : (C.pi X).Flt)
    (c : S → ℝ) :
    (sectors (fun i => X i ⊗ₒ Y)).width ((piTens X Y).mapF (Y.tensRight.mapF x)) c =
      Y.vol * (sectors X).width x c :=
  (AddFun.Link.relFlag_piTens Y x).width Y.scales_tensRight c

theorem pooled_piTens [Fintype S] [Fintype P] (Y : C.Obj) (x : (C.pi X).Flt)
    (n : ℕ) (π : S → Equiv.Perm P) :
    (sectors (fun i => X i ⊗ₒ Y)).pooled n π ((piTens X Y).mapF (Y.tensRight.mapF x)) =
      Y.vol * (sectors X).pooled n π x :=
  (AddFun.Link.relFlag_piTens Y x).pooled Y.scales_tensRight n π

theorem permCost_piTens [Finite S] [Finite P] (Y : C.Obj) (x : (C.pi X).Flt)
    (π : S → Equiv.Perm P) :
    permCost π ((piTens X Y).mapF (Y.tensRight.mapF x)) =
      Y.vol * permCost π x :=
  (AddFun.Link.relFlag_piTens Y x).permCost Y.scales_tensRight π

end Obj
end OAI.NumberTheory.ShaFiniteness.Stage
