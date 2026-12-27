module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease.Latch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CupDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TensorOf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pair.Kunneth

/-!
# Relative suspension via cup with the twisting class

Crossing a diagram with the punctured line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease

open CategoryTheory Function Dia QP Sing
open scoped TensorProduct Common.Analytic

variable {k : Type} [Field k]

namespace Arc

/-! ## Künneth and the reset summand -/

private theorem arc_exact
    {A W T : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup T] [Module ℚ T]
    (p : A →ₗ[ℚ] W →ₗ[ℚ] T) (h : Bijective (TensorProduct.lift p))
    (u : W) (ev : W →ₗ[ℚ] ℚ) (hu : ev u = 1)
    (r : T →ₗ[ℚ] T)
    (hr : ∀ x w, r (p x w) = p x (w - ev w • u)) :
    Injective (p.flip u) ∧ Exact (p.flip u) r := by
  constructor
  · intro x y e
    have t : x ⊗ₜ[ℚ] u = y ⊗ₜ u := h.injective <| by
      rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul]
      exact e
    replace t := congrArg (TensorProduct.rid ℚ A ∘ ev.lTensor A) t
    simpa [hu] using t
  · intro z
    constructor
    · intro e
      have q : z - r z ∈ (p.flip u).range := by
        clear e
        obtain ⟨a,rfl⟩ := h.surjective z
        induction a with
        | add x y hx hy =>
          rw [map_add,map_add,add_sub_add_comm]
          exact add_mem hx hy
        | tmul x w =>
          rw [TensorProduct.lift.tmul,hr,map_sub,map_smul,sub_sub_cancel]
          exact Submodule.smul_mem _ _ ⟨x,rfl⟩
      rw [e,sub_zero] at q
      exact q
    · rintro ⟨x,rfl⟩
      rw [LinearMap.flip_apply,hr,hu,one_smul,sub_self,map_zero]


variable (D : Dia (QP k)) (s : k →+* ℂ)

abbrev punct (k : Type) [Field k] := of (gm k)
def start (k : Type) [Field k] : gm k ⟶ gm k := (gm k).toTrivial ≫ gmOne k
abbrev spin := D.tensor (punct k)
def rest := D.id.tensor (ofHom (start k))

abbrev H := D.ev (beth s)

abbrev cup : (H D s).Pair (H (punct k) s) (H (spin D) s) :=
  D.ptCup (punct k) s ℚ

def wind : (H D s).Hom (H (spin D) s) 1 where
  toAddMonoidHom := ((cup D s).overQ.flip ((gmMark s).winding ℚ)).toAddMonoidHom
  map_deg := fun _ _ h => (cup D s).deg h (gmMark s).deg_winding
  d_map := by intro x; rw [DG.d_H,DG.d_H,map_zero,tw_zero]

lemma wind_ap (x) : wind D s x = cup D s x ((gmMark s).winding ℚ) := rfl

variable {D} {E : Dia (QP k)}

lemma cup_natural (f : D ⟶ᵈ E) (g : punct k ⟶ᵈ punct k) (x y) :
    (f.tensor g).ev (beth s) (cup E s x y) =
      cup D s (f.ev (beth s) x) (g.ev (beth s) y) :=
  tensor_ptCup f g s ℚ x y

lemma wind_natural (f : D ⟶ᵈ E) (x) :
    (f.tensor (punct k).id).ev (beth s) (wind E s x) =
      wind D s (f.ev (beth s) x) := by
  rw [wind_ap,cup_natural,Hom.ev_id, DG.id_apply, wind_ap]

variable (D)

private lemma reset_ap {X : Type} [TopologicalSpace X] (c : CircleMark X)
    (x : X) (w : Betti X ℚ) :
    bPull (f := fun _ : X => x) continuous_const ℚ w =
      w - evalLoop c.loop w • c.winding ℚ := by
  exact (bPull_const X x w).trans <| eq_sub_iff_add_eq.mpr (by
    have h : bAtPt x w = bAtPt c.base w := by
      conv_lhs => rw [← c.decomp w]
      simp [CircleMark.bAtPt_wind]
    rw [h, CircleMark.smul_winding]
    exact c.decomp _)

lemma start_ap (w : H (punct k) s) :
    (ofHom (start k)).ev (beth s) w =
      w - evalLoop (gmMark s).loop w • (gmMark s).winding ℚ :=
  reset_ap (gmMark s) ((gmOne k).hom.app s ()) w

lemma wind_exact :
    Injective (wind D s) ∧ Exact (wind D s) ((rest D).ev (beth s)) :=
  arc_exact (cup D s).overQ
    (D.ptCup_kunneth (punct k) s ℚ).bijective_tensor
    ((gmMark s).winding ℚ)
    (evalLoop (gmMark s).loop |>.toRatLinearMap) (gmMark s).evalLoop_winding
    ((rest D).ev (beth s)).overQ (by
      intro x w
      rw [rest, DG.Hom.overQ_apply, DG.Pair.overQ_apply,
        cup_natural, Hom.ev_id, DG.id_apply, start_ap]
      rfl)

-- Shorthand to align DG presentations in signatures
abbrev real (b : k →+* Qbar) : Rzn (H D (arch b)) := D.realize b

lemma wind_seat (b : k →+* Qbar) :
    (real D b).Hom ((real (spin D) b).twist 1)
      (wind D (arch b)).overQ (seat b) := by
  have u := ((D.pair_seat_ptCup (punct k) b).flip.compl₁₂
    (hom_gm_winding_seat b) Rzn.Hom.id).twist 1 0
  rw [Rzn.twist_tate, neg_add_cancel, Rzn.tate_zero, Rzn.twist_zero, add_zero] at u
  have v := u.apply_unit
  change (real D b).Hom ((real (spin D) b).twist 1)
    ((cup D (arch b)).overQ.flip ((1 : ℚ) • (gmMark (arch b)).winding ℚ)) (seat b) at v
  rw [one_smul] at v
  exact v

end Arc


namespace Step

open Arc

variable {C : Type*} [Category C]
variable (S T : Step C k) (D : Dia C)

abbrev Arc := spin (S.Pair D)

/-- Identification for the product diagram with the punctured line. -/
def lens : (S.Arc D).Iso (S.Yard D) :=
  ((S.Pair D).tensorOf (gm k)).trans ((D.nat S.i).mapConeIso (ProdCat.right _))

lemma lens_rest :
    rest (S.Pair D) ≫ᵈ (S.lens D).hom =
      (S.lens D).hom ≫ᵈ S.yardReset D := by
  rw [rest,lens,Dia.Iso.hom_trans, ← Hom.post_assoc,
    tensorOf_natural_of, Hom.post_assoc, Hom.post_assoc, yardReset_eq]
  exact congrArg (((S.Pair D).tensorOf (gm k)).hom ≫ᵈ ·)
    ((D.nat S.i).nat_cone (ProdCat.rightMap (start k)))

lemma Pass.lens_sq {S T} (g : Pass S T) :
    (g.pair D).tensor (punct k).id ≫ᵈ (T.lens D).hom =
      (S.lens D).hom ≫ᵈ g.yard D := by
  rw [lens,lens,Dia.Iso.hom_trans,Dia.Iso.hom_trans,← Hom.post_assoc]
  have e :
      (g.pair D).tensor (punct k).id ≫ᵈ ((T.Pair D).tensorOf (gm k)).hom =
      ((S.Pair D).tensorOf (gm k)).hom ≫ᵈ (g.pair D).map (ProdCat.right _) :=
    tensorOf_natural (g.pair D) (gm k)
  rw [e, Hom.post_assoc, Hom.post_assoc, pair, across]
  exact congrArg (((S.Pair D).tensorOf (gm k)).hom ≫ᵈ ·)
    (map_coneMap (D.nat g.y) (D.nat g.x) (by rw [← nat_comp, ← nat_comp, g.ix]) (ProdCat.right (gm k)))

def gate : S.Arc D ⟶ᵈ S.Court D := (S.lens D).hom ≫ᵈ S.crossIn D

lemma gate_reset :
    S.gate D ≫ᵈ S.courtReset D =
      rest (S.Pair D) ≫ᵈ S.gate D := by
  rw [gate,Hom.post_assoc,in_reset,← Hom.post_assoc,← lens_rest,Hom.post_assoc]

lemma Pass.gate_sq {S T} (g : Pass S T) :
    S.gate D ≫ᵈ g.court D =
      (g.pair D).tensor (punct k).id ≫ᵈ T.gate D := by
  rw [gate,gate,Hom.post_assoc,natural_in, ← Hom.post_assoc, ← lens_sq,Hom.post_assoc]

variable (s : k →+* ℂ)

lemma gate_bijective : Bijective ((S.gate D).ev (beth s)) := by
  rw [gate,Hom.ev_post]
  exact ((S.lens D).ev_bijective (beth s)).comp (S.in_bijective D s)

/-- Wind and return to the closed relative cone. -/
def crank : (H (S.Pair D) s).Hom (H (S.Court D) s) 1 :=
  (((S.gate D).ev (beth s)).inverse₀ (S.gate_bijective D s)).composeLeft
    (wind (S.Pair D) s)

lemma gate_crank (x) : (S.gate D).ev (beth s) (S.crank D s x) = wind (S.Pair D) s x := by
  rw [crank,DG.Hom.composeLeft_apply,DG.Hom.apply_inverse₀]

lemma crank_injective : Injective (S.crank D s) := fun _ _ e =>
  (wind_exact (S.Pair D) s).1 (by rw [←gate_crank, ←gate_crank, e])

lemma crank_exact : Exact (S.crank D s) ((S.courtReset D).ev (beth s)) := by
  intro x
  rw [← (S.gate_bijective D s).injective.eq_iff, map_zero,
    ev_ev,gate_reset,← ev_ev,(wind_exact (S.Pair D) s).2]
  exact exists_congr (fun _ => by rw [← gate_crank,(S.gate_bijective D s).injective.eq_iff])

lemma Pass.crank_natural {S T} (g : Pass S T) (x) :
    (g.court D).ev (beth s) (T.crank D s x) =
      S.crank D s ((g.pair D).ev (beth s) x) := by
  apply (S.gate_bijective D s).injective
  rw [ev_ev,gate_sq,← ev_ev,gate_crank,gate_crank,wind_natural]

private theorem acts {A B : Dia (QP k)} (u : A ⟶ᵈ B) (b : k →+* Qbar) :
    (real B b).Hom (real A b) (u.ev (beth (arch b))).overQ (seat b) :=
  u.hom_seat b

lemma crank_seat (b : k →+* Qbar) :
    (real (S.Pair D) b).Hom ((real (S.Court D) b).twist 1)
      (S.crank D (arch b)).overQ (seat b) := by
  apply ((acts (S.gate D) b).twist 1).cancel_inj (S.gate_bijective D (arch b)).injective
  have e : ((S.gate D).ev (beth (arch b))).overQ ∘ₗ (S.crank D (arch b)).overQ =
      (wind (S.Pair D) (arch b)).overQ := LinearMap.ext (S.gate_crank D (arch b))
  rw [e]
  exact wind_seat (S.Pair D) b


/-- One-step suspension, a natural split injection in total degree 1,
an isomorphism onto the summand cut out by the time-one projector. -/
def latch : (H (S.Pair D) s).Hom (H (D.map S.Z) s) 1 :=
  ((D.nat S.j).ι.ev (beth s)).composeLeft (S.crank D s)

lemma latch_injective : Injective (S.latch D s) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  apply (S.crank_injective D s).eq_iff' (map_zero _)|>.mp
  exact S.forget_detect D s _ ((S.crank_exact D s _).mpr ⟨x,rfl⟩) e

lemma latch_exact : Exact (S.latch D s) ((D.nat S.e).ev (beth s)) := by
  intro z
  constructor
  · intro h
    obtain ⟨y,t,rfl⟩ := S.forget_range D s z h
    obtain ⟨x,rfl⟩ := (S.crank_exact D s _).mp t
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    rw [latch,DG.Hom.composeLeft_apply,forget_e,
      (S.crank_exact D s _).mpr ⟨x,rfl⟩,map_zero]

lemma Pass.latch_natural {S T} (g : Pass S T) (x) :
    (D.nat g.z).ev (beth s) (T.latch D s x) =
      S.latch D s ((g.pair D).ev (beth s) x) := by
  rw [latch,latch,DG.Hom.composeLeft_apply,DG.Hom.composeLeft_apply,
    ev_ev,←natural_ι, ← ev_ev, crank_natural]

variable (b : k →+* Qbar)

lemma latch_seat :
    (real (S.Pair D) b).Hom ((real (D.map S.Z) b).twist 1)
      (S.latch D (arch b)).overQ (seat b) :=
  ((acts (D.nat S.j).ι b).twist 1).comp (S.crank_seat D b)


private lemma slice {P Z : Dia (QP k)}
    (f : (H P (arch b)).Hom (H Z (arch b)) 1)
    (h : (real P b).Hom ((real Z b).twist 1) f.overQ (seat b))
    (j : Injective f) (i : ℤ) :
    ∃ g, (P.realizeN b i).Hom ((Z.realizeN b (i+1)).twist 1)
      g (seat b) ∧ Injective g := by
  let g : ((P.pt (arch b)).B ℚ).Hom ((Z.pt (arch b)).B ℚ) 1 := f
  refine ⟨g.sliceMapQ i _ rfl,?_,fun _ _ e => Subtype.ext (j (congrArg Subtype.val e))⟩
  apply ((Z.hom_sliceIn b _).twist 1).cancel_inj (DG.sliceIn_injective ..)
  exact h.comp (P.hom_sliceIn b i)

lemma launch (i : ℤ) :
    ∃ f, ((S.Pair D).realizeN b i).Hom (((D.map S.Z).realizeN b (i+1)).twist 1)
      f (seat b) ∧ Injective f :=
  slice b (S.latch D (arch b)) (S.latch_seat D b) (S.latch_injective D (arch b)) i

end Step

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease
