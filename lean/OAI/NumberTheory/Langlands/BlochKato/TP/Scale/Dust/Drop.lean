module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Fade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shadow

/-!
# Intersection test

On the H of a slot, use two projections:

* fog projection: quotient by a given-scale ball;
* reduction: quotient by the level modulus.

Vanishing under both is precisely membership in the image
of H of the intersection piece, under the simultaneous purity
laws for eligible bites. Thus literal intersection bounds at
the coefficient level still give useful bounds on classes here.
We only need the forward direction.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T} {i : ℤ}

/-! The map of intervals
`u/(u∩v) ↪ parent/v` fits in a vertical SES.
As in `chroma_vertical`; this uses that
`(u+v) ∩ stalk = (u ∩ stalk) + (v ∩ stalk)`.
-/

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]
variable (h : a.OK) {u v : F.A.Sub}
include h

private theorem inf_vert (hu : a.elig u) (hv : a.elig v) :
    (F.bite (u ⊓ v) u).Vertical (F.bite v a.parent) (F.bite (u ⊔ v) a.parent)
      (Sub.push inf_le_right (h.le hu)) (Sub.push le_sup_right le_rfl) where
  left := F.bitePush _ _
  right := F.bitePush _ _
  ses t := {
    inj := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨_, x, _, rfl⟩ e
      refine Subtype.ext ((Sub.cut_zero _ _ x).mpr ⟨x.2, ?_⟩)
      exact (Sub.cut_zero v a.parent ⟨_, h.le hu x.2⟩).mp (Subtype.ext_iff.mp e)
    surj := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨_, x, hx, rfl⟩, rfl⟩
    ex := by
      intro x
      constructor
      · rcases x with ⟨_, x, xt, rfl⟩
        intro e
        have z : x.val ∈ (F.w t ⊓ (u ⊔ v)).space :=
          ⟨xt, (Sub.cut_zero _ _ x).mp (Subtype.ext_iff.mp e)⟩
        rw [h.split hu hv, Sub.sup_space] at z
        obtain ⟨y, hy, w, hw, f⟩ := Submodule.mem_sup.mp z
        refine ⟨⟨_, ⟨y, hy.2⟩, hy.1, rfl⟩, Subtype.ext ?_⟩
        change (v.cut a.parent).f ⟨y, h.le hu hy.2⟩ = (v.cut a.parent).f x
        symm
        rw [← sub_eq_zero, ← map_sub, Sub.cut_zero]
        change x.val - y ∈ _
        rw [← f, add_sub_cancel_left]
        exact hw.2
      · rintro ⟨⟨_, x, _, rfl⟩, rfl⟩
        exact Subtype.ext ((Sub.cut_zero (u ⊔ v) a.parent ⟨_, h.le hu x.2⟩).mpr
          (le_sup_left (a := u) (b := v) x.2))
  }

end

private theorem fade_short (g : a.Good K) (t : T) (d : HR) :
    Short ((F.pieceIncl (a.b d)).map K t) ((g.toOK.fade d K).diag t) :=
  .ofSES {
    inj := F.pieceIncl_inj (g.toOK.b_le d) g.cover (g.fog_reg _) t
    surj := g.toOK.fade_surj d K t
    ex := fun _ => (g.toOK.fade_zero ..).trans g.toOK.mem_ball_piece
  }

private theorem inf_inj (g : a.Good K)
    (van : ∀ v, a.elig v → ((F.bite v a.parent).slot K t).Van (i-1))
    {u v} (hu : a.elig u) (hv : a.elig v) :
    Injective (((inf_vert g.toOK hu hv).left.map K t).H i) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  have s := g.sup hu hv
  obtain ⟨y, rfl⟩ := (((inf_vert g.toOK hu hv).short (g.reg s g.root (g.le s)) t).exact_δ_H
    (i-1) i (sub_add_cancel ..) x).mp e
  rw [(van _ s).elim y 0, map_zero]

variable {V : Fabric R T} {f : F.A ⟶d V.A} {p : ℕ}

private theorem lift_inf
    (h : a.Shadow p V f) (g : a.Good K)
    (van : ∀ v, a.elig v → ((F.bite v a.parent).slot K t).Van (i-1))
    (d : HR) (y : (F.slot K t).H i)
    (fd : ((g.toOK.fade d K).diag t).H i y = 0)
    (pz : (h.reduction.map K t).H i y = 0) :
    ∃ x, ((F.pieceIncl (a.b d ⊓ a.zone p)).map K t).H i x = y := by
  obtain ⟨x, rfl⟩ := ((fade_short g t d).exact_H i y).mp fd
  have hu := g.cloud d
  have hv := g.toOK.elig_zone p
  let r := F.pieceVertical (p := a.b d ⊓ a.zone p) inf_le_left
  have e : (r.right.map K t).H i x = 0 := by
    have sq : (h.compare_goes.map K t).comp
        (((inf_vert g.toOK hu hv).left.map K t).comp (r.right.map K t)) =
        (h.reduction.map K t).comp ((F.pieceIncl (a.b d)).map K t) :=
      Hom.ext_apply fun z => by
        obtain ⟨z, rfl⟩ := (F.piece _).rf_surj _ _ z
        rfl
    apply inf_inj g van hu hv
    apply (Hom.quasi_of_bijective _ (h.compare_slot_bijective K t) i).1
    have eq := congrArg (fun k => Hom.H k i x) sq
    simp only [Hom.comp_H, LinearMap.comp_apply, pz] at eq
    rwa [map_zero, map_zero]
  obtain ⟨w, rfl⟩ := ((r.short (g.reg (g.inf hu hv) hu inf_le_left) t).exact_H i x).mp e
  have inc : ((F.pieceIncl (a.b d)).map K t).comp (r.left.map K t) =
      (F.pieceIncl (a.b d ⊓ a.zone p)).map K t :=
    Hom.ext_apply fun z => by
      obtain ⟨z, rfl⟩ := (F.piece _).rf_surj _ _ z
      rfl
  exact ⟨w, by rw [← inc, Hom.comp_H]; rfl⟩

public theorem Shadow.drop
    (h : a.Shadow p V f) (g : a.Good K)
    (van : ∀ v, a.elig v → ((F.bite v a.parent).slot K t).Van (i-1))
    (d c : HR) (r : HZ)
    (gap : a.b d ⊓ a.zone p ≤ (a.b c).comap (a.act r))
    (y : (F.slot K t).H i)
    (fd : ((g.toOK.fade d K).diag t).H i y = 0)
    (pz : (h.reduction.map K t).H i y = 0) :
    ((g.toOK.fade c K).diag t).H i
      (((g.toOK.ball_drift K t).z r).H i y) = 0 := by
  obtain ⟨x, rfl⟩ := lift_inf h g van d y fd pz
  have e : ((g.toOK.fade c K).diag t).comp
      (((g.toOK.ball_drift K t).z r).comp ((F.pieceIncl (a.b d ⊓ a.zone p)).map K t)) =
      0 := by
    apply Hom.ext_apply
    intro z
    obtain ⟨z, rfl⟩ := (F.piece _).rf_surj _ _ z
    let z' : (F.w t).cx := ⟨z.val.val, z.2⟩
    have hz : (g.toOK.weft t).hz r z' ∈ (g.toOK.weft t).b c := gap z.val.2
    have fd' := (g.toOK.fade_zero c K t _).mpr (g.toOK.rf_mem_ball hz)
    exact fd'
  have eq := congrArg (fun k => Hom.H k i x) e
  rw [Hom.comp_H, Hom.comp_H, Hom.zero_H] at eq
  exact eq

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
