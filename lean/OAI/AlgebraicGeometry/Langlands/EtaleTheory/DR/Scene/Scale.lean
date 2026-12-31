module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Ticket
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Printed

/-! Scale on a Scene. Implications for Printed and degree zero cells. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Forms Laurent Laurent.Grid

variable {K : Type} [Field K] {d p m n : ℕ}

namespace Scene

variable {Y : Over (spec K)} {S : Scene Y} {P : Skin (Idx d) S.B}

structure Scale (S : Scene Y) (P : Skin (Idx d) S.B) where
  tag {n : ℕ} (w : W d n) : Ticket w ((S.patch P).obj w)
  base (w : W d 0) : (tag w).Base
  lens {n : ℕ} (w : W d (n+1)) : (tag w).Lens
  natural {m n : ℕ} (α : Δ m n) (w : W d n) (x) :
    (tag w).ρ ((tag (w ∘ α)).a.res (tag w).a (P.face S.π α w) x) = (tag (w ∘ α)).ρ x

namespace Scale

variable (c : Scale S P)

lemma bright (w : W d n) : (c.tag w).Bright := by
  cases n with
  | zero =>
    exact (c.tag w).bright_origin (c.base w)
      (Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨i,_⟩; exact i.elim0))
  | succ => exact (c.lens w).bright

variable (S P) in
abbrev upper (p : ℕ) : CoAb := (P.loom S.π (forms (spot p) K)).row p

variable (S P) in
abbrev lower (p : ℕ) : CoAb := ((P.pull S.j).loom S.p (forms (spot p) K)).row p

variable (S P) in
abbrev arrow (p) : (upper S P p).trail.Hom (lower S P p).trail :=
  ((S.patch P).weave (forms (spot p) K)).trail p

def beam (p) : (upper S P p).trail.Hom (grid K d).trail :=
  CoAb.trailMap _ _ (fun _ => {
    toFun x w := (c.tag w).ray p (x w)
    map_zero' := funext fun _ => map_zero _
    map_add' _ _ := funext fun _ => map_add _ _ _
  }) (fun α x => funext fun w =>
    ((c.tag _).natural (c.tag w) (P.face S.π α w) (c.natural α w) (x _)).symm)

lemma inj (p n) : Function.Injective ((c.beam p).f n) :=
  fun _ _ h => funext fun w => (c.tag w).inj _ (congrFun h w)

lemma lands (p n x) : (c.beam p).f n x ∈ L p :=
  fun w => (c.tag w).lands (x w)

lemma restrict (p n x) : (arrow S P p).f n x = 0 ↔ (c.beam p).f n x ∈ R p :=
  ⟨fun h w => (c.bright w).restrict (x w) (congrFun h w),
    fun h => funext fun w => ((c.bright w).restrict_iff _).mpr (h w)⟩

lemma lift_zero {y : Table K d n} (h : y ∈ L 0) : ∃ x, (c.beam 0).f n x = y := by
  choose x e using fun w => (c.tag w).ray_zero (h w)
  exact ⟨x,funext e⟩

include c

lemma clear (p) : (arrow S P p).ClearRow where
  surj n y := by
    choose x e using fun w => (c.bright w).surj p (y w)
    exact ⟨x,funext e⟩
  zero x h z :=
    c.inj p 0 ((r_start ((c.restrict p 0 x).mp h) ((c.beam p).cocycle z)).trans (map_zero _).symm)
  succ n x h z := by
    obtain ⟨y,l,a⟩ := r_fill ((c.restrict p _ x).mp h) ((c.beam p).cocycle z)
    choose t e f using fun w => (c.bright w).lift (l w)
    have d : (c.beam p).f n t = y := funext e
    exact ⟨t,funext f,c.inj _ _ (by erw [← Cx.Hom.comm,d]; exact a)⟩

lemma printed (h : P.fam.Cover zariski) : S.Printed :=
  ⟨_, inferInstance, P, h, ⟨fun w => (c.tag w).a⟩, ⟨fun w => (c.tag w).b⟩,
    Skin.Arrow.ink_of_spot (fun p => c.clear p)⟩

lemma zero_mod {n} (x)
    (h : (lower S P 0).trail.d n ((arrow S P 0).f n x) = 0) :
    alt ((c.beam 0).f n x) ∈ R 0 := by
  rw [Cx.Hom.comm] at h
  change (grid K d).trail.d n _ ∈ _
  rw [Cx.Hom.comm]
  exact (c.restrict _ _ _).mp h

lemma pureRow (h : 0 < d) : (lower S P 0).trail.PureRow where
  zero y z := by
    obtain ⟨x,rfl⟩ := (c.clear 0).surj 0 y
    exact (c.restrict 0 _ _).mpr (start_mod h (c.lands 0 _ x) (c.zero_mod x z))
  succ n y z := by
    obtain ⟨x,rfl⟩ := (c.clear 0).surj _ y
    obtain ⟨w,l,e⟩ := fill_mod h (c.lands 0 _ x) (c.zero_mod x z)
    obtain ⟨w,rfl⟩ := c.lift_zero l
    refine ⟨(arrow S P 0).f n w, Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [Cx.Hom.comm,← map_sub,c.restrict,map_sub,← Cx.Hom.comm]
    exact e

end Scale
end Scene
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
