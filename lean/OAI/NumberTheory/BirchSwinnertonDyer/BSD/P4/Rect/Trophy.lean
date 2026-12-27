module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bracket

/-!
# Splitting the leg quotient

Across cutoff and pole. `Winner` need only be constructed at
one pole (at the peak cutoff).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log

section

variable {R : Type} [Ring R]
variable {A B C : Raw R} {S : Subring R}

namespace IsoOver

/-- Inverse. -/
def hinv {f : A ⟶ B} (h : IsoOver f S) : B ⟶ A :=
  @CategoryTheory.inv _ _ _ _ f h.iso

variable {f : A ⟶ B} (h : IsoOver f S)

@[reassoc] theorem hinv_hom : h.hinv ≫ f = 𝟙 _ :=
  letI := h.iso
  IsIso.inv_hom_id _

@[reassoc] theorem hom_hinv : f ≫ h.hinv = 𝟙 _ :=
  letI := h.iso
  IsIso.hom_inv_id _

theorem over_hinv : h.hinv.over S := h.back'

theorem reverse : IsoOver h.hinv S :=
  .mk' f h.hinv_hom h.hom_hinv h.over_hinv h.over

include h

theorem comp {g : B ⟶ C} (k : IsoOver g S) : IsoOver (f ≫ g) S :=
  .mk' (k.hinv ≫ h.hinv) (by rw [Category.assoc,k.hom_hinv_assoc,h.hom_hinv])
    (by rw [Category.assoc,h.hinv_hom_assoc,k.hinv_hom])
    (h.over.comp k.over) (k.over_hinv.comp h.over_hinv)

end IsoOver


structure Half (S : Subring R) (f : A ⟶ B) (g : B ⟶ C) : Prop where
  over : g.over S
  zero : f ≫ g = 0
  split : ∃ σ τ, σ ≫ g = 𝟙 _ ∧ g ≫ σ + τ ≫ f = 𝟙 _ ∧ σ.over S ∧ τ.over S


namespace Half

attribute [reassoc] zero

theorem epi {f : A ⟶ B} {g : B ⟶ C} (h : Half S f g) : Epi g :=
  let ⟨σ,_,e,_⟩ := h.split
  (SplitEpi.mk σ e).epi

/-- Descend splitting to a quotient. -/
theorem descend {A' B' : Raw R} {f' : A' ⟶ B'} {f : A ⟶ B}
    {g' : B' ⟶ C} {g : B ⟶ C} (h : Half S f g)
    (p : A ⟶ A') (q : B ⟶ B') (m : B' ⟶ B)
    (mq : m ≫ q = 𝟙 _) (ep : Epi p)
    (left : p ≫ f' = f ≫ q) (right : q ≫ g' = g)
    (P : p.over S) (Q : q.over S) (M : m.over S) :
    Half S f' g' := by
  have mg : m ≫ g = g' := by rw [←right, ← Category.assoc,mq,Category.id_comp]
  obtain ⟨σ,τ,e,r,U,V⟩ := h.split
  refine ⟨mg ▸ M.comp h.over, ?_, σ ≫ q, m ≫ τ ≫ p, ?_, ?_, U.comp Q, M.comp (V.comp P)⟩
  · rw [← cancel_epi p, ← Category.assoc,left,Category.assoc,right,h.zero,comp_zero]
  · rw [Category.assoc,right,e]

  · have w := congrArg (fun x => m ≫ x ≫ q) r
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc, Category.id_comp,mq] at w
    rw [←mg,Category.assoc,Category.assoc,Category.assoc,left,w]

/-- Variance. -/
theorem iso {A' B' : Raw R} {f' : A' ⟶ B'} {f : A ⟶ B}
    {g : B ⟶ C} (h : Half S f g)
    {p : A' ⟶ A} {q : B' ⟶ B}
    (P : IsoOver p S) (Q : IsoOver q S)
    (left : f' ≫ q = p ≫ f) :
    Half S f' (q ≫ g) := by
  have := Q.iso
  have := P.reverse.iso
  refine h.descend P.hinv Q.hinv q Q.hom_hinv inferInstance ?_ (Q.hinv_hom_assoc _) P.over_hinv
    Q.over_hinv Q.over
  rw [← cancel_mono q,Category.assoc,left,Category.assoc,Q.hinv_hom,
    Category.comp_id,P.hinv_hom_assoc]

end Half
end


namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary) {p : Packet} (hp : Here C p.face)

structure Winner (hp : Here C p.face) (K : Raw C.R.W.AQ) where
  out (c a) : D.uq Y p c a ⟶ K
  ratchet_out {c d} (e : c ≤ d) (a) :
    D.ratchet Y hp a e ≫ out d a = out c a
  hoist_out (c) {a b} (g : a ≤ b) :
    D.hoist Y p c a b ≫ out c b = out c a
  over (c a) : (out c a).over (C.inBlockQ (D.foot p.face))
  half {c} (h : p.slab.hi ≤ c) (a) : Half (C.inBlockQ (D.foot p.face))
    (D.ratchet Y hp a (p.slab.bottom_hi.trans h)) (out c a)

attribute [reassoc] Winner.ratchet_out Winner.hoist_out

variable {c d : ℝ} {a b : Caps}

/-- Carry between arbitrary poles. -/
def sling (c) (a b) : D.uq Y p c a ⟶ D.uq Y p c b :=
  D.hoist Y p c a (a ⊔ b) ≫ (D.iso_hoist Y hp c le_sup_right).hinv


@[reassoc] theorem sling_hoist (c) {u} (ha : a ≤ u) (hb : b ≤ u) :
    D.sling Y hp c a b ≫ D.hoist Y p c b u = D.hoist Y p c a u := by
  rw [sling,← D.hoist_hoist Y hp c le_sup_right (sup_le ha hb),Category.assoc,
    IsoOver.hinv_hom_assoc,D.hoist_hoist Y hp c le_sup_left (sup_le ha hb)]


theorem sling_self (c a) : D.sling Y hp c a a = 𝟙 _ :=
  IsoOver.hom_hinv _

theorem iso_sling (c a b) : IsoOver (D.sling Y hp c a b) (C.inBlockQ (D.foot p.face)) :=
  (D.iso_hoist Y hp c le_sup_left).comp (D.iso_hoist Y hp c le_sup_right).reverse

@[reassoc] theorem hoist_sling (c) (e : a ≤ b) (t) :
    D.hoist Y p c a b ≫ D.sling Y hp c b t = D.sling Y hp c a t := by
  have l : b ≤ b ⊔ t := le_sup_left
  have := (D.iso_hoist Y hp c (le_sup_right (a := b) (b := t))).iso
  rw [← cancel_mono (D.hoist Y p c t (b ⊔ t)),Category.assoc,
    D.sling_hoist Y hp c l le_sup_right,D.hoist_hoist Y hp c e l,
    D.sling_hoist Y hp c (e.trans l) le_sup_right]

@[reassoc] theorem ratchet_sling (e : c ≤ d) (a b) :
    D.ratchet Y hp a e ≫ D.sling Y hp d a b =
    D.sling Y hp c a b ≫ D.ratchet Y hp b e := by
  have l : a ≤ a ⊔ b := le_sup_left
  have r : b ≤ a ⊔ b := le_sup_right
  have := (D.iso_hoist Y hp d r).iso
  rw [← cancel_mono (D.hoist Y p d b (a ⊔ b)),Category.assoc,Category.assoc,
    D.sling_hoist Y hp d l r,
    D.ratchet_hoist Y hp e l,D.ratchet_hoist Y hp e r,D.sling_hoist_assoc Y hp c l r]


def crash (c a) : D.uq Y p c a ⟶ D.uq Y p p.slab.hi a :=
  D.ratchet Y hp a (le_max_left c p.slab.hi) ≫
    (D.iso_ratchet Y hp a le_rfl (le_max_right ..)).hinv

theorem crash_over (c a) : (D.crash Y hp c a).over (C.inBlockQ (D.foot p.face)) :=
  (D.ratchet_over Y hp a _).comp (IsoOver.over_hinv _)

theorem iso_crash (h : p.slab.hi ≤ c) (a) :
    IsoOver (D.crash Y hp c a) (C.inBlockQ (D.foot p.face)) :=
  (D.iso_ratchet Y hp a h _).comp (D.iso_ratchet Y hp a le_rfl _).reverse

@[reassoc] theorem crash_ratchet (e : c ≤ d) (h : p.slab.hi ≤ d) (a) :
    D.crash Y hp c a ≫ D.ratchet Y hp a h = D.ratchet Y hp a e := by
  rw [crash,← D.ratchet_ratchet Y hp a (le_max_right ..) (max_le e h),
    Category.assoc,IsoOver.hinv_hom_assoc,ratchet_ratchet]

theorem crash_hi (a) : D.crash Y hp p.slab.hi a = 𝟙 _ :=
  IsoOver.hom_hinv _

@[reassoc] theorem ratchet_crash (e : c ≤ d) (a) :
    D.ratchet Y hp a e ≫ D.crash Y hp d a = D.crash Y hp c a := by
  have h := le_max_right d p.slab.hi
  have := (D.iso_ratchet Y hp a le_rfl h).iso
  rw [← cancel_mono (D.ratchet Y hp a h),Category.assoc,
    D.crash_ratchet Y hp (le_max_left ..) h, ratchet_ratchet,
    D.crash_ratchet Y hp (e.trans (le_max_left ..)) h]


def route (b c a) : D.uq Y p c a ⟶ D.uq Y p p.slab.hi b :=
  D.sling Y hp c a b ≫ D.crash Y hp c b

@[reassoc] theorem ratchet_route (e : c ≤ d) (a b) :
    D.ratchet Y hp a e ≫ D.route Y hp b d a = D.route Y hp b c a := by
  rw [route,ratchet_sling_assoc,ratchet_crash,route]

@[reassoc] theorem hoist_route (c) (g : a ≤ b) (u) :
    D.hoist Y p c a b ≫ D.route Y hp u c b = D.route Y hp u c a := by
  rw [route,D.hoist_sling_assoc Y hp c g,route]

theorem route_over (b c a) : (D.route Y hp b c a).over (C.inBlockQ (D.foot p.face)) :=
  (D.iso_sling Y hp c a b).over.comp (D.crash_over Y hp c b)

theorem iso_route (b) (h : p.slab.hi ≤ c) (a) :
    IsoOver (D.route Y hp b c a) (C.inBlockQ (D.foot p.face)) :=
  (D.iso_sling Y hp c a b).comp (D.iso_crash Y hp h b)

theorem route_hi (b) : D.route Y hp b p.slab.hi b = 𝟙 _ := by
  rw [route,sling_self,crash_hi,Category.comp_id]


namespace Winner

variable {D Y hp} {K : Raw C.R.W.AQ}
variable {π : D.uq Y p p.slab.hi b ⟶ K}

def extend (hπ : Half (C.inBlockQ (D.foot p.face)) (D.ratchet Y hp b p.slab.bottom_hi) π) :
    D.Winner Y hp K where
  out c a := D.route Y hp b c a ≫ π

  ratchet_out e a := D.ratchet_route_assoc Y hp e a b _
  hoist_out c _ _ g := D.hoist_route_assoc Y hp c g b _
  over c a := (D.route_over Y hp b c a).comp hπ.over
  half h a := hπ.iso (D.iso_sling Y hp _ a b) (D.iso_route Y hp b h a) (by
    rw [ratchet_route,← D.ratchet_route Y hp p.slab.bottom_hi a b,route,
      crash_hi,Category.comp_id,ratchet_sling])

theorem extend_out (hπ : Half (C.inBlockQ (D.foot p.face)) (D.ratchet Y hp b p.slab.bottom_hi) π) :
    (extend hπ).out p.slab.hi b = π := by
  simp only [extend, route_hi, Category.id_comp]

variable (T : D.Winner Y hp K)

@[reassoc] theorem crash_out (c a) :
    D.crash Y hp c a ≫ T.out p.slab.hi a = T.out c a := by
  rw [← T.ratchet_out (le_max_right c _), D.crash_ratchet_assoc Y hp (le_max_left ..), ratchet_out]

@[reassoc] theorem sling_out (c a b) :
    D.sling Y hp c a b ≫ T.out c b = T.out c a := by
  rw [← T.hoist_out c (show b ≤ a ⊔ b from le_sup_right),
    D.sling_hoist_assoc Y hp c le_sup_left le_sup_right, T.hoist_out c le_sup_left]

@[reassoc] theorem route_out (b c a) :
    D.route Y hp b c a ≫ T.out p.slab.hi b = T.out c a := by
  rw [route, Category.assoc, crash_out, sling_out]


theorem unique (T' : D.Winner Y hp K)
    (e : T.out p.slab.hi b = T'.out p.slab.hi b) : T = T' := by
  have eq : T.out = T'.out := by
    funext c a
    rw [← T.route_out b, e, route_out]
  cases T; cases T'; cases eq; rfl

end Winner

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
