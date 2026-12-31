module

public import OAI.GroupTheory.Langlands.GC.Kummer
public import OAI.GroupTheory.Langlands.GC.Restriction

/-!
# Kummer bases
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {K L : Type} [Field K] [Field L] {p : ℕ}
  {G J : Type} [Group G] [Group J] [TopologicalSpace G] [TopologicalSpace J]
  {a : AbsGal K →ₜ* G} {b : AbsGal L →ₜ* J}
  {M : GMod G}

namespace KSeq

variable [NeZero p]

/-- Change absolute module. -/
@[expose] def adjust {M N : GMod (AbsGal K)} (c : KSeq p M)
    (f : GMod.Hom N M) (h : Function.Bijective f.f) : KSeq p N where
  i := c.i.comp f
  inj _ _ e := h.injective (c.inj e)
  exact x := (c.exact x).trans (by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := h.surjective y
      exact ⟨y,hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨f.f y,hy⟩)

@[expose] def restrict [CharZero K] (c : KSeq p (M.res a))
    (r : ClosureHom K L) (i : J →ₜ* G)
    (sq : ∀ g, i (b g) = a (r.galMap g)) :
    KSeq p ((M.res i).res b) :=
  (c.res r).adjust
    ⟨AddMonoidHom.id M,continuous_id,fun g x ↦
      show M.ρ (i (b g)) x = _ by rw [sq]; rfl⟩
    Function.bijective_id

theorem eval_κ {M : GMod (AbsGal K)} (c : KSeq p M) {x y} (hy : p • y = GM.base x) (g h) :
    c.i.f (M.evalH1 g h (c.κ x)) = (gm K).ρ g y - y := by
  obtain ⟨z,hz,hx,e⟩ := c.exists_rep_of hy
  rw [← hx, GMod.evalH1_cls _ _ hz,e]

end KSeq

variable [NeZero p] {U : Type} [AddCommGroup U]

/-- A saturated group of units computing H¹ via Kummer. -/
structure KBase (c : KSeq p (M.res a)) (u : U →+ Additive Kˣ) : Prop where
  cover : Function.Surjective a
  inj : Function.Injective u
  sat (x y) : p • x = u y → ∃ z, u z = x
  range : (M.resH a 1).range = (c.κ.comp u).range

namespace KBase

variable [CharZero K]

theorem full (sa : Function.Surjective a)
    (sr : Function.Surjective (M.resH a 1)) (c : KSeq p (M.res a)) :
    KBase c (AddMonoidHom.id (Additive Kˣ)) :=
  ⟨sa,Function.injective_id,fun x _ _ ↦ ⟨x,rfl⟩, AddSubgroup.ext fun x ↦
    ⟨fun _ ↦ c.κ_surj x,fun _ ↦ sr x⟩⟩

theorem absolute {M : GMod (AbsGal K)}
    (c : KSeq p (M.res (ContinuousMonoidHom.id _))) :
    KBase (M := M) (a := ContinuousMonoidHom.id _) c (AddMonoidHom.id (Additive Kˣ)) :=
  full (a := ContinuousMonoidHom.id _) (M := M) Function.surjective_id (fun x ↦ ⟨x,GMod.resH_id (A := M) x⟩) c

variable {u : U →+ Additive Kˣ} {c : KSeq p (M.res a)}
  (h : KBase c u) (t : M.Triv)

include h

private theorem exists_ι (t : M.Triv) (x) :
    ∃ y, GM.base (u y) = c.i.f x := by
  obtain ⟨z,hz⟩ := GM.of_inv (x := c.i.f x) (fun g ↦ by
    rw [← c.i.comm,GMod.res_act,t])
  obtain ⟨y,rfl⟩ := h.sat z 0 (GM.base_inj (by
    rw [map_nsmul,hz,map_zero,map_zero,← map_nsmul,c.kills,map_zero]))
  exact ⟨y,hz⟩

def ι (t : M.Triv) : M →+ U :=
  AddMonoidHom.mk' (fun x ↦ (h.exists_ι t x).choose) fun x y ↦
    h.inj (GM.base_inj (by
      rw [map_add u _ _,map_add GM.base,(h.exists_ι t _).choose_spec,(h.exists_ι t _).choose_spec,
        (h.exists_ι t _).choose_spec,map_add]))

theorem base_ι (x) :
    GM.base (u (h.ι t x)) = c.i.f x :=
  (h.exists_ι t x).choose_spec

theorem ι_inj : Function.Injective (h.ι t) :=
  fun _ _ e ↦ c.inj (by rw [← h.base_ι t,← h.base_ι t,e])

theorem exact_ι : Function.Exact (h.ι t) (p • ·) := by
  intro y
  change p • y = 0 ↔ _
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (c.exact (GM.base (u y))).mp (by
      rw [GMod.times_apply,← map_nsmul,← map_nsmul,hy,map_zero,map_zero])
    exact ⟨x,h.inj (GM.base_inj ((h.base_ι t x).trans hx))⟩
  · rintro ⟨x,rfl⟩
    rw [← map_nsmul]
    exact (congrArg (h.ι t) (c.kills x)).trans (map_zero _)

variable [IsTopologicalGroup G]

omit [CharZero K] [IsTopologicalGroup G] in
private theorem exists_π (x) : ∃ y, M.resH a 1 y = c.κ (u x) :=
  show _ ∈ (M.resH a 1).range from h.range.symm ▸ ⟨x,rfl⟩

def π : U →+ M.H 1 :=
  AddMonoidHom.mk' (fun x ↦ (h.exists_π x).choose) fun x y ↦
    M.resH_injective_one a h.cover (by
      rw [map_add (M.resH a 1),(h.exists_π _).choose_spec,(h.exists_π _).choose_spec,
        (h.exists_π _).choose_spec,map_add,map_add])

omit [CharZero K] in
theorem res_π (x) : M.resH a 1 (h.π x) = c.κ (u x) :=
  (h.exists_π x).choose_spec

omit [CharZero K] in
theorem π_surj : Function.Surjective h.π := by
  intro y
  obtain ⟨x,hx⟩ := show M.resH a 1 y ∈ (c.κ.comp u).range by rw [← h.range]; exact ⟨y,rfl⟩
  exact ⟨x,M.resH_injective_one a h.cover ((h.res_π x).trans hx)⟩

theorem exact_π : Function.Exact (p • ·) h.π := by
  intro x
  rw [← (M.resH_injective_one a h.cover).eq_iff,h.res_π,map_zero,c.κ_zero]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := h.sat y x hy
    exact ⟨y,h.inj ((map_nsmul ..).trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨u y,(map_nsmul ..).symm⟩

omit [CharZero K] in
theorem eval_π {x y} (hy : p • y = GM.base (u x)) (g hg) :
    c.i.f (M.evalH1 (a g) hg (h.π x)) = (gm K).ρ g y - y := by
  rw [← M.evalH1_res,h.res_π,c.eval_κ hy]

end KBase

end OAI.GroupTheory.Langlands.GC
