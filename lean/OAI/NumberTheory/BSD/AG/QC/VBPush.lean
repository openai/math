module
public import OAI.NumberTheory.BSD.AG.QC.FLF
public import OAI.NumberTheory.BSD.AG.VB.Sheaf

/-!
# Pushforward of vector bundles

`VB.IsPush f E ε` with `ε : E.pull f ⟶ᵥ F` means E presents
the sheaf pushforward of F along f. Equivalently ε acts bijectively
on sections on each open (on the right, sections on the inverse
image). We give the adjunction and locality. For f finite locally
free over QCS base, pushforward exists.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

variable {X Y Z : Space} {E : VB X} {F : VB Y} {G : VB Z}
variable {f : AG.Hom Y X} {ε : E.pull f ⟶ᵥ F}

theorem bij_iff_of_square {A : Type*} {B : Type*} {C : Type*} {D : Type*} {u : A → B} {v : C → D}
    {p : A → C} {q : B → D} (hp : Function.Bijective p)
    (hq : Function.Bijective q) (e : ∀ a, v (p a) = q (u a)) :
    Function.Bijective v ↔ Function.Bijective u := by
  rw [← hp.of_comp_iff, ← hq.of_comp_iff' u]
  exact iff_of_eq (congrArg Function.Bijective (funext e))

namespace VB

def IsPush (f : AG.Hom Y X) (E : VB X) {F : VB Y} (ε : E.pull f ⟶ᵥ F) : Prop :=
  (shOfPull f ε).IsPush

theorem bijective_shOfPull_Γ_iff :
    Function.Bijective (shOfPull f ε).Γ ↔
      Function.Bijective (fun s => ε.Γ (E.Γpull f s)) :=
  bij_iff_of_square E.shΓ.bijective F.shΓ.bijective (shOfPull_Γ f ε)

set_option backward.isDefEq.respectTransparency false in
theorem isPush_id_iff {V : VB X} {u : V ⟶ᵥ E} :
    IsPush (.id X) V u ↔ u.Bij := by
  rw [IsPush, shOfPull_id, Sh.Map.isPush_id_iff, Hom.bij_iff_sh]

namespace IsPush

theorem sh (h : IsPush f E ε) : (shOfPull f ε).IsPush := h

theorem Γ (h : IsPush f E ε) : Function.Bijective (fun s => ε.Γ (E.Γpull f s)) :=
  bijective_shOfPull_Γ_iff.mp h.sh.Γ

theorem comp_iff (h : IsPush f E ε) (g : AG.Hom X Z) (u : G.pull g ⟶ᵥ E) :
    IsPush (g.comp f) G (ε.comp (u.pull f)) ↔ IsPush g G u := by
  rw [IsPush, IsPush, ← shOfPull_comp]
  exact h.sh.comp_iff _

theorem comp {g : AG.Hom X Z} {u : G.pull g ⟶ᵥ E}
    (h : IsPush f E ε) (hu : IsPush g G u) :
    IsPush (g.comp f) G (ε.comp (u.pull f)) :=
  (h.comp_iff g u).mpr hu

theorem pre_iff (h : IsPush f E ε) {V : VB X} {u : V ⟶ᵥ E} :
    IsPush f V (ε.comp (u.pull f)) ↔ u.Bij :=
  (h.comp_iff (.id X) u).trans isPush_id_iff

theorem post (h : IsPush f E ε) {W : VB Y} {v : F ⟶ᵥ W} (hv : v.Bij) :
    IsPush f E (v.comp ε) :=
  (isPush_id_iff.mpr hv).comp h

theorem postIso (h : IsPush f E ε) {W : VB Y} (e : F ≃ᵥ W) :
    IsPush f E (e.hom.comp ε) :=
  h.post e.bij

theorem adj (h : IsPush f E ε) (V : VB X) :
    Function.Bijective (fun u : V ⟶ᵥ E => ε.comp (u.pull f)) := by
  refine (bij_iff_of_square (shOfPull_bijective V E (.id X))
    (shOfPull_bijective V F f) (v := fun k => (shOfPull f ε).comp k)
    (fun u => shOfPull_comp (E := V) (.id X) f u ε)).mp ?_
  exact ⟨fun _ _ e => h.sh.cancel e, fun k => (h.sh.unique _ k).exists⟩

variable {V : VB X}

theorem cancel (h : IsPush f E ε) {u v : V ⟶ᵥ E}
    (e : ε.comp (u.pull f) = ε.comp (v.pull f)) : u = v :=
  (h.adj V).1 e

theorem existsUnique (h : IsPush f E ε) (v : V.pull f ⟶ᵥ F) :
    ∃! u : V ⟶ᵥ E, ε.comp (u.pull f) = v := by
  obtain ⟨u, hu⟩ := (h.adj V).2 v
  exact ⟨u, hu, fun _ e => h.cancel (e.trans hu.symm)⟩

theorem unique (h : IsPush f E ε) (g : AG.Hom X Z) (T : VB Z)
    (v : T.pull (g.comp f) ⟶ᵥ F) :
    ∃! u : T.pull g ⟶ᵥ E, ε.comp (u.pull f) = v :=
  h.existsUnique (V := T.pull g) v

def lift (h : IsPush f E ε) (v : V.pull f ⟶ᵥ F) : V ⟶ᵥ E :=
  (h.existsUnique v).choose

theorem comp_lift (h : IsPush f E ε) (v : V.pull f ⟶ᵥ F) :
    ε.comp ((h.lift v).pull f) = v :=
  (h.existsUnique v).choose_spec.1

theorem bij_lift (h : IsPush f E ε) {v : V.pull f ⟶ᵥ F} (hv : IsPush f V v) :
    (h.lift v).Bij :=
  h.pre_iff.mp (by rw [comp_lift]; exact hv)

end IsPush

/-! ### Restriction -/

set_option backward.isDefEq.respectTransparency false in
theorem shOfPull_restrict (U : Open X) :
    (shOfPull (E := E.pull U.incl) (f.restrict U) (ε.pull (f.pre U).incl)).comp
        (E.shPull U.incl) =
      (F.shPull _).comp (shOfPull f ε) := by
  apply sh_ext_down
  intro s
  rw [Sh.Map.comp_act, Sh.Map.comp_act, down_shOfPull, down_shPull,
      down_shPull, down_shOfPull]
  rfl

theorem IsPush.restrict (h : IsPush f E ε) (U : Open X) :
    IsPush (f.restrict U) (E.pull U.incl) (ε.pull (f.pre U).incl) :=
  h.sh.base_open (f.cart_restrict U) U.isOpenImmersion_incl
    (E.isPull_shPull _) (F.isPull_shPull _) (fun s =>
      congrArg (fun k => k.act s) (shOfPull_restrict (ε := ε) U))

end VB
namespace Sh.Map

private theorem compare_pull {M : Sh X} {N : Sh Y} {p : Sh.Map f M N}
    (hp : p.IsPull) : ∃ u : Sh.Arrow (M.pull f) N, u.Bijective ∧ u.comp (M.toPull f) = p := by
  obtain ⟨u, rfl, -⟩ := (M.isPull f).unique (.id Y) p
  exact ⟨u, isPull_id_iff.mp (((M.isPull f).comp_iff u).mp hp), rfl⟩

theorem bijective_restrict_Γ_iff {M : Sh X} {N : Sh Y} {φ : Sh.Map f M N}
    (U : Open X) {M' : Sh U.space} {N' : Sh (f.pre U).space}
    {ψ : Sh.Map (f.restrict U) M' N'}
    {p : Sh.Map U.incl M M'} (hp : p.IsPull)
    {q : Sh.Map (f.pre U).incl N N'} (hq : q.IsPull)
    (e : ψ.comp p = q.comp φ) :
    Function.Bijective (φ.restrict U).Γ ↔ Function.Bijective ψ.Γ := by
  obtain ⟨u, hu, rfl⟩ := compare_pull hp
  obtain ⟨v, hv, rfl⟩ := compare_pull hq
  have E : ψ.comp u = v.comp (φ.restrict U) := by
    apply (M.isPull U.incl).cancel
    rw [comp_assoc, e, comp_assoc, comp_assoc, restrict_toRestrict]
  exact (bij_iff_of_square hu.Γ hv.Γ (fun s => congrArg (fun k => k.Γ s) E)).symm

end Sh.Map
namespace VB

open Topology

/-- Action on sections of open restrictions. -/
def pushSections (f : AG.Hom Y X) (E : VB X) {F : VB Y} (ε : E.pull f ⟶ᵥ F)
    (U : Open X) : (E.pull U.incl).Γ → (F.pull (f.pre U).incl).Γ :=
  fun s => (ε.pull (f.pre U).incl).Γ ((E.pull U.incl).Γpull (f.restrict U) s)

theorem IsPush.pushSections (h : IsPush f E ε) (U : Open X) :
    Function.Bijective (VB.pushSections f E ε U) :=
  (h.restrict U).Γ

set_option backward.isDefEq.respectTransparency false in
theorem bijective_pushSections_iff (U : Open X) :
    Function.Bijective (pushSections f E ε U) ↔
      Function.Bijective ((shOfPull f ε).restrict U).Γ := by
  rw [Sh.Map.bijective_restrict_Γ_iff U (E.isPull_shPull _) (F.isPull_shPull _)
    (shOfPull_restrict U), bijective_shOfPull_Γ_iff]
  rfl

theorem isPush_iff :
    IsPush f E ε ↔ ∀ U, Function.Bijective (pushSections f E ε U) := by
  simp_rw [bijective_pushSections_iff]
  exact Sh.Map.isPush_iff_restrict

theorem isPush_of_basis
    (h : ∀ x V, V ∈ 𝓝 x → ∃ U : Open X, x ∈ U ∧ (U : Set (Point X)) ⊆ V ∧
      Function.Bijective (pushSections f E ε U)) :
    IsPush f E ε := by
  simp_rw [bijective_pushSections_iff] at h
  exact Sh.Map.isPush_of_basis h

theorem isPush_iff_affine [QCS X] :
    IsPush f E ε ↔ ∀ (U : Open X) [Affine U.space],
      Function.Bijective (pushSections f E ε U) := by
  simp_rw [bijective_pushSections_iff]
  exact Sh.Map.isPush_iff_affine

theorem isPush_iff_Γ [Affine X] [QCS Y] :
    IsPush f E ε ↔ Function.Bijective (fun s => ε.Γ (E.Γpull f s)) := by
  rw [← bijective_shOfPull_Γ_iff]
  exact Sh.Map.isPush_iff_Γ E.sh_qc F.sh_qc

end VB

/-! ### Chosen push and existence -/
namespace VB

theorem exists_choice (f : AG.Hom Y X) (F : VB Y) :
    ∃ (E : VB X) (ε : E.pull f ⟶ᵥ F),
      (∃ (V : VB X) (v : V.pull f ⟶ᵥ F), IsPush f V v) → IsPush f E ε := by
  by_cases h : ∃ (V : VB X) (v : V.pull f ⟶ᵥ F), IsPush f V v
  · obtain ⟨V, v, h⟩ := h
    exact ⟨V, v, fun _ => h⟩
  · exact ⟨triv X Unit, 0, fun k => (h k).elim⟩

/-- Chosen vector bundle pushforward, arbitrary if one does not exist. -/
def push (F : VB Y) (f : AG.Hom Y X) : VB X :=
  (exists_choice f F).choose

def counit (f : AG.Hom Y X) (F : VB Y) : (F.push f).pull f ⟶ᵥ F :=
  (exists_choice f F).choose_spec.choose

theorem IsPush.chosen (h : IsPush f E ε) :
    IsPush f (F.push f) (counit f F) :=
  (exists_choice f F).choose_spec.choose_spec ⟨E, ε, h⟩

end VB

variable [QCS X] {n : ℕ}

theorem Hom.FLF.exists_isPush (hf : f.FLF n) (F : VB Y) :
    ∃ (E : VB X) (ε : E.pull f ⟶ᵥ F), VB.IsPush f E ε ∧ E.rank = n * F.rank := by
  have hLf : F.sh.LocallyFree (Fin F.rank) :=
    F.sh_locallyFree.reindex (Fintype.equivFin _).symm
  obtain ⟨E, he, p, hp⟩ := Sh.locallyFree_iff_vb.mp ((F.sh.isPush f).locallyFree hf hLf)
  obtain ⟨ε, heq⟩ := (VB.shOfPull_bijective E F f).2 ((F.sh.ofPush f).comp p)
  rw [Fintype.card_fin] at he
  refine ⟨E, ε, ?_, he⟩
  rw [VB.IsPush, heq]
  exact (F.sh.isPush f).comp (Sh.Map.isPush_id_iff.mpr hp)

theorem VB.IsPush.rank (h : VB.IsPush f E ε) (hf : f.FLF n) (x : Point X) :
    E.rank = n * F.rank := by
  obtain ⟨V, v, hv, hr⟩ := hf.exists_isPush F
  exact ((hv.bij_lift h).rank_eq x).trans hr

theorem Hom.FLF.isPush (hf : f.FLF n) (F : VB Y) :
    VB.IsPush f (F.push f) (F.counit f) := by
  obtain ⟨_, _, h, -⟩ := hf.exists_isPush F
  exact h.chosen

theorem Hom.FLF.rank_push (hf : f.FLF n) (F : VB Y) (x : Point X) :
    (F.push f).rank = n * F.rank :=
  (hf.isPush F).rank hf x

end OAI.NumberTheory.BSD.AG
