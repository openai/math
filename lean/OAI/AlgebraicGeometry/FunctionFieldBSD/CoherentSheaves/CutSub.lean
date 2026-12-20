module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutResidual
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub

/-!
# Divisibility by a raw function in a module

`M.cutSub s` denotes the largest subsheaf stalkwise divisible by `s`. If
`s` cuts a hypersurface (e.g., regular for a line bundle), the stalks are
exactly the divisible parts; thus `cutSub` is the kernel of restriction.

We give the associated short exact sequence and describe the graded pieces.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} (M : X.Mod) {s t : X.Raw}

def cutSub (s : X.Raw) : M.Sub :=
  Sub.core fun x =>
    let a : X.𝒪 x := s x
    LinearMap.range (a • (LinearMap.id : M x →ₗ[X.𝒪 x] M x))

lemma le_cutSub_iff (P : M.Sub) :
    P ≤ M.cutSub s ↔ ∀ x, ∀ m ∈ P.stalk x, ∃ n, s x • n = m := by
  rw [cutSub, Sub.le_core_iff]
  rfl

variable {M} {x : X} {m : M x}

lemma exists_of_mem_cutSub (h : m ∈ (M.cutSub s).stalk x) :
    ∃ n, s x • n = m :=
  (M.le_cutSub_iff _).mp le_rfl x m h

variable (M)

lemma cutSub_mono (h : ∀ x, s x ∣ t x) : M.cutSub t ≤ M.cutSub s := by
  rw [le_cutSub_iff]
  intro x m hm
  obtain ⟨n, rfl⟩ := exists_of_mem_cutSub hm
  obtain ⟨q, e⟩ := h x
  exact ⟨q • n, by rw [e, mul_smul]⟩

lemma cutSub_mul_le (s t : X.Raw) : M.cutSub (s*t) ≤ M.cutSub s :=
  M.cutSub_mono fun _ => dvd_mul_right ..

lemma cutSub_pow_le (s : X.Raw) {i j : ℕ} (h : i ≤ j) : M.cutSub (s^j) ≤ M.cutSub (s^i) :=
  M.cutSub_mono fun _ => pow_dvd_pow _ h

lemma cutSub_one : M.cutSub 1 = ⊤ := by
  refine top_unique ((M.le_cutSub_iff _).mpr fun x m _ => ?_)
  exact ⟨m, one_smul (X.𝒪 x) m⟩

lemma cutSub_eq_bot (h : ∀ x (m : M x), s x • m = 0) :
    M.cutSub s = ⊥ := by
  apply bot_unique
  intro x m hm
  obtain ⟨n, rfl⟩ := exists_of_mem_cutSub hm
  rw [h]
  exact Submodule.zero_mem _

end OAI.NumberTheory.Transcendence.ModSh

namespace AlgebraicGeometry.Scheme.Hom.IsHypersurface

variable {X Y : Scheme.{0}} {M : X.Mod} {s : X.Raw} {i : Y ⟶ X}
  {N : Y.Mod} {u : ModSh.Map i.map𝒪 M N} (hi : i.IsHypersurface s)

include hi

lemma cutSub_eq_ker (hu : u.IsBC) : M.cutSub s = u.transpose.ker := by
  apply le_antisymm
  · intro x m hm
    rw [ModSh.Hom.ker_stalk, LinearMap.mem_ker]
    exact (hi.exact_transpose hu x m).mpr (ModSh.exists_of_mem_cutSub hm)
  · rw [ModSh.le_cutSub_iff]
    intro x m hm
    rw [ModSh.Hom.ker_stalk, LinearMap.mem_ker] at hm
    exact (hi.exact_transpose hu x m).mp hm

lemma mem_cutSub {x : X} {m : M x} : m ∈ (M.cutSub s).stalk x ↔ ∃ n, s x • n = m := by
  rw [hi.cutSub_eq_ker (M.isBC_unit i), ModSh.Hom.ker_stalk, LinearMap.mem_ker]
  exact hi.exact_transpose (M.isBC_unit i) x m

lemma shortExact_cutSub (hu : u.IsBC) :
    ModSh.ShortExact (M.cutSub s).subtype u.transpose := by
  have := hi.closed
  refine ⟨fun x => Subtype.val_injective, fun x m => ?_, hu.surjective_transpose_closed⟩
  rw [hi.exact_transpose hu x m]
  change (∃ n, s x • n = m) ↔ _
  rw [← hi.mem_cutSub]
  exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨n, rfl⟩; exact n.2⟩

end AlgebraicGeometry.Scheme.Hom.IsHypersurface

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {T : X.Line} {t : X.Raw} (M : X.Mod) (ht : T.Reg t)

/-- The multiplication map onto `cutSub`. -/
def cutOnto : (M.twist T⁻¹).Hom (M.cutSub t).mod :=
  (M.cutMul ht).codRestrict _ (fun _ m => ht.cut.mem_cutSub.mpr ⟨m, rfl⟩)

lemma cutOnto_val (x : X) (m : M x) :
    (M.cutOnto ht x m).val = t x • m := rfl

lemma cutOnto_surjective (x : X) : Function.Surjective (M.cutOnto ht x) := by
  rintro ⟨m, hm⟩
  obtain ⟨n, rfl⟩ := exists_of_mem_cutSub hm
  exact ⟨n, rfl⟩

end OAI.NumberTheory.Transcendence.ModSh

namespace AlgebraicGeometry.Scheme.Hom.IsHypersurface
open OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {M : X.Mod} {s t : X.Raw} {i : Y ⟶ X}
  {N : Y.Mod} {L T : X.Line}

/-- Identify the graded piece from `t` to `t*s`. The condition says that
after dividing by t we get an unambiguous answer modulo s. The equation
specifies the symbol map of the exact sequence. -/
lemma shortExact_cutSub_layer (hi : i.IsHypersurface s)
    (hs : L.Reg s) (ht : T.Reg t)
    (h : ∀ x (m : M x), t x • m = 0 → ∃ n, s x • n = m)
    {v : ModSh.Map i.map𝒪 (M.twist T⁻¹) N} (hv : v.IsBC) :
    ∃ w : (M.cutSub t).mod.Hom (N.fwd i), w.comp (M.cutOnto ht) = v.transpose ∧
      ShortExact (Sub.inclusion (M.cutSub_mul_le t s)) w := by
  have := hi.closed
  have hk (x : X) : LinearMap.ker (M.cutOnto ht x) ≤ LinearMap.ker (v.transpose x) :=
    fun m hm => (hi.exact_transpose hv x m).mpr <|
      h x m (congrArg Subtype.val (LinearMap.mem_ker.mp hm))
  obtain ⟨w, hw⟩ := Hom.exists_desc_of_ker_le (u := M.cutOnto ht) (v := v.transpose)
    (M.cutOnto_surjective ht) hk
  have key (x : X) (m : M x) : w x (M.cutOnto ht x m) = 0 ↔ ∃ n, s x • n = m := by
    change ((w.comp (M.cutOnto ht)) x) m = 0 ↔ _
    rw [hw]
    exact hi.exact_transpose hv x m
  refine ⟨w, hw, fun _ => Submodule.inclusion_injective (M.cutSub_mul_le t s _), ?_, ?_⟩
  · intro x m
    constructor
    · obtain ⟨m, rfl⟩ := M.cutOnto_surjective ht x m
      rw [key]
      rintro ⟨n, rfl⟩
      refine ⟨⟨t x • s x • n, (ht.mul hs).cut.mem_cutSub.mpr ⟨n, ?_⟩⟩, rfl⟩
      rw [Pi.mul_apply, mul_smul]
    · rintro ⟨⟨m, hm⟩, rfl⟩
      obtain ⟨n, e⟩ := exists_of_mem_cutSub hm
      rw [Pi.mul_apply, mul_smul] at e
      subst m
      exact (key x _).mpr ⟨n, rfl⟩
  · intro x n
    obtain ⟨m, rfl⟩ := hv.surjective_transpose_closed x n
    rw [← hw]
    exact ⟨_, rfl⟩

end AlgebraicGeometry.Scheme.Hom.IsHypersurface
