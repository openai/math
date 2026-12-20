module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowFlat
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutResidual

/-!
# Basic API for power-flat modules
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


open Function

namespace IsPowFlat

variable {R S M N : Type*} [Monoid R] [Monoid S]
  [AddCommGroup M] [AddCommGroup N] [DistribMulAction R M] [DistribMulAction S N]
  {s : R} {t : S} {m : ℕ}

theorem nil (h : IsPowFlat M s m) (v : M) : s ^ m • v = 0 :=
  (h (Nat.zero_add _) _).2 ⟨v, by simp⟩

theorem pow {l : ℕ} (h : IsPowFlat M s (m * l)) : IsPowFlat M (s ^ l) m := by
  intro a b e
  rw [← pow_mul', ← pow_mul']
  exact h (by rw [← add_mul, e])

theorem quotient (h : IsPowFlat M s m) {l : ℕ} (le : l ≤ m)
    {f : M → N} (surj : Function.Surjective f) (he : Exact (fun v => s^l • v) f)
    (comm : ∀ v, f (s • v) = t • f v) : IsPowFlat N t l := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  have cp (n : ℕ) (v) : f (s^n • v) = t^n • f v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, comm, ih, ← mul_smul, ← pow_succ']
  intro a b e z
  constructor
  · obtain ⟨v,rfl⟩ := surj z
    change t^b • f v = 0 → _
    rw [← cp, he]
    rintro ⟨w, hw⟩
    have : s^(i+b) • v = 0 := by
      rw [pow_add, mul_smul, ← hw, ← mul_smul, ← pow_add, Nat.add_comm, h.nil]

    obtain ⟨u,rfl⟩ := (h (show a+(i+b) = l+i by omega) _).mp this
    exact ⟨f u,(cp ..).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := surj w
    change t^b • t^a • f v = 0
    rw [← mul_smul, ← pow_add, Nat.add_comm, e, ← cp]
    exact (he _).mpr ⟨v,rfl⟩

theorem equiv (h : IsPowFlat M s m)
    {f : M → N} (hf : Function.Bijective f) (h0 : f 0 = 0)
    (comm : ∀ v, f (s • v) = t • f v) : IsPowFlat N t m := by
  refine h.quotient le_rfl hf.2 ?_ comm
  intro v
  rw [← h0, hf.1.eq_iff]
  constructor
  · rintro rfl; exact ⟨0,h.nil _⟩
  · rintro ⟨w,rfl⟩; exact h.nil _

theorem of_equiv (h : IsPowFlat N t m)
    {f : M → N} (hf : Function.Bijective f) (h0 : f 0 = 0)
    (comm : ∀ v, f (s • v) = t • f v) : IsPowFlat M s m := by
  let e := Equiv.ofBijective f hf
  have left (w) : f (e.symm w) = w := e.apply_symm_apply w
  apply h.equiv e.symm.bijective
  · apply hf.1; rw [left,h0]
  · intro w; apply hf.1; rw [left,comm,left]

end IsPowFlat

lemma AlgebraicGeometry.Scheme.Hom.IsHypersurface.powFlat_scalar
    {X Y : Scheme.{0}} {s : X.Raw} {m : ℕ} {i : Y ⟶ X}
    (hi : i.IsHypersurface (s^m)) (hn : ∀ x, IsRegular (s x)) (y : Y) :
    IsPowFlat (Y.Os y) (i.rawMap s y) m := by
  intro a b e
  have hi' : i.IsHypersurface (s^b * s^a) := by rw [← pow_add, Nat.add_comm,e]; exact hi
  have h := hi'.exact_residual (fun x => (hn x).pow _) y
  simp only [map_pow, Pi.pow_apply] at h
  exact h

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {s : X.Raw} {m : ℕ} {M : X.Mod} {N : Y.Mod}

lemma VB.powFlat_scalar (h : M.VB)
    (hx : ∀ x, IsPowFlat (X.Os x) (s x) m) : M.PowFlat s m := by
  intro x a b e
  have : Module.Free (X.Os x) (M x) := (h x).free
  exact Module.Flat.exact_smul _ (hx x e)

lemma VB.powFlat {i : Y ⟶ X} (h : N.VB)
    (hi : i.IsHypersurface (s^m)) (hn : ∀ x, IsRegular (s x)) :
    N.PowFlat (i.rawMap s) m := h.powFlat_scalar (hi.powFlat_scalar hn)

namespace PowFlat

theorem pow {l : ℕ} (h : M.PowFlat s (m * l)) : M.PowFlat (s ^ l) m :=
  fun x => (h x).pow

theorem twist (h : M.PowFlat s m) (L : X.Line) : (M.twist L).PowFlat s m := h

theorem equiv {M' : X.Mod} (h : M.PowFlat s m) (e : M.Equiv M') : M'.PowFlat s m := by
  intro x
  exact (h x).equiv (e x).bijective (map_zero _) ((e x).map_smul _)

/-- Power-flatness under forward images by closed topological embeddings.
Applies in particular to Frobenius. -/
theorem push {i : Y ⟶ X} (h : N.PowFlat (i.rawMap s) m) (hi : Topology.IsClosedEmbedding i)
    {u : Map i.map𝒪 M N} (hu : u.IsPush) : M.PowFlat s m := by
  have c := (Map.isPush_iff_isClosedEmbedding hi).mp hu
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := hx
    exact (h y).of_equiv (c.1 y) (map_zero _) ((u y).map_smulₛₗ _)
  · intro a b e v
    have := c.2 x hx
    exact iff_of_true (Subsingleton.elim ..) ⟨0,Subsingleton.elim ..⟩

theorem fwd {i : Y ⟶ X} (h : N.PowFlat (i.rawMap s) m) (hi : Topology.IsClosedEmbedding i) :
    (N.fwd i).PowFlat s m := h.push hi (N.isPush_counit i)

end PowFlat

lemma _root_.AlgebraicGeometry.Scheme.Hom.IsHypersurface.exact_stalk
    {i : Y ⟶ X} (hi : i.IsHypersurface s)
    {u : Map i.map𝒪 M N} (hu : u.IsBC) (y : Y) :
    Exact (fun v => s (i y) • v) (u y) := by
  have := hi.closed
  have hb := (Map.isPush_iff_isClosedEmbedding i.isClosedEmbedding).mp (N.isPush_counit i)
  intro v
  rw [← u.counitMod_transpose, map_eq_zero_iff _ (hb.1 y).injective]
  exact hi.exact_transpose hu _ _

theorem Map.IsBC.surjective_stalk_closed
    {i : Y ⟶ X} [IsClosedImmersion i]
    {u : Map i.map𝒪 M N} (hu : u.IsBC) (y : Y) : Function.Surjective (u y) :=
  (hu y).surjective (SurjectiveOnStalks.stalkMap_surjective i y)

/-- Restriction to the l-th thickening of a power-flat module on the m-th thickening. -/
theorem PowFlat.restrict {i : Y ⟶ X} (h : M.PowFlat s m) {l : ℕ} (le : l ≤ m)
    (hi : i.IsHypersurface (s^l))
    {u : Map i.map𝒪 M N} (hu : u.IsBC) : N.PowFlat (i.rawMap s) l := by
  intro y
  have := hi.closed
  exact (h (i y)).quotient le (hu.surjective_stalk_closed y) (hi.exact_stalk hu y)
    ((u y).map_smulₛₗ _)

end OAI.NumberTheory.Transcendence.ModSh
