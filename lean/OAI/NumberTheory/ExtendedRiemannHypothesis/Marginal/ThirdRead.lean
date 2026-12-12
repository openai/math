module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Read
public import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Bound
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.ReadEquiv

/-!
# Comparing a third read with the fresh context

Application of the marginal lemma. For a fresh z,
consider its three reads. Instead of the paper's choice of coordinates
(z and all-but-one shares in each list), we use redundant variables:
a tuple indexed by *all* the fresh labelings, giving coefficients for a
linear combination of those labelings. The resulting parametrization is
linear (for the shares) and surjective (unit vectors). Nothing is lost,
since pulling back a centered view along a surjective relabeling does not
change its price.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Marginal

variable {E ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {q e : ℕ}
local notation "G" => ZMod (q ^ e)

/-! ## Fresh labelings -/

variable (ι κ ν) in
/-- Labelings for three reads. -/
private abbrev Triple (x : E → G) :=
  Shares ν (fun z : Shares κ (fun w : Shares ι x => x w.base) => x z.base.base)

local notation "A" => Triple ι κ ν ((fun z => z) : G → G)

/-- Project to a fresh labeling. -/
private def fresh (x : E → G) : Triple ι κ ν x → A :=
  let f := Shares.mapBase (ι := ι) x (x := id)
  let g := Shares.mapBase (ι := κ) f (x := Shares.base)
  Shares.mapBase (ι := ν) g (x := fun z => z.base.base)

private theorem share_combo {α : Type} [Fintype α] (w : α → G)
    {x : E → G} (z : α → Shares ι x) :
    ∑ᶠ i, ∑ a, (z a).part i * w a = ∑ a, x (z a).base * w a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, Shares.sum_part]

/-- Parametrize by linear combinations of labelings. -/
private def combo [Fintype A] (w : A → G) : A :=
  { base :=
      { base :=
          { base := ∑ a, a.base.base.base * w a
            part := fun i => ∑ a, a.base.base.part i * w a
            sum_part := share_combo w (fun a => a.base.base) }
        part := fun j => ∑ a, a.base.part j * w a
        sum_part := share_combo w Shares.base }
    part := fun k => ∑ a, a.part k * w a
    sum_part := share_combo w (fun a => a) }

private theorem combo_surjective [Fintype A] : Function.Surjective (combo : _ → A) := by
  classical
  intro a
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  ext <;> simp [combo]

/-! ## Copying the linear shares -/

/-- The information adjoined by a read. -/
private def copies (s : ι → Finset Plane) (f : E → ι → G) : View Plane E :=
  View.copy 0 f ⊔ View.join fun i => View.copies (s i) (fun z => f z i)

private theorem LinearView.copies_combo {α : Type} [Fintype α] (s : ι → Finset Plane)
    (c : α → ι → G) :
    LinearView (copies s (fun w : α → G => fun i => ∑ a, c a i * w a)) := by
  classical
  let := Fintype.ofFinite ι
  let f (w : α → G) (i) := ∑ a, c a i * w a
  refine ⟨(i : ι) × ↥(insert 0 (s i)), inferInstance, fun j => j.2.val, fun j w => f w j.1, ?_, ?_⟩
  · intro j
    choose z hz using fun a => ZMod.intCast_surjective (c a j.1)
    exact ⟨z, fun _ => Finset.sum_congr rfl fun a _ => by rw [zsmul_eq_mul, hz]⟩
  · change copies s f = _
    ext t x y
    constructor
    · rintro ⟨h0, hs⟩ ⟨i, u, hu⟩ rfl
      rcases Finset.mem_insert.mp hu with hu | hu
      · exact congrFun (h0 hu) i
      exact hs i hu
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        funext i
        exact h ⟨i, 0, Finset.mem_insert_self ..⟩ rfl
      · exact fun i ht => h ⟨i, t, Finset.mem_insert_of_mem ht⟩ rfl

private theorem LinearView.sup {S B α : Type} [AddCommGroup B] [Fintype α]
    {U V : View S (α → B)} (hU : LinearView U) (hV : LinearView V) :
    LinearView (U ⊔ V) := by
  obtain ⟨I, _, s, L, hL, rfl⟩ := hU
  obtain ⟨J, _, t, M, hM, rfl⟩ := hV
  refine ⟨I ⊕ J, inferInstance, Sum.elim s t, Sum.elim L M, ?_, ?_⟩
  · exact Sum.forall.mpr ⟨hL, hM⟩
  · ext
    simp [observe, Sum.forall]

/-! ## Third read -/

variable {K : Type} [Field K]
variable [Fact q.Prime] [CharP K q]
variable [Finite E] [Nonempty E] [Nonempty ι] [Nonempty κ] [Nonempty ν]

/-- Normalized cost of a third read in a centered view: it is at most
the normalized cost of that third read in the fresh setting (also with
the same two reads already performed). -/
public theorem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.maskCost_marginal (p : PlanePrice (trivAV K))
    (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) (t : κ → Finset Plane) (r : ν → Finset Plane) :
    p.maskCost ((V.read x s).read (fun z => x z.base) t) (fun z => x z.base.base) r ≤
      p.maskCost (((⊥ : View Plane G).read (fun z => z) s).read (fun z => z.base) t)
        (fun z => z.base.base) r := by
  let := Fintype.ofFinite A
  -- Extend each old context (two reads performed) with variables for
  -- the third shares, at the center only.
  let V₀ : View Plane (Triple ι κ ν x) :=
    ((V.read x s).read (fun z => x z.base) t).comap Shares.base
  let U : View Plane A :=
    (((⊥ : View Plane G).read (fun z => z) s).read (fun z => z.base) t).comap Shares.base
  let U' : View Plane A := copies r Shares.part
  -- Both the old and new copies are linear on the parameter space.
  have hu : LinearView (U.comap combo) := by
    simp only [U, View.read, View.comap_sup, View.comap_bot]
    rw [bot_sup_eq]
    exact (LinearView.copies_combo s (fun z : A => z.base.base.part)).sup
      (LinearView.copies_combo t (fun z : A => z.base.part))
  have hu' : LinearView (U'.comap combo) :=
    LinearView.copies_combo r (fun z : A => z.part)
  -- Choose parameters representing the shares of the actual reads.
  -- Hence the old copies are indeed available.
  choose vars hv using fun z : Triple ι κ ν x => combo_surjective (fresh x z)
  have hv' : combo ∘ vars = fresh x := funext hv
  have hav : (U.comap combo).comap vars ≤ V₀.center := by
    rw [View.comap_comap, hv']
    intro i a b h
    exact ⟨⟨trivial, h.1.1.2⟩, h.1.2⟩
  -- Marginal bound; on its fresh side, ranging over all parameters
  -- costs the same as ranging over A.
  have h := (bound p q e).center V₀ vars _ _ hu hu' hav
  rw [View.comap_comap, hv', ← View.comap_sup U U',
    p.center_comap _ _ combo_surjective, p.center_comap _ _ combo_surjective] at h
  -- Before revealing the third shares, forget the extra variables.
  dsimp only [V₀, U] at h
  rw [p.center_comap _ _ Shares.base_surjective,
    p.center_comap _ _ Shares.base_surjective] at h
  unfold Price.maskCost
  exact sub_le_sub_right h _

end Marginal

end OAI.NumberTheory.ExtendedRiemannHypothesis
