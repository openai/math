module

public import OAI.NumberTheory.BSD.C14.Cost.Link
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C14.Cost.Sector
import OAI.NumberTheory.BSD.C14.Cost.Fork
import OAI.NumberTheory.BSD.C14.Cost.Tensor
import OAI.NumberTheory.BSD.C14.Cost.Submod
import OAI.NumberTheory.BSD.C14.Register.Weigh
import OAI.NumberTheory.BSD.C03.Slope.Law

/-!
# Construction of the purse

Extend by Lipschitz infimum; all finite register realizations match by
tensor invariance. Then use submodularity with sectors and the fork
lemma to verify the turned convexity property.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C14.Cost
open ShaFiniteness Stage Obj HeckeWeil.AR Frames
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] [A.Ambient] (v : A.Place) (t : ℝ)
  {w : Word A} (F : Frames w)
  {ι : Type} [Fintype ι]

private def purse : Purse F.B where
  weigh := F.weigh (liftPrice v t)
  valid {ι} _ Z b :=
    ∃ (D : A.Bundle) (f : F.Frame D Z) (s : Blocks D.DCut ι),
      (⨆ i, v.dspec t D (s.block i)) = ⊤ ∧ ∀ i, f.send (s.block i) = b.block i

private theorem sector {D : A.Bundle} {Z : Sites A} (f : F.Frame D Z)
    (s : Blocks D.DCut ι) (b : Blocks F.B.L ι)
    (hs : (⨆ i, v.dspec t D (s.block i)) = ⊤)
    (h : ∀ i, f.send (s.block i) = b.block i) :
    (purse v t F).Sector Z b := by
  refine ⟨?_, D, f, s, hs, h⟩
  intro i
  rw [← h]
  exact f.send_here _

private theorem sector_unit :
    (purse v t F).Sector ∅ (blocksUnit F.B.L) := by
  apply sector v t F F.empty (blocksUnit _)
  · simp [blocksUnit]
  · exact fun _ => F.empty.send_top

variable (hv : v.n = 1) (ht : 0 < t)
include hv ht

private theorem price : Price (liftPrice v t) where
  nonneg _ n _ := liftPrice_nonneg v ht.le n
  lip _ _ _ U V := by
    rw [← div_eq_inv_mul]
    exact liftPrice_lip v ht U V
  clear _ _ _ _ h := liftPrice_dclear v ht.le h
  iso _ _ _ _ := liftPrice_dcomap_iso v t
  tens _ _ _ _ hn hp := liftPrice_tens_top v hv ht.le hn hp

private theorem weigh_send {D : A.Bundle} {Z : Sites A} (f : F.Frame D Z) (U : D.DCut) :
    (purse v t F).weigh (f.send U) = liftPrice v t D U :=
  (price v t hv ht).weigh_send F f U

private theorem lip : ChargeLip (purse v t F).weigh 1 where
  bot := (price v t hv ht).weigh_neutral F F.B.neutral.bot_mem
  lip _ _ := by rw [one_mul]; exact (price v t hv ht).weigh_lip F ..

variable [AC.BarePlace.EvalGap]

/-- Submodularity after gate turns, on images of exact pairs. -/
private theorem turned_submod {Z R : Sites A} {b : Blocks F.B.L ι}
    (hb : (purse v t F).Sector Z b)
    {g : ι → Gate} {a : Finset ℕ} (hg : ∀ i, (g i).On a)
    {D : A.Bundle} (f : F.Frame D R)
    (ha : bits a ⊆ R) (d : Disjoint Z R)
    {X Y : D.DCut} (h : ExactPair v t D X Y) :
    let c := turned (purse v t F) b g
    c (f.send X ⊓ f.send Y) + c (f.send X ⊔ f.send Y) ≤ c (f.send X) + c (f.send Y) := by
  obtain ⟨B, k, s, cover, blocks⟩ := hb.valid
  choose e he using fun i => f.exists_handles (hg i) ha
  let m (U : D.DCut) (i : ι) := (e i).fiber.hom.dcomap U
  have eq (U) : turned (purse v t F) b g (f.send U) =
      liftPrice v t (B ⊗ᵦ D) (B.dmix D s (m U)) := by
    rw [turned, ← weigh_send v t F hv ht (k.tens f d), AC.Bundle.dmix, Generic.send_iSup]
    congr 1
    rw [Blocks.glue]
    refine iSup_congr fun i => ?_
    rw [Frame.tens_send, blocks, ← he i]
  have ei : m (X ⊓ Y) = m X ⊓ m Y :=
    funext fun i => Hom.dcomap_inf ..
  have es : m (X ⊔ Y) = m X ⊔ m Y :=
    funext fun i => map_sup (e i).fiber.dmapIso.symm X Y
  dsimp only
  rw [← Generic.send_inf, ← Generic.send_sup, eq, eq, eq, eq, ei, es]
  exact liftPrice_dmix_submod v B D s hv ht cover (fun i => exactPair_iso v t (e i) h)

private theorem sound : (purse v t F).Sound where
  weigh_nonneg := (price v t hv ht).weigh_nonneg F
  weigh_lip := (price v t hv ht).weigh_lip F
  weigh_neutral := (price v t hv ht).weigh_neutral F
  weigh_rename := (price v t hv ht).weigh_rename F
  weigh_gate := (price v t hv ht).weigh_gate F
  sector_blocksUnit := sector_unit ..
  turn_add := by
    intro ι _ Z S T a b g X x y s u hb hg hw hzs hzt hst hX hx nx hy ny hs hu
    let T' := T ∪ (bits a \ S)
    have d : Disjoint S T' := Finset.disjoint_union_right.mpr ⟨hst, Finset.disjoint_sdiff⟩
    have dz : Disjoint Z (S ∪ T') := Finset.disjoint_union_right.mpr ⟨hzs,
      Finset.disjoint_union_right.mpr ⟨hzt, hw.mono_right Finset.sdiff_subset⟩⟩
    have ha : bits a ⊆ S ∪ T' := by
      intro i hi
      by_cases h : i ∈ S
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩))
    let l := F.frame S
    let r := F.frame T'
    let f := l.tens r d
    obtain ⟨U, e⟩ := r.exists_send (hX.mono Finset.subset_union_left)
    obtain ⟨D, hD, hU, hn, hp⟩ :=
      exists_fork v t hv l.neutral r.neutral r.pos U
    refine turn_add_reduction _ _ _ (lip v t F hv ht) hst hX hx nx hy ny hs hu
      (basis_embed f.send_embed hD) ?_ ?_ ?_
    · exact ⟨_, hU, (l.tens_send_right r d U).trans e⟩
    · intro z hz nz
      obtain ⟨W, rfl⟩ := l.exists_send hz
      exact ⟨_, hn W ((l.send_neutral _).mp nz), l.tens_send_left r d W⟩
    · rintro _ ⟨_, hi, rfl⟩ _ ⟨_, hj, rfl⟩
      exact turned_submod v t F hv ht hb hg f ha dz (hp _ hi _ hj)

private theorem lifted : F.Lifted v t (purse v t F) where
  wt := hv
  pos := ht
  sound := sound v t F hv ht
  weigh_send := weigh_send v t F hv ht
  sector := sector v t F

end OAI.NumberTheory.BSD.C14.Cost

namespace OAI.NumberTheory.BSD.C14

public theorem liftTheorem [AC.BarePlace.EvalGap] : LiftTheorem where
  exists_lifted F v hv t ht := ⟨_, Cost.lifted v t F hv ht⟩

end OAI.NumberTheory.BSD.C14
