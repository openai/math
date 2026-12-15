module

public import OAI.NumberTheory.Beal.SectorTap.Exact
public import OAI.NumberTheory.Beal.SectorTap.Interpolation

import OAI.NumberTheory.Beal.SectorTap.Box
import OAI.NumberTheory.Beal.ProbeCalculus.Identities

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K] {c : Cut} {d : ℝ}

namespace World

variable {W : World L} {x : W.Val (fun _ => 𝓞 K)}

theorem HasTapMod.at_exact (hx : W.HasTapMod c d 0 x) (ht : W.Typed c.J x) :
    W.At (up d) x := by
  have hex (i : ι) : ∃ m : ℕ, 0 < m ∧
      ((Set.range (x i)).Finite → Set.InjOn (modO m) (Set.range (x i))) := by
    by_cases h : (Set.range (x i)).Finite
    · obtain ⟨m,hm,hi⟩ := ((eventually_gt_atTop 0).and
        (SectorTap.eventually_injOn_modO h)).exists
      exact ⟨m,hm,fun _ => hi⟩
    · exact ⟨1,one_pos,fun h' => (h h').elim⟩
  choose m hm hi using hex
  have (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  have h := hx.send_exact (fun i => (modO (m i)).toAddMonoidHom)
  refine (at_of_mask c.le (ht.map _) h).of_factors (ht.finite.mono fun i hf w v =>
    hi i hf (Set.mem_range_self w) (Set.mem_range_self v))

theorem hasTapMod_iff_at (ht : W.Typed c.J x) (hf : W.At 0 x) :
    W.HasTapMod c d 0 x ↔ W.At (up d) x :=
  ⟨fun hx => hx.at_exact ht,
   fun ha => hasTapMod_of_at (ht.mono c.le) hf ha (by simp)⟩

end World

theorem Read.tapMod_eq_tap [Fact (¬ CountableInterFilter u.toFilter)] {X : Type} [Finite X] [Nonempty X]
    {A : Env X} {f : X → 𝓞 K} (hf : A.Typed c.J f) :
    (Read.tapMod c d 0 f : Read L (fun _ => A)) = Read.tap (up d) (fun _ => f) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_tapMod (hf.mono c.le), World.sees_tap,
    World.hasTapMod_iff_at (hx.typed (.of_forall fun _ => hf)) (hx.zero.map _)]

end OAI.NumberTheory.Beal.ProbeCalculus
