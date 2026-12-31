module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS

/-!
# Returning local-system values
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Cardinal
open scoped Topology

variable {R S : Arith} {m : Map R S}

def Return.bundleRow (r : Return m) (A : Row R.B) (i : (r.backC A.bdl.obj).IsIso) :
    (r.bundleR.row (m.bundleR.row A)).Iso A where
  hom := i.iso.hom
  inv := i.iso.inv
  hom_inv := i.iso.hom_inv
  inv_hom := i.iso.inv_hom
  same := rfl

namespace ReturnFilter

variable [LMS.CompletionTheory.{0}]
variable {θ : Cardinal.{0}} (F : ReturnFilter m θ)
variable {v : R.Place} {w : S.Place} {A : Row R.B}

theorem back_loc (h : m.place v = w) (ht : ℵ₀ < θ) (x : v.system A) :
    ∀ᶠ r in F.l, ∀ k : r.place w = v, ∀ i,
      v.system.act (r.bundleRow A i)
        (r.loc k (A := m.bundleR.row A) (m.loc h x)) = x := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp (v.denseRange_pt A x)
  choose z hz using hy
  have ht' : #ℕ < θ := mk_nat ▸ ht
  filter_upwards [(eventually_cardinal_forall ht').mpr (fun n => F.back_lat h (z n))]
    with r hr k i
  refine (isClosed_eq ((v.system.continuous_act (r.bundleRow A i)).comp
    (((r.loc k).continuous (m.bundleR.row A)).comp ((m.loc h).continuous A)))
    continuous_id).mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  simp only [Set.mem_ofPred_eq, Function.comp_apply, id_eq, ← hz n]
  rw [Map.loc_pt, Map.loc_pt, Place.Lat.act_pt]
  exact congrArg Place.Lat.pt (hr n k i)

end ReturnFilter
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
