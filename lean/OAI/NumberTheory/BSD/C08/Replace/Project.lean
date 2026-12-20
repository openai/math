module

public import OAI.NumberTheory.BSD.C08.Replace.Renew
import OAI.NumberTheory.BSD.C08.Replace.Quotient
import OAI.NumberTheory.BSD.C08.Pose.Seg
import OAI.NumberTheory.BSD.C08.Pose.Price
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Comparing bag queries

Given an induced interval on a box and one on a bag, box projection descends
to a surjection of the intervals. The generic kernel is simply the part of
the cylinder on the bag kernel.

Now do this along a centered run and suppose the box intervals are linked
to the renewed box, realizing the renewal's weak link. Then the bag intervals
link to the renewed bag and projections correspond. Indeed, since the bag
kernel is stable, we know the limit of the parts; since we know the degree of
the bag interval limit, this implies recovery for these kernels.

Thus UI extends to bags. Moreover for any choice of bag query we get a
weak link compatible with box projection; unique since that projection
is surjective.
-/

@[expose] public section
noncomputable section

open Function
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}
variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}

namespace C08.Replace
open AC
variable (z : Scene R R' S T)

open Masks

section term

variable {x : MObj R} {B : Box} {k : SlotKey G} {w : ℝ} {C : A.Bundle}
variable [A.Ambient] [R.Rich] [InduceAPI]

private theorem ends {U : C.Cut} {U₀ U₁}
    (h₀ : x.LiftBase B .full w (.refl _) U U₀)
    (h : x.LiftBase B k w (.refl _) U U₁) :
    (x.masks.bagProj B k w ⊗ₕᵦ C.id).fiber.map U₀ = U₁ ∧
    (x.masks.bagProj B k w ⊗ₕᵦ C.id).obj.map ((x.x.slot B w ⊗ᵦ C).sat U₀) =
      (x.bag B k w ⊗ᵦ C).sat U₁ := by
  rw [← (Obj.Hom.id_map _).symm.trans h₀.eq, ← (Obj.Hom.id_map _).symm.trans h.eq]
  exact ⟨x.masks.map_hat R B k w C U, h.law.proj_sat h.code w⟩

private theorem descend [BagAPI] {X Y₀ Y : A.Bundle} {P : C.Pose X}
    {Q₀ : (x.x.slot B w ⊗ᵦ C).Pose Y₀}
    {Q : (x.bag B k w ⊗ᵦ C).Pose Y}
    (q₀ : x.LiftPos B .full w (.refl _) P Q₀)
    (q : x.LiftPos B k w (.refl _) P Q) :
    ∃ f, Q₀.Desc Q (x.masks.bagProj B k w ⊗ₕᵦ C.id) f ∧ Surjective f.obj ∧
      f.fiber.ker = Q₀.part (x.masks.slotKer B w (k.profile B) ⊗ₛ ⊤) := by
  obtain ⟨l,_⟩ := ends q₀.lo q.lo
  obtain ⟨h,s⟩ := ends q₀.hi q.hi
  have d := Q₀.desc_spec Q _ ⟨l.le,h.le⟩
  refine ⟨_, d, d.obj.surjective ?_, Q₀.pre_injective ?_⟩
  · rwa [← Q₀.sat_hi, ← Q.sat_hi]
  · rw [d.pre_ker, ← l, Obj.Hom.comap_map, sup_comm, Q₀.pre_part,
      Bundle.Hom.tens_fiber, Bundle.id_fiber,
      Obj.Hom.ker_tens_id_of_surjective (x.masks.bagProj_fiber_surjective B k w),
      (x.base.bagLaw q.bagGood).ker_bagProj]

end term

namespace Compare

variable [A.Ambient] [R.Rich] [A'.Ambient] [T.IsLimit]
variable [BagAPI] [InduceAPI] [SlotAPI] [SharpAPI]
variable [StableAPI] [GenericAPI] [BarePlace.EvalGap]
variable [CoreAPI] [InterpolationAPI] [DiagTheory] [MasksKernel]

variable {z} {x : MObj R} {B : Box} {k : SlotKey G} {w : ℝ}
variable (d : Compare z x)

variable {Y : I → A.Bundle}
variable {Q : ∀ i, (x.bag B k (w+z.c i) ⊗ᵦ z.C i).Pose (Y i)}
variable (q : ∀ i, x.LiftPos B k (w+z.c i) (.refl _) (z.P i) (Q i))

variable {Y₀ : I → A.Bundle}
variable {Q₀ : ∀ i, (x.x.slot B (w+z.c i) ⊗ᵦ z.C i).Pose (Y₀ i)}
variable (q₀ : ∀ i, x.LiftPos B .full (w+z.c i) (.refl _) (z.P i) (Q₀ i))

include q q₀ in
private theorem project
    {m₀ : T.Link Y₀ (d.y.slot B w)}
    (r₀ : z.K.Realized x B .full w z.c (fun _ => .refl _) z.shadow Q₀
      z.l.fiber m₀.fiber (d.slot B w).fiber.iso) :
    ∃ (m : T.Link Y (d.obj.bag B k w)) (f : ∀ i, Y₀ i ⟶ᵦ Y i),
      (∀ i, (Q₀ i).Desc (Q i) (x.masks.bagProj B k (w+z.c i) ⊗ₕᵦ (z.C i).id) (f i)) ∧
      m₀.relHom m f (d.obj.masks.bagProj B k w) := by
  obtain ⟨i⟩ := Filter.nonempty_of_neBot (u : Filter I)
  have hk := (q i).bagGood
  choose f desc sur ker using fun i => descend (q₀ i) (q i)
  have s := rel_part (x.base.stableLaw.stable_slotKer hk.slotGood)
    (z.run.shadow.juxtaposed z.run.eventually_nonneg q₀) r₀
  rw [d.slotKer, ← (d.obj.base.bagLaw (d.bagGood hk)).ker_bagProj] at s
  have t := z.run.lift_mass q
  rw [zero_mul, add_zero, ← d.bag_mass hk] at t
  obtain ⟨m,rel⟩ := m₀.quotient_link_of_mass f _ sur (d.obj.masks.bagProj_surjective B k w)
    (s.congr (fun i => (ker i).symm)) t
  exact ⟨m,f,desc,rel⟩

/-- Compatible with box projection. -/
def Fits (s : z.M.WeakLink (x.bag B k w) (d.obj.bag B k w)) : Prop :=
  (d.slot B w).fiber.relHom s.fiber
    (x.masks.bagProj B k w).fiber (d.obj.masks.bagProj B k w).fiber

include q in
private theorem answer :
    ∃ (m : T.Link Y (d.obj.bag B k w)) (s : z.M.WeakLink (x.bag B k w) (d.obj.bag B k w)),
      d.Fits s ∧ z.K.Realized x B k w z.c (fun _ => .refl _) z.shadow Q
        z.l.fiber m.fiber s.fiber.iso := by
  obtain ⟨m, _, desc, rel⟩ := d.project q (fun i => (d.model i).lift B w) (d.real B w)
  have a := z.run.shadow.juxtaposed z.run.eventually_nonneg q
  obtain ⟨e,r⟩ := a.realized z.K z.l.fiber m.fiber
  exact ⟨m, ⟨⟨e⟩, r.bireg a⟩, (AddFun.Link.relHom_iff ..).mpr
    (r.proj (d.real B w) a.law desc rel.fiber).symm, r⟩

theorem exists_fit (w : ℝ) (h : x.masks.BagGood B k) :
    ∃ s : z.M.WeakLink (x.bag B k w) (d.obj.bag B k w), d.Fits s := by
  choose _ _ q using fun i =>
    MObj.LiftPos.exists (w := w+z.c i) (.refl _) _ h (z.run.lo i) (z.run.hi i)
  obtain ⟨_,s,hs,_⟩ := d.answer q
  exact ⟨s,hs⟩

include q in
theorem realizes
    {s : z.M.WeakLink (x.bag B k w) (d.obj.bag B k w)} (h : d.Fits s) :
    ∃ m : T.Link Y (d.obj.bag B k w), z.K.Realized x B k w z.c (fun _ => .refl _) z.shadow Q
      z.l.fiber m.fiber s.fiber.iso := by
  obtain ⟨m,s',h',r⟩ := d.answer q
  have e : s = s' := PlaceEnv.Map.WeakLink.ext (AddFun.Link.eq_of_rel_id
    (AddFun.Link.relHom.cancel_right h (d.obj.masks.bagProj_fiber_surjective B k w) h'))
  exact ⟨m,e.symm ▸ r⟩

include q d in
theorem ui : UI u Y := by
  obtain ⟨m, _⟩ := d.answer q
  exact m.ui

include q q₀ d in
theorem project_epi {y₀ y} (n₀ : T.Link Y₀ y₀) (n : T.Link Y y) :
    ∃ (f : ∀ i, Y₀ i ⟶ᵦ Y i) (g : y₀ ⟶ᵦ y),
      (∀ i, (Q₀ i).Desc (Q i) (x.masks.bagProj B k (w+z.c i) ⊗ₕᵦ (z.C i).id) (f i)) ∧
      n₀.relHom n f g ∧ Surjective g.obj := by
  have h : d.Fits (k := .full) (d.slot B w) := (d.slot B w).fiber.rel_id
  obtain ⟨m₀,r₀⟩ := d.realizes q₀ h
  obtain ⟨m,f,desc,rel⟩ := d.project q q₀ r₀
  exact ⟨f, _, desc, (m.rel_change n).hom.comp (rel.comp (n₀.rel_change m₀).hom),
    (m.change n).obj.surjective.comp
      ((d.obj.masks.bagProj_surjective B k w).comp (n₀.change m₀).obj.surjective)⟩

end Compare
end C08.Replace
end OAI.NumberTheory.BSD
