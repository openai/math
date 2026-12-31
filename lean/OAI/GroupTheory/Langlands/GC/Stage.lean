module

public import OAI.GroupTheory.Langlands.GC.Transport
public import OAI.GroupTheory.Langlands.GC.Trace
public import OAI.GroupTheory.Langlands.GC.Incl
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia

/-!
# A suitable global stage
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {E : Type} [Field E] [NumberField E]
    {p : ℕ} {S : Finset (Place K)} {f : Layer K L}
open Transport

structure Stage (p : ℕ) (f : Layer K L) (S : Finset (Place K)) where
  mark : Mark p S
  F : Frame S p
  c : Cover (GS S) f.Δ
  q (x) : c.q (GS.pi S x) = f.q x
  s : c.Split F.μ

omit [NumberField L] in
theorem Stage.align (a : Stage p f S) : Align f.kernel a.c :=
  fun x ↦ by rw [a.q, f.mem]

/-- A marked extension over a subgroup. -/
structure Visit (a : Stage p f S) (r : ClosureHom K E) (P : Subgroup f.Δ) where
  mark : Mark p (above r S)
  j : Incl (GS (above r S)) (GS S)
  sq (x) : j.r (GS.pi _ x) = GS.pi S (r.galMap x)
  o : Incl.Over a.c P j

variable [Fact p.Prime] [Sampling]

omit [NumberField L] in
theorem visits (p : ℕ) [Fact p.Prime] (r : ClosureHom K E) (P : Subgroup f.Δ)
    (hr : r.range = (f.sub P).toSubgroup) :
    ∀ᶠ S in atTop, ∀ a : Stage p f S, Nonempty (Visit a r P) := by
  filter_upwards [embeds r,(Transport.tendsto r).eventually (mark p)] with S h m
  intro a
  obtain ⟨j,i,sq⟩ := h
  have o := via a.c P _ _ _ _ (GS.surjective S) (GS.surjective _) sq
    (fun x ↦ by rw [a.q]; exact f.preimage P r hr x)
  exact ⟨⟨m,Incl.ofCompact a.c P j i o,sq,o⟩⟩

variable [CFT.LocalFormation] [CFT.BrauerSum]
    [Duality.LocalEuler] [Duality.ProjectiveDevissage]

omit [NumberField L] in
private theorem stages (h : f.cover.Split ((roots K p).tor p)) :
    ∀ᶠ S in atTop, Nonempty (Stage p f S) := by
  filter_upwards [mark p,away (FinPlace.eventually_inertia f.kernel.toOpenSubgroup)]
    with S m k
  obtain ⟨F⟩ := Trace.frame m.toAmple
  obtain ⟨c,q⟩ := Kill.desc_cover (GS.gens S) f.cover (by
    rintro _ ⟨v,hv,t,ht,rfl⟩; exact f.mem.mp (k v hv t ht))
  refine ⟨⟨m,F,c,q,?_⟩⟩
  intro g hg x
  obtain ⟨g,rfl⟩ := GS.surjective S g
  have e := h g ((q g).symm.trans hg) x
  exact Subtype.ext ((F.d.down_act g x.val).trans (congrArg Subtype.val e))

theorem setup (p : ℕ) [Fact p.Prime] (N : OpenNormalSubgroup (AbsGal K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (E : Type) (_ : Field E) (_ : NumberField E)
      (f : Layer K L) (r : ClosureHom K E) (P : Sylow p f.Δ),
      f.kernel ≤ N ∧
      ∀ᶠ S in atTop, ∃ a : Stage p f S,
        Nonempty (Visit a r P) ∧ Nonempty (Visit a f.r ⊥) := by
  have := (dualMu K p).finite_tor
  have n : (N : Set (AbsGal K)) ∈ 𝓝 1 := N.isOpen.mem_nhds N.one_mem
  obtain ⟨L,_,_,f,le⟩ := Layer.global_small (inter_mem n
    (GMod.uniform_fixed (A := (roots K p).tor p) continuous_id))
  have s : f.cover.Split ((roots K p).tor p) := fun _ h ↦ (le (f.mem.mpr h)).2
  let P : Sylow p f.Δ := Classical.ofNonempty
  obtain ⟨E,_,_,r,hr⟩ := exists_global (f.sub P)
  refine ⟨L,_,inferInstance,E,_,inferInstance,f,r,P,fun _ h ↦ (le h).1,?_⟩
  filter_upwards [stages s, visits (f := f) p r P hr,
    visits (f := f) p f.r ⊥ f.self] with S h k t
  exact h.elim (fun a ↦ ⟨a,k a,t a⟩)

end OAI.GroupTheory.Langlands.GC
