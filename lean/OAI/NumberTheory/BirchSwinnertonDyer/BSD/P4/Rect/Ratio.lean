module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Walls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SpotBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.ReduceBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect
open Tail SharedCat Sharp P3.Stars Category

attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] {p : Cfg}

namespace Spot

variable {q : Spot p} {U V W : q.Stars ⥤ C}
variable {f : U ⟶ V} {g : V ⟶ W} (h : IsSES f g)
include h

private lemma subdivision_quotient (su : AcyclicShrink U) (sv : AcyclicShrink V)
    (du : Subdivision U) (dv : Subdivision V) : Subdivision W where
  empty s e := by
    have := (h.app s).epi
    exact (dv.empty s e).of_epi (g.app s)
  pullback t w := by
    have u := Guard.of_pullback (s := cutSquare t w U) (du.pullback t w)
    have v := Guard.of_pullback (s := cutSquare t w V) (dv.pullback t w)
    have k := cut_squareSES t w h
    exact Guard.pullback (s := cutSquare t w W) (Guard.ses k k.one.zero
      (cut_top_epi t w su) (cut_bot_epi t w su) (by simp) (by simp) u v
      (u.mono_k (by simp; infer_instance)) (v.mono_k (by simp; infer_instance)))
      (cut_top_epi t w (shrink_quotient h su sv))

private lemma insert_quotient (iu : AcyclicInsert U p.span p.bw)
    (iv : AcyclicInsert V p.span p.bw)
    (m : ∀ {J : Finset ℝ} (e : Insertion q.locus J),
      e.Large p.span p.bw → Mono ((tip e).map f)) :
    AcyclicInsert W p.span p.bw := by
  intro J e he n hn
  have a : IsSES (Functor.whiskerLeft e.stars f) (Functor.whiskerLeft e.stars g) :=
    .of_app fun _ => h.app _
  let s := (a.map (cubeFr J).cochainFunctor).les
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (s.isZero₃_iff n).mpr ⟨(iv e he n hn).isZero_homology.epi _, ?_⟩
  rcases lt_or_eq_of_le (show n + 1 ≤ J.card by omega) with hn | hn
  · exact (iu e he _ hn).isZero_homology.mono _
  · rw [hn]
    exact m e he

end Spot

variable {X : Raw p C} {r : Rate p} {A : Set ℝ}

namespace Valid

variable (x : Valid X)

private lemma ratioSpot (q : Spot p) :
    IsSES ((restrict q.ok).map x.gl) ((restrict q.ok).map (cokernel.π x.gl)) :=
  .of_app fun _ => (IsSES.cokernel x.gl).app _

/-- Laurent-mod-meromorphic is regular. -/
lemma ratio_regular : Regular (cokernel x.gl) base := by
  refine AcyclicShrink.regular (.of_fixed fun i => ?_) p.stage.domain
    (.of_fixed fun i => ?_)
  · exact Spot.shrink_quotient (x.ratioSpot (p.fixed i))
      (x.g_tests.localize _).shrink (x.l_tests.localize _).shrink
  · exact Spot.subdivision_quotient (x.ratioSpot (p.fixed i))
      (x.g_tests.localize _).shrink (x.l_tests.localize _).shrink
      (x.g_tests.localize _).toSubdivision (x.l_tests.localize _).toSubdivision

lemma ratio_stable (s : StableOn X r A) (m : Rescue s.toStrong A) :
    Stable (p.block A (cokernel x.gl)) (subbase A) p.span p.bw where
  stage := p.patch_stage _
  regular := x.ratio_regular.restrict (p.patch_stage A).domain _ (subbase_le A)
  insert := .of_fixed fun i => Spot.insert_of_finite (q := p.patchFixed A i) fun q _ l =>
    have inA : q.inside A := fun j => p.patch_inside A i ⟨_, l _ j.property⟩
    Spot.insert_quotient (x.ratioSpot q)
      (x.g_tests.insert s q.ok (fun _ k => inA ⟨_, k⟩))
      (x.l_tests.insert s q.ok (fun _ k => inA ⟨_, k⟩)) (m.full q inA)

end Valid

section

variable {G L R V Z : C} {l : G ⟶ L} {r : G ⟶ R} {u : L ⟶ V} {v : R ⟶ V}
variable (t : BinarySES l r u v)

include t

private lemma port_right_mono [Mono l] : Mono v := by
  let s := BinSum.std L R
  refine Preadditive.mono_of_cancel_zero _ fun f hf => ?_
  have k : (f ≫ s.inr) ≫ s.desc u v = 0 := by simp [hf]
  have z : (t s).lift _ k = 0 := by
    rw [← cancel_mono l, zero_comp]
    simpa using (t s).lift_f_assoc _ k s.fst
  have := (t s).lift_f_assoc _ k s.snd
  rw [z] at this
  simpa using this.symm

private lemma port_right_ratio {a : L ⟶ Z} (h : IsSES l a) :
    Nonempty (Z ≅ cokernel v) := by
  obtain ⟨p, hp, k⟩ := t.port_desc a 0 (by rw [h.zero, comp_zero, add_zero])
  have b : l ≫ u ≫ cokernel.π v = 0 := by
    simpa [Preadditive.add_comp] using t.port_balance =≫ cokernel.π v
  have := h.epi
  refine ⟨h.desc _ b, cokernel.desc v p k, (cancel_epi a).mp ?_, ?_⟩
  · rw [h.g_desc_assoc, assoc, cokernel.π_desc, hp, comp_id]
  · rw [← cancel_epi (cokernel.π v), cokernel.π_desc_assoc, comp_id]
    exact t.port_ext (by rw [← assoc, hp, h.g_desc]) (by rw [← assoc, k, zero_comp, cokernel.condition])

end

namespace Valid

variable (x : Valid X)

lemma cofaces_Z (s : StableOn X r A) : Cofaces x.Z.diagram A :=
  have h := x.z_tests.post Pro.const
  cofaces_limit x.Z h.toSubdivision (h.stable s)

private lemma cofaces_left {U V W : Finset ℝ ⥤ C} {f : U ⟶ V} {g : V ⟶ W}
    (s : IsSES f g) (v : Cofaces V A) (w : Cofaces W A) : Cofaces U A := by
  intro D J hn hd hD hJ n hi
  have s' : IsSES (Functor.whiskerLeft (attachTo D J) f)
      (Functor.whiskerLeft (attachTo D J) g) :=
    IsSES.of_app (fun i => s.app _)
  have s'' : IsSES ((cubeFr J).cochainMap _) ((cubeFr J).cochainMap _) :=
    s'.map (cubeFr J).cochainFunctor
  exact s''.les.exactAt₁ n (w D J hn hd hD hJ (n-1) (by omega)) (v D J hn hd hD hJ n hi)

variable [fl : Flooring p]

lemma cofaces_R (s : StableOn X r A) (u : Cofaces x.A A) : Cofaces x.R A :=
  cofaces_left x.R_F_Z (x.F_cofaces s u) (x.cofaces_Z s)

lemma RV_mono : Mono x.RV := by
  have : Mono x.GL := NatTrans.mono_of_mono_app _
  exact port_right_mono x.V_ses

/-- Port-mod-compact is the Laurent quotient, with formal faces. -/
lemma formal_ratio (Z : FaceLimit ((cokernel x.gl) ⋙ Pro.const)) :
    Nonempty (Z.diagram ≅ cokernel x.RV) := by
  have t : IsSES (Functor.whiskerRight x.gl Pro.const)
      (Functor.whiskerRight (cokernel.π x.gl) Pro.const) :=
    .of_app fun i => ((IsSES.cokernel x.gl).app i).map Pro.const
  exact port_right_ratio x.V_ses (x.G.isSES x.L Z (x.g_tests.post Pro.const).regular
    (x.l_tests.post Pro.const).toSubdivision (x.ratio_regular.post Pro.const).subdiv t)

lemma cofaces_ratio (s : StableOn X r A) (m : Rescue s.toStrong A) :
    Cofaces (cokernel x.RV) A := by
  have u := (x.ratio_regular.post Pro.const).subdiv
  let Z := FaceLimit.chosen p.stage.domain u
  obtain ⟨e⟩ := x.formal_ratio Z
  exact (cofaces_limit Z u ((x.ratio_stable s m).post Pro.const)).iso e

/-- With coface concentration also for the panes, both sharp port inputs follow. -/
theorem sentinels (s : StableOn X r A) (m : Rescue s.toStrong A)
    (u : Cofaces x.A A) : Sentinels x A := by
  have := x.RV_mono
  have comp := x.cofaces_R s u
  have ratio := x.cofaces_ratio s m
  exact ⟨this, ratio, Cofaces.extension (IsSES.cokernel x.RV) comp ratio⟩

end Valid
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
