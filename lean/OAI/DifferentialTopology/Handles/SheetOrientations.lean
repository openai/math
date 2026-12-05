module

public import OAI.DifferentialTopology.Handles.PatchNeighborhoods
public import OAI.DifferentialTopology.Handles.LocalPathsInPatches

/-! Local meridian values along a sheet with a defining submersion. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [CommGroup G] {H : (timeParameter → X) → G}

variable {μ : X → coordinatePlane} {x : X}

lemma DefiningSubmersion.exists_product_chart (a : DefiningSubmersion U μ x) (d : localDim x = 4) :
 ∃ k : X → coordinatePlane, LocalDiffeoAt (fun y => (k y, μ y)) x := by
 obtain ⟨l, n⟩ := a.surjectiveDifferential.slice a.smoothAt
 have w := n.same
 rw[localDim_split, localDim_coordinatePlane _, localDim_eq_finrank, d] at w

 let e := ContinuousLinearEquiv.ofFinrankEq (F := coordinatePlane)
     (show _ = finrank ℝ coordinatePlane from (add_left_cancel (a := 2) (by rw[←w]; simp[coordinatePlane])))
 have i : LocalDiffeoAt (fun p : coordinatePlane×_ => (e p.2, p.1)) (μ x, l x) :=
    ((InverseGerms.identity (μ x)).localDiffeoAt.prodMap (LocalDiffeoAt.lin e _)).join
       (InverseGerms.localDiffeoAt (f := Prod.swap) (g := Prod.swap)
          ⟨⟨by unfold Prod.swap; fun_prop, by unfold Prod.swap; fun_prop,.of_forall fun _ => rfl⟩,
              .of_forall fun _ => rfl⟩)
 exact ⟨e ∘ l, n.join i⟩

lemma DefiningSubmersion.exists_patchInverse (a : DefiningSubmersion U μ x) (d : localDim x = 4) :
 ∃ (k : X → coordinatePlane) (f : coordinatePlane×coordinatePlane → X) (A B : Set coordinatePlane),
   x ∈ patchImage f A B ∧ PatchInverse f U A B (fun y => (k y, μ y)) := by
 obtain ⟨k, n⟩ := a.exists_product_chart d
 let q := fun y => (k y, μ y)
 obtain ⟨f, v⟩ := n.inverseGerms
 have e : q x = (k x, 0) := Prod.ext rfl a.zero
 have s : InverseGerms f q (k x, 0) := e ▸ v.flip
 have r := (v.inverseSmoothAt.continuousAt.eventually (show ∀ᶠt in 𝓝 (f (q x)), t∉U↔μ t=0 from v.leftInverse_apply.symm ▸ a.exterior_iff)).and
       v.flip.leftInverseNear
 have w:∀ᶠp in 𝓝 (k x,0),f p∉U↔p.2=0:=by
   rw [←e]
   exact r.mono fun y j => j.1.trans (iff_of_eq
     (congr_arg (·= 0) (show μ (f y) = y.2 from congr_arg Prod.snd j.2)))

 obtain ⟨u, b, h⟩ := Metric.mem_nhds_iff.mp (w.and s.near)
 let A := ball (k x) u
 let B := ball (0 : coordinatePlane) u
 have y : A ×ˢ B ⊆ ball (k x, 0) u := fun z t => by
    rw[mem_ball, Prod.dist_eq, max_lt_iff]; exact t
 have S : DiffeoOn f (A ×ˢ B) :=
   ⟨fun _ t => (h (y t)).2.localDiffeoAt, fun _ t _ i e =>
     (h (y t)).2.leftInverse_apply.symm.trans ((congr_arg q e).trans (h (y i)).2.leftInverse_apply)⟩
 exact ⟨k, f, A, B, ⟨(k x, 0), ⟨mem_ball_self b, mem_ball_self b⟩, e ▸ v.leftInverse_apply⟩,
       ⟨isOpen_ball, isOpen_ball, convex_ball .., convex_ball .., mem_ball_self b, S, fun _ i => (h (y i)).1⟩,
       (by rintro _ ⟨z, i, rfl⟩; change q (f z) ∈ _; rw[(h (y i)).2.leftInverse_apply]; exact i),
       fun _ i => (h (y i)).2,
       (by rintro _ ⟨_, i, rfl⟩; exact (h (y i)).2.flip)⟩

def LocalMeridianValue (μ : X → coordinatePlane) (H : (timeParameter → X) → G) (x : X) (g : G) :=
 ∀{f:coordinatePlane→X}{z},f z=x→ SmoothAt f z→LocalDiffeoAt (μ∘f) z→
   ∀ᶠr in 𝓝[>]0,H (f∘localSquareLoop z r)=g ^ (detSign (differential (μ∘f) z):ℤ)

variable {g l : G}

lemma DefiningSubmersion.exists_local_section (a : DefiningSubmersion U μ x) :
 ∃ f : coordinatePlane → X, f 0 = x ∧ LeftInverseGerm f μ 0 := by
 obtain ⟨f, s, n⟩ := a.surjectiveDifferential.exists_sectionGerm a.smoothAt
 rw[a.zero] at s n
 exact ⟨f, s, n⟩

lemma LocalMeridianValue.eventually_localSquareLoop {f : coordinatePlane → X}
 (h : LocalMeridianValue μ H x g) (e : f 0 = x) (m : LeftInverseGerm f μ 0) :
 ∀ᶠr in 𝓝[>]0,H (f∘localSquareLoop 0 r)=g:=by
 have t := h e m.smoothAt ((InverseGerms.identity _).localDiffeoAt.congrNear m.leftInverseNear)
 have v:differential (μ∘f) 0=(1:coordinatePlane→L[ℝ] coordinatePlane):=
    (differential_congrNear m.leftInverseNear).trans (tangentProjection_eq_id _)
 rwa [v, detSign_one, Units.val_one, zpow_one] at t

lemma LocalMeridianValue.unique (a : DefiningSubmersion U μ x) (c : LocalMeridianValue μ H x g)
    (d : LocalMeridianValue μ H x l) : g = l := by
 obtain ⟨f, w, q⟩ := a.exists_local_section
 obtain ⟨_, p, t⟩ := ((c.eventually_localSquareLoop w q).and (d.eventually_localSquareLoop w q)).exists
 exact p.symm.trans t

lemma DefiningSubmersion.localMeridianValue_local (a : DefiningSubmersion U μ x)
    (h : IsPathTransport U H) (d : localDim x = 4) :
    ∃g, ∀ᶠy in 𝓝 x, y∉U→LocalMeridianValue μ H y g:=by
 obtain ⟨k, p, A, B, ix, m⟩ := a.exists_patchInverse d
 obtain ⟨z, u, w⟩ := ix
 let b := transverseSlice p z.1
 have t := m.toProductPatch.puncturedSlice_mapsTo u.1
 have r := concentric_loops_conjugate (h.pullback t.1 (MapsTo.mono t.2 Subset.rfl inter_subset_left))
      (diff_singleton_mem_nhdsWithin (m.openFiber.mem_nhds m.containsZero))
 obtain ⟨v, e⟩ := r.exists
 have y:∀ᶠu in 𝓝 x,u∈patchImage p A B:=m.toProductPatch.productPatch.isOpen.mem_nhds
      ⟨z, u, w⟩

 refine ⟨H (b ∘ localSquareLoop 0 v),?_⟩
 filter_upwards [y] with x j n f s l c r'
 subst x
 filter_upwards[e, m.meridian_power u.1 j n c r' h] with w d a
 obtain ⟨_,-, o⟩ := d
 obtain ⟨_,-, p⟩ := a
 simp only[MulAut.conj_apply, mul_inv_cancel_comm] at p o
 rw[p,←o]
 rfl

lemma DefiningSubmersion.notMem (a : DefiningSubmersion U μ x) : x ∉ U :=
    a.exterior_iff.self_of_nhds.2 a.zero

lemma exists_common_value {S : Set X}
 (p : IsPreconnected S)
 (a :∀ x ∈ S, DefiningSubmersion U μ x)
 (d : HasDimension X 4)
 (h : IsPathTransport U H) : ∃ g,∀ x ∈ S, LocalMeridianValue μ H x g := by
   by_cases y : S.Nonempty
   swap
   · rw[Set.not_nonempty_iff_eq_empty.mp y]; exact ⟨1, by simp⟩
   obtain ⟨x, i⟩ := y
   obtain ⟨b, r⟩ := (a x i).localMeridianValue_local h (d _)
   refine ⟨b, fun y j =>?_⟩
   refine p.induction₂' (fun x y=>LocalMeridianValue μ H x b→LocalMeridianValue μ H y b)
     ?_ (fun _ _ _ _ _ _ X Y t => Y (X t)) i j
     (r.self_of_nhds (a x i).notMem)

   intro y j
   obtain ⟨q, v⟩ := (a y j).localMeridianValue_local h (d _)
   filter_upwards[v.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z t u
   have w1 : LocalMeridianValue μ H y q := v.self_of_nhds (a y j).notMem
   have w2 : LocalMeridianValue μ H z q := t (a z u).notMem
   exact ⟨fun n => LocalMeridianValue.unique (a _ j) w1 n ▸ w2, fun n => LocalMeridianValue.unique (a _ u) w2 n ▸ w1⟩

lemma LocalMeridianValue.locallyTrivialHolonomy (a : DefiningSubmersion U μ x) (d : localDim x = 4)
   (h : IsPathTransport U H) (t : LocalMeridianValue μ H x 1) : LocallyTrivialHolonomy U H x := by
 obtain ⟨_, _, _, _, i, m⟩ := a.exists_patchInverse d
 obtain ⟨f, y, q⟩ := a.exists_local_section
 subst x
 exact m.locallyTrivialHolonomy h i a.notMem q.smoothAt
    ((InverseGerms.identity (0 : coordinatePlane)).localDiffeoAt.congrNear q.leftInverseNear)
    (LocalMeridianValue.eventually_localSquareLoop t rfl q).frequently

end DifferentialTopology.Handles

end

end

end OAI
