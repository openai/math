module

public import OAI.DifferentialTopology.Handles.SurfacePatches

/-! Transport around loops in a product patch and its smaller neighborhoods. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

section

omit [SmoothRetract X] in
structure LocalPushOff (U W : Set X) (x : X) (g : X×timeParameter → X) : Prop where
 continuousOn : ContinuousOn g (W ×ˢ univ)
 avoids :∀ x ∈ U ∩ W,∀ t, t ≠ 0 → g (x, t) ∈ U ∩ W
 initialEndpoint :∀ y ∈ W, g (y, 1) = y
 fixedCenter :∀ t, g (x, t) = x
 contractsAtZero :∀ y ∈ W, g (y, 0) = x

lemma intervalSegment_ne {t : timeParameter} (a : t ≠ 0) (s : timeParameter) :
    intervalSegment 1 t s ≠ 0 := by
   suffices w : 0<(intervalSegment 1 t s).val from ne_of_gt w
   have w : 0<t.val := lt_of_le_of_ne t.prop.1 (Ne.symm (Subtype.coe_injective.ne a))
   exact convex_Ioi (𝕜 := ℝ) (0 : ℝ) zero_lt_one w (sub_nonneg.mpr s.prop.2) s.prop.1 (by ring)

variable {W V : Set X} {x : X} {g : X×timeParameter → X}

omit [SmoothRetract X] in
lemma LocalPushOff.exists_pushOff_parameter (n : LocalPushOff U W x g) (c : V ∈ 𝓝 x)
    {p : timeParameter → X} (i : ContinuousInto p (U ∩ W)) :
    ∃ t : timeParameter, t ≠ 0 ∧∀ s, g (p s, t) ∈ V := by
    have l := i.continuous
    have w : Continuous (fun z : timeParameter×timeParameter => g (p z.2, z.1)) := n.continuousOn.comp_continuous
        (l.comp continuous_snd |>.prodMk continuous_fst) fun _ => ⟨(i.mapsInto _).2, trivial⟩
    have k := isCompact_univ (X := timeParameter) |>.eventually_uniform_on_compact (y := (0 : timeParameter)) (q := fun t s => g (p s, t) ∈ V)
      (fun s _ => (w.tendsto (0, s)).eventually (by dsimp; rw [n.contractsAtZero _ (i.mapsInto _).2]; exact c))
    obtain ⟨t,u,v⟩:=((show ∀ᶠt in 𝓝[≠](0:timeParameter),t≠0 from self_mem_nhdsWithin).and
       (k.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t, u, fun s => v s trivial⟩

omit [SmoothRetract X] in
lemma LocalPushOff.reduce (n : LocalPushOff U W x g) (c : V ∈ 𝓝 x)
    (h : IsPathTransport U H)
    {b : X} (w :∀ t, g (b, t) ∈ V) :
    transportValues (U ∩ W) H b b ⊆ transportValues (U ∩ V) H b b := by
   rintro _ ⟨p, i, rfl, e, rfl⟩
   obtain ⟨t, v, d⟩ := n.exists_pushOff_parameter c i
   let m : timeParameter×timeParameter → X := fun z => g (p z.1, intervalSegment 1 t z.2)
   have z := i.continuous
   have a : ContinuousInto m U :=
       ⟨n.continuousOn.comp_continuous
         (show Continuous (fun z : timeParameter×timeParameter => (p z.1, intervalSegment 1 t z.2)) by fun_prop)
         (fun _ => ⟨(i.mapsInto _).2, trivial⟩), fun _ => (n.avoids _ (i.mapsInto _) _ (intervalSegment_ne v _)).1⟩
   have j : ContinuousInto (fun s => m (s, 1)) (U ∩ V) :=
       ⟨a.continuous.comp (by fun_prop), fun s => ⟨a.mapsInto _, by simpa[m] using d s⟩⟩
   have b : ContinuousInto (fun s => m (0, s)) (U ∩ V) :=
       ⟨a.continuous.comp (by fun_prop), fun _ => ⟨a.mapsInto _, w _⟩⟩
   have l := h.squareLaw a
   have x := j.leads (H := H)
   change _ ∈ transportValues _ _ (m (0, 1)) (m (1, 1)) at x
   have p0 (s) : m (s, 0) = p s := by simp[m, n.initialEndpoint _ (i.mapsInto s).2]
   have p1 (s) : m (1, s) = m (0, s) := by simp[m, e]
   rw [p1] at x
   have y := (h.restrict inter_subset_left).conj_mem b.leads x
   simp only[p0, p1] at l
   rw [MulAut.conj_apply,←l, mul_inv_cancel_right, p0] at y
   exact y

omit [SmoothRetract X] in
lemma LocalPushOff.transportValues_subset (n : LocalPushOff U W x g) (c : V ∈ 𝓝 x)
   (h : IsPathTransport U H) (r : x ∈ W) :
   ∀ᶠb in 𝓝 x, transportValues (U∩W) H b b ⊆ transportValues (U∩V) H b b :=by
   have w := isCompact_univ (X := timeParameter) |>.eventually_forall_of_prod_nhdsWithin (m := 𝓝[W] x) (p := fun b t => g (b, t) ∈ V)

   · specialize w (fun t i => by
        rw[←nhdsWithin_prod_eq]
        exact (n.continuousOn _ ⟨r,i⟩).eventually (show ∀ᶠ y in 𝓝 (g (x,t)), y∈V by rw[n.fixedCenter];exact c))
     refine (eventually_nhdsWithin_iff.mp w).mono (fun b i m j =>?_)
     refine n.reduce c h (fun t => i ?_ t trivial) j
     obtain ⟨p, v, h',-⟩ := j
     exact h' ▸ (v.mapsInto _).2

variable {A B : Set coordinatePlane} {q : X → coordinatePlane×coordinatePlane} {f : coordinatePlane×coordinatePlane → X}

lemma PatchInverse.exists_localPushOff (n : PatchInverse f U A B q) (d : x ∈ patchImage f A B)
  (w : x ∉ U) :∃ g, LocalPushOff U (patchImage f A B) x g := by
 let y : X×timeParameter → coordinatePlane×coordinatePlane := fun z => (1-z.2.val) • q x+z.2.val • q z.1
 have v : MapsTo y (patchImage f A B ×ˢ univ) (A ×ˢ B) := fun z i =>
    n.convexBase.prod n.convexFiber (n.mapsInto _ d) (n.mapsInto _ i.1) (sub_nonneg.mpr z.2.prop.2)
      z.2.prop.1 (by ring)
 have c : ContinuousOn y (patchImage f A B ×ˢ univ) := by
    have l : ContinuousOn (q ∘ Prod.fst) (patchImage f A B ×ˢ (univ : Set timeParameter)) := ContinuousOn.comp
      (t := patchImage f A B) (fun x m => (n.rightInverse x m).smoothAt.continuousAt.continuousWithinAt)
      continuousOn_fst fun _ m => m.1
    exact (continuousOn_const.sub (continuous_subtype_val.comp continuous_snd).continuousOn).smul
        continuousOn_const |>.add ((continuous_subtype_val.comp continuous_snd).continuousOn.smul l)
 refine ⟨f ∘ y, n.diffeoOn.cont.comp c v,?_, fun b m => by simp[y, (n.rightInverse b m).toLeftInverseGerm.leftInverse_apply],
        ?_, fun _ _ => by simp[y, (n.rightInverse _ d).toLeftInverseGerm.leftInverse_apply]⟩
 · intro z i t u
   have r : (q z).2 ≠ 0 := fun a => (n.mem_sheet_iff i.2).mpr a i.1
   have p : (y (z, t)).2 ≠ 0 := by
      have : t.val ≠ 0 := Subtype.coe_injective.ne u
      simpa [y, (n.mem_sheet_iff d).mp w] using smul_ne_zero this r
   have b : y (z, t) ∈ A ×ˢ B := v ⟨i.2, trivial⟩
   exact ⟨not_not.mp (mt (n.zeroSection_iff _ b).mp p), mem_image_of_mem f b⟩
 intro t
 simp[y,←add_smul, (n.rightInverse _ d).toLeftInverseGerm.leftInverse_apply]

lemma IsProductPatch.transportValues_subset (m : IsProductPatch U W) (h : IsPathTransport U H)
  (i : x ∈ W) (w : x ∉ U) (c : V ∈ 𝓝 x) :
   ∀ᶠb in 𝓝 x, transportValues (U∩W) H b b ⊆ transportValues (U∩V) H b b:=by
  obtain ⟨_, _, f, n, rfl⟩ := m
  obtain ⟨q, k⟩ := n.exists_patchInverse
  exact (k.exists_localPushOff i w).choose_spec.transportValues_subset c h i

def LocallyTrivialHolonomy (U : Set X) (H : (timeParameter → X) → G)
    (x : X) :=∃ V ∈ 𝓝 x, TrivialHolonomyOn H (U ∩ V)

variable {d : coordinatePlane}

lemma ProductPatch.eventually_mem_inter (n : ProductPatch f U A B) (c : d ∈ A)
   (j : V ∈ 𝓝 (f (d, 0))) :
   ∀ᶠr in 𝓝[>]0,ContinuousInto (Handles.transverseSlice f d ∘ localSquareLoop 0 r) (U∩V):=by
   have y := n.puncturedSlice_mapsTo c
   have w : ContinuousAt (Handles.transverseSlice f d) 0 := (n.diffeoOn.localDiffeoAt _ ⟨c, n.containsZero⟩).smoothAt.continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
   have b := inter_mem (diff_singleton_mem_nhdsWithin (n.openFiber.mem_nhds n.containsZero))
     (mem_nhdsWithin_of_mem_nhds (w.tendsto j))
   exact (localSquareLoop_small b).mono fun _ i => i.comp (y.1.mono inter_subset_left)
       fun _ v => ⟨(y.2 v.1).1, v.2⟩

lemma IsProductPatch.trivialHolonomy (m : IsProductPatch U W) (h : IsPathTransport U H)
   (c : x ∈ W) (u : x ∉ U) (k : LocallyTrivialHolonomy U H x) : TrivialHolonomyOn H (U ∩ W) := by
   obtain ⟨A, B, f, n, rfl⟩ := m
   obtain ⟨⟨y, z⟩, p, rfl⟩ := c
   have e : z = 0 := (n.zeroSection_iff _ p).mp u
   subst z
   obtain ⟨V, b, t⟩ := k
   intro p'
   exact n.trivialHolonomy p.1 h <| (n.eventually_mem_inter p.1 b |>.mono fun _ i => t i (by simp [localSquareLoop_closed])).frequently

lemma IsProductPatch.locallyTrivialHolonomy (m : IsProductPatch U W) (h : IsPathTransport U H)
   (c : x ∈ W) (u : x ∉ U) : LocallyTrivialHolonomy U H x ↔ TrivialHolonomyOn H (U ∩ W) :=
   ⟨fun k => m.trivialHolonomy h c u k, fun z => ⟨_, m.isOpen.mem_nhds c, z⟩⟩

variable {p : coordinatePlane → X} {z : coordinatePlane}

lemma LocallyTrivialHolonomy.eventually_trivial_meridian (k : LocallyTrivialHolonomy U H (p z))
    (s : SmoothAt p z)
 (i:∀ᶠy in 𝓝 z,p y∉U→y=z):
  ∀ᶠr in 𝓝[>]0,H (p∘localSquareLoop z r)=1:=
  let ⟨_, t, k'⟩ := k
  (eventually_mem_complement s t i).mono fun _ w => k' w (by simp [localSquareLoop_closed])

lemma PatchInverse.locallyTrivialHolonomy (m : PatchInverse f U A B q)
   (h : IsPathTransport U H) (i : p z ∈ patchImage f A B) (c : p z ∉ U)
   (s : SmoothAt p z) (a : LocalDiffeoAt ((Prod.snd ∘ q) ∘ p) z)
   (d:∃ᶠr in 𝓝[>]0,H (p∘localSquareLoop z r)=1):
   LocallyTrivialHolonomy U H (p z) := by
   obtain w := (m.mapsInto _ i)
   refine ⟨patchImage f A B, m.toProductPatch.productPatch.isOpen.mem_nhds i, m.toProductPatch.trivialHolonomy w.1 h ?_⟩
   exact (d.and_eventually (m.meridian_power w.1 i c s a h)).mono fun r j => by
      obtain ⟨t, _, e⟩ := j.2
      have k := (map_eq_one_iff (MulAut.conj t) (MulAut.conj t).injective).mp (e.symm.trans j.1)
      rcases Int.units_eq_one_or (detSign (differential ((Prod.snd ∘ q) ∘ p) z)) with l|l <;>
         rw[l] at k <;> simpa using k

end
end DifferentialTopology.Handles

end

end

end OAI
