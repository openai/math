module

public import OAI.DifferentialTopology.LinearIsomorphisms
public import OAI.DifferentialTopology.Homotopies

namespace OAI

@[expose] public section

/-! Transport for images of projections (idempotent families). -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section

def IsProjection (m:F→L[ℝ] F):Prop:=∀v,m (m v)=m v

variable {p q:F→L[ℝ] F}

omit [FiniteDimensional ℝ F] in
lemma IsProjection.close (a : IsProjection p) (d :‖p-q‖<1)
    {v : F} (e : q (p v) = 0) : p v = 0 := by
 by_contra m
 have s := ContinuousLinearMap.le_opNorm (p-q) (p v)
 rw[sub_apply, a v, e, sub_zero] at s
 exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr m) d).not_ge s

/-- partial frame through projection. -/
def InjectiveAfterProjection (p:F→L[ℝ] F)(n:E→L[ℝ] F):Prop:=Injective (p ∘ n)

variable {n:E→L[ℝ] F}

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma InjectiveAfterProjection.tilt (h : InjectiveAfterProjection p n) (a : IsProjection p)
    (d :‖p-q‖<1) :
   InjectiveAfterProjection q (p ∘L n):=by
 intro v w e
 apply h
 rw[comp_apply, comp_apply,←sub_eq_zero,←map_sub]
 exact a.close d (by rw [map_sub, map_sub]; exact sub_eq_zero.mpr e)

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma InjectiveAfterProjection.free (h : InjectiveAfterProjection p n) {v : E}
    (e : p (n v) = 0) : v = 0 :=
 h <| show p (n v) = p (n 0) from by simp [e]

omit [FiniteDimensional ℝ F] in
lemma injectiveAfterProjection_open :
    IsOpen {u:(F→L[ℝ] F) × (E→L[ℝ] F) | InjectiveAfterProjection u.1 u.2}:=
 ContinuousLinearMap.isOpen_injective.preimage
    (show Continuous (fun u:(F→L[ℝ] F) × (E→L[ℝ] F)=>u.1 ∘L u.2) from by fun_prop)

lemma injectiveAfterProjection_exists (a : IsProjection p) (b : finrank ℝ (p.range) = finrank ℝ E) :
   ∃n:E→L[ℝ] F,InjectiveAfterProjection p n:=by
 obtain ⟨w⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq b.symm
 let n: E→L[ℝ] F:=(p.range).subtypeL ∘L w.toLinearMap.toContinuousLinearMap
 have t (v : E) : p (n v) = n v :=
   let ⟨_, u⟩ := (w v).prop; show p (w v).val = (w v).val by rw [←u]; exact a _
 exact ⟨n, fun x y m => w.injective (Subtype.ext <| (t x).symm.trans (m.trans (t y)))⟩
end

section
variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y]
  {m:Y→F→L[ℝ] F}{K:Set X}{U:Set Y}
def HasProjectedFrame (m:Y→F→L[ℝ] F)(E:Type) [NormedAddCommGroup E][NormedSpace ℝ E]
    (K : Set X) (f : X → Y) : Prop :=
  ∃n:X→E→L[ℝ] F, ContinuousOn n K ∧ ∀x∈K, InjectiveAfterProjection (m (f x)) (n x)

variable {f g : X → Y}

omit [TopologicalSpace Y][FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma HasProjectedFrame.congrNear (h : HasProjectedFrame m E K f) (e : EqOn f g K) :
    HasProjectedFrame m E K g :=
 let ⟨n, a, b⟩ := h; ⟨n, a, fun x i => e i ▸ b x i⟩

omit [TopologicalSpace Y][FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma HasProjectedFrame.step (h : HasProjectedFrame m E K f)
    (a :∀ x ∈ K, IsProjection (m (f x)))
    (c : ContinuousOn (m ∘ f) K)
    (d :∀ x ∈ K, ‖m (f x)-m (g x)‖<1) :
    HasProjectedFrame m E K g :=
 let ⟨n, p, q⟩ := h
 ⟨fun x=>m (f x) ∘L n x,c.clm_comp p,fun _ i=>(q _ i).tilt (a _ i) (d _ i)⟩

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma HasProjectedFrame.slide (k : IsCompact K)
    (a :∀ y ∈ U, IsProjection (m y)) (c : ContinuousOn m U)
    (e : HomotopicOn f g K U) (h : HasProjectedFrame m E K f) :
    HasProjectedFrame m E K g := by
 obtain ⟨r, d⟩ := e
 let v := fun t => HasProjectedFrame m E K (fun x => r (t, x))
 suffices j : v 0 → v 1 from (show HasProjectedFrame m E K (fun x => r (1, x)) from j (h.congrNear d.initial.symm)).congrNear d.final
 have i := c.comp d.continuousOn d.mapsTo
 have y (t : ℝ) (n : t ∈ timeInterval) : ContinuousOn (fun x => m (r (t, x))) K :=
    i.comp (continuousOn_const.prodMk continuousOn_id) (fun _ u => ⟨n, u⟩)
 have z (t : ℝ) (n : t ∈ timeInterval) (x : X) (u : x ∈ K) := a _ (d.mapsTo (x := (t, x)) ⟨n, u⟩)

 refine isPreconnected_Icc.induction₂' (fun t t' => v t → v t') ?_
    (fun _ _ _ _ _ _ y z h => z (y h)) zero_mem_timeInterval one_mem_timeInterval
 intro t n
 have q:∀ᶠw in 𝓝[timeInterval] t,∀x∈K,‖m (r (t,x))-m (r (w,x))‖<1:=by
    refine k.eventually_forall_of_prod_nhdsWithin (p := fun w x => _) ?_
    intro x u; rw [← nhdsWithin_prod_eq]

    let c': ContinuousOn (fun p : ℝ×X =>‖m (r (t, p.2))-m (r p)‖) (timeInterval ×ˢ K) :=
      (((y _ n).comp continuousOn_snd (fun _ j => j.2)).sub i).norm
    exact (c' (t, x) ⟨n, u⟩).eventually_lt continuousWithinAt_const (by simp)
 filter_upwards[q, self_mem_nhdsWithin] with s p r
 exact ⟨fun w => HasProjectedFrame.step w (z t n) (y _ n) p,
    fun w => HasProjectedFrame.step w (z s r) (y _ r)
      (fun _ u => by rw[norm_sub_rev]; exact p _ u)⟩
end

section
variable {X:Type} [TopologicalSpace X][SmoothRetract X] {m:X→F→L[ℝ] F}{K:Set X}

lemma HasProjectedFrame.smoothAt (k : IsCompact K)
    (c : ContinuousOn m K) (p : HasProjectedFrame m E K id) :
    ∃n:X→E→L[ℝ] F, ∀x∈K,SmoothAt n x ∧ InjectiveAfterProjection (m x) (n x):=by
 obtain ⟨u, d, q⟩ := p
 have s:∀ᶠn in compactOpenNhds K u,∀x∈K,InjectiveAfterProjection (m x) (n x):=by
   refine k.eventually_forall_of_prod_nhdsWithin (p := fun n x => _) ?_
   intro x v
   exact ((((c _ v).tendsto.comp tendsto_snd).prodMk_nhds
     (tendsto_evaluation k (d _ v))).eventually (injectiveAfterProjection_open.eventually_mem (show (m x, u x) ∈ _
            from q x v)))
 obtain ⟨n, w, r⟩ := ((frequently_smooth k d).and_eventually s).exists
 exact ⟨n, fun x v => ⟨w x v, r x v⟩⟩
end

end DifferentialTopology

end

end

end OAI
