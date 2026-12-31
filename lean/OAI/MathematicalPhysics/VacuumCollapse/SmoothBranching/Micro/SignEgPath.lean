module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Path estimates for Egorov calculus

* `OrdOn b m T A`: at every hypertime in T, A is of order m.
  Path calculus can be done without extra boundedness assumptions:
  at each level, get uniform bounds. E.g. entry-continuous A
  sends continuous paths that are bounded in **some** Sobolev
  level to continuous paths. Also derivative rule, compositions.
* `SkewOn`: pointwise SkewGen. Get `DiagCriterion` and hence
  WP with exponential cost, given entry continuity.
* Derivative rule for energy (`OrdOn.deriv_energy`): along
  y' = G y + f,
  ⟨y,A y⟩' = ⟨y,(A' + flux(G,A)) y⟩ plus f terms.
* Also `OrdOn.deriv_inter`: (A y)' = H(A y) + ... .
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll RealArith

open Ultra Set

/-! ## Operator estimate helpers -/

section

variable {I J K : Hy Type} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {c : Hy ℝ}
variable {w w' : [UIdx] → Wt I} {v v' : [UIdx] → Wt J} {u : [UIdx] → Wt K}
variable {A : [UIdx] → Op I J} {B : [UIdx] → Op J K}

lemma RBd.paste [GRel R b] (hb : RBd R v u B c) (ha : OBd b w v A 1) :
    RBd R w u (B ∘ₗ A) c := by simpa only [mul_one] using hb.comp ha

lemma RBd.paste_right [GRel R b] (hb : OBd b v u B 1) (ha : RBd R w v A c) :
    RBd R w u (B ∘ₗ A) c := by simpa only [one_mul] using hb.comp_right ha

lemma RBd.weight_le (ha : RBd R w v A c) (hw : Ev (w ≤ w')) (hv : Ev (v' ≤ v)) :
    RBd R w' v' A c :=
  let ⟨t,h,ht⟩ := ha
  ⟨t, filter_all _ => (¡h).wmono ¡hw ¡hv, ht⟩

lemma RBall.weight_le {x : [UIdx] → Arr I} (hx : RBall R w x c) (hw : Ev (w' ≤ w)) :
    RBall R w' x c :=
  let ⟨t,h,ht⟩ := hx
  ⟨t, filter_all _ => (¡h).wmono ¡hw, ht⟩

end

/-! ## Path operators -/

variable {n : ℕ} {I J K : Type}
variable {b : Budget} {m m' r s t : ℝ} {S T : Hy (Set ℝ)}

abbrev OrdOn (b : Budget) (m : ℝ) (T : Hy (Set ℝ)) (A : Hy (ℝ → FOp n I J)) : Prop :=
  ∀ u : Hy ℝ, Ev (u ∈ T) → OrdOp b m (A u)

abbrev SkewOn (b : Budget) (T : Hy (Set ℝ)) (G : Hy (ℝ → FOp n I I)) : Prop :=
  ∀ u : Hy ℝ, Ev (u ∈ T) → SkewGen b (G u)

section

variable {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
variable {w : Hy (Wt I)} {v : Hy (Wt J)} {A : Hy (ℝ → Op I J)}
variable {y : Hy (Traj I)} {d : Hy ℝ}

lemma path_ap_gbound
    (h : ∀ u : Hy ℝ, Ev (u ∈ T) → OBd b w v (A u) 1)
    (hy : GBound R (wpg T w) y d)
    (hc : Ev (ContinuousOn (fun u => A u (y u)) T)) :
    GBound R (wpg T v) (fun u => A u (y u)) d :=
  wpg_gbound_iff.mpr ⟨hc, fun u hu => by
    simpa only [one_mul] using (h u hu).ap_right (wpg_gbound_eval hy hu)⟩

end

namespace OrdOn

variable {A A' : Hy (ℝ → FOp n I J)}

lemma restrict (h : OrdOn b m T A) (hs : Ev (S ⊆ T)) : OrdOn b m S A :=
  fun u hu => h u (filter_all _ => (¡hs) ¡hu)

/-- Uniform bounds. Arguments s, t are input and output levels. -/
lemma uniform (h : OrdOn b m T A) (s t : ℝ) (hst : t + m ≤ s := by rarith) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 ≤ C) ∧ Ev (BdOn T (vsob s) (vsob t) A C) :=
  rbd_uniform fun u hu =>
    let ⟨C,hC,hb⟩ := h u hu t
    ⟨C, hb.mono (fun h => h.wmono (vsob_mono hst) le_rfl), hC⟩

lemma maps (h : OrdOn b m T A) (s t : ℝ) (hst : t + m ≤ s := by rarith) :
    Ev (MapsOn T (vsob s) (vsob t) A) :=
  let ⟨_,_,_,hb⟩ := h.uniform s t hst
  hb.mono BdOn.mapsOn

lemma maps_from (h : OrdOn b m T A) (s : ℝ) :
    Ev (MapsOn T (vsob s) (vsob (s-m)) A) :=
  h.maps s (s-m)

/-- Convenience for derivative pairs. -/
lemma maps_both (h : OrdOn b m T A) (h' : OrdOn b m' T A') (s t : ℝ)
    (hst : t + max m m' ≤ s) :
    Ev (MapsOn T (vsob s) (vsob t) A ∧ MapsOn T (vsob s) (vsob t) A') :=
  (h.maps s t ((add_le_add le_rfl (le_max_left ..)).trans hst)).and
    (h'.maps s t ((add_le_add le_rfl (le_max_right ..)).trans hst))

/-! ## Path calculus -/

variable {y y' : Hy (ℝ → FSeq n I)}

lemma ap_fits (h : OrdOn b m T A) (hy : Ev (FitsOn T (vsob s) y))
    (t : ℝ) (hst : t + m ≤ s := by rarith) :
    Ev (FitsOn T (vsob t) (fun u => A u (y u))) :=
  filter_all _ => (¡(h.maps s t hst)).ap ¡hy

lemma ap_cont [Finite I] (h : OrdOn b m T A)
    (hc : Ev (EntryContinuousOn T A))
    (hy : Ev (FitsOn T (vsob s) y)) (hcy : Ev (ContinuousOn y T)) :
    Ev (ContinuousOn (fun u => A u (y u)) T) :=
  filter_all _ => (¡hc).cont ¡(h.maps_from (s-1))
    (compactWt_vsob (sub_lt_self s one_pos)) ((¡hy).wpg_mem ¡hcy)

lemma ap_mem [Finite I] (h : OrdOn b m T A)
    (hc : Ev (EntryContinuousOn T A))
    (hy : Ev ((wpg T (vsob s)).mem y))
    (t : ℝ) (hst : t + m ≤ s := by rarith) :
    Ev ((wpg T (vsob t)).mem (fun u => A u (y u))) :=
  have hf := hy.mono wpg_fitsOn
  filter_all _ => (¡(h.ap_fits hf t hst)).wpg_mem ¡(h.ap_cont hc hf (hy.mono pg_cont))

lemma ap_gbound [Finite I] {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {d : Hy ℝ}
    (h : OrdOn b m T A) (hc : Ev (EntryContinuousOn T A))
    (hy : GBound R (wpg T (vsob s)) y d)
    (t : ℝ) (hst : t + m ≤ s := by rarith) :
    GBound R (wpg T (vsob t)) (fun u => A u (y u)) d :=
  let ⟨C,hC,_,hb⟩ := h.uniform s t hst
  path_ap_gbound (fun _ hu => ⟨C, filter_all _ => (¡hb) _ ¡hu, hC⟩) hy
    ((h.ap_mem hc hy.mem t hst).mono pg_cont)

lemma ap_deriv (h : OrdOn b m T A) (h' : OrdOn b m' T A')
    (hT : Ev (Convex ℝ T)) (hd : Ev (EntryDerivOn T A A'))
    (hy : Ev (FitsOn T (vsob s) y)) (hy' : Ev (FitsOn T (vsob t) y'))
    (hdy : Ev (PathDerivOn T y y')) :
    Ev (PathDerivOn T (fun u => A u (y u)) (fun u => A' u (y u) + A u (y' u))) :=
  have hm := h.maps_both h' (min s t) _ (sub_add_cancel _ _).le
  filter_all _ => (¡hd).apply ¡hT (¡hm).1 (¡hm).2 ¡hdy
    ((¡hy).wmono (vsob_mono (min_le_left ..))) ((¡hy').wmono (vsob_mono (min_le_right ..)))

variable {l l' : ℝ} {B B' : Hy (ℝ → FOp n K I)}

lemma comp_cont [Finite I]
    (h : OrdOn b m T A) (g : OrdOn b l T B)
    (hc : Ev (EntryContinuousOn T A)) (gc : Ev (EntryContinuousOn T B)) :
    Ev (EntryContinuousOn T (fun u => A u ∘ₗ B u)) :=
  filter_all _ => (¡hc).comp ¡gc ¡(h.maps_from 0) ¡(g.maps (1+l) 1)
    (compactWt_vsob zero_lt_one)

lemma comp_deriv
    (h : OrdOn b m T A) (h' : OrdOn b m' T A')
    (g : OrdOn b l T B) (g' : OrdOn b l' T B')
    (hT : Ev (Convex ℝ T))
    (hd : Ev (EntryDerivOn T A A')) (gd : Ev (EntryDerivOn T B B')) :
    Ev (EntryDerivOn T (fun u => A u ∘ₗ B u) (fun u => A' u ∘ₗ B u + A u ∘ₗ B' u)) :=
  have hm := h.maps_both h' 0 _ (sub_add_cancel _ _).le
  have gm := g.maps_both g' _ 0 le_rfl
  filter_all _ => (¡hd).comp ¡gd ¡hT (¡hm).1 (¡hm).2 (¡gm).1 (¡gm).2

end OrdOn

/-! ## Energy -/

lemma SkewGen.energyLE {G : Hy (FOp n I I)} (h : SkewGen b G) (s : ℝ) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 ≤ C ∧ EnergyLE (vsob s) G C) :=
  let ⟨C,hC,h⟩ := h.energy s
  ⟨C, hC, h.mono fun h => ⟨h.1, fun _ hx => (le_abs_self _).trans (h.2 _ (hx.fits _))⟩⟩

namespace SkewOn

variable {G : Hy (ℝ → FOp n I I)}

lemma restrict (h : SkewOn b T G) (hs : Ev (S ⊆ T)) : SkewOn b S G :=
  fun u hu => h u (filter_all _ => (¡hs) ¡hu)

lemma ord (h : SkewOn b T G) : OrdOn b 1 T G :=
  fun u hu => (h u hu).ord

lemma energyLE (h : SkewOn b T G) (s : ℝ) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ u ∈ T, EnergyLE (vsob s) (G u) C) :=
  b.uniform_mono _ (fun u => EnergyLE (vsob s) (G u))
    (.of_forall fun _ _ _ hle h => h.mono hle)
    fun u hu =>
      let ⟨C,hC,h⟩ := (h u hu).energyLE s
      ⟨C,hC,h.mono And.right⟩

variable [Finite I]

lemma diagonal (h : SkewOn b T G) (hc : Ev (EntryContinuousOn T G)) (s : ℝ) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (DiagCriterion T (vsob s) (vsob (s-1)) (vsob (s-2)) G C) :=
  let ⟨C,hC,h₀,he⟩ := h.energyLE s
  let ⟨D,_,_,he'⟩ := h.energyLE (s-1)
  ⟨C,hC, filter_all _ =>
    ⟨compactWt_vsob (sub_lt_self _ one_pos),
      ¡(h.ord.maps s (s-1)), ¡(h.ord.maps (s-1) (s-2)),
      ¡hc, (¡h₀).le, ¡he, D, ¡he'⟩⟩

lemma uwpOn {u v : Hy ℝ} (h : SkewOn Budget.base (Icc u v) G)
    (hc : Ev (EntryContinuousOn (Icc u v) G))
    (hu : Ev (u ≤ v)) (hl : Real.exp (v-u) ≲[b] 1) (s : ℝ) :
    UWPOn b (fixedQ (vsob s)) (Icc u v) (instant G) := by
  obtain ⟨C,hC,hd⟩ := h.diagonal hc s
  refine ⟨_, exp_cost (hu.mono sub_nonneg.mpr) ?_ hl, hd.mono DiagCriterion.wpOn⟩
  simpa only [one_mul] using (Budget.bound_base.mp hC).mul (.refl (v-u))

end SkewOn

/-! ## Energy identities -/

def mixedFlux (G : Op I I) (H : Op J J) (A : Op I J) : Op I J :=
  A ∘ₗ G + adj H ∘ₗ A

lemma mixedFlux_eq_interFlux (G : Op I I) (H : Op J J) (A : Op I J) :
    mixedFlux G H A = interFlux G (-adj H) A := by
  simp [mixedFlux, interFlux]

lemma deriv_mixedFlux
    {R : Set ℝ} {u : ℝ} {w W : Wt I} {v V : Wt J}
    {G : ℝ → Op I I} {H : ℝ → Op J J} {A A' : ℝ → Op I J}
    {y f : Traj I} {z g : Traj J}
    (hR : Convex ℝ R) (hw : w ≤ W) (hv : v ≤ V)
    (hA : MapsOn R w v⁻¹ A) (hA' : MapsOn R w v⁻¹ A') (hd : EntryDerivOn R A A')
    (hG : MapsOn R W w G) (hH : MapsOn R V v H)
    (hy : FitsOn R W y) (hf : FitsOn R w f) (dy : PathDerivOn R y (instant G y + f))
    (hz : FitsOn R V z) (hg : FitsOn R v g) (dz : PathDerivOn R z (instant H z + g))
    (hu : u ∈ R) :
    HasDerivWithinAt (fun t => pair (z t) (A t (y t)))
      (pair (z u) ((A' u + mixedFlux (G u) (H u) (A u)) (y u)) +
        pair (g u) (A u (y u)) + pair (z u) (A u (f u))) R u := by
  have hy' := (hG.ap hy).add hf
  have hz' := (hH.ap hz).add hg
  have hyl := hy.wmono hw
  have hAy := (hA.ap hyl).fits hu
  have dAy := hd.apply hR hA hA' dy hyl hy'
  refine (dz.pair hR dAy (by rwa [inv_inv]) ((hA'.ap hyl).add (hA.ap hy')) hu
    (by rw [inv_inv]; exact (hz.wmono hv).fits hu) hAy).congr_deriv ?_
  simp only [mixedFlux, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply,
    instant_apply, map_add, pair_add_left, pair_add_right]
  rw [instant_apply] at hAy
  rw [(hH.maps hu).pair_adj (hz.fits hu) hAy]
  ac_rfl

namespace OrdOn

variable {G : Hy (ℝ → FOp n I I)} {H : Hy (ℝ → FOp n J J)}
variable {y f : Hy (ℝ → FSeq n I)} {z g : Hy (ℝ → FSeq n J)}

section

variable {A A' : Hy (ℝ → FOp n I J)}

lemma deriv_mixed
    (hA : OrdOn b m T A) (hA' : OrdOn b m T A')
    (hT : Ev (Convex ℝ T)) (hd : Ev (EntryDerivOn T A A'))
    (hG : OrdOn b 1 T G)
    (hy : Ev (FitsOn T (vsob (s+1)) y)) (hf : Ev (FitsOn T (vsob s) f))
    (dy : Ev (PathDerivOn T y (fun u => G u (y u) + f u)))
    (hH : OrdOn b 1 T H)
    (hz : Ev (FitsOn T (vsob (t+1)) z)) (hg : Ev (FitsOn T (vsob t) g))
    (dz : Ev (PathDerivOn T z (fun u => H u (z u) + g u)))
    (hm : m ≤ s+t := by rarith) :
    Ev (∀ u ∈ T, HasDerivWithinAt (fun v => pair (z v) (A v (y v)))
      (pair (z u) ((A' u + mixedFlux (G u) (H u) (A u)) (y u)) +
        pair (g u) (A u (y u)) + pair (z u) (A u (f u))) T u) := by
  have hle : -t + m ≤ s := by rarith [hm]
  have h := hA.maps s (-t) hle
  have h' := hA'.maps s (-t) hle
  simp only [vsob_neg] at h h'
  exact filter_all _ => fun _ => deriv_mixedFlux ¡hT
    (vsob_mono (le_add_of_nonneg_right zero_le_one))
    (vsob_mono (le_add_of_nonneg_right zero_le_one))
    ¡h ¡h' ¡hd ¡(hG.maps (s+1) s) ¡(hH.maps (t+1) t)
    ¡hy ¡hf ¡dy ¡hz ¡hg ¡dz

lemma deriv_inter
    (hA : OrdOn b m T A) (hA' : OrdOn b m' T A')
    (hT : Ev (Convex ℝ T)) (hd : Ev (EntryDerivOn T A A'))
    (hG : OrdOn b 1 T G)
    (hy : Ev (FitsOn T (vsob (s+1)) y)) (hf : Ev (FitsOn T (vsob s) f))
    (dy : Ev (PathDerivOn T y (fun u => G u (y u) + f u)))
    (H : Hy (ℝ → FOp n J J)) :
    Ev (PathDerivOn T (fun u => A u (y u)) (fun u =>
      H u (A u (y u)) + (A' u + interFlux (G u) (H u) (A u)) (y u) + A u (f u))) :=
  (hA.ap_deriv hA' hT hd hy
    (filter_all _ => (¡(hG.ap_fits hy s)).add ¡hf) dy).mono fun hd =>
      hd.congr_deriv fun _ _ => by
        simp only [interFlux, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          Pi.add_apply, map_add]
        abel

end

variable {A A' : Hy (ℝ → FOp n I I)}

/-- Derivative of energy along a solution with source. -/
lemma deriv_energy
    (hA : OrdOn b m T A) (hA' : OrdOn b m T A')
    (hT : Ev (Convex ℝ T)) (hd : Ev (EntryDerivOn T A A'))
    (hG : OrdOn b 1 T G)
    (hy : Ev (FitsOn T (vsob (s+1)) y)) (hf : Ev (FitsOn T (vsob s) f))
    (dy : Ev (PathDerivOn T y (fun u => G u (y u) + f u)))
    (hm : m ≤ 2*s := by rarith) :
    Ev (∀ u ∈ T, HasDerivWithinAt (fun v => pair (y v) (A v (y v)))
      (pair (y u) ((A' u + energyFlux (G u) (A u)) (y u)) +
        pair (f u) (A u (y u)) + pair (y u) (A u (f u))) T u) :=
  hA.deriv_mixed hA' hT hd hG hy hf dy hG hy hf dy (two_mul s ▸ hm)

lemma deriv_energy_hom
    (hA : OrdOn b m T A) (hA' : OrdOn b m T A')
    (hT : Ev (Convex ℝ T)) (hd : Ev (EntryDerivOn T A A'))
    (hG : OrdOn b 1 T G)
    (hy : Ev (FitsOn T (vsob (s+1)) y))
    (dy : Ev (PathDerivOn T y (fun u => G u (y u))))
    (hm : m ≤ 2*s := by rarith) :
    Ev (∀ u ∈ T, HasDerivWithinAt (fun v => pair (y v) (A v (y v)))
      (pair (y u) ((A' u + energyFlux (G u) (A u)) (y u))) T u) := by
  simpa only [Pi.zero_apply, pair_zero_left, map_zero, pair_zero_right, add_zero] using
    hA.deriv_energy hA' hT hd hG hy (.of_forall FitsOn.zero)
      (by simpa only [Pi.zero_apply, add_zero]) hm

end OrdOn

lemma wpg_pair_cont {S : Set ℝ} {w v : Wt I} {y z : Traj I}
    (hy : (wpg S w).mem y) (hz : (wpg S v).mem z) (hw : CompactWt w v⁻¹) :
    ContinuousOn (fun u => pair (y u) (z u)) S := by
  obtain ⟨_,hy⟩ := hy
  obtain ⟨_,hz⟩ := hz
  intro u hu
  exact (hw.tendsto (hy.cont u hu)
    (Filter.mem_of_superset self_mem_nhdsWithin (fun _ hr => hy.bound _ hr))).pair_weak
    (hw.maps.ap (Ball.fits (hy.bound u hu))) (hz.cont u hu)
    (Filter.mem_of_superset self_mem_nhdsWithin (fun _ hr => hz.bound _ hr))

lemma wpg_pair_cont_vsob [Finite I] {S : Set ℝ} {y z : ℝ → FSeq n I}
    (hy : (wpg S (vsob s)).mem y) (hz : (wpg S (vsob t)).mem z)
    (h : 0 < s+t := by rarith) :
    ContinuousOn (fun u => pair (y u) (z u)) S :=
  wpg_pair_cont hy hz (by rw [← vsob_neg]; exact compactWt_vsob (by rarith [h]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
