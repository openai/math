module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Recovery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Translation and convex interpolation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open Filter MeasureTheory Reading VerticalSystem
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
local notation "R" => AinfC p
variable {a : Apt N} {t : ℝ} {r : Reading p X} {f : Plane → ℝ}

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]

variable (c : LocalScene p N)
variable (a)

section Vert
variable (t) (u : ℝ)

lemma vert_digit (d : Patch) (k) (y : X → R) :
    c.D.vertState u (c.test a t (digit k y) d.depth) =
      c.test a (t + u) (digit k y) d.depth := by
  obtain ⟨h,hr⟩ := (ready p k d.b).exists
  obtain ⟨z,hcl⟩ := exists_close h k y
  simp only [test_eq_stage _ _ _ _ hr hcl,stage,OrderIso.map_sup,OrderIso.map_iSup,
    Scene.vert_record,vert_upgrade,higher]

lemma vert_patch (d : Patch) (hr : r.Valid) :
    c.D.vertState u (c.test a t r d.depth) = c.test a (t + u) r d.depth := by
  obtain ⟨_,_,k,y,he⟩ := hr.model' d.b
  simp only [test_model _ _ _ _ hr k y (he _ le_rfl),OrderIso.map_sup,OrderIso.map_iSup,
    Scene.vert_record,vert_digit,higher]

lemma vert (hr : r.Valid) (hf : IsDepth f) :
    c.D.vertState u (c.test a t r f) = c.test a (t + u) r f := by
  obtain ⟨v,hv⟩ := exists_wave (target_lsc hf)
  simp only [(hv.realizes hr).eq,part,OrderIso.map_sup,OrderIso.map_iSup,
    Scene.vert_record,higher,vert_patch _ _ _ _ _ hr]

end Vert

variable {ι : Type} [Finite ι] (w : Weight ι) (u : ι → ℝ)

omit [VerticalSystem] [Law] [DigitLaws] [ProfileAPI] in
lemma blend_record :
    c.D.Blend w (c.D.record (0,w.bary u) (id (α:=X))).val
      (fun i => (c.D.record (0,u i) id).val) := by
  simpa only [← Scene.vertState_val,Scene.vert_record,higher,zero_add] using
    (c.D.blend_const w (c.D.record (0,0) (id (α:=X))).val).vert (t:=u) rfl

lemma blend_digit (k) (y : X → R) (d : Patch) (e : ι → Patch)
    (hc : ∀ i, (e i).chart = d.chart) (hb : d.b = w.bary (fun i => (e i).b)) :
    c.D.Blend w (c.test a (w.bary u) (digit k y) d.depth).val
      (fun i => (c.test a (u i) (digit k y) (e i).depth).val) := by
  obtain ⟨h,hd,he⟩ := ((ready p k d.b).and
    (eventually_all.mpr (fun i => ready p k (e i).b))).exists
  obtain ⟨z,hcl⟩ := exists_close h k y
  simp only [test_eq_stage _ _ _ _ hd hcl,test_eq_stage _ _ _ _ (he _) hcl,stage,hb]
  apply Scene.Blend.supState (blend_record ..)
  apply Scene.Blend.iSupState
  intro j
  have m : rate p h j * w.bary (fun i => (e i).b) =
      w.bary (fun i => rate p h j * (e i).b) :=
    w.bary_map _ (Algebra.lmul ℝ ℝ (rate p h j))
  rw [m]
  refine (blend_upgrade c (program p X d.chart h k j) a w u z _).mono le_rfl fun i => ?_
  rw [hc]

lemma blend_patch (hr : r.Valid) (d : Patch) (e : ι → Patch)
    (hc : ∀ i, (e i).chart = d.chart) (hb : d.b = w.bary (fun i => (e i).b)) :
    c.D.Blend w (c.test a (w.bary u) r d.depth).val
      (fun i => (c.test a (u i) r (e i).depth).val) := by
  obtain ⟨cap,hcap⟩ := (Set.finite_range (fun i => (e i).b)).bddAbove
  have hd : d.b ≤ cap :=
    hb.trans_le ((w.bary_mono (fun i => hcap (Set.mem_range_self i))).trans_eq (w.bary_const _))
  obtain ⟨_,_,k,y,he⟩ := hr.model' cap
  have ht (v) (d : Patch) (h : d.b ≤ cap) := test_model a v c d hr k y (he _ h)
  simp only [ht _ _ hd,ht _ _ (hcap (Set.mem_range_self _))]
  exact Scene.Blend.supState (blend_record ..)
    (Scene.Blend.iSupState fun _ => blend_digit _ _ _ _ _ _ _ _ hc hb)

lemma blend (hr : r.Valid) (hf : IsDepth f) {g : ι → Plane → ℝ}
    (hg : ∀ i, IsDepth (g i))
    (h : ∀ᵐ q ∂Λ Plane, f q ≤ w.bary (fun i => (g i q)⁺)) :
    c.D.Blend w (c.test a (w.bary u) r f).val
      (fun i => (c.test a (u i) r (g i)).val) := by
  let Z := {z : State c.D.data X // c.D.Blend w z.val
    (fun i => (c.test a (u i) r (g i)).val)}
  let s := ⨆ z : Z, z.val
  have le {z} (hz : c.D.Blend w z.val (fun i => (c.test a (u i) r (g i)).val)) :
      z ≤ s := le_iSup (fun z : Z => z.val) ⟨z,hz⟩
  refine (Scene.Blend.iSupState_left (fun z : Z => z.property)).mono
    (State.val_mono (show _ ≤ s from ?_)) (fun _ => le_rfl)
  rcases isEmpty_or_nonempty X with _|_
  · exact (Subsingleton.elim ..).le
  refine (test_le hr hf).mpr ⟨c.held_iff.mpr (le ((blend_record c w u).mono le_rfl
    (fun i => State.val_mono (record_le hr (hg i))))), (c.spectrum s).profile_glue hr hf ?_⟩
  filter_upwards [ae_ne_zero,h] with q hq hqf
  refine le_of_forall_lt_imp_le_of_dense fun r₀ hr₀ => ?_
  obtain ⟨v,hv,hr₀',hv'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr₀
  have hvf : v < f q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hv).mp hv'
  let x i := (g i q)⁺ + (v - f q)
  have hx i : x i < (g i q)⁺ := by simp [x,hvf]
  have hne : ∀ᶠ z in 𝓝 q, ∀ i, x i < (g i z)⁺ :=
    eventually_all.mpr fun i => hg i q _ (hx i)
  obtain ⟨C,hC,hCg⟩ := exists_chart hq hne
  let e (i) : Patch := ⟨C,(x i)⁺,posPart_nonneg _⟩
  have hwb : v ≤ w.bary (fun i => (e i).b) := by
    refine le_trans ?_ (w.bary_mono (f:=x) (fun _ => le_posPart _))
    unfold x
    rw [w.bary_add,w.bary_const]
    linarith
  let d : Patch := ⟨C,_,hv.trans hwb⟩
  have hd : c.test a (w.bary u) r d.depth ≤ s := by
    apply le
    refine (blend_patch a c w u hr d e (fun _ => rfl) rfl).mono le_rfl fun i =>
      State.val_mono (test_mono hr (e i).isDepth (hg i) ((e i).val_le.mpr fun z hz =>
        depth_ofReal_le.mpr ?_))
    exact max_le (hCg hz i).le (posPart_nonneg _)
  exact hr₀'.le.trans ((ENNReal.ofReal_le_ofReal hwb).trans
    (((d.accepts ..).mp ((test_le hr d.isDepth).mp hd)).2 q hC))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
