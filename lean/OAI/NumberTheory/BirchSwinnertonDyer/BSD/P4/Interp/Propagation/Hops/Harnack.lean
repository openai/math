module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Perron

/-!
# Uniform Harnack on a compact part of the scene
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops

open Common Scene Ad.RS Set Metric Filter
open scoped BSD.Common.Analytic Topology

section Compact

variable {X : Type} [TopologicalSpace X]

def Bound (P : (X → ℝ) → Prop) (m : ℝ) (x y : X) : Prop :=
  ∀ u, P u → u x ≤ m * u y

variable {P : (X → ℝ) → Prop}

omit [TopologicalSpace X] in
lemma Bound.trans {m n} {x y z} (h : Bound P m x y) (hm : 0 ≤ m)
    (k : Bound P n y z) : Bound P (m*n) x z := by
  intro u hu
  rw [mul_assoc]
  exact (h u hu).trans (mul_le_mul_of_nonneg_left (k u hu) hm)

lemma global_bound {K : Set X} (hc : IsCompact K) (hp : IsPreconnected K)
    (nn : ∀ x ∈ K, ∀ u, P u → 0 ≤ u x)
    (loc : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Bound P 4 x y ∧ Bound P 4 y x) :
    ∃ m ≥ 1, ∀ x ∈ K, ∀ y ∈ K, Bound P m x y := by
  obtain ⟨s, hs, h⟩ := hc.elim_nhds_subcover (fun x => {y | _}) loc
  have h' : ∀ᶠ m in atTop, ∀ x y : s, Bound P m x y := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    suffices ∃ c ≥ 0, Bound P c x y by
      obtain ⟨c, -, hc⟩ := this
      filter_upwards [eventually_ge_atTop c] with m hm u hu
      exact (hc u hu).trans (mul_le_mul_of_nonneg_right hm (nn _ (hs _ y.prop) _ hu))
    refine hp.induction₂' (fun x y => ∃ c ≥ 0, Bound P c x y) ?_ ?_ (hs _ x.prop) (hs _ y.prop)
    · intro z hz
      exact (loc z hz).filter_mono nhdsWithin_le_nhds |>.mono fun _ h =>
        ⟨⟨4, by norm_num, h.1⟩, ⟨4, by norm_num, h.2⟩⟩
    · rintro a b c _ _ _ ⟨m, hm, h⟩ ⟨n, hn, h'⟩
      exact ⟨_, mul_nonneg hm hn, h.trans hm h'⟩
  obtain ⟨m, hm, hb⟩ := ((eventually_ge_atTop 1).and h').exists
  refine ⟨4 * (m * 4), by linarith, fun x hx y hy => ?_⟩
  obtain ⟨a, ha, hax⟩ := mem_iUnion₂.mp (h hx)
  obtain ⟨b, hb', hby⟩ := mem_iUnion₂.mp (h hy)
  exact hax.2.trans (by norm_num) ((hb ⟨a, ha⟩ ⟨b, hb'⟩).trans (by linarith) hby.1)

end Compact

lemma local_harnack {r : ℝ} {f : ℂ → ℝ} (hf : HarmOn f (closedBall 0 r))
    (h : ∀ z ∈ closedBall 0 r, 0 ≤ f z) (hr : 0 < r) {z} (hz : z ∈ ball 0 (r/2/2)) :
    f 0 ≤ 4 * f z ∧ f z ≤ 4 * f 0 := by
  have aux {a b R} (hb : closedBall b R ⊆ closedBall 0 r)
      (ha : a ∈ ball b (R/2)) : f a ≤ 4 * f b :=
    (hf.mono (ball_subset_closedBall.trans hb)).harnack (hf.continuousOn.mono hb)
      (fun _ hw => h _ (hb (sphere_subset_closedBall hw))) ha
  exact ⟨aux (closedBall_subset_closedBall' (by linarith [mem_ball.mp hz]))
    (mem_ball'.mpr hz), aux (closedBall_subset_closedBall (half_le_self hr.le)) hz⟩

open Dipole
variable {T : Tower} {C : Scene T} {U : DivTable T} {N : C.Mark U}
  {σ : Emb} {L : Link T C.τ σ} {n : ℕ+}
variable {r : ℝ}

/-- Part of the scene over the complement of low closed half-disks. -/
@[expose] public def clear (N : C.Mark U) (r : ℝ) : Set C.D :=
  {x | ∀ a, C.foot x ∉ low N a '' closedBall 0 (r/2)}

lemma clear_open (h : r < N.r) : IsOpen (clear N r) := by
  have hc (a) : IsClosed (low N a '' closedBall 0 (r/2)) :=
    ((isCompact_closedBall ..).image_of_continuousOn ((low_continuous a).mono
      (closedBall_subset_ball (by linarith [N.pos])))).isClosed
  refine isOpen_iff_mem_nhds.mpr fun x hx => eventually_all.mpr fun a => ?_
  exact (foot_continuous C).continuousAt.eventually
    ((hc a).isOpen_compl.eventually_mem (hx a))

public lemma clear_lift (hr : 0 < r) {B : Bowl U σ n} (hb : Matches N r L B)
    (G : Ride C L n) {x} (hx : x ∈ clear N r) :
    G.g x ∈ exterior B (1/2) := by
  rintro a ⟨z, hz, e⟩
  obtain ⟨H, -, hH⟩ := hb a
  rw [hH] at e
  apply hx a.base
  refine ⟨_, ?_, meet e⟩
  simpa [abs_of_pos hr, div_eq_mul_inv] using mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hr.le

public structure Test (N : C.Mark U) (r : ℝ) (u : C.D → ℝ) : Prop where
  nonneg {x} : x ∈ clear N r → 0 ≤ u x
  harm {p s} : IsPlot C.π p s → ∀ {z}, z ∈ s → p z ∈ clear N r → HarmAt (u ∘ p) z

public lemma test_lift (hr : 0 < r) {B : Bowl U σ n} (hb : Matches N r L B)
    {u} (hu : HarmOn u (exterior B (1/2))) (nn : ∀ x ∈ exterior B (1/2), 0 ≤ u x)
    (G : Ride C L n) : Test N r (u ∘ G.g) where
  nonneg hx := nn _ (clear_lift hr hb G hx)
  harm := by
    intro p s hp z hz hx
    exact (hu ((G.g ∘ p) z) (clear_lift hr hb G hx)).comp (hol_iff.mpr (G.an hp hz))

lemma test_local (hr : r < N.r) {x} (hx : x ∈ clear N r) :
    ∀ᶠ y in 𝓝 x, Bound (Test N r) 4 x y ∧ Bound (Test N r) 4 y x := by
  obtain ⟨p, rfl, hm, s, hp, h0⟩ := C.local_plot x
  have hc := hp.cont.continuousAt (hp.isOpen.mem_nhds h0)
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hp.isOpen.mem_nhds h0) (hc ((clear_open hr).mem_nhds hx)))
  rw [← hm, eventually_map]
  filter_upwards [ball_mem_nhds (0:ℂ) (half_pos (half_pos hR))] with z hz
  have aux (u) (hu : Test N r u) := local_harnack (f := u ∘ p)
    (fun _ hw => hu.harm hp (h hw).1 (h hw).2) (fun _ hw => hu.nonneg (h hw).2) hR hz
  exact ⟨fun u hu => (aux u hu).1, fun u hu => (aux u hu).2⟩

public lemma test_global (hr : r < N.r) {K : Set C.D} (hc : IsCompact K)
    (hp : IsPreconnected K) (h : K ⊆ clear N r) :
    ∃ m ≥ 1, ∀ u, Test N r u → ∀ x ∈ K, ∀ y ∈ K, u x ≤ m * u y := by
  obtain ⟨m, hm, b⟩ := global_bound (P := Test N r) hc hp
    (fun _ hx _ hu => hu.nonneg (h hx)) (fun _ hx => test_local hr (h hx))
  exact ⟨m, hm, fun u hu x hx y hy => b x hx y hy u hu⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops
