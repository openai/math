module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] [H.Good A] {X : A.C} [Neutral X]
variable {T : Tape A} [T.Good] {w : ℝ} {z : TimeAxis} {F : Level}

open Film Lens

/-- A depth clear of future windows. -/
def Bounded (d : Depth A) : Prop :=
  ∀ (L : Level) (W : Stripe L) b, ∀ᶠ n in atTop, d.Coprm (W.depth A b n)

def Ready (f : TimeAxis → Cut X) (p : Profile) (z : TimeAxis) (e : ℝ) :=
  ∀ (G : Germ), ∀ b > 0, b ≤ p (z * G.θ⁻¹) * z.R →
    dirDist (G.bar b (fun n => f (low n))) (G.bar b (fun _ => f z)) ≤ b * e

structure Slots (q : Lens T w z) (f : TimeAxis → Cut X) (p : Profile) (e δ : ℝ) where
  d : ℝ → Depth A
  bounded (n) : Bounded (d n)
  disjoint {s} : Bounded s → ∀ᶠ n in atTop, s.Coprm (d n)
  fixed {x y : Cut (T.obj w ⊗ X)} : Visible x → Visible y →
    Tendsto (fun n => (d n).excess x y) atTop (𝓝 0)
  cost : ∀ᶠ n in atTop, (d n).cost / z.R ∈ Set.Icc (p.mu - δ) p.mu
  bare : ∀ ε > 0, ∀ᶠ n in atTop,
    (d n).fee (T.kernel w (p.right (low n))) q.k ≤ ε
  mark : ∀ ε > 0, ∀ᶠ n in atTop,
    (d n).fee (box (T.kernel w (p.right (low n))) (f (low n))) (box q.k (f z)) ≤
      q.m * z.R * (p.mu * e) + ε

omit [H.Good A] in
lemma Bounded.zero : Bounded (0 : Depth A) := by simp [Bounded]

omit [H.Good A] in
lemma Bounded.add {s d : Depth A} (hs : Bounded s) (hd : Bounded d) : Bounded (s + d) := by
  intro F W b
  filter_upwards [hs F W b, hd F W b] with n h k
  exact h.add_left k

variable {p : Profile} {e δ : ℝ} {f : TimeAxis → Cut X}

section
variable {ι : Type*} {s : Finset ι} {W : ι → Stripe F} {b : ι → ℝ}
variable (pos : ∀ j ∈ s, 0 < b j)
  (disj : (s : Set ι).Pairwise (fun i j => Disjoint (W i).set (W j).set))

include pos disj

private lemma fee {u v : ℝ → Cut X}
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) (r : ℝ)
    (h : ∀ j ∈ s, ∀ G : Germ, G.θ ∈ (W j).set →
      dirDist (G.bar (b j) u) (G.bar (b j) v) ≤ b j * r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop,
      (∑ j ∈ s, (W j).depth A (b j) n).fee (u n) (v n) ≤
      (∑ j ∈ s, b j * (W j).κ) * r + ε := by
  obtain ⟨η,hη,hη'⟩ := shrink s.card he
  filter_upwards [(eventually_all_finset s).mpr (fun j hj =>
    (W j).mean_fee_le (pos j hj).le hu hv (h j hj) hη)] with n hn
  rw [Depth.fee_sum (hu n) (hv n) (fun _ hi _ hj h => Stripe.depth_coprm _ (disj hi hj h) ..)]
  refine (Finset.sum_le_sum hn).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm _ η, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum (fun j _ => le_of_eq ?_)) hη'
  ring

private lemma pack (q : Lens T w z)
    (hp : 0 ≤ p) (act : Act f) (he : 0 ≤ e) (ready : Ready f p z e)
    (budget : ∀ᶠ n in atTop,
      (∑ j ∈ s, ((W j).depth A (b j) n).cost) / z.R ∈ Set.Icc (p.mu - δ) p.mu)
    (room : ∀ j ∈ s, ∀ θ ∈ (W j).set, b j ≤ p (z * θ⁻¹) * z.R ∧
      ∀ x, 0 < q.p x → b j ≤ (p (x * θ⁻¹) - q.p x) * x.R) :
    Nonempty (Slots q f p e δ) := by
  let u n := T.kernel w (p.right (low n))
  have vu n : Visible (u n) := (Act.kernel T w hp).visible _
  have vk : Visible q.k := q.k_rat.visible
  have hit j (hj : j ∈ s) (G : Germ) (hg : G.θ ∈ (W j).set) :
      dirDist (G.bar (b j) u) (G.bar (b j) (fun _ => q.k)) = 0 := by
    have h := G.fuse T w (pos j hj).le le_rfl hp q.lsc.nonneg
      (by simpa using (room j hj G.θ hg).2)
    apply dirDist_eq_zero.mpr
    simpa [kernel_zero] using h
  have cop n i (hi : i ∈ s) j (hj : j ∈ s) (h : i ≠ j) :=
    Stripe.depth_coprm A (disj hi hj h) (b i) (b j) n
  refine ⟨⟨fun n => ∑ j ∈ s, (W j).depth A (b j) n,
    ?_,?_,?_,by simpa only [Depth.cost_sum] using budget,?_,?_⟩⟩
  · intro n K H c
    filter_upwards [(eventually_all_finset s).mpr (fun j _ =>
      H.eventually_depth_coprm A (W j) n)] with m hm
    exact (Depth.coprm_sum_right (fun j hj => hm j hj c (b j))).symm
  · intro d hd
    filter_upwards [(eventually_all_finset s).mpr (fun j _ => hd _ (W j) (b j))] with n hn
    exact Depth.coprm_sum_right hn
  · intro x y hx hy
    simp_rw [Depth.excess_sum hx hy (cop _)]
    rw [← Finset.sum_const_zero (s := s)]
    refine tendsto_finsetSum _ fun j hj => ?_
    convert ((((W j).tendsto_cost A (pos j hj).le).const_mul (dirDist x y)).sub
      ((W j).fee_const (pos j hj).le hx hy)) using 2
    · rfl
    ring
  · intro ε he
    simpa using fee pos disj vu (fun _ => vk) 0 (fun j hj G hg => by rw [hit j hj G hg,mul_zero]) he
  · intro ε hε
    have total : (∑ j ∈ s, b j * (W j).κ) ≤ p.mu * z.R :=
      le_of_tendsto (tendsto_finsetSum s (fun j hj => (W j).tendsto_cost A (pos j hj).le))
        (budget.mono (fun _ h => (div_le_iff₀ z.R_pos).mp h.2))
    have vf n := act.visible (low n)
    refine (fee pos disj (fun n => (vu n).box (vf n)) (fun _ => vk.box (act.visible z))
      (q.m * e) ?_ hε).mono ?_
    · intro j hj G hg
      have mr : meanRank G.ω (fun _ => q.k) = size q.k :=
        tendsto_nhds_unique (lim_rank ..) tendsto_const_nhds
      refine (dirDist_triangle ..).trans ((add_le_add
        (G.dir_bar_box_left_le _ vu (fun _ => vk) vf)
        (G.dir_bar_box_right _ (fun _ => vk) vf (fun _ => act.visible z)).le).trans ?_)
      rw [hit j hj G hg,zero_mul,zero_add,mr,q.codim,mul_left_comm (b j)]
      exact mul_le_mul_of_nonneg_left (ready G _ (pos j hj) (room j hj _ hg).1) q.pos.le
    · intro n h
      refine h.trans (add_le_add ?_ le_rfl)
      exact (mul_le_mul_of_nonneg_right total (mul_nonneg q.pos.le he)).trans_eq (by ring)

end

variable (T w z) in
lemma slots (hp : p.Lsc) (level : p.AtLevel F) (act : Act f) (he : 0 ≤ e)
    (ready : Ready f p z e) (hd : 0 < δ) :
    ∀ᶠ q in focus T w z F, Nonempty (Slots q f p e δ) := by
  obtain ⟨m,s,sle,area⟩ : ∃ (m : Mesh) (s : Step F m),
      s.prof ≤ p ∧ p.mu - δ < s.prof.mu := by
    obtain ⟨i,h⟩ := ((hp.rises_inner level Mesh.tendsto_test).mu.eventually
      (lt_mem_nhds (sub_lt_self _ hd))).exists
    exact ⟨_,_,hp.toBasic.inner_le _ _,h⟩
  let J := m.stripe (F := F)
  let budget (ρ : ℝ) := ∑ j ∈ s.supp,
    (s.h j - ρ) * Real.exp (z.t - ρ) * ((J j).κ - (2*ρ / F.degree))
  have eq : budget 0 = s.prof.mu * z.R := by
    simp [budget,s.mu_prof,Finset.sum_mul, TimeType.R, mul_right_comm _ (Real.exp _), J]
  have lim : Tendsto budget (𝓝[>] 0) (𝓝 (budget 0)) := by
    refine Continuous.continuousWithinAt ?_
    unfold budget
    fun_prop
  obtain ⟨ρ,hρ,short,len,good,gain⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < m.d/2 ∧ ρ < 0.27 ∧
      (∀ j ∈ s.supp, ρ < s.h j) ∧ (p.mu - δ) * z.R < budget ρ := by
    refine (show ∀ᶠ ρ in 𝓝[>] (0 : ℝ), _ from ?_).exists
    have i : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, i.eventually (gt_mem_nhds (half_pos m.pos)),
      i.eventually (gt_mem_nhds (show (0:ℝ) < 0.27 by norm_num)),
      (eventually_all_finset s.supp).mpr (fun j hj =>
        i.eventually (gt_mem_nhds ((s.mem_supp j).mp hj))),
      lim.eventually (lt_mem_nhds ((mul_lt_mul_of_pos_right area z.R_pos).trans_eq eq.symm))]
    exact fun ρ h g k u v => ⟨h,g,k,u,v⟩
  let I : Stripe F := ⟨z.t - ρ,z.t + ρ,F.res z.g,by linarith only [hρ], by linarith only [len]⟩
  let W j := (J j).window I
  let b j := (s.h j - ρ) * Real.exp (z.t - ρ)
  have pos j (hj : j ∈ s.supp) : 0 < b j :=
    mul_pos (sub_pos.mpr (good j hj)) (Real.exp_pos _)
  have il : I.len = 2*ρ := by unfold Stripe.len; dsimp [I]; ring
  have fit j : I.len < (J j).len := by simp [il,J]; linarith only [short]
  have send j : (W j).Sends (J j) I := Stripe.window_sends (fit j)
  have kw j : (W j).κ = (J j).κ - I.κ := Stripe.window_sends_κ (fit j)
  filter_upwards [near (half_pos hρ)] with q hq
  refine pack pos (W := W) (fun i _ j _ ne =>
    (send i).disjoint (send j) (m.disjoint ne)) q hp.nonneg act he ready ?_ ?_
  · have slot j (hj : j ∈ s.supp) :
        b j * (W j).κ < s.h j * (J j).κ * z.R := by
      rw [mul_right_comm (s.h j)]
      refine mul_lt_mul'' ?_ ((kw j).trans_lt (sub_lt_self _ I.κ_pos))
        (pos j hj).le (W j).κ_pos.le
      exact mul_lt_mul'' (sub_lt_self _ hρ) (Real.exp_lt_exp.mpr (sub_lt_self _ hρ))
        (sub_nonneg.mpr (good j hj).le) (Real.exp_nonneg _)
    have lim j (hj : j ∈ s.supp) := (W j).tendsto_cost A (pos j hj).le
    have lo : (p.mu - δ) * z.R < ∑ j ∈ s.supp, b j * (W j).κ := by
      simpa only [kw,show I.κ = 2*ρ/F.degree by rw [Stripe.κ,il]] using gain
    filter_upwards [(tendsto_finsetSum _ lim).eventually (le_mem_nhds lo),
      (eventually_all_finset s.supp).mpr (fun j hj =>
        (lim j hj).eventually_le_const (slot j hj))] with n low hi
    refine ⟨(le_div_iff₀ z.R_pos).mpr low,(div_le_iff₀ z.R_pos).mpr
      ((Finset.sum_le_sum hi).trans ?_)⟩
    simpa only [s.mu_prof,Finset.sum_mul] using
      mul_le_mul_of_nonneg_right (Profile.mu_mono sle) z.R_pos.le
  · intro j hj θ ht
    have bound (x : TimeAxis) (hx : |x.t - z.t| ≤ ρ/2) (hg : F.res x.g = F.res z.g)
        (h : ℝ) (hh : h ≤ ρ/2) : b j ≤ (p (x * θ⁻¹) - h) * x.R := by
      have lt := abs_le.mp hx
      have l : z.t - ρ < x.t := by linarith only [lt,hρ]
      have r : x.t < z.t + ρ := by linarith only [lt,hρ]
      have mem : x ∈ I.set := (I.mem_set x).mpr ⟨⟨l.le,r⟩,hg⟩
      have shift := (I.mul_mem_shift_set x θ⁻¹).mpr mem
      rw [map_inv] at shift
      have key := (s.prof_on (Stripe.le_def.mp (send j (F.resTime θ) ht) shift)).symm.trans_le (sle _)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr l.le) (sub_nonneg.mpr (good j hj).le)
        |>.trans (mul_le_mul_of_nonneg_right
          (sub_le_sub key (by linarith only [hρ,hh])) x.R_pos.le)
    exact ⟨by simpa using bound z (by simp [(half_pos hρ).le]) rfl 0 (half_pos hρ).le,
      fun x hx => bound x (hq.radius x hx.ne') (hq.colour x hx.ne') _ (hq.height x)⟩

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
