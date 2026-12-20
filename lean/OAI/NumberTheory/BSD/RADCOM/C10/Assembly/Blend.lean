module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.LaneBox
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Budget
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Mixing lanes

Penalties add: we use only submodularity, nonnegativity
and vanishing at each upper endpoint.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Site.Blend
attribute [local instance_reducible] Scale.raw
open Ends Filter Topology

section
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
  (f : L → ℝ)
  (hf : ∀ a b, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b)
  (hn : ∀ a, 0 ≤ f a)
include hf hn

private theorem sum_bin {A B x y : L} (hd : Disjoint A B) (ha : f A = 0)
    (hb : f B = 0) (hx : x ≤ A) (hy : y ≤ B) :
    f (x ⊔ y) = f x + f y := by
  have h := hf (x ⊔ y) A
  have h' := hf (y ⊔ A) B
  rw [sup_inf_assoc_of_le _ hx, (hd.symm.mono_left hy).eq_bot, sup_bot_eq,
    sup_assoc, sup_eq_right.mpr (hx.trans (le_sup_right (a := y)))] at h
  rw [sup_inf_assoc_of_le _ hy, hd.eq_bot, sup_bot_eq] at h'
  linarith [hf x y, hn (x ⊓ y), hn (y ⊔ A ⊔ B)]

private theorem sum_submod (h0 : f ⊥ = 0)
    {ι : Type*} {s : Finset ι} {A x : ι → L}
    (hd : s.SupIndep A) (ha : ∀ i, f (A i) = 0) (hx : ∀ i, x i ≤ A i) :
    f (s.sup x) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp [h0]
  | @insert i s hi ih =>
    have hd' := hd.subset (Finset.subset_insert ..)
    have ha' : f (s.sup A) = 0 := by rw [ih hd' (fun i => le_rfl)]; simp [ha]
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih hd' hx]
    exact sum_bin f hf hn (hd (Finset.subset_insert ..) (Finset.mem_insert_self ..) hi)
      (ha _) ha' (hx i) (Finset.sup_mono_fun fun j _ => hx j)

end

public section

variable {s : Kit} {D C R Λ : Type} [Fintype D] [Fintype C]
  [Fintype R] [Nonempty R] [Fintype Λ]
variable {d : Site s} (hd : d.Laws) {a : D ↪ C} {Y : s.N.Ob}
  {p : Λ → (R × Bool ≃ D)} {w : Λ → ℝ}
  {v : Λ → Ends (d.r.Tpl C Y)} (h : d.Blend a p w v)
include hd h
local notation "S" => d.r.stage a Y
local notation "L" => d.r.all (R × Bool)
local notation "K" => Ends.lo (mix v)
local notation "T" => Ends.hi (mix v)

theorem le : K ≤ T :=
  Finset.sup_mono_fun fun i _ => (h.lane i).le hd

private theorem disj_lo : Finset.univ.SupIndep fun i => (v i).lo :=
  h.disj.mono fun i _ => (h.lane i).le hd

variable [s.Law]

theorem nonneg (i) : 0 ≤ w i := (h.lane i).nonneg hd

theorem budget : d.r.Ω.Budget d.centered d.budget a ((S).bias (mix v) 0) := by
  have he : (S).bias (mix v) 0 = ∑ i, (S).bias (v i) 0 := by
    funext ω
    have hl := (S).cov_legal (S).zero_mem_dom ω
    rw [Finset.sum_apply]
    simp only [Stage.bias, Finset.sum_sub_distrib]
    congr 1
    · exact h.disj.val_below (Term.rk · ((S).cov 0 ω)) le_rfl (Term.rk_bot hl)
        fun _ _ _ _ => Term.rk_val hl ..
    · exact (h.disj_lo hd).val_below (Term.rk · ((S).cov 0 ω)) le_rfl (Term.rk_bot hl)
        fun _ _ _ _ => Term.rk_val hl ..
  rw [he]
  exact .sum hd.centered_L2 _ fun i _ => (h.lane i).budget hd

variable {Z : HMat D}

omit hd in
private theorem ρ_hi (hz : Z ∈ (S).dom) :
    (S).ρ Z T = ∑ i, (S).ρ Z (v i).hi :=
  h.disj.val_below _ le_rfl ((S).ρ_bot hz) fun _ _ _ _ => (S).ρ_val hz ..

private theorem mass_sum (hz : Z ∈ (S).dom) :
    (S).mass K T Z = ∑ i, (S).mass (v i).lo (v i).hi Z := by
  unfold Stage.mass
  rw [Finset.sum_sub_distrib, h.ρ_hi hz]
  congr 1
  exact (h.disj_lo hd).val_below _ le_rfl ((S).ρ_bot hz) fun _ _ _ _ => (S).ρ_val hz ..

theorem mass : (S).mass K T 0 = ∑ i, w i := by
  rw [h.mass_sum hd (S).zero_mem_dom]
  exact Finset.sum_congr rfl fun i _ => (h.lane i).mass

/-- All lanes in their regular neighborhoods. -/
structure Contact (d : Site s) (a : D ↪ C) (p : Λ → R × Bool ≃ D) (Z : HMat D) : Prop where
  dom : Z ∈ (d.r.geo.word a).dom
  select (i) : Z.select (p i) ∈ (d.r.all (R × Bool)).dom
  joint (i) : EndAt (d.r.all (R × Bool)) (d.joint R).K (d.joint R).T
    (Z.select (p i)) ((d.joint R).M (Z.select (p i)))

omit h [s.Law] in
theorem contact (a : D ↪ C) (p : Λ → R × Bool ≃ D) :
    ∀ᶠ Z in 𝓝 0, Contact d a p Z := by
  have he (i) : Tendsto (fun Z : HMat D => Z.select (p i)) (𝓝 0) (𝓝 0) := by
    simpa using! (HMat.selectL (p i)).continuous.tendsto 0
  let G := d.r.geo.word a
  filter_upwards [G.isOpen_dom.mem_nhds G.zero_mem_dom,
    eventually_all.mpr fun i => (he i).eventually ((L).isOpen_dom.mem_nhds (L).zero_mem_dom),
    eventually_all.mpr fun i => (he i).eventually (hd.joint R).near]
    with Z hz hp he using ⟨hz, hp, he⟩

omit h [s.Law] in
theorem contact_zero (a : D ↪ C) (p : Λ → R × Bool ≃ D) :
    Contact d a p 0 :=
  (contact hd a p).self_of_nhds

variable [s.CostLimit] (hz : Contact d a p Z)
include hz

private theorem scaled (i) :
    Lane.ScaledAt d a (p i) (w i) (v i) Z :=
  (h.lane i).scaled hd hz.dom (hz.select i) (hz.joint i)

theorem mass_eq :
    (S).mass K T Z = ∑ i, d.ratio R (w i) * (d.joint R).mass (Z.select (p i)) := by
  rw [h.mass_sum hd hz.dom]
  exact Finset.sum_congr rfl fun i _ => (h.scaled hd hz i).mass

theorem rankT : (S).ρ Z T = (S).ρ 0 T := by
  rw [h.ρ_hi hz.dom, h.ρ_hi (S).zero_mem_dom]
  exact Finset.sum_congr rfl fun i _ => (h.scaled hd hz i).rankT

variable (x : QCol D)

section
variable {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
include ht hr

private theorem fee_sum {u : Λ → d.r.Tpl C Y} (hu : ∀ i, u i ≤ (v i).hi) :
    (S).F Z x (Finset.univ.sup u) t r = ∑ i, (S).F Z x (u i) t r :=
  sum_submod ((S).F Z x · t r)
    (fun _ _ => (S).F_submod hz.dom x _ _ ht hr)
    (fun _ => (S).F_nonneg hz.dom x _ ht hr) ((S).F_bot hz.dom x ht hr)
    h.disj (fun i => (h.scaled hd hz i).feeT x ht hr) hu

private theorem fee_hi : (S).F Z x T t r = 0 := by
  rw [mix_hi, h.fee_sum hd hz x ht hr (fun _ => le_rfl)]
  exact Finset.sum_eq_zero fun i _ => (h.scaled hd hz i).feeT x ht hr

theorem fee_lo : (S).F Z x K t r =
    ∑ i, d.ratio R (w i) * (L).F (Z.select (p i)) (QMat.select (p i) * x) (d.joint R).K t r := by
  rw [mix_lo, h.fee_sum hd hz x ht hr (fun i => (h.lane i).le hd)]
  exact Finset.sum_congr rfl fun i _ => (h.scaled hd hz i).feeK x ht hr

private theorem fee_tag (i) :
    (S).F Z x K t r - (S).F Z x (K ⊔ (v i).hi) t r =
      d.ratio R (w i) * (L).F (Z.select (p i)) (QMat.select (p i) * x) (d.joint R).K t r := by
  classical
  let u j := if j = i then (v j).hi else (v j).lo
  have he : K ⊔ (v i).hi = Finset.univ.sup u := by
    refine le_antisymm (sup_le (Finset.sup_mono_fun ?_) ?_) (Finset.sup_le ?_)
    · exact fun j _ => by dsimp [u]; split; exact (h.lane j).le hd; exact le_rfl
    · exact Finset.le_sup_of_le (Finset.mem_univ i) (by simp [u])
    · intro j hj
      by_cases hij : j = i
      · simp [u, hij]
      · rw [show u j = (v j).lo from ite_eq_right hij]
        exact le_sup_of_le_left (Finset.le_sup (f := fun k => (v k).lo) hj)
  have hu (j) : u j ≤ (v j).hi := by dsimp [u]; split; exact le_rfl; exact (h.lane j).le hd
  rw [he, mix_lo, h.fee_sum hd hz x ht hr (fun j => (h.lane j).le hd),
    h.fee_sum hd hz x ht hr hu, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [u, ↓reduceIte, (h.scaled hd hz i).feeT x ht hr,
      sub_zero, (h.scaled hd hz i).feeK x ht hr]
  · intro j _ hij; simp [u, hij]

end

theorem hT : (S).h Z x T = 0 := by
  apply neg_injective
  refine tendsto_nhds_unique ((S).tendsto_F hz.dom x T) ?_
  rw [neg_zero]
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ht =>
    (h.fee_hi hd hz x ht ht).symm)

omit [Fintype Λ] hd h [s.Law] in
private theorem tendsto_joint (i) :
    Tendsto (fun t => (L).F (Z.select (p i)) (QMat.select (p i) * x) (d.joint R).K t t) atTop
      (𝓝 (((d.joint R).M (Z.select (p i))).quad (QMat.select (p i) * x))) := by
  simpa only [(hz.joint i).hK, neg_neg] using
    (L).tendsto_F (hz.select i) (QMat.select (p i) * x) (d.joint R).K

theorem neg_hK : -(S).h Z x K =
    ∑ i, d.ratio R (w i) * ((d.joint R).M (Z.select (p i))).quad (QMat.select (p i) * x) := by
  refine tendsto_nhds_unique ((S).tendsto_F hz.dom x _) ?_
  exact (tendsto_finsetSum _ fun i _ => (tendsto_joint hz x i).const_mul _).congr'
    ((eventually_ge_atTop 0).mono fun _ ht => (h.fee_lo hd hz x ht ht).symm)

theorem h_tag (i) :
    (S).h Z x (K ⊔ (v i).hi) - (S).h Z x K =
      d.ratio R (w i) * ((d.joint R).M (Z.select (p i))).quad (QMat.select (p i) * x) := by
  rw [← neg_sub_neg]
  exact tendsto_nhds_unique (((S).tendsto_F hz.dom x _).sub ((S).tendsto_F hz.dom x _))
    (((tendsto_joint hz x i).const_mul _).congr'
      ((eventually_ge_atTop 0).mono fun _ ht => (h.fee_tag hd hz x ht ht i).symm))

end
end OAI.NumberTheory.BSD.RADCOM.C10.Site.Blend
