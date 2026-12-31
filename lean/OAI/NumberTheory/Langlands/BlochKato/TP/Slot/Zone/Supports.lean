module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zone
import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps

/-!
# Mark operations on box and seam
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zone

open scoped NNReal
open Pad ED

section
variable {P D R S : Type} [AddCommGroup P] [Module ℝ P]
variable [AddCommGroup R] [AddCommGroup S] (c : Catalog D P)

theorem seam_shift_mem (f : R →+ S)
    {W : Cost P → AddSubgroup R} {W' : Cost P → AddSubgroup S}
    {q : Cost P} (hf : ∀ p z, z ∈ W p → f z ∈ W' (q+p))
    {x y d p z} (hz : z ∈ c.seam W x y d p) : f z ∈ c.seam W' x y d (q+p) := by
  have hm (t) : (W t).map f ≤ W' (q+t) :=
    AddSubgroup.map_le_iff_le_comap.mpr (hf t)
  have le : (c.seam W x y d p).map f ≤ c.seam W' x y d (q+p) := by
    refine (c.le_seam W').mpr
      ⟨(AddSubgroup.map_mono (c.seam_le ..)).trans (hm _), fun a b ht => ?_⟩
    refine (AddSubgroup.map_mono (c.seam_le_test _ ht)).trans ?_
    rw [AddSubgroup.map_sup, add_sub_assoc, add_sub_assoc]
    exact sup_le_sup (hm _) (hm _)
  exact le ⟨z,hz,rfl⟩

end

variable {P D R V : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable [AddCommMonoid D] [Module ℝ≥0 D] [AddCommGroup V]
variable [CommRing R] [Algebra K0 R] [Division] [TorsionData]

variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable {c : Catalog D P} {μ : Mix D V} {h : V → ℝ} {m : ℕ → V → Mark R} {g : Turn V}
variable {I : Band} {s p : Cost P}

variable (k : Zone A w B E c μ h m g I s p)
include k

open Aspect

theorem supports_of (Z : (Fin 3 → P) → Submodule E.R R)
    (compact : ∀ a, E.Compact (Z a : Set R))
    (act : ∀ a b u x, u ∈ Z a → Stamp B E (seat g.placed b) x → x * u ∈ Z (a+b)) :
    k.box.Supports Z where
  compact := compact
  unary i d f _ a u hu := by
    apply act _ _ _ _ hu
    rw [k.mark, Edges.Box.cost, seat_single]
    exact k.scroll.eval ..
  pair i := by
    rw [k.mark]
    let v := g.tag i
    have nn : 0 ≤ 4 * h v := mul_nonneg (by norm_num) (k.nn _)
    obtain ⟨r,hr⟩ := exists_gt (4 * h v)
    obtain ⟨l,q,dis,wl,wq⟩ := k.twins r (nn.trans hr.le)
    refine ⟨fun j => Pi.single i (cond j q l), ?_, fun j => ?_⟩
    · ext t
      by_cases hti : t = i
      · subst t; simpa
      · simp [hti]
    have nz : 0 ≤ cond j q l := by
      cases j
      · exact dis.ge.trans inf_le_left
      · exact dis.ge.trans inf_le_right
    have wz : A.width (cond j q l) = r := by cases j <;> simp [wl,wq]
    obtain ⟨x,y,t,hx,hy⟩ := k.scroll.pair (g.placed i) v _ nz (wz.symm ▸ hr)
    refine ⟨x,y,t,fun a u hu => ?_⟩
    change _ ∈ Z (a - Pi.single i ((2 * h v) • A.H) + Pi.single i _) ∧
           _ ∈ Z (a - Pi.single i ((2 * h v) • A.H) + Pi.single i _)
    rw [sub_add_eq_add_sub, add_sub_assoc, ← Pi.single_sub]
    exact ⟨act _ _ _ _ hu (by rwa [seat_single]), act _ _ _ _ hu (by rwa [seat_single])⟩

theorem supports : k.box.Supports k.box.W := by
  refine k.supports_of _ (fun a => (k.solid.ok _).compact) ?_
  intro a b u x hu hx
  change _ ∈ B.ribbon I s (p + seat g.placed (a+b))
  rw [map_add, ← add_assoc, add_comm]
  exact B.static_mul_mem_ribbon hx.1 hx.2.2 hu

theorem supports_socket {d : D} {ρ : Rate} (hr : Ready c μ h d g.u g.v ρ) :
    k.box.Supports (k.socket hr).Z := by
  refine k.supports_of _ (fun a => (k.tidy hr.good _).compact) ?_
  intro a b u x hu hx
  change _ ∈ c.seam (B.ribbon I s) g.x g.y d (p + seat g.placed (a+b))
  rw [map_add, ← add_assoc, add_comm]
  exact seam_shift_mem c (AddMonoidHom.mulLeft x)
    (fun _ _ hz => B.static_mul_mem_ribbon hx.1 hx.2.2 hz) hu

theorem commutes : SMulCommClass K0 E.R R := by
  constructor
  intro x f y
  induction f using Point.R.induction with
  | gen z =>
      simp only [Point.of_smul, Algebra.smul_def, B.smul_mul E, (k.scroll.scalar x).2.1]
  | zero => simp
  | add _ _ h₁ h₂ => rw [add_smul, smul_add, h₁,h₂,add_smul]
  | neg _ h₁ => rw [neg_smul, smul_neg, h₁,neg_smul]

theorem valid : k.box.Valid where
  stone := (k.solid.ok 0).stone
  commutes := k.commutes
  height_nn _ := k.nn _
  height_z := k.hz
  width_mono := A.mono
  H_nn := k.nonneg
  H_width := A.width_H
  disjoint := k.twins
  rate_nn := k.rate_nn
  regular i := by rw [k.mark]; exact k.scroll.regular ..
  equiv i d f _ := by
    rw [k.mark]
    intro z u
    rw [B.smul_mul E,(k.scroll.eval ..).2.1]
  supports := k.supports
  meet a b := by
    apply Submodule.toAddSubgroup_injective
    change B.ribbon I s (p + seat g.placed (a ⊓ b)) = _
    rw [seat_inf, add_inf, k.solid.meet]
    rfl
  volume a := by rw [← k.length]; exact (k.solid.ok _).size_ofReal

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zone
