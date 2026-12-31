module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Coupon for one trial, and a sequence ready for replay
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open CategoryTheory UpperHalfPlane Filter Topology
open ArithmeticGeometry.Langlands.Slot LatticeModifications Replay Sweep Detect

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C H : Bool → RatSlot}
  {p : License} {t : Climate G W} {l : G → ℝ}


/-! ## Stage extremizers and isometry of screen -/

section
open Orbit

lemma Economy.charge {S : Screen W (Query C)} (e : Economy S)
    {r : Reading W (Query C)} (hr : r ∈ S.span) (w : W) : Charged (r w) := by
  induction hr using Submodule.span_induction with
  | mem _ h => obtain ⟨σ,rfl⟩ := h; exact e.charged σ w
  | zero => intro i A V B h; simp
  | add _ _ _ _ a b =>
    intro i A V B h
    simpa only [LinearMap.add_apply, Pi.add_apply, add_add_add_comm] using congrArg₂ (· + ·) (a i h) (b i h)
  | smul c _ _ a =>
    intro i A V B h
    simpa only [LinearMap.smul_apply, Pi.smul_apply, smul_add] using congrArg (c • ·) (a i h)

variable (P : Pitch p t l)

namespace Pitch
variable {r : Reading W (Query P.C)}

lemma mass (i V) :
    P.S.m ⟨i,(P.α i).obj V⟩ = ((P.H i).P I).mass V := by
  rw [P.economy.mass]
  exact (P.gap i 0).mass _

def cashier (r : Reading W (Query P.C)) (hr : r ∈ P.S.span)
    (i : Bool) (V : (P.H i).Act) : W →L[ℝ] ℝ :=
  let f : W →ₗ[ℝ] ℝ :=
    { toFun := fun w => stage P.α r i w V
      map_add' := fun _ _ => by unfold stage; rw [map_add]; rfl
      map_smul' := fun _ _ => by unfold stage; rw [map_smul]; rfl }
  { f with
    cont := by
      obtain ⟨K,_,b⟩ := P.S.span_bound hr
      let X : Query P.C := ⟨i,(P.α i).obj V⟩
      exact (f.mkContinuous (K * P.S.m X) fun w => by
        rw [Real.norm_eq_abs, mul_right_comm K]
        exact b w X).continuous }

lemma cap (hr : r ∈ P.S.span) (i w V) :
    |stage P.α r i w V| ≤ P.S.size (r w) * ((P.H i).P I).mass V := by
  rw [← P.mass]; exact (P.S.finite hr w).abs_le _

lemma narrow (hr : r ∈ P.S.span) (w : W) (h : P.S.size (r w) = 1)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ (i : Bool) (A : (P.H i).Act) (φ : ℝ),
      let Q := (P.H i).P I
      φ ∈ Set.Icc (-1/2) (1/2) ∧ Q.Icc (φ-ε) (φ+ε) A ∧
      Q.mass A ∈ Set.Icc (1/2) 1 ∧
      Q.mass A - |stage P.α r i w A| ≤ ε := by
  have cap' (i V) : |r w ⟨i,V⟩| ≤ ((P.C i).P I).mass V := by
    simpa only [h,one_mul,P.economy.mass] using (P.S.finite hr w).abs_le ⟨i,V⟩
  choose δ pos narrow using fun i => P.strong i _ (P.economy.charge hr w i) (cap' i) ε hp
  suffices ∃ i V, (1-δ i) * ((P.C i).P I).mass V < |r w ⟨i,V⟩| by
    obtain ⟨i,hi⟩ := this
    exact ⟨i, narrow i hi⟩
  by_contra! hn
  let d := min 1 (min (δ true) (δ false))
  have hd : 0 < d := lt_min zero_lt_one (lt_min (pos _) (pos _))
  suffices P.S.size (r w) ≤ 1-d from by linarith
  apply Screen.size_le (sub_nonneg.mpr (min_le_left ..))
  rintro ⟨i,V⟩
  have : d ≤ δ i := by cases i <;> simp [d]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_left this _) (P.S.nonneg _))
  rw [P.economy.mass]
  exact hn i V

lemma size_le (hr : r ∈ P.S.span) (w : W) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i V, |stage P.α r i w V| ≤ b * ((P.H i).P I).mass V) :
    P.S.size (r w) ≤ b := by
  by_contra! hn
  let c := (P.S.size (r w))⁻¹
  have hc : 0 < c := inv_pos.mpr (hb.trans_lt hn)
  have e : c * P.S.size (r w) = 1 := inv_mul_cancel₀ (hb.trans_lt hn).ne'
  have cb : c * b < 1 := e ▸ mul_lt_mul_of_pos_left hn hc
  obtain ⟨i,V,_,_,_,⟨m,_⟩,low⟩ := P.narrow (P.S.span.smul_mem c hr) w
    (by rw [LinearMap.smul_apply, (P.S.finite hr w).size_smul, abs_of_pos hc, e])
    (show 0 < (1-c*b)/4 from by linarith)
  change _ - |c * stage P.α r i w V| ≤ _ at low
  rw [abs_mul, abs_of_pos hc] at low
  have b₁ := mul_le_mul_of_nonneg_left (h i V) hc.le
  have b₂ := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr cb.le)
  linarith

lemma shift_side (hr : r ∈ P.S.span) (h : G)
    (H : ∀ U ∈ 𝓝 h, ∀ i, Tangent t P.S P.α i (!i) U)
    (v : W) (c : ℝ) (hc : 0 ≤ c) (i : Bool)
    (right : ∀ A, |stage P.α r (!i) v A| ≤ c * ((P.H (!i)).P I).mass A)
    (V) : |stage P.α r i (t.shift h v) V| ≤ c * ((P.H i).P I).mass V := by
  apply Climate.sticky (isClosed_le (P.cashier r hr i V).continuous.abs continuous_const)
  intro U hu
  obtain ⟨bar,b,k⟩ := H U hu i
  obtain ⟨Y,u,s⟩ := k V
  have lim (f : Reading W (Query P.C)) (hf : f ∈ P.S.span) :
      Tendsto (fun n => stage P.α f (!i) v (Y n)) atTop
        (𝓝 (stage P.α f i (bar v) V)) := by
    induction hf using Submodule.span_induction with
    | mem _ k => obtain ⟨_,rfl⟩ := k; exact s _ _
    | zero => exact tendsto_const_nhds
    | add _ _ _ _ a b => exact a.add b
    | smul c _ _ a => exact a.const_smul c
  let bill := fun ε : ℝ => c * ((1+ε) * ((P.H i).P I).mass V)
  suffices |stage P.α r i (bar v) V| ≤ bill 0 by
    simp only [bill, add_zero, one_mul] at this
    exact ⟨_, b v, this⟩
  have bc : Continuous bill := by unfold bill; fun_prop
  apply ge_of_tendsto (bc.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with ε hp
  apply le_of_tendsto (lim r hr).abs
  filter_upwards [u ε hp] with n hn
  exact (right _).trans (mul_le_mul_of_nonneg_left hn hc)

lemma preserve [IsTopologicalGroup G] (hr : r ∈ P.S.span)
    (g : G) (hg : g ∈ connectedComponent (1 : G)) (w : W) :
    P.S.size (r (t.shift g w)) = P.S.size (r w) := by
  refine Climate.preserve (p := fun v => P.S.size (r v)) ?_ g hg w
  filter_upwards [P.tangent] with h H v
  refine P.size_le hr _ (P.S.finite hr v).size_nonneg fun i V => ?_
  exact P.shift_side hr h H v _ (P.S.finite hr v).size_nonneg i (P.cap hr _ _) V

lemma narrow_side (hr : r ∈ P.S.span) (w : W) (h : P.S.size (r w) = 1)
    {ε : ℝ} (hp : 0 < ε) (i : Bool) :
    ∃ (A : (P.H i).Act) (φ : ℝ),
      let Q := (P.H i).P I
      φ ∈ Set.Icc (-1/2) (1/2) ∧ Q.Icc (φ-ε) (φ+ε) A ∧
      Q.mass A ∈ Set.Icc (1/2) 1 ∧
      Q.mass A - |stage P.α r i w A| ≤ ε := by
  obtain ⟨δ,d,u⟩ := P.strong i _ (P.economy.charge hr w i)
    (fun V => by
      simpa only [h,one_mul,P.economy.mass] using (P.S.finite hr w).abs_le ⟨i,V⟩) ε hp
  apply u
  by_contra! hn
  let c := max (1-δ) 0
  have cp : 0 ≤ c := le_max_right _ _
  have z (V) : |stage P.α r i w V| ≤ c * ((P.H i).P I).mass V := by
    rw [← P.mass,P.economy.mass]
    exact (hn _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Price.mass_nonneg ..))
  have : c < 1 := max_lt (by linarith) zero_lt_one
  refine (this.trans_eq h.symm).not_ge (P.size_le hr w cp ?_)
  intro j
  rcases (show j = i ∨ (!j) = i by cases i <;> cases j <;> simp) with rfl|rfl
  · exact z
  · simpa only [t.one] using P.shift_side hr 1 P.tangent.self_of_nhds w c cp j z

end Pitch

end

/-! ## Coupon for one trial, and a sequence ready for replay -/

section
variable [IsTopologicalGroup G] {P : Pitch p t l}
open Orbit

abbrev Office (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  Subgroup.connectedComponentOfOne G

/-- One trial. -/
structure Ticket (P : Pitch p t l) where
  n : ℕ
  root : Reading W (Query P.C)
  w : W
  mem : root ∈ P.S.span
  unit : P.S.size (root w) = 1
  modulus (g) : g ∈ Office G → P.S.size (root (t.shift g w - w)) ≤ (n:ℝ)^4 * l g
  φ : ℝ

namespace Ticket

variable (y : Ticket P)

def read (i) (g : Office G) (V : (P.C i).Act) : ℝ :=
  y.root (t.shift g y.w) ⟨i,V⟩

def stage (i) (g : Office G) (V : (P.H i).Act) : ℝ :=
  y.read i g ((P.α i).obj V)

lemma charge (i g) : IsCharge (y.read i g) :=
  P.economy.charge y.mem _ _

lemma stage_charge (i g) : IsCharge (y.stage i g) :=
  fun _ _ _ h => y.charge i g (h.map (P.exact i))

lemma cap (i g V) : |y.read i g V| ≤ ((P.C i).P I).mass V := by
  simpa only [read, P.preserve y.mem g.val g.property, y.unit, one_mul, P.economy.mass]
    using (P.S.finite y.mem (t.shift g y.w)).abs_le ⟨i,V⟩

lemma bound (i g V) : |y.stage i g V| ≤ ((P.H i).P I).mass V := by
  exact (y.cap ..).trans_eq ((P.gap i 0).mass V)

lemma modulus_at (i V) (g : Office G) (x : G) (hx : x ∈ Office G) :
    |P.cashier _ y.mem i V (t.shift g (t.shift x y.w - y.w))| ≤
      ((y.n:ℝ)^4 * l x) * ((P.H i).P I).mass V := by
  refine (P.cap y.mem i _ V).trans ?_
  rw [P.preserve y.mem g.val g.property]
  exact mul_le_mul_of_nonneg_right (y.modulus x hx) (Price.mass_nonneg ..)

def Starts (i : Bool) (ε : ℝ) : Prop :=
  let Q := (P.H i).P I
  ∃ V, Q.Icc (y.φ - ε) (y.φ + ε) V ∧ Q.mass V ∈ Set.Icc (1/2) 1 ∧
    Q.mass V - y.stage i 1 V ≤ ε

def Vertex : Prop :=
  ∀ i x f hf, let e := P.last i x f hf
    Vertices e.P e.colors (y.read i) y.n e.cost

end Ticket

/-- Sequence of trial coupons on common schedule. -/
structure Flight (P : Pitch p t l) where
  y : ℕ → Ticket P
  tends : Tendsto (fun m => (y m).n) atTop atTop
  vertex (m) : (y m).Vertex
  base : ℝ
  floor : Floor (base + 1/32)
  phase (m) : (y m).φ ∈ Set.Icc (base+1/4) (base+3/4)
  side : ℕ → Bool
  anchor : side 0 = true
  step (k) : side k = !(side (k+1))
  start (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ m in atTop, (y m).Starts (side (dawn P.B)) ε
  R : ℕ → Set G
  one (k) : 1 ∈ R k
  room (k) : R k ⊆ P.V ∩ Office G
  valid (k) : ∀ g ∈ R k, ∀ m, t.shift g (y m).w ∈ P.K
  wind (k) : ∀ᶠ h in 𝓝 (1 : G), h ∈ Office G ∧ ∀ g ∈ R (k+1), h⁻¹*g ∈ R k

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
