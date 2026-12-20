module

public import OAI.NumberTheory.BSD.C02.Charge.BranchDepth
public import OAI.NumberTheory.BSD.C02.Model.Prism
import OAI.NumberTheory.BSD.C02.Charge.Pair
import OAI.NumberTheory.RankCircuits.W.Tag
import OAI.NumberTheory.RankCircuits.W.Depth

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Spectrum
open scoped NumberField Pointwise

variable {p : Nat.Primes}
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

/-! Regularity of p modulo any Teich scalar of finite depth. -/

lemma teich_dvd_of_dvd_p {t : Ainf p} (ht : W.IsTeich t) (hne : t ≠ 0)
    (x : W p A) (h : W.scalar A t ∣ p.val * x) : W.scalar A t ∣ x := by
  obtain ⟨y,hy⟩ := h
  have eq : W.head (W.scalar A t * y) = 0 := by
    rw [← hy, W.head_eq_zero]
    exact dvd_mul_right _ _
  rw [W.head_mul, ht.scalar.head] at eq
  have reg := W.scalar_regular_head (A := A) t (by rwa [ht.head])
  obtain ⟨z,rfl⟩ : (p.val : W p A) ∣ y := by
    rw [← W.head_eq_zero]
    exact reg.left (eq.trans (mul_zero _).symm)
  exact ⟨z, W.regular.left (hy.trans (mul_left_comm ..))⟩

lemma teich_dvd_of_dvd_p_pow {t : Ainf p} (ht : W.IsTeich t) (hne : t ≠ 0)
    (k : ℕ) (x : W p A) (h : W.scalar A t ∣ p.val ^ k * x) : W.scalar A t ∣ x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (teich_dvd_of_dvd_p ht hne _ h)

variable {P : RingPrism p} {N : ℕ}

lemma teich_dvd_grid {t : Ainf p} {r : ℝ} (hr : r ≤ N * P.μ)
    (ht : W.IsTeich t) (he : ‖W.ghost 0 t‖ = Real.exp (-r)) :
    t ∣ (P.map P.u) ^ N := by
  obtain ⟨z,_,hz⟩ := W.teich_div ht (P.teich.power N) (by
    rw [map_pow, norm_pow, P.teich_norm, ← Real.exp_nat_mul,
      mul_neg, he, Real.exp_le_exp]
    exact neg_le_neg hr)
  rw [W.scalar_self] at hz
  exact ⟨z,hz⟩

variable {K : Type} [Field K] [NumberField K]
  {v : FinEmb K p} {B : BranchPacket P v}
  {i : WPrism.Node K P.J} {m k : ℕ} {c : P.T K}

lemma rect_wmap (hc : B.RectComp i m k c N)
    {t : Ainf p} {r : ℝ} (hr : r ≤ N * P.μ)
    (ht : W.IsTeich t) (he : ‖W.ghost 0 t‖ = Real.exp (-r)) :
    Over.ofL K (W.scalar A t) ∣
      B.bp.overMap A (B.β i) ^ m * B.bp.overMap A c -
        Over.ofL K ((p.val : W p A) ^ k) := by
  have dh : Over.ofL K (W.scalar A t) ∣ B.bp.overMap A (P.U K ^ N) := by
    rw [map_pow, WPrism.overMap_eq, Over.map_ofL, Over.map_ofL]
    rw [← map_pow, ← map_pow (W.scalar A)]
    exact map_dvd _ (map_dvd _ (teich_dvd_grid hr ht he))
  apply dh.trans
  simpa only [map_sub, map_mul, map_pow, map_natCast] using map_dvd (B.bp.overMap A) hc

variable [IsGalois ℚ K] {ι : Type} [Finite ι]

lemma rect_teich_iff (hc : B.RectComp i m k c N)
    {t : Ainf p} {r : ℝ} (hr : r ≤ N * P.μ)
    (ht : W.IsTeich t) (he : ‖W.ghost 0 t‖ = Real.exp (-r))
    (b : Module.Basis ι ℤ (𝓞 K)) (x : Over K (W p A)) :
    x ∈ (W.branch (WPrism.color v i) i.1.val)^m ⊔
        Ideal.span {Over.ofL K (W.scalar A t)} ↔
      ∀ l, W.Deep k r (Over.coord b l (B.bp.overMap A c * x)) := by
  have hne : t ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at he
    exact (Real.exp_pos _).ne he
  rw [B.bp.branch_eq i, Ideal.span_singleton_pow, ← Ideal.span_insert]
  refine (mem_pair_rect_iff b (rect_wmap hc hr ht he)
    (teich_dvd_of_dvd_p_pow ht hne _) x).trans ?_
  rw [Ideal.span_pair_comm]
  exact forall_congr' fun _ => (W.deep_ideal ht he).symm

lemma rect_deep_iff (hc : B.RectComp i m k c N)
    (b : Module.Basis ι ℤ (𝓞 K)) (x : Over K (W p A))
    {h : ℝ} (hh : h ≤ N * P.μ) :
    BranchDeep (WPrism.color v i) i.1.val m h x ↔
      ∀ l, W.Deep k h (Over.coord b l (B.bp.overMap A c * x)) := by
  constructor
  · intro hx l
    apply W.deep_of_lt
    intro g hg
    rcases le_total g 0 with hg0|hg0
    · exact W.deep_nonpos hg0
    obtain ⟨r,hgr,hr,t,ht,he⟩ := W.exists_teich_between p hg0 hg
    have h' := (rect_teich_iff hc (hr.le.trans hh) ht he b x).mp
      (hx r (hg0.trans_lt hgr) hr.le t ht he)
    exact (h' l).mono hgr.le
  · intro hx r _ hr t ht he
    exact (rect_teich_iff hc (hr.trans hh) ht he b x).mpr (fun l => (hx l).mono hr)

variable {S : Scene} {α : Type}

omit [Finite ι] [IsGalois ℚ K] in
lemma coord_overMap_signal (B : BranchPacket P v)
    (b : Module.Basis ι ℤ (𝓞 K)) (l : ι) (w : World S p α)
    (F : Frame S) (U : Set F.M) (f : α → 𝓞 K) (c : P.T K) :
    Over.coord b l (B.bp.overMap w.M.A c * w.M.oe F U (w.signal f)) =
      w.proj F U (fun a => P.map (Over.coord b l (c * Over.ofR P.R (f a)))) := by
  rw [WPrism.overMap_eq, ← w.M.oe_scalar_mul, ← w.overVal_const,
    w.signal_eq, ← map_mul, Model.coord_oe, World.coord_overVal]
  apply congrArg (w.proj F U)
  funext a
  rw [← Over.coord_map, map_mul, Over.map_ofR]
  rfl

/-- Conversion with a specified complementary factor, at the semantic
level. -/
public theorem BranchPacket.RectComp.branchDeep_iff
    (hc : B.RectComp i m k c N)
    (b : Module.Basis ι ℤ (𝓞 K)) (w : World S p α)
    (F : Frame S) (U : Set F.M) (f : α → 𝓞 K)
    {h : ℝ} (hh : h ≤ N * P.μ) :
    BranchDeep (PrismRaw.changeColor v i.2) i.1.val m h
        (w.M.oe F U (w.signal f)) ↔
      ∀ l, W.Deep k h (w.proj F U
        (fun a => P.map (Over.coord b l (c * Over.ofR P.R (f a))))) := by
  refine (rect_deep_iff hc b _ hh).trans (forall_congr' fun l => ?_)
  rw [coord_overMap_signal]

omit [NumberField K] [IsGalois ℚ K] in
lemma branchDeep_overPhi {i j : ℤ} {h : ℝ} {x : Over K (W p A)}
    (hx : BranchDeep v (j+i) m ((p.val : ℝ)^(-i) * h) x) :
    BranchDeep v j m h (W.overPhi i x) := by
  intro r hr hrh t ht he
  have hp := W.qpow_pos p (-i)
  have he' : ‖W.ghost 0 (W.phi (-i) t)‖ = Real.exp (-((p.val : ℝ)^(-i) * r)) := by
    rw [W.ghost_phi, zero_add]
    exact ht.ghost_norm he _
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
    (hx _ (mul_pos hp hr) (mul_le_mul_of_nonneg_left hrh hp.le)
      _ (ht.phi (-i)) he')
  refine Submodule.mem_sup.mpr
    ⟨_, (W.overPhi_branch v i j m y).mpr hy, _, ?_, (map_add ..).symm⟩
  rw [Ideal.mem_span_singleton] at hz ⊢
  have hd := map_dvd (W.overPhi i) hz
  simpa [W.overPhi,W.phi_scalar,W.phi_phi] using hd

omit [IsGalois ℚ K] in
public lemma branchDeep_frob (w : World S p α)
    (F : Frame S) {U : Set F.M} (hU : IsCell U)
    (v : FinEmb K p) (i j : ℤ) (m : ℕ) (h : ℝ) (f : α → 𝓞 K) :
    BranchDeep v j m h (w.M.oe F ((p.val : ℝ)^i • U) (w.signal f)) ↔
    BranchDeep v (j+i) m ((p.val : ℝ)^(-i) * h) (w.M.oe F U (w.signal f)) := by
  have e := w.M.oe_phi F hU i (w.signal f)
  rw [World.overPhi_signal] at e
  rw [← e]
  refine ⟨fun hx => ?_, branchDeep_overPhi⟩
  rw [← W.overPhi_neg i (w.M.oe F U _)]
  apply branchDeep_overPhi
  rw [neg_neg, zpow_neg, mul_inv_cancel_left₀ (W.qpow_pos p i).ne',
    add_neg_cancel_right]
  exact hx

end OAI.NumberTheory.BSD.C02
