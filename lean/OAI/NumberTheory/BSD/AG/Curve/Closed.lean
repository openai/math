module
public import OAI.NumberTheory.BSD.AG.Curve.Relative
import OAI.NumberTheory.BSD.AG.Curve.MonProof
import OAI.NumberTheory.BSD.AG.Coh.Cech
import OAI.NumberTheory.BSD.AG.QC.Free
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.Pos.Serre
import OAI.NumberTheory.BSD.AG.Pos.Embed

/-!
# Riemann-Roch in a closed fiber

First establish clean positive powers for theta over an arbitrary
good ring. This is the input needed for Serre vanishing, as well
as for instantiating the CBC hypothesis.

Then derive the degree results in algebraically closed fibers via
the eventual section count of large twists. No group structure yet.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

namespace Model

variable {E : Geo} {m : Model E} {A B : Type} [CommRing A] [CommRing B]

/-! ## Acyclicity via overlap -/

section

variable [Smooth E A]

theorem acyclic_iff (L : Line (m.over (Spec A))) : L.Acyclic ↔ m.Split L := by
  have := m.affine_chart A false
  have := m.affine_chart A true
  have := m.qcs_spec A
  have := QCS.affine_inf (m.chart (Spec A) false) (m.chart (Spec A) true)
  rw [Line.acyclic_iff_Γ (U := m.chart (Spec A) false) (V := m.chart (Spec A) true)
    (fun p => m.cover p.x.2)
    (Line.acyclic_affine _) (Line.acyclic_affine _) (Line.acyclic_affine _)]
  constructor
  · intro h s hs
    obtain ⟨a,b,e⟩ := h ⟨s,hs⟩
    refine ⟨_,_,a.isSection,b.isSection.neg,?_⟩
    rw [map_neg,sub_neg_eq_add]
    exact congrArg Subtype.val e.symm
  · intro h s
    obtain ⟨a,b,ha,hb,e⟩ := h s.isSection
    refine ⟨⟨_,ha⟩,-⟨_,hb⟩,?_⟩
    rw [map_neg, ← sub_eq_add_neg]
    exact Subtype.ext e.symm

/-- Criterion for clean lines on the curve. -/
theorem clean (L : Line (m.over (Spec A)))
    (fin : Module.Finite A L.Γ) (proj : Module.Projective A L.Γ)
    (h : ∀ ⦃B : Type⦄ [CommRing B] (f : A →+* B),
      BC (changeΓ L f) ∧ (L.pull (m.changeBase f)).Acyclic) :
    L.Clean A := by
  have h' {B : Type} [CommRing B] {f : A →+* B}
      {Y : Space} [Over B Y] {g : Hom Y (m.over (Spec A))} (c : g.CartOver f) :
      BC (L.ΓpullBase c.overMap) ∧ (L.pull g).Acyclic := by
    obtain ⟨i,ci,rfl⟩ := (m.cartOver f).lift_cart (τ := algebraMap B B) c
    have := Smooth.map E f
    have := m.qcs_spec B
    exact ⟨((h f).1.comp_iff_of _ _ (fun _ => rfl) (fun _ => rfl)).mpr
        ((L.pull (m.changeBase f)).bc_Γ_flat ci),
      ((h f).2.pull_flat ci :)⟩
  exact .mk (.mk fin proj fun c => (h' c).1) (fun c => (h' c).2)

end

open RankCircuits.EC (Weight)

variable [CartierAPI]

theorem clean_theta (m : Model E) (A : Type) [CommRing A] [Smooth E A] {n : ℕ} (hn : 0 < n) :
    (n • m.thetaO (Spec A)).Clean A := by
  let L := n • m.thetaO (Spec A)
  let b := m.basis A n
  have : Module.Free A L.Γ := Module.Free.of_basis b
  refine clean L (.of_basis b) (by infer_instance) ?_
  intro B _ f
  have := Smooth.map E f
  have e : L.pull (m.changeBase f) = n • m.thetaO (Spec B) :=
    Line.nsmul_pull _ _ _
  constructor
  · have hb : ∃ c : Module.Basis (Weight n) B (L.pull (m.changeBase f)).Γ,
        ∀ i, (c i).val = m.mon (Spec B) n i := by
      rw [e]
      exact ⟨_,m.basis_val B n⟩
    obtain ⟨c,hc⟩ := hb
    refine ((Sh.IsFrame.basis b).bc_iff _).mpr ⟨c,fun i => Subtype.ext ?_⟩
    rw [hc,changeΓ_val, basis_val]
    rfl
  · rw [e, acyclic_iff]
    exact m.split_pos B hn

open Filter

public theorem cbcAPI : CBCAPI where
  cbc m A _ _ := (m.ample_theta A).cbc ((eventually_gt_atTop 0).mono
    (fun _ hn => clean_theta m A hn))

/-! ## Section count -/

variable {K : Type} [Field K]
variable {L M D : Line (m.over (Spec K))}
  {s : Val (m.over (Spec K))}
  {p : Hom (Spec K) m.C}

local notation "k" => LR.of K
local notation "C₀" => Model.«over» m (Spec K)
local notation "Θ" => thetaO m (Spec K)

def Reaches (L : Line C₀) (p : Hom (Spec K) m.C) : Prop :=
  ∃ s, L.Section s ∧ s (m.atPt (R := k) (p (RingHom.id _ : Spec K k))) ≠ 0

omit [CartierAPI] in
theorem reaches_of_generated (hg : L.Generated) (p) : Reaches L p := by
  obtain ⟨n,t,ht,h⟩ := hg.sections
  obtain ⟨i,hi⟩ := h (m.totalPt (R := k) (p (RingHom.id _ : Spec K k)))
  exact ⟨_,ht i,hi.ne_zero⟩

open Module (finrank)

omit [CartierAPI] in
theorem rank_pair {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Module.Finite K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] K)
    (hf : Function.Injective f)
    (he : LinearMap.range f = LinearMap.ker g) :
    (finrank K W : ℤ) ≤ finrank K V + 1 ∧
      ((finrank K W : ℤ) = finrank K V + 1 ↔ ∃ w, g w ≠ 0) := by
  have h := g.finrank_range_add_finrank_ker
  rw [← he, ← (LinearEquiv.ofInjective f hf).finrank_eq] at h
  by_cases hz : ∃ w, g w ≠ 0
  · have full : LinearMap.range g = ⊤ := by
      obtain ⟨w,hw⟩ := hz
      refine top_unique (fun a _ => ⟨(a / g w) • w, ?_⟩)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
    rw [full, finrank_top, Module.finrank_self] at h
    exact ⟨by omega, iff_of_true (by omega) hz⟩
  · have bot : LinearMap.range g = ⊥ := by
      apply bot_unique
      rintro _ ⟨w,rfl⟩
      exact of_not_not fun h => hz ⟨w,h⟩
    rw [bot, finrank_bot] at h
    exact ⟨by omega, iff_of_false (by omega) hz⟩

open RankCircuits.EC (card_weights)

variable [Smooth E K]

theorem h_theta {n : ℕ} (hn : 0 < n) : h (n • Θ) = n := by
  rw [h, Module.finrank_eq_card_basis (m.basis K n)]
  simp [Weight, card_weights hn]

variable [CBCAPI]

theorem step (hs : m.PointDiv p D s) (L : Line C₀) :
    h (L+D) ≤ h L + 1 ∧ (h (L+D) = h L + 1 ↔ Reaches (L+D) p) := by
  let N := L+D
  let q : m.C k := p (RingHom.id K)
  let g : N.Γ →ₗ[K] K := ev _ q
  let f : L.Γ →ₗ[K] N.Γ := Line.ΓmulEq K (add_comm D L) ⟨_,hs.isSection⟩
  have hi : Function.Injective f := fun t u e =>
    Subtype.ext ((hs.cartier (good_spec E K)).cancel t.isSection u.isSection
      (congrArg Subtype.val e))
  have he : LinearMap.range f = LinearMap.ker g := by
    apply le_antisymm
    · rintro _ ⟨t,rfl⟩
      change s (m.atPt q) * t.val (m.atPt q) = 0
      rw [(hs.zeros (m.atPt q)).mpr rfl, zero_mul]
    · intro t ht
      have z : (m.graph p).val t.val = 0 :=
        section_zero_local (R := k) (t.isSection.pull _) ht
      obtain ⟨u,hu,eu⟩ := hs.divide (good_spec E K) t.isSection z
      rw [show N - D = L from add_sub_cancel_right ..] at hu
      exact ⟨⟨_,hu⟩,Subtype.ext eu.symm⟩
  have := finite N
  obtain ⟨h₁,h₂⟩ := rank_pair f g hi he
  exact ⟨h₁, h₂.trans ⟨by rintro ⟨t,ht⟩; exact ⟨_,t.isSection,ht⟩,
    by rintro ⟨t,ht,h⟩; exact ⟨⟨t,ht⟩,h⟩⟩⟩

omit [CartierAPI] in
theorem h_pos : 0 < h L ↔ ∃ s, L.Section s ∧ s ≠ 0 := by
  have := finite L
  rw [h, Int.natCast_pos, Module.finrank_pos_iff]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := exists_ne (0 : L.Γ)
    exact ⟨_,t.isSection, fun e => ht (Subtype.ext e)⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨⟨⟨s,hs⟩,0, fun e => h (congrArg Subtype.val e)⟩⟩

omit [CBCAPI] in
/-- Fiberwise input: high theta twists globally generated and acyclic. -/
theorem high (L : Line C₀) : ∀ᶠ n : ℕ in atTop,
    (L + n • Θ).Generated ∧ (L + n • Θ).Acyclic :=
  ((m.ample_theta K).generated_add L).and ((m.ample_theta K).acyclic_add
    ((eventually_gt_atTop 0).mono (fun _ hn => (clean_theta m K hn).acyclic)) L)

/-- The eventual value of h(L+nθ) - n. -/
def chi (L : Line C₀) : ℤ :=
  Classical.epsilon (fun d => ∀ᶠ n : ℕ in atTop, h (L+n • Θ) = d + n)

theorem chi_spec (L : Line C₀) : ∀ᶠ n : ℕ in atTop, h (L+n • Θ) = chi L + n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (high L)
  unfold chi
  apply Classical.epsilon_spec (p := fun d => ∀ᶠ n : ℕ in atTop, h (L+n • Θ) = d + n)
  refine ⟨h (L+N • Θ)-N, eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have hg := (hN (n+1) (by omega)).1
    rw [succ_nsmul, ← add_assoc] at hg ⊢
    rw [(step (m.thetaDiv _) _).2.mpr (reaches_of_generated hg _), ih]
    omega

theorem chi_le (L : Line C₀) : chi L ≤ h L := by
  have bd (n : ℕ) : h (L + n • Θ) ≤ h L + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      exact (step (m.thetaDiv _) _).1.trans (by omega)
  obtain ⟨n,e⟩ := (chi_spec L).exists
  have := bd n
  omega

theorem chi_zero : chi (0 : Line C₀) = 0 := by
  obtain ⟨n,e,hn⟩ := ((chi_spec (0 : Line C₀)).and (eventually_gt_atTop 0)).exists
  rw [zero_add,h_theta hn] at e
  omega

theorem chi_iso (e : L.Iso M) : chi L = chi M := by
  obtain ⟨n,hL,hM⟩ := ((chi_spec L).and (chi_spec M)).exists
  rw [h_iso (e.add (.refl _)), hM] at hL
  omega

theorem chi_point (hs : m.PointDiv p D s) (L : Line C₀) : chi (L+D) = chi L + 1 := by
  obtain ⟨n,hL,hD,hg,-⟩ := ((chi_spec L).and
    ((chi_spec (L+D)).and (high (L+D)))).exists
  rw [add_right_comm L D] at hg hD
  rw [(step hs _).2.mpr (reaches_of_generated hg p), hL] at hD
  omega

theorem chi_sub_point (hs : m.PointDiv p D s) (L : Line C₀) :
    chi (L-D) = chi L - 1 :=
  eq_sub_of_add_eq (by rw [← chi_point hs, sub_add_cancel])

theorem chi_shift (L : Line C₀) (n : ℤ) : chi (L+n • Θ) = chi L + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [add_smul, one_smul, ← add_assoc, chi_point (m.thetaDiv _), ih, add_assoc]
  | pred _ ih =>
    rw [sub_smul, one_smul, ← add_sub_assoc, chi_sub_point (m.thetaDiv _), ih, add_sub_assoc]

variable [IsAlgClosed K]

theorem chi_nonneg (hs : L.Section s) (hne : s ≠ 0) : 0 ≤ chi L := by
  obtain ⟨n,hL,hn⟩ := ((chi_spec L).and (eventually_gt_atTop 0)).exists
  let f := L.Γmul (n • Θ) K ⟨_,hs⟩
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr (fun t e => Subtype.ext ?_)
    by_contra h
    exact m.mul_ne_closed hs t.isSection hne h (congrArg Subtype.val e)
  have := finite (L + n • Θ)
  have h : h (n • Θ) ≤ h (L + n • Θ) := Int.ofNat_le.mpr (f.finrank_le_finrank_of_injective hi)
  rw [hL, h_theta hn] at h
  omega

omit [CartierAPI] [CBCAPI] in
theorem cl_zero (hs : L.Section s) (hn : ∀ x : m.C k, s (m.atPt x) ≠ 0) :
    Pic.cl L = 0 := by
  have hu : ∀ y : Point C₀, IsUnit (s y.x) := by
    intro y
    refine (m.detectClosed K).subset isOpen_univ hs.basic.2 ?_ (Set.mem_univ y)
    rintro _ ⟨-,x,rfl⟩
    exact show IsUnit (s (m.atPt x) : K) from isUnit_iff_ne_zero.mpr (hn x)
  exact Pic.cl_zero.mpr ⟨(Line.Iso.mk' s (by rwa [sub_zero]) hu).symm⟩

theorem unit_of_zero (hs : L.Section s) (hne : s ≠ 0) (hz : chi L = 0)
    (x : m.C k) : s (m.atPt x) ≠ 0 := by
  intro hx
  obtain ⟨t,ht,rfl⟩ := m.divide_eval x hs hx
  have h := chi_nonneg ht (by rintro rfl; exact hne (mul_zero _))
  rw [chi_sub_point (m.pointDiv _), hz] at h
  omega

theorem cl_of_zero (hz : chi L = 0) (hp : 0 < h L) : Pic.cl L = 0 := by
  obtain ⟨s,hs,hne⟩ := h_pos.mp hp
  exact cl_zero hs (unit_of_zero hs hne hz)

theorem cl_of_one (hd : chi L = 1) :
    ∃ p, Pic.cl L = Pic.cl (m.divisor p) := by
  obtain ⟨s,hs,hne⟩ := h_pos.mp (lt_of_lt_of_le (by rw [hd]; decide) (chi_le L))
  have hz : ∃ x : m.C k, s (m.atPt x) = 0 := by
    by_contra! hn
    obtain ⟨i⟩ := Pic.cl_zero.mp (cl_zero hs hn)
    rw [chi_iso i, chi_zero] at hd
    omega
  obtain ⟨x,hx⟩ := hz
  obtain ⟨t,ht,rfl⟩ := m.divide_eval x hs hx
  refine ⟨test x, sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact cl_zero ht (unit_of_zero ht (by rintro rfl; exact hne (mul_zero _))
    (by rw [chi_sub_point (m.pointDiv _), hd, sub_self]))

theorem chi_add (L M : Line C₀) : chi (L+M) = chi L + chi M := by
  have hz : chi (M + (1-chi M) • Θ) = 1 := by rw [chi_shift, add_sub_cancel]
  obtain ⟨p,hp⟩ := cl_of_one hz
  obtain ⟨i⟩ := Pic.cl_eq.mp hp
  have e := chi_iso ((Line.Iso.refl L).add i)
  rw [chi_point (m.pointDiv p), ← add_assoc, chi_shift] at e
  omega

theorem chi_neg (L : Line C₀) : chi (-L) = -chi L := by
  have e := chi_add (-L) L
  rw [neg_add_cancel, chi_zero] at e
  omega

/-- In degree one there is exactly one dimension: either subtracting
theta gives no section, or the line was theta already. -/
theorem h_one (hd : chi L = 1) : h L = 1 := by
  by_cases hp : 0 < h (L-Θ)
  · have hz : chi (L-Θ) = 0 := by rw [chi_sub_point (m.thetaDiv _), hd, sub_self]
    have hc := cl_of_zero hz hp
    rw [map_sub, sub_eq_zero] at hc
    obtain ⟨i⟩ := Pic.cl_eq.mp hc
    rw [h_iso i, ← one_smul ℕ Θ, h_theta (by decide)]
    rfl
  · have h1 := chi_le L
    have h2 := (step (m.thetaDiv _) (L-Θ)).1
    rw [sub_add_cancel] at h2
    omega

theorem h_of_pos (hd : 0 < chi L) : h L = chi L := by
  let n := (chi L - 1).toNat
  have e : chi L = n + 1 := by dsimp [n]; omega
  clear hd
  generalize n = a at e
  induction a generalizing L with
  | zero =>
    have d : chi L = 1 := by omega
    rw [h_one d, d]
  | succ a ih =>
    have d := chi_sub_point (m.thetaDiv _) L
    have h1 := chi_le L
    have h2 := (step (m.thetaDiv _) (L-Θ)).1
    rw [sub_add_cancel, ih (L := L - Θ) (by omega)] at h2
    omega

theorem h_of_neg (hd : chi L < 0) : h L = 0 := by
  refine le_antisymm (le_of_not_gt (fun hp => ?_)) (Int.natCast_nonneg _)
  obtain ⟨s,hs,hn⟩ := h_pos.mp hp
  exact hd.not_ge (chi_nonneg hs hn)

theorem h_le_dual (hd : chi L = 0) : h L ≤ h (-L) := by
  by_cases hp : 0 < h L
  · obtain ⟨i⟩ := Pic.cl_zero.mp (cl_of_zero hd hp)
    rw [h_iso i, h_iso i.neg, neg_zero]
  · exact (not_lt.mp hp).trans (Int.natCast_nonneg _)

theorem deg_chi (L : Line C₀) : deg L = chi L := by
  rw [deg]
  rcases lt_trichotomy (chi L) 0 with hd | hd | hd
  · rw [h_of_neg hd, h_of_pos (by rw [chi_neg]; omega), chi_neg, zero_sub, neg_neg]
  · have d : chi (-L) = 0 := by rw [chi_neg, hd, neg_zero]
    have e := h_le_dual d
    rw [neg_neg] at e
    rw [le_antisymm (h_le_dual hd) e, sub_self, hd]
  · rw [h_of_pos hd, h_of_neg (by rw [chi_neg]; omega), sub_zero]

theorem reaches_two (hd : 2 ≤ chi L) (p : Hom (Spec K) m.C) : Reaches L p := by
  have h := (step (m.pointDiv p) (L-m.divisor p)).2
  rw [sub_add_cancel] at h
  have d := chi_sub_point (m.pointDiv p) L
  exact h.mp (by rw [h_of_pos (by omega), h_of_pos (by omega), d, sub_add_cancel])

theorem eval_two (hd : 2 ≤ chi L) : m.EvalSurj L := by
  obtain ⟨s,hs,h⟩ := reaches_two hd (m.zero _)
  refine m.evalSurj_of_unit hs ?_
  let U := (m.origin _).pre hs.basic
  have hm : (⟨k,RingHom.id K⟩ : Point (Spec K)) ∈ U :=
    (isUnit_iff_ne_zero (a := (_ : K))).mpr h
  obtain ⟨t,ht,e⟩ := principal_at U.2 _ hm
  exact fun p => e p ((show IsUnit t from ht).map p.x)

theorem acyclic_of_pos (hd : 0 < chi L) : L.Acyclic := by
  rw [acyclic_iff]
  have down (n : ℕ) : m.Split (L + n • Θ) → m.Split L := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      intro h
      refine ih (m.split_of_add (m.thetaCartier (good_spec E K))
        (eval_two ?_) h)
      rw [chi_point (m.thetaDiv _), ← natCast_zsmul, chi_shift]
      omega
  obtain ⟨n,-,ha⟩ := (high L).exists
  exact down n ((acyclic_iff _).mp ha)

theorem closedRR : ClosedRR m K where
  add L M := by rw [deg_chi, chi_add, deg_chi, deg_chi]
  point hs := by
    have e := chi_point hs 0
    rw [zero_add, chi_zero, zero_add] at e
    rw [deg_chi, e]
  rank hd := by
    rw [deg_chi] at hd ⊢
    exact h_of_pos hd
  nonneg hs hn := by rw [deg_chi]; exact chi_nonneg hs hn
  unit hs hn hd := unit_of_zero hs hn ((deg_chi _).symm.trans hd)
  generate hd x := by
    rw [deg_chi] at hd
    obtain ⟨s,hs,h⟩ := reaches_two hd (test x)
    rw [test_id] at h
    exact ⟨s,hs,h⟩
  acyclic hd := by rw [deg_chi] at hd; exact acyclic_of_pos hd

public theorem closedAPI : ClosedAPI where
  rr _ _ _ _ _ := closedRR

end Model
end OAI.NumberTheory.BSD.AG.Curve
