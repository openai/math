module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG.BG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order
public import Mathlib.RingTheory.PowerSeries.Binomial

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG
open Common LineBundle Module Filter
open scoped PowerSeries

variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch} {x y : L.Section}
variable {G : Type}
local notation "𝕂" => AlgebraicClosure ℚ

open PowerSeries


local notation "T" => (PowerSeries.X : 𝕂⟦X⟧)

private theorem unit_root {f : 𝕂⟦X⟧} (hf : f.constantCoeff ≠ 0)
    {n : ℕ} (hn : 0 < n) : ∃ g, g ^ n = f := by
  have B (r : ℚ) (k : ℕ) : binomialSeries 𝕂 r ^ k = binomialSeries 𝕂 (k*r) := by
    induction k with
    | zero => simp [binomialSeries_zero]
    | succ k ih => rw [_root_.pow_succ, ih, Nat.cast_succ, add_mul, one_mul, binomialSeries_add]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq f.constantCoeff hn
  let h := C f.constantCoeff⁻¹ * f - 1
  have hh : h.constantCoeff = 0 := by simp [h,hf]
  have hs := HasSubst.of_constantCoeff_zero hh
  refine ⟨C z * (binomialSeries 𝕂 (n : ℚ)⁻¹).subst h, ?_⟩
  rw [mul_pow, ← map_pow, hz, ← subst_pow hs, B,
    mul_inv_cancel₀ (by exact_mod_cast hn.ne'), ← Nat.cast_one, binomialSeries_nat,
    pow_one, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X]
  change C f.constantCoeff * (1 + (_ - 1)) = _
  rw [add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hf, map_one, one_mul]

private theorem normal {f : 𝕂⟦X⟧} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n)
    (ho : f.order = n) :
    ∃ a : 𝕂⟦X⟧, HasSubst a ∧ a.order = 1 ∧ f.subst a = T ^ n := by
  have hc := mt constantCoeff_divXPowOrder_eq_zero_iff.mp hf
  obtain ⟨g,hg⟩ := unit_root hc hn
  have hp : (T*g)^n = f := by
    rw [mul_pow, hg]
    simpa [ho] using (X_pow_order_mul_divXPowOrder (f := f))
  have hi : IsUnit (coeff 1 (T*g)) := by
    rw [← hg, map_pow] at hc
    simpa using (mt (fun h => by rw [h, zero_pow hn.ne']) hc : g.constantCoeff ≠ 0)
  refine ⟨_, HasSubst.substInvOfIsUnit (T*g) hi, order_eq.mpr ⟨?_,?_⟩, ?_⟩
  · rintro i he
    obtain rfl : i = 1 := by exact_mod_cast he
    rw [coeff_one_substInvOfIsUnit]
    exact Units.ne_zero _
  · intro i he
    obtain rfl : i = 0 := Nat.lt_one_iff.mp (by exact_mod_cast he)
    rw [coeff_zero_eq_constantCoeff, constantCoeff_substInvOfIsUnit]
  · rw [← hp, subst_pow (HasSubst.substInvOfIsUnit ..),
      subst_substInvOfIsUnit_right _ (by simp)]


private theorem normalize {p : X.pts 𝕂} (hx : x ≠ 0) (hp : x.app p = 0)
    (hy : y.app p ≠ 0) :
    ∃ (a : X.Param p) (e : (L.fiber a.arc).Frame) (n : ℕ), 0 < n ∧ x.order p = n ∧
      L.taylor a.arc e x = T ^ n ∧ L.taylor a.arc e y = 1 := by
  let a : X.Param p := Classical.ofNonempty
  let d : (L.fiber a.arc).Frame := Classical.ofNonempty
  have ho : (L.taylor a.arc d y).order = 0 := by
    rw [← y.order_param, Section.order_eq_zero.mpr hy]
  have hu : IsUnit (L.taylor a.arc d y) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, Ne,
      ← one_le_order_iff_constCoeff_eq_zero, ho]
    decide
  let e := hu.unit • d
  have he : L.taylor a.arc e y = 1 := by
    change (hu.unit • d).coord _ = 1
    rw [LineMod.Frame.coord_smul]
    exact Units.inv_mul hu.unit
  obtain ⟨n,hn⟩ : ∃ n : ℕ, x.order p = n :=
    ⟨_, (_root_.ENat.natCast_toNat (x.order_ne_top hx p)).symm⟩
  have hp' : 0 < n := by
    have := hn ▸ (Section.one_le_order_iff.mpr hp)
    exact_mod_cast this
  obtain ⟨t,hs,ho,hh⟩ := normal
    ((map_ne_zero_iff _ (L.taylor_injective a e)).mpr hx) hp' ((x.order_param ..).symm.trans hn)
  have := Sch.smooth_dim_curve X.toSch
  have hr : X.RegularArc (X.substArc hs a.arc) := by
    rw [← Sch.arcOrder_eq_one, Sch.arcOrder_substArc, a.arcOrder, ho, one_mul]
  refine ⟨hr.param (by rw [Sch.center_substArc, a.center]), substFrame hs e, n,hp',hn,
    (taylor_subst hs ..).trans ?_, (taylor_subst hs ..).trans ?_⟩
  · rw [Sch.changeVar, coe_substAlgHom]
    exact hh
  · rw [he, map_one]

def test (x y : L.Section) : Option 𝕂 → L.Section
  | none => y
  | some c => x - c • y

variable (h : Pair x y)

namespace Pair
include h

theorem test_ne : ∀ i, test x y i ≠ 0
  | none => h.y_ne
  | some c => h.x_sub c

theorem test_y {c : 𝕂} {p : X.pts 𝕂} (hp : (test x y (some c)).app p = 0) :
    y.app p ≠ 0 := by
  intro he
  simp [test, he] at hp
  exact ((h.gen p).resolve_left (not_not_intro hp)) he

theorem test_unique (p : X.pts 𝕂) : ∃! i, (test x y i).app p = 0 := by
  by_cases hp : y.app p = 0
  · refine ⟨none,hp,?_⟩
    rintro (_|c) hc
    · rfl
    · exact (h.test_y hc hp).elim
  let d : (L.fiber p).Frame := Classical.ofNonempty
  have hy : d.coord (y.app p) ≠ 0 := by simpa using hp
  let c := d.coord (x.app p) / d.coord (y.app p)
  have he (a : 𝕂) : (test x y (some a)).app p = 0 ↔ c = a := by
    rw [← map_eq_zero_iff d.coord d.coord.injective]
    simpa [test, sub_eq_zero] using (div_eq_iff hy (a := d.coord (x.app p)) (c := a)).symm
  refine ⟨some c,(he c).mpr rfl,?_⟩
  rintro (_|a) ha
  · exact (hp ha).elim
  · rw [(he _).mp ha]

def label (h : Pair x y) (p : X.pts 𝕂) := (h.test_unique p).exists.choose

theorem label_iff (p : X.pts 𝕂) (i) :
    h.label p = i ↔ (test x y i).app p = 0 :=
  let he := (h.test_unique p).exists.choose_spec
  ⟨by rintro rfl; exact he, (h.test_unique p).unique he⟩

theorem label_surj : Function.Surjective h.label := by
  intro i
  obtain ⟨p,hp⟩ := (test x y i).exists_zero h.pos
  exact ⟨p,(h.label_iff ..).mpr hp⟩

open Cardinal in
theorem points : Nonempty (X.pts 𝕂 ≃ Option 𝕂) := by
  let Z i := (test x y i).zeros.support
  have hz p : p ∈ Z (h.label p) := by
    have hp := (h.label_iff p _).mp rfl
    rw [← Section.one_le_order_iff, Section.order_eq_zeros (h.test_ne _)] at hp
    exact Finsupp.mem_support_iff.mpr fun e => by simp [e] at hp
  have ne (i) : Nonempty ↥(Z i) := by
    obtain ⟨p,rfl⟩ := h.label_surj i
    exact ⟨⟨p,hz p⟩⟩
  choose f hf using fun i => exists_surjective_nat ↥(Z i)
  let g : Option 𝕂 × ℕ → X.pts 𝕂 := fun t => f t.1 t.2
  have hg : Function.Surjective g := by
    intro p
    obtain ⟨n,hn⟩ := hf (h.label p) ⟨p,hz p⟩
    exact ⟨(_,n),congrArg Subtype.val hn⟩
  have he := mk_le_of_surjective hg
  rw [mk_prod, lift_id, lift_id, mk_nat, mul_aleph0_eq (aleph0_le_mk _)] at he
  exact Cardinal.eq.mp (he.antisymm (mk_le_of_surjective h.label_surj))

end Pair

def xval (n : ℕ) : Option 𝕂 → 𝕂⟦X⟧
  | some c => C c + T ^ n
  | none => 1

def yval (n : ℕ) : Option 𝕂 → 𝕂⟦X⟧
  | some _ => 1
  | none => T ^ n

structure Charts (h : Pair x y) where
  pt : X.pts 𝕂 ≃ Option 𝕂
  a (p : X.pts 𝕂) : X.Param p
  e (p) : (L.fiber (a p).arc).Frame
  index : X.pts 𝕂 → ℕ
  pos (p) : 0 < index p
  order (p) : (test x y (h.label p)).order p = index p
  x_eq (p) : L.taylor (a p).arc (e p) x = xval (index p) (h.label p)
  y_eq (p) : L.taylor (a p).arc (e p) y = yval (index p) (h.label p)

theorem charts (pt : X.pts 𝕂 ≃ Option 𝕂) : ∃ D : Charts h, D.pt = pt := by
  have aux p i (hp : (test x y i).app p = 0) :
      ∃ (a : X.Param p) (e : (L.fiber a.arc).Frame) (n : ℕ),
        0 < n ∧ (test x y i).order p = n ∧
        L.taylor a.arc e x = xval n i ∧ L.taylor a.arc e y = yval n i := by
    cases i with
    | none =>
      obtain ⟨a,e,n,hn,ho,hy,hx⟩ := normalize h.y_ne hp ((h.gen p).resolve_right (not_not_intro hp))
      exact ⟨a,e,n,hn,ho,hx,hy⟩
    | some c =>
      obtain ⟨a,e,n,hn,ho,hx,hy⟩ := normalize (h.x_sub c) hp (h.test_y hp)
      refine ⟨a,e,n,hn,ho,?_,hy⟩
      rw [map_sub, map_smul, hy, Algebra.smul_def, mul_one, sub_eq_iff_eq_add'] at hx
      exact hx
  choose a e n hn ho hx hy using fun p => aux p _ ((h.label_iff p _).mp rfl)
  exact ⟨⟨pt,a,e,n,hn,ho,hx,hy⟩,rfl⟩

variable {h} (D : Charts h) [Fintype G]
namespace Profile.BasisData

variable {P : Profile G x} (B : P.BasisData y)

/-- Coordinates of a section. -/
def code (n : ℕ) (s : (L^n).Section) : PencilMon G →₀ 𝕂 :=
  ((B.b n).repr s).embDomain (Function.Embedding.subtype _)

@[instance_reducible] def data : PencilData where
  Gen := G
  unit := P.unit
  start := P.start
  table g j := B.code _ ((B.s g).gmul (B.s j))
  Point := Option 𝕂
  tGen i g := (L^P.start g).taylor (D.a (D.pt.symm i)).arc ((D.e _).pow _) (B.s g)
  tX i := L.taylor (D.a (D.pt.symm i)).arc (D.e _) x
  tY i := L.taylor (D.a (D.pt.symm i)).arc (D.e _) y


theorem code_val (n : ℕ) (s : (L^n).Section) (m : P.H n) :
    B.code n s m.val = (B.b n).repr s m :=
  Finsupp.embDomain_apply_self _ _ m

theorem code_pure (n : ℕ) (s : (L^n).Section) :
    (B.data D).Pure (B.code n s) n := by
  intro m hm
  by_contra hne
  apply hm
  refine _root_.Finsupp.embDomain_of_notMem_range _ _ _ ?_
  rintro ⟨m,rfl⟩
  exact hne m.2

theorem exists_code {n : ℕ} {c} (hc : (B.data D).Pure c n) :
    ∃ s, B.code n s = c := by
  refine ⟨(B.b n).repr.symm (Finsupp.subtypeDomain _ c), ?_⟩
  ext m
  by_cases hm : (B.data D).weight m = n
  · rw [B.code_val _ _ ⟨m,hm⟩, LinearEquiv.apply_symm_apply]
    rfl
  · exact (not_not.mp (mt (B.code_pure D _ _ _) hm)).trans (not_not.mp (mt (hc m) hm)).symm

theorem expansion (n : ℕ) (s : (L^n).Section) (i : Option 𝕂) :
    (B.data D).expansion i (B.code n s) =
      (L^n).taylor (D.a (D.pt.symm i)).arc ((D.e _).pow n) s := by
  rw [PencilData.expansion, code, Finsupp.linearCombination_embDomain]
  conv_rhs => rw [← (B.b n).linearCombination_repr s]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, B.eq]
  congr 1
  exact (P.read_mono _ ⟨_,D.e _⟩ n m).symm

theorem order (n : ℕ) (s : (L^n).Section) (i) :
    ((B.data D).expansion i (B.code n s)).order = s.order (D.pt.symm i) := by
  rw [expansion]
  exact (s.order_param ..).symm

theorem shift {b : Bool} {n : ℕ} {s : (L^n).Section}
    (hs : s ∈ V (if b then y else x) n) (m : P.H n)
    (hm : (B.b n).repr s m ≠ 0) : 1 ≤ if b then m.val.y else m.val.x := by
  classical
  cases n with
  | zero =>
    have he : s = 0 := (Submodule.mem_bot ..).mp hs
    simp [he] at hm
  | succ n =>
    obtain ⟨t,rfl⟩ := hs
    by_contra h0
    apply hm
    rw [← (B.b n).sum_repr t, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ne : P.bump b i ≠ m := by
      rintro rfl
      apply h0
      cases b <;> simp [bump]
    rw [map_smul, B.eq, step_mono, ← B.eq, map_smul, Basis.repr_self]
    simp [ne]

theorem divisible (b : Bool) {n : ℕ} {c} (hc : (B.data D).Pure c n)
    (hs : ∀ i, (L.taylor (D.a (D.pt.symm i)).arc (D.e _) (if b then y else x)).order ≤
      ((B.data D).expansion i c).order) (m) (hm : c m ≠ 0) :
    1 ≤ if b then m.y else m.x := by
  obtain ⟨s,rfl⟩ := B.exists_code D hc
  let m' : P.H n := ⟨m,hc m hm⟩
  apply B.shift (s := s) _ m' ((B.code_val n s m') ▸ hm)
  rw [mem_V h.pos]
  intro p
  obtain ⟨i,rfl⟩ := D.pt.symm.surjective p
  specialize hs i
  rw [order, ← Section.order_param] at hs
  exact hs

theorem good (hd : (Fintype.card G : ℤ) = L.degree) (hi : B.Integral) :
    (B.data D).Good where
  start_eq_zero := P.zero
  table_weight _ _ := B.code_pure D _ _
  table_integral g j m := by
    by_cases hm : (B.data D).table g j m = 0
    · rw [hm]; exact isIntegral_zero
    · rw [show (B.data D).table g j m = _ from
        B.code_val _ ((B.s g).gmul (B.s j)) ⟨m,B.code_pure D _ _ _ hm⟩]
      exact hi ..
  expansion_table i g j := (B.expansion D _ _ i).trans (Total.read_gmul ⟨_,D.e _⟩ _ _)
  gen_unit i := B.read_unit ⟨_,D.e _⟩
  frame i := by
    simp only [data, D.x_eq, D.y_eq]
    cases h.label _ <;> simp [xval, yval, (D.pos _).ne']
  divisible_X _ _ hc hs := B.divisible D false hc hs
  divisible_Y _ _ hc hs := B.divisible D true hc hs
  divisor c n hc hne := by
    obtain ⟨s,rfl⟩ := B.exists_code D hc
    have hs : s ≠ 0 := by
      rintro rfl
      simp [code] at hne
    refine ⟨s.zeros.mapDomain D.pt, fun i => ?_, ?_⟩
    · obtain ⟨p,rfl⟩ := D.pt.surjective i
      change _ = ((s.zeros.mapDomain D.pt (D.pt p) : ℕ) : ℕ∞)
      rw [Finsupp.mapDomain_apply_of_injective D.pt.injective, order,
        Equiv.symm_apply_apply, Section.order_eq_zeros hs]
    · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      have he := Section.degree_eq_zeroCount hs
      rw [degree_pow, ← hd, ← Nat.cast_mul, Nat.cast_inj] at he
      exact he.symm

def geo (hd : (Fintype.card G : ℤ) = L.degree) (hi : B.Integral)
    (hG : G = Unit ∨ ∃ n, G = Fin n) :
    GPencilProto X L x y where
  P := ⟨_,B.good D hd hi⟩
  coded := ⟨hG,rfl⟩
  radical := by
    intro i
    refine ⟨_, D.pos (D.pt.symm i), ?_⟩
    simp only [data, D.x_eq, D.y_eq]
    cases h.label _ with
    | none => exact Or.inr ⟨rfl,rfl⟩
    | some c => exact Or.inl ⟨rfl,c,rfl⟩
  deg_eq := hd
  generate := h.gen
  points := D.pt
  split := B.s
  basis := B.b
  split_unit := B.unit
  basis_eq := B.eq
  param := D.a
  frame := D.e
  tX p := congrArg (fun q => L.taylor (D.a q).arc (D.e q) x) (D.pt.symm_apply_apply p)
  tY p := congrArg (fun q => L.taylor (D.a q).arc (D.e q) y) (D.pt.symm_apply_apply p)
  tGen p g := congrArg (fun q => (L^P.start g).taylor (D.a q).arc ((D.e q).pow _) (B.s g))
    (D.pt.symm_apply_apply p)

end Profile.BasisData

theorem exists_geo (h : Pair x y) {S : ∀ n : ℕ, Set (L^n).Section}
    (hs : ∀ n, Submodule.span 𝕂 (S n) = ⊤) (hu : Section.one ∈ S 0)
    (hz : ∀ n, ∀ t ∈ S n, ∀ m : ℤ, m • t ∈ S n) :
    ∃ A : GPencilData X L x y, ∀ g, A.split g ∈ S _ := by
  have hd : (Fintype.card (Fin L.degree.toNat) : ℤ) = L.degree := by simp [h.pos.le]
  obtain ⟨P⟩ := profile_exists h hd
  obtain ⟨B,hi,hB⟩ := P.basis_exists h hs hu hz
  obtain ⟨D,_⟩ := charts h h.points.some
  let G := B.geo D hd hi (Or.inr ⟨_,rfl⟩)
  obtain ⟨H,hH,he⟩ := G.exists_canonical
  refine ⟨⟨H,hH⟩, fun g => ?_⟩
  have : H.support ⊆ {s | s.2 ∈ S s.1} := by
    rw [he]
    rintro _ ⟨g',rfl⟩
    exact hB g'
  exact @this ⟨_, H.split g⟩ ⟨g,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilBG
