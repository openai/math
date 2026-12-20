module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Persistence
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Graded
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Routing
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.WProd

variable {B : Blocks} {v : Dims B}
variable {ι : Type*} [Fintype ι]
    {L : ι → Type*} [∀ i, RankLat (L i)]
    {w : ι → {r : ℝ // 0 < r}}
    {d : ∀ i, Deg (L i) (Form v)}

section WProd

section
variable {J : Type*} [Fintype J] {f : J → F (WProd L w)}
variable (e : ι → Euler v)
variable (h : ∀ i, (d i).EBase) (hf : ∀ j, (wprod w d).FinReg (f j))
include h hf

theorem cross_wprod (a b : Side v J) :
    (wprod w d).cross (∑ i, (w i).1 • e i) f a b =
      ∑ i, (w i).1 * (d i).cross (e i) (fun j => get (f j) i) a b := by
  have swap (g : J → ι → ℝ) : (∑ j, ∑ i, g j i) = ∑ i, ∑ j, g j i :=
    Finset.sum_comm
  have fd j := (hf j).fd_wprod h
  simp only [cross_apply, sum_apply, smul_apply, fd, pair_get,
    map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, swap]
  simp only [mul_left_comm (w _).val]

theorem adjust_wprod (a b z : Side v J) (k : ℝ) :
    (wprod w d).adjust (∑ i, (w i).1 • e i) f a b z k =
      ∑ i, (w i).1 * (d i).adjust (e i) (fun j => get (f j) i) a b z k := by
  have zero := cross_wprod (fun _ => 0) h hf z z
  simp only [smul_zero, Finset.sum_const_zero] at zero
  simp only [adjust, zero, cross_wprod e h hf, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_left_comm k]

end

variable (w) {e : ι → Euler v}

theorem ineq_wprod (h : ∀ i, (d i).EBase) (hi : ∀ i, (d i).Ineq (e i)) :
    (wprod w d).Ineq (∑ i, (w i).1 • e i) := by
  intro J _ f hf a b z k hc
  let g i j := get (f j) i
  have base {x : Side v J} (hx : 0 ≤ x) i := (h i).side (g i) hx
  rw [adjust_wprod e h hf, ereal_coe_sum,
    wprod_side, wprod_side, energy_wprod w (base hc.left),
    energy_wprod w (base (add_nonneg hc.left hc.right)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hg (j : J) : (d i).FinReg (g i j) :=
    (finReg_wprod _ _ _).mp (hf j) i
  have hw : 0 ≤ ((w i).1 : EReal) := EReal.coe_nonneg.mpr (w i).2.le
  rw [EReal.coe_mul, ← EReal.left_distrib_of_nonneg_of_ne_top hw (by simp)]
  exact mul_le_mul_of_nonneg_left (hi i hg hc) hw

theorem ei_wprod (h : ∀ i, (d i).EI (e i)) :
    (wprod w d).EI (∑ i, (w i).1 • e i) where
  toEGrowth := eGrowth_wprod w (fun i => (h i).toEGrowth)
  symm := .sum fun i _ => .smul _ (h i).symm
  ineq := ineq_wprod w (fun i => (h i).toEBase) (fun i => (h i).ineq)

end WProd

section Central
variable (w) (h : ∀ i, (d i).EBase)

theorem pair_central_neg (s : ι → ℝ) (z : F (WProd L w)) :
    pair (central (-s)) z = -pair (central s) z := by
  rw [pair_comm, pair_comm (central s)]
  simp [pair_central]

include h

theorem adm_central (s : ι → ℝ) : (wprod w d).Adm (central s) :=
  (eBase_wprod w h).adm (finReg_central w h s)

theorem fd_central_neg (s : ι → ℝ) :
    (wprod w d).fd (central (-s)) = -(wprod w d).fd (central s) := by
  simp [fd_central w h]

theorem fd_central_avg (s : ι → ℝ) :
    (wprod w d).fd (central s) =
      ∑ i, ((w i).1 * total (L i) * s i) • (d i).avg := by
  rw [fd_central w h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (d i).total_smul_avg (h i).deg_bot, smul_comm (s i)]
  simp only [mul_smul]

theorem SafeCharge.of_central (s : ι → ℝ) (M : Form v) :
    (wprod w d).SafeCharge (central s) M :=
  ⟨adm_central w h s, .inr ⟨_, adm_central w h (-s), fd_central_neg w h s,
    pair_central_neg w s⟩⟩

theorem oppositeBonus_wprod :
    (wprod w d).OppositeBonus (bonusEuler w d) := by
  refine ⟨bonusEuler_symm w d, fun p q => ?_⟩
  let s := fun i => (p.xy q).dot (d i).avg
  refine ⟨_, _, adm_central w h s, adm_central w h (-s), fd_central_neg w h s,
    pair_central_neg w s, le_of_eq ?_⟩
  rw [bonusEuler_sq, fd_central_avg w h, size_central_sq]
  refine congrArg (p.k q * ·) ?_
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  dsimp [s]
  ring

end Central

section Opposite

variable {K : Type*} [RankLat K] {D : Deg K (Form v)} {e b : Euler v}
variable {J : Type*} [Fintype J] {f : J → F K} {a c : Side v J}

theorem EIGood.cross_le_bonus (h : D.EIGood e) (hb : D.OppositeBonus b)
    (hf : ∀ j, D.Adm (f j)) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    D.cross (e+b) f a c ≤ (D.side f c).fd (D.side f a).opt :=
  h.le_of_direction hf ha hc (h.gain_bonus hb hf ha hc)

theorem EIGood.fd_lower_bonus (h : D.EIGood e) (hb : D.OppositeBonus b)
    (hf : ∀ j, D.Adm (f j)) (ha : 0 ≤ a) {Y : Form v} (hY : 0 ≤ Y) :
    e a.1 Y + b a.1 Y + ∑ j, a.2 j * Y.dot (D.fd (f j)) ≤
      Y.dot (D.fd (D.side f a).opt) := by
  have g := h.cross_le_bonus hb hf ha (c := (Y, 0)) ⟨hY, le_rfl⟩
  rw [cross_test_right, side_test, (h.adm_opt hf ha).fd_test] at g
  exact g

theorem EIGood.hasBonus (h : D.EIGood e) (hb : D.OppositeBonus b) :
    D.HasBonus e b := by
  intro J _ f hf a ha X Y hX hY
  exact h.fd_lower_bonus hb hf (a := (X, a)) ⟨hX, ha⟩ hY

end Opposite

variable {e : Euler v}

theorem hasBonus_wprod (h : ∀ i, (d i).EBase) (g : (wprod w d).EIGood e) :
    (wprod w d).HasBonus e (bonusEuler w d) :=
  g.hasBonus (oppositeBonus_wprod w h)

theorem ei_wprod_shift (h : ∀ i, (d i).EBase) (g : (wprod w d).EI e) (m : ι → Form v) :
    (wprod w (fun i => (d i).charge (indic ⊤) (m i))).EI (shiftEuler w d e m) := by
  classical
  let f (i : ι) : F (WProd L w) := central (Pi.single i 1)
  have move (i : ι) :
      (d i).charges (fun j => get (f j) i) m = (d i).charge (indic ⊤) (m i) := by
    refine Deg.ext (fun _ => .rfl) fun U => ?_
    rw [deg_charges, deg_charge, Finset.sum_eq_single i]
    · simp [f, get_central, pair_indic]
    · intro j _ hji
      simp [f, get_central, Ne.symm hji]
    · simp
  have orth : Pairwise fun i j => pair (f i) (f j) = 0 := by
    intro i j hij
    simp only [f, pair_central_central]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases he : k = i
    · subst k; simp [hij]
    · simp [he]
  have amount (i : ι) :
      (wprod w d).chargeEuler 0 (f i) (m i) = (w i).1 • (d i).shiftIncrement (m i) := by
    have hs : size (f i) ^ 2 = (w i).1 * total (L i) := by
      simp [f, size_central_sq, Pi.single_apply]
    have hd : (wprod w d).fd (f i) = ((w i).1 * total (L i)) • (d i).avg := by
      simp [f, fd_central_avg w h, Pi.single_apply]
    rw [chargeEuler_of_mass _ _ hs hd, zero_add, mul_smul]
    rfl
  have p := g.charges_safe (f := f) (m := m) (fun i => .of_central w h _ _)
  rw [wprod_charges, chargesEuler_orthogonal _ _ m orth] at p
  simp only [move, amount] at p
  exact p

end OAI.NumberTheory.BSD.RADCOM.Deg

/-! ## Grading -/

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.WProd Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L] {c : FChain L}
variable {d : Deg L (Form v)} {e : Euler v} {J : Type*} [Fintype J]

section Cat
variable {f : J → F c.Gr}

theorem side_grade (d : Deg L (Form v)) (c : FChain L) (g : J → F L) (a : Side v J) :
    (d.side g a).grade c = (d.grade c).side (fun j => c.gradeF (g j)) a := by
  rw [side, side, charges_grade, grade_test]

variable (hd : d.EBase) (hcat : ∀ j, c.CanCatF (f j))
include hd hcat

theorem cross_cat (e : Euler v) (a b : Side v J) :
    d.cross e (fun j => c.catF (f j)) a b = (d.grade c).cross e f a b := by
  simp_rw [cross_apply, hd.fd_cat (hcat _), (hcat _).pair_catF_catF (hcat _)]

/-- When charges concatenate, EI energy inequality on the grading
with RHS full energy and LHS objective at any concatenable flag. -/
theorem ineq_grade_cat (hi : d.Ineq e) (hc : d.ChainReg c)
    (hf : ∀ j, (d.grade c).FinReg (f j)) {x} (hx : c.CanCatF x)
    (hx' : (d.grade c).FinReg x)
    {a b z : Side v J} {k : ℝ} (hab : Compatible a b z k) :
    ((((d.grade c).side f a).obj x + (d.grade c).adjust e f a b z k : ℝ) : EReal) ≤
      ((d.grade c).side f (a+b)).energy := by
  let g j := c.catF (f j)
  have hg j : d.FinReg (g j) := hd.finReg_cat (hcat j) (hf j)
  have gr (u : Side v J) : (d.side g u).grade c = (d.grade c).side f u := by
    simp_rw [side_grade, g, (hcat _).gradeF_catF]
  have adj : d.adjust e g a b z k = (d.grade c).adjust e f a b z k := by
    rw [adjust, adjust, cross_cat hd hcat, cross_cat hd hcat]
  have fin : (d.side g a).FinReg (c.catF x) := hd.finReg_cat hx hx'
  have reg : (d.side g (a+b)).ChainReg c := ⟨hc.lo, hc.hi⟩
  rw [← adj, ← gr, ← gr, ← (hd.side g hab.left).obj_cat hx, EReal.coe_add]
  exact (add_le_add_left fin.obj_le_energy _).trans ((hi.any hg hab).trans
    ((hd.side g (add_nonneg hab.left hab.right)).energy_le_grade reg))

end Cat

theorem EBase.energy_side_of_obj_error (hd : d.EBase) {f : J → F L}
    {a b : Side v J} {r : ℝ} (C : ℝ)
    (h : ∀ (t : ℝ), 0 < t → ∀ x, d.FinReg x →
      (((d.side f a).obj x + (t*r - t^2*C) : ℝ) : EReal) ≤
        (d.side f (a + t • b)).energy) :
    (d.side f a).energy + (r : EReal) ≤ (d.side f (a+b)).energy := by
  have sub {x y : EReal} {z : ℝ} : x ≤ y - z ↔ x + z ≤ y :=
    EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))
  refine ereal_euler_of_error C fun t ht => ?_
  refine le_trans ?_ (hd.energy_side_convex f a (a+b)
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _))
  rw [show (1-t) • a + t • (a+b) = a + t • b by module, ← sub]
  refine energy_le_iff.mpr fun x hx => ?_
  rw [sub, ← EReal.coe_add]
  exact h t ht.1 x hx

section Scalar
variable {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, RankLat (K i)]
    (w : ι → {r : ℝ // 0 < r}) {D : ∀ i, Deg (K i) ℝ}
    (h : ∀ i, (D i).EBase)

theorem pair_central_smul (u : ι → ℝ) (s : ℝ) (x : F (WProd K w)) :
    pair x (central (s • u)) = s * pair x (central u) := by
  simp only [pair_central, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem size_sq_central_smul (u : ι → ℝ) (s : ℝ) :
    size (central (s • u) : F (WProd K w)) ^ 2 =
      s^2 * size (central u : F (WProd K w)) ^ 2 := by
  simp only [size_central_sq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fd_central_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [Preorder V]
    {G : ∀ i, Deg (K i) V} (hG : ∀ i, (G i).EBase)
    (u : ι → ℝ) (s : ℝ) :
    (wprod w G).fd (central (s • u)) = s • (wprod w G).fd (central u) := by
  simp only [fd_central w hG, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum, smul_comm s]

include h

/-- Change of origin by a central translation. -/
theorem offset_charge_central (u : ι → ℝ) (s : ℝ) :
    let d := wprod w D
    let H := (central u : F (WProd K w))
    let r : ℝ := s * d.fd H + s^2 * size H ^ 2 / 2
    (d.charge H s).energy = d.energy + (r : EReal) ∧
    ∀ x, d.FinReg x →
      (d.charge H s).obj (translate (s • u) x) = d.obj x + r := by
  dsimp only
  constructor
  · have eq : (wprod w D).charge (central u) s =
        (wprod w D).charge (central (s • u)) 1 := by
      refine Deg.ext (fun _ => .rfl) fun z => ?_
      rw [deg_charge, deg_charge, smul_eq_mul, smul_eq_mul,
        pair_comm, pair_comm (central _), pair_central_smul]
      ring
    rw [eq, energy_charge_central w h, size_sq_central_smul,
      fd_central_smul w h, smul_eq_mul]
  intro x hx
  have ad := (eBase_wprod w h).adm (hx.translate (s • u))
  rw [obj, obj, ad.fd_charge, hx.fd_translate h, size_translate_sq,
    size_sq_central_smul, fd_central_smul w h, pair_translate,
    pair_central_smul, pair_central_smul, pair_self,
    pair_comm (central u) x, smul_eq_mul, smul_eq_mul]
  ring

end Scalar

variable (hd : d.EBase) (hc : d.ChainReg c)

include hd hc in
theorem offset_side_grade (f : J → F c.Gr) {a : Side v J} (ha : 0 ≤ a)
    (u : c.ι → ℝ) (s : ℝ) :
    let D := (d.grade c).side f a
    let H := c.center u
    let r : ℝ := s * D.fd H + s^2 * size H ^ 2 / 2
    (D.charge H s).energy = D.energy + (r : EReal) ∧
    ∀ x, D.FinReg x →
      (D.charge H s).obj (translate (s • u) x) = D.obj x + r := by
  rw [grade, wprod_side]
  exact offset_charge_central _ (fun i => (hd.eBase_layerD hc i).side _ ha) u s

variable {τ : J → Type*} [∀ j, Fintype (τ j)]

theorem Expansion.reroute_linear {f : J → F L} {H : F L} {g : (Σ j, τ j) → F L}
    (r : d.Expansion f H g) (s t y : ℝ) (a b : Side v J) :
    r.reroute (s + y * t) (a + y • b) = r.reroute s a + y • r.reroute t b := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> simp [reroute, route, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem offset_arith (x r l m n s t y : ℝ) (z : EReal)
    (h : (((x + (s*l + s^2*n/2)) + y*(r + s*m + t*l + s*t*n) : ℝ) : EReal) ≤
      z + (((s+y*t)*(l+y*m) + (s+y*t)^2*n/2 : ℝ) : EReal)) :
    (((x + (y*r - y^2*(t*m+t^2*n/2))) : ℝ) : EReal) ≤ z := by
  let rhs := (s+y*t)*(l+y*m) + (s+y*t)^2*n/2
  have eq : (x + (s*l + s^2*n/2)) + y*(r + s*m + t*l + s*t*n) =
      (x + (y*r - y^2*(t*m+t^2*n/2))) + rhs := by dsimp [rhs]; ring
  rw [eq, EReal.coe_add] at h
  exact (EReal.addLECancellable_coe rhs).add_le_add_iff_right.mp h

variable {f : J → F c.Gr}
include hd hc

/-- Recovery of the graded EI inequality from an expansion into
concatenable charges and a central separating score. -/
theorem ineq_grade_expansion (hi : d.Ineq e)
    {u : c.ι → ℝ} (hu : StrictAnti u)
    {g : (Σ j, τ j) → F c.Gr} (hcat : ∀ i, c.CanCatF (g i))
    (hg : ∀ i, (d.grade c).FinReg (g i))
    (r : (d.grade c).Expansion f (c.center u) g)
    {a b z : Side v J} {k : ℝ} (hab : Compatible a b z k) :
    ((d.grade c).side f a).energy + ((d.grade c).adjust e f a b z k : EReal) ≤
      ((d.grade c).side f (a+b)).energy := by
  obtain ⟨t, ht⟩ := (r.eventually_compatible hab).exists
  let H := c.center u
  have fin := hd.finReg_center hc u
  have base := hd.eBase_grade hc
  have adm := base.adm fin
  have cats (i) : c.CanCatF (prepend H g i) := by
    cases i with
    | none => exact c.canCatF_center hu.antitone
    | some i => exact hcat i
  have fins (i) : (d.grade c).FinReg (prepend H g i) := by
    cases i with
    | none => exact fin
    | some i => exact hg i
  refine base.energy_side_of_obj_error
    (t * ((d.grade c).side f b).fd H + t^2 * size H ^ 2 / 2)
    (fun y hy x hx => ?_)
  obtain ⟨s,hs,hx'⟩ := (ht.and (c.eventually_canCatF_translate hx.simple.capped hu)).exists
  have p := ineq_grade_cat hd cats hi hc fins hx' (hx.grade_translate _)
    (hs.scale_right hy.le)
  have hy' : 0 ≤ a + y • b := add_nonneg hab.left (smul_nonneg hy.le hab.right)
  rw [adjust_scale_right _ _ _ _ _ _ _ hy.le, r.adjust_reroute adm,
    ← r.reroute_linear, r.side_reroute, r.side_reroute,
    (offset_side_grade hd hc f hab.left u s).2 x hx,
    (offset_side_grade hd hc f hy' u (s+y*t)).1,
    adm.fd_side_add, fd_side_smul] at p
  exact offset_arith _ _ _ _ _ _ _ _ _ p

theorem ineq_grade (hi : d.Ineq e) : (d.grade c).Ineq e := by
  intro J _ f hf a b z k hab
  obtain ⟨u, hu⟩ := c.exists_strictAnti
  obtain ⟨s, hs⟩ := (eventually_all.mpr fun j =>
    c.eventually_canCatF_translate (hf j).simple.capped hu).exists
  let g (i : Σ _ : J, Unit) := translate (s • u) (f i.1)
  refine ineq_grade_expansion hd hc hi hu (g := g) (fun i => hs i.1)
    (fun i => (hf i.1).grade_translate _) ?_ hab
  have fd : (d.grade c).fd (c.center (s • u)) = s • (d.grade c).fd (c.center u) :=
    fd_central_smul _ (hd.eBase_layerD hc) u s
  exact {
    c := fun _ => -s
    w := fun _ _ => 1
    nonneg := fun _ _ => zero_le_one
    fd_eq := by
      intro j
      simp only [g, one_smul, Fintype.sum_unique]
      rw [(hf j).fd_grade_translate hd hc, fd, neg_smul]
      abel
    pair_eq := by
      intro j x
      simp only [g, one_mul, Fintype.sum_unique]
      rw [pair_comm, pair_comm (translate _ _), pair_translate,
        pair_central_smul, pair_comm (c.center u)]
      unfold FChain.center
      ring
  }

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM.Energy

universe u

theorem gradedEI : GradedEI.{u} where
  grade hd hi hc := Deg.ineq_grade hd hc hi
  wprod w _ _ h := Deg.ei_wprod w h
  shift := Deg.ei_wprod_shift
  bonus := Deg.hasBonus_wprod

end OAI.NumberTheory.BSD.RADCOM.Energy
