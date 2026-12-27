module

import Mathlib.Algebra.Module.Submodule.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Spire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Inversion

/-!
# The special fibre: points and local expansions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special

open PowerSeries Grid
open scoped Classical

/-- At a sound place, we have a special fibre in the Spire sense. -/
structure Canopy (P : Pencil) (v : AbsPlace) extends Air v where
  sound : P.Sound v

namespace Canopy

variable {P : Pencil} {v : AbsPlace} (R : Canopy P v)
  {n m : ℕ} {s t : P.USec}

lemma exists_of (h : P.Sound v) : Nonempty (Canopy P v) :=
  (Air.exists_of h.nonarch).map fun a ↦ ⟨a,h⟩

def setoid : Setoid P.Point where
  r x y := P.chord v x y < 1
  iseqv := {
    refl x := by simp
    symm := fun h ↦ (R.sound.metric.chord_comm ..).trans_lt h
    trans := fun h g ↦ (R.sound.metric.ultra ..).trans_lt (max_lt h g)
  }

abbrev Point := Quotient R.setoid

def pt (x : P.Point) : R.Point := Quotient.mk _ x

instance : Nonempty R.Point := ⟨R.pt (Classical.arbitrary _)⟩

lemma same (x y : P.Point) :
    R.pt x = R.pt y ↔ P.chord v x y < 1 :=
      ⟨Quotient.exact, @Quotient.sound _ R.setoid x y⟩

/-- Specializing a divisor. -/
def specialize (D : P.Point →₀ ℕ) := D.mapDomain R.pt

lemma repr (c : R.Point) : R.pt c.out = c := Quotient.out_eq _

lemma spec_add (D E : P.Point →₀ ℕ) :
    R.specialize (D+E) = R.specialize D + R.specialize E :=
  Finsupp.mapDomain_add

lemma spec_mono : Monotone R.specialize := Finsupp.mapDomain_mono

lemma spec_at (D : P.Point →₀ ℕ) (x) :
    D x ≤ R.specialize D (R.pt x) := by
  have lo := R.spec_mono (Finsupp.single_le_iff.mpr (le_refl (D x))) (R.pt x)
  simpa only [specialize, Finsupp.mapDomain_single, Finsupp.single_eq_same] using lo

lemma spec_wt (D : P.Point →₀ ℕ) : wt (R.specialize D) = wt D := by
  induction D using peel_induction with
  | zero => simp [specialize]
  | add D x ih =>
    rw [R.spec_add, wt_add, wt_add, ih]
    simp [specialize]

lemma spec_pos {D : P.Point →₀ ℕ} {c}
    (h : R.specialize D c ≠ 0) : ∃ x ∈ D.support, R.pt x = c :=
  Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))

lemma spec_zero (s : P.USec) (x : P.Point) :
    R.specialize s.zeros (R.pt x) = nearCount v s x := by
  rw [specialize, Finsupp.mapDomain, Finsupp.sum_apply, nearCount]
  congr 1
  funext y i
  simp only [Finsupp.single_apply, show R.pt y = R.pt x ↔ _ from
    eq_comm.trans (R.same x y)]

abbrev disk := R.sound.disk

def localBranch (x : P.Point) : Branch v P :=
  ⟨(R.disk x).expansion, (R.disk x).mul, (R.disk x).integral⟩

/-- Expansion reduced coefficientwise. -/
def germ (n : ℕ) (x : P.Point) := R.echo (R.localBranch x) n

lemma order (hs : P.Primitive v n s) (x : P.Point) :
    (R.germ n x (R.shade n s)).order = R.specialize s.zeros (R.pt x) := by
  rw [germ, R.echo_shade _ hs.pure hs.wholeAt, R.spec_zero]
  change (R.series ((R.disk x).expansion n s)).order = _
  obtain ⟨unit,small⟩ := R.sound.near (R.disk x) hs
  rw [order_eq_nat, R.cf]
  exact ⟨(R.unit unit.le).mpr unit,
    fun i hi ↦ by rw [R.cf]; exact (R.vanishes (small i hi).le).mpr (small i hi)⟩

lemma constant (hs : P.At n s) (hw : P.WholeAt v s) (x : P.Point) :
    constantCoeff (R.germ n x (R.shade n s)) = R.red (P.nVal v n x s) := by
  rw [germ, R.echo_shade _ hs hw]
  change constantCoeff (R.series ((R.disk x).expansion n s)) = _
  rw [← coeff_zero_eq_constantCoeff_apply, R.cf, coeff_zero_eq_constantCoeff_apply,
    (R.disk x).constant]

lemma at_unit (hs : P.At n s) (hw : P.WholeAt v s) (x : P.Point)
    (hx : v.abs (P.nVal v n x s) = 1) : (R.germ n x (R.shade n s)).order = 0 := by
  rw [← not_ne_iff, order_ne_zero_iff_constCoeff_eq_zero, R.constant hs hw]
  exact (R.unit hx.le).mpr hx

lemma apart {c c' : R.Point} (h : c ≠ c') : P.chord v c'.out c.out = 1 := by
  refine (P.chord_le_one ..).antisymm (le_of_not_gt ?_)
  rwa [← R.same, R.repr, R.repr, eq_comm]

lemma lift_primitive {z : P.HMon n → R.k} (hz : z ≠ 0) :
    ∃ s : P.USec, P.Primitive v n s ∧ R.shade n s = z := by
  obtain ⟨s,hs,ws,rfl⟩ := R.lift z
  exact ⟨s,R.primitive hs ws hz,rfl⟩

def spire : Spire R.k P.HMon R.Point where
  d := P.deg
  g := seedGenus P
  pos := P.deg_pos
  base := seedBase P
  lower n := by
    have lo := P.card_hMon_lower n
    rw [add_mul, one_mul] at lo
    unfold seedGenus seedBase
    omega
  hilbert := hilbert P
  exp {n} c := R.germ n c.out
  mul := R.toAir.times
  exp_mul _ z w := R.echo_times _ z w
  zeros ne := by
    obtain ⟨s,hs,rfl⟩ := R.lift_primitive ne
    exact ⟨_, (R.spec_wt _).trans (hs.pure.zeros_sum hs.ne),
      fun c ↦ (R.order hs c.out).trans (by rw [R.repr])⟩
  pad c n := by
    obtain ⟨s,hs,hw,he⟩ := R.sound.metric.pad c.out n
    exact ⟨_, R.at_unit hs hw _ (by rw [he, map_one])⟩
  very := P.very
  tangent c := by
    let d := R.disk c.out
    refine ⟨R.shade _ d.T, ?_⟩
    rw [germ, R.echo_shade _ d.at_T d.whole_T]
    change (R.series (d.expansion _ d.T)).order = 1
    have eq : R.series X = X := by
      ext i; rw [R.cf, coeff_X, coeff_X]
      split
      · exact R.one
      · exact R.zero
    rw [d.expansion_T, eq, order_X]
  separate {c c'} ne := by
    obtain ⟨s,hs,hw,h0,hy⟩ := R.sound.metric.separate c'.out c.out
    refine ⟨_, R.at_unit hs hw _ (hy.trans (R.apart ne)), ?_⟩
    rw [Order.one_le_iff_ne_zero, order_ne_zero_iff_constCoeff_eq_zero,
      R.constant hs hw, (P.nVal_eq_zero ..).mpr h0, R.zero]

lemma z_shade (hs : P.Primitive v n s) :
    R.spire.z (R.shade n s) = R.specialize s.zeros := by
  ext c; rw [← _root_.ENat.natCast_inj, ← R.spire.order (R.shade_ne hs)]
  exact (R.order hs c.out).trans (by rw [R.repr])

lemma germ_order {z : P.HMon n → R.k} (ne : z ≠ 0) (x : P.Point) :
    (R.germ n x z).order = R.spire.z z (R.pt x) := by
  obtain ⟨s,hs,rfl⟩ := R.lift_primitive ne
  rw [R.order hs, R.z_shade hs]

lemma shade_mul (hs : P.At n s) (ws : P.WholeAt v s) (ht : P.At m t) (wt : P.WholeAt v t) :
    R.shade (n+m) (s*t) = R.spire.mul (R.shade n s) (R.shade m t) := by
  apply R.spire.exp_inj (Classical.arbitrary R.Point)
  rw [R.spire.exp_mul]
  exact R.echo_mul _ hs ws ht wt

/-! ### Interpolation through lifted points -/

open Module

variable {D : P.Point →₀ ℕ}

private abbrev Slots (D : P.Point →₀ ℕ) := (x : D.support) × Fin (D x)

private def restrict (n : ℕ) (D : P.Point →₀ ℕ) :
    (P.HMon n → Qbar) →ₗ[Qbar] (Slots D → Qbar) :=
  LinearMap.pi fun i ↦ (P.uJet i.1 i.2).comp (assemble P n)

private lemma vanishing {u : P.HMon n → Qbar} (hu : u ∈ (restrict n D).ker)
    (hne : assemble P n u ≠ 0) : D ≤ (assemble P n u).zeros := by
  intro x
  rw [← _root_.ENat.natCast_le_natCast, (pure_assemble u).zeros_eq hne, P.le_order_iff]
  intro j hj
  exact congrFun (LinearMap.mem_ker.mp hu)
    ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,j,hj⟩

private lemma low (n : ℕ) (D : P.Point →₀ ℕ) :
    Fintype.card (P.HMon n) ≤ wt D + finrank R.k (R.fiber (restrict n D).ker) := by
  rw [← finrank_pi Qbar, ← (restrict n D).finrank_range_add_finrank_ker]
  refine add_le_add ?_ (R.fiber_dim _)
  refine (Submodule.finrank_le _).trans ?_
  simp [Slots, Fintype.card_sigma, wt, Finsupp.sum, Finset.sum_attach]

private lemma from_fiber {z : P.HMon n → R.k} (hz : z ∈ R.fiber (restrict n D).ker)
    (ne : z ≠ 0) :
    ∃ s : P.USec, P.Primitive v n s ∧ R.shade n s = z ∧ D ≤ s.zeros := by
  obtain ⟨u,hu,iu,eu⟩ := hz
  have e : R.shade n (assemble P n u) = z := by rwa [Air.shade, row_assemble]
  have hs := R.primitive (pure_assemble u) (Air.whole_assemble iu) (e ▸ ne)
  exact ⟨_,hs,e,vanishing hu hs.ne⟩

lemma reduction_lift (h : wt D + 2*R.spire.g ≤ n*R.spire.d + 1)
    {z : P.HMon n → R.k} (hz : z ∈ R.spire.thru n (R.specialize D)) (ne : z ≠ 0) :
    ∃ s : P.USec, P.Primitive v n s ∧ R.shade n s = z ∧ D ≤ s.zeros := by
  suffices R.fiber (restrict n D).ker = R.spire.thru n (R.specialize D) from
    R.from_fiber (this.symm ▸ hz) ne
  apply Submodule.eq_of_le_of_finrank_le
  · intro u hu
    by_cases he : u = 0
    · rw [he]; exact Submodule.zero_mem _
    obtain ⟨s,hs,rfl,hd⟩ := R.from_fiber hu he
    rw [R.spire.mem_iff he, R.z_shade hs]
    exact R.spec_mono hd
  change R.spire.dim _ _ ≤ _
  have hi := R.spire.rr (n := n) (D := R.specialize D) (by rwa [R.spec_wt])
  rw [R.spec_wt] at hi
  have := R.low n D; have := R.spire.lower n
  omega

private lemma avoid (E : R.Point →₀ ℕ) (h : wt E + 2*R.spire.g ≤ n*R.spire.d)
    (T : Finset R.Point) :
    ∃ z ∈ R.spire.thru n E, z ≠ 0 ∧ ∀ c ∈ T, R.spire.z z c = E c := by
  let a := Classical.arbitrary R.Point
  let U := insert a T
  let V := R.spire.thru n E
  obtain ⟨z,g⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun c : U ↦ (R.spire.thru n (E + Finsupp.single c.val 1)).comap V.subtype) (by
      intro c eq
      obtain ⟨y,hy,he⟩ := R.spire.hits h c
      apply (R.spire.fail hy c).mpr he
      suffices (⟨y,hy⟩ : V) ∈
          (R.spire.thru n (E + Finsupp.single c.val 1)).comap V.subtype from this
      rw [eq]; trivial)
  have step (c) (hc : c ∈ U) := (R.spire.fail z.prop c).mp (g ⟨c,hc⟩)
  have ne : z.val ≠ 0 := by
    intro he
    simpa [he] using step a (Finset.mem_insert_self a T)
  exact ⟨z, z.prop, ne, fun c hc ↦ _root_.ENat.natCast_inj.mp
    ((R.spire.order ne c).symm.trans (step c (Finset.mem_insert_of_mem hc)))⟩

theorem interp : P.Interpolates v (2*R.spire.g) := by
  intro n T D incl hd
  change wt D + 2*R.spire.g ≤ n*R.spire.d at hd
  obtain ⟨z,hz,ne,good⟩ := R.avoid (R.specialize D) (by rwa [R.spec_wt]) (T.image R.pt)
  obtain ⟨s,hs,rfl,lo⟩ := R.reduction_lift (hd.trans (Nat.le_succ _)) hz ne
  rw [R.z_shade hs] at good
  obtain ⟨E,hE⟩ := exists_add_of_le lo
  have eq (x) (hx : x ∈ T) (y) (he : R.pt x = R.pt y) : s.zeros y = D y := by
    have g := good _ (Finset.mem_image_of_mem _ hx)
    rw [he, hE, R.spec_add, Finsupp.add_apply] at g
    have := R.spec_at E y
    rw [hE, Finsupp.add_apply]
    omega
  refine ⟨s,hs,fun x hx ↦ eq x hx x rfl, ?_⟩
  intro x hx y hy hny
  have sep : R.pt x ≠ R.pt y := by
    intro he
    apply hny
    exact incl (Finsupp.mem_support_iff.mpr
      ((eq x hx y he) ▸ Finsupp.mem_support_iff.mp hy))
  have one : P.chord v x y = 1 :=
    (P.chord_le_one ..).antisymm (le_of_not_gt (mt (R.same x y).mpr sep))
  rw [chord, _root_.ite_eq_right (ne_of_mem_of_not_mem hx hny), Real.exp_eq_one_iff,
      neg_eq_zero] at one
  exact one

/-! ### Bézout -/

private lemma two (hs : P.Primitive v n s) (ht : P.Primitive v n t)
    (sep : P.SeparateRed v s.zeros.support t.zeros.support)
    (hm : n*R.spire.d + 2*R.spire.g ≤ m*R.spire.d + 1)
    (z : P.HMon (n+m) → R.k) :
    ∃ a b : P.USec, P.At m a ∧ P.At m b ∧ P.WholeAt v a ∧ P.WholeAt v b ∧
      R.shade (n+m) (s*a + t*b) = z := by
  obtain ⟨u,w,rfl⟩ := R.spire.pair (R.shade_ne hs) (R.shade_ne ht) (by
    rw [R.z_shade hs, R.z_shade ht]
    intro c
    by_contra! h
    obtain ⟨x,hx,ex⟩ := R.spec_pos h.1
    obtain ⟨y,hy,ey⟩ := R.spec_pos h.2
    have near := (R.same x y).mp (ex.trans ey.symm)
    obtain ⟨ne,h0⟩ := sep x hx y hy
    simp [chord, ne, h0] at near) hm z
  obtain ⟨a,ha,wa,rfl⟩ := R.lift u
  obtain ⟨b,hb,wb,rfl⟩ := R.lift w
  refine ⟨a,b,ha,hb,wa,wb,?_⟩
  rw [R.shade_add (hs.wholeAt.mul R.nonarch wa) (ht.wholeAt.mul R.nonarch wb),
    R.shade_mul hs.pure hs.wholeAt ha wa,
    R.shade_mul ht.pure ht.wholeAt hb wb]

include R in
theorem bezout : P.Bezout v := by
  intro n s t hs ht sep
  filter_upwards [Filter.eventually_ge_atTop (n + (n*R.spire.d + 2*R.spire.g))]
    with k hk f hf wf
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
  have hm : n*R.spire.d + 2*R.spire.g ≤ m*R.spire.d + 1 := by
    have := Nat.le_mul_of_pos_right m R.spire.pos
    omega
  let Good (x : P.HMon (n+m) → Qbar) :=
    ∃ a b : P.USec, assemble P (n+m) x = s*a + t*b ∧
      P.At m a ∧ P.At m b ∧ P.WholeAt v a ∧ P.WholeAt v b
  suffices Good (row P (n+m) f) by
    rw [Nat.add_sub_cancel_left]
    unfold Good at this; rwa [assemble_row hf] at this
  apply R.fill Good
  · rintro x y ⟨a,b,e,ha,hb,wa,wb⟩ ⟨c,d,e',hc,hd,wc,wd⟩
    refine ⟨a+c,b+d,?_,ha.add hc,hb.add hd,wa.add R.nonarch wc, wb.add R.nonarch wd⟩
    rw [map_add,e,e',mul_add,mul_add]
    abel
  · rintro x c ⟨a,b,e,ha,hb,wa,wb⟩ hc
    refine ⟨c • a,c • b,?_,ha.smul _,hb.smul _,wa.smul hc,wb.smul hc⟩
    rw [map_smul,e,smul_add,mul_smul_comm,mul_smul_comm]
  · intro z
    obtain ⟨a,b,ha,hb,wa,wb,e⟩ := R.two hs ht sep hm z
    have ws := hs.wholeAt.mul R.nonarch wa
    have wt := ht.wholeAt.mul R.nonarch wb
    exact ⟨_, Air.row_int (ws.add R.nonarch wt) _,
      ⟨a,b,assemble_row ((At.times hs.pure ha).add (At.times ht.pure hb)),ha,hb,wa,wb⟩, e⟩
  · exact Air.row_int wf _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Canopy
