module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Rel

/-!
# Axis bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.MeasureTheory TimeGroup Set Pump Surface

structure Pool (μ : Mission) where
  s : Finset Nat.Primes
  populated : s.Nonempty
  split (p) : p ∈ s → p ∈ μ.C.split

variable {μ : Mission} {k : ℕ}

instance (u : Pool μ) : Nonempty u.s := u.populated.to_subtype

def Pool.total (u : Pool μ) := ∑ p ∈ u.s, logPrime p

lemma Pool.total_pos (u : Pool μ) : 0 < u.total :=
  Finset.sum_pos (fun p _ => logPrime_pos p) u.populated

lemma Pool.good (u : Pool μ) (p : u.s) : p.val ∈ μ.C.good := (u.split _ p.2).1

lemma Pool.total_eq (u : Pool μ) : u.total = ∑ p : u.s, logPrime p := by
  exact (Finset.sum_attach u.s logPrime).symm

structure Pole (μ : Mission) (k : ℕ) where
  i : Bool
  u : Pool μ
  b : ℝ
  pos : 0 < b

abbrev PhaseAt (μ : Mission) (k) := Phase (μ.C.G k)

lemma flag_meas (μ : Mission) (k) {p} (h : p ∈ μ.C.good) :
    Measurable[(μ.B k).m p] (μ.C.flag k (p := p)) :=
  measurable_const.prodMk ((μ.B k).frob_meas _ h)

abbrev sector {p} (μ : Mission) (z : PhaseAt μ k p) := shoot μ (μ.C.flag k z)

lemma Mask_sum {I α : Type} {m : MeasurableSpace α} (s : Finset I) (f : I → Mask m)
    (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on <;> simp_all

namespace Pole
open scoped Classical
variable (a : Pole μ k)

abbrev Cell := a.u.s × Code μ k

def mask (p : a.u.s) (d : Code μ k) : Mask ((μ.B k).m p) :=
  Mask.piece ((flag_meas μ k (a.u.good p)) (shoot_meas μ d)) a.b

def single (c : a.Cell) := (μ.B k).prime _ (a.mask c.1 c.2)

abbrev band := install a.i (fun c => (μ.B k).axis a.i (a.single c))

def all := ∑ p : a.u.s, (μ.B k).prime p (Mask.const a.b)

lemma read (p d z) :
    a.mask p d z = if sector μ z = d then a.b else 0 := by
  rw [mask, Mask.coe_piece,indicator_apply]
  exact if_congr Iff.rfl rfl rfl

lemma nn (p d) : 0 ≤ a.mask p d := Mask.nonneg_iff.mpr fun z => by
  rw [a.read]; split; exact a.pos.le; exact le_rfl

lemma sum (p) : ∑ d, a.mask p d = Mask.const a.b := Mask.ext fun z => by
  simp [Mask_sum,read]

lemma D : a.band.D = (μ.B k).axis a.i a.all := by
  change ∑ c, (μ.B k).axis a.i (a.single c) = _
  rw [← map_sum, Fintype.sum_prod_type]
  simp only [single, ← map_sum (μ.B k |>.prime _), a.sum]
  rfl

lemma depth_all (p : a.u.s) : (μ.B k).depth p a.all = Mask.const a.b := by
  rw [all,map_sum,Fintype.sum_eq_single p,depth_prime]
  exact fun q n => depth_prime_ne _ (fun e => n (Subtype.ext e.symm)) _

lemma single_nn (c) : 0 ≤ a.single c :=
  ((μ.B k).prime _).nonneg (a.nn _ _)

lemma depth_single (c) (p) (z : PhaseAt μ k p) :
    (μ.B k).depth p (a.single c) z =
      if p = c.1.val ∧ sector μ z = c.2 then a.b else 0 := by
  by_cases e : p = c.1.val
  · subst p; rw [single,depth_prime,read]; simp
  · simp [single,depth_prime_ne _ e,e]

lemma overlap {c c'} (n : c ≠ c') : a.single c ⊓ a.single c' = 0 := by
  refine (μ.B k).axis_ext fun p => Mask.ext fun z => ?_
  rw [map_inf,map_zero,Mask.inf_apply, Mask.zero_apply,a.depth_single,a.depth_single]
  split <;> split
  · rename_i h h'
    exact (n (Prod.ext (Subtype.ext (h.1.symm.trans h'.1)) (h.2.symm.trans h'.2))).elim
  · exact min_eq_right a.pos.le
  · exact min_eq_left a.pos.le
  · simp

def T := a.b * a.u.total

lemma T_pos : 0 < a.T := mul_pos a.pos a.u.total_pos

lemma mass : (μ.B k).mass a.all = a.T := by
  rw [all,map_sum, T, Pool.total_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]

lemma cost : a.band.T = a.T := by
  rw [Band.T,a.D,deg_axis,a.mass]
  change Section.wp a.i a.T 0 a.i = a.T
  simp

lemma leak : a.band.leak = 0 := by
  rw [Band.leak,a.D,deg_axis]
  change Section.wp a.i _ 0 (!a.i) = 0
  simp

lemma good : a.band.Good :=
  install_good _ _ (fun c => .axis _ (a.u.good c.1) (a.nn _ _))
    (fun _ _ n => by rw [← map_inf,a.overlap n,map_zero])
    (a.T_pos.trans_eq a.cost.symm)

lemma energy : a.band.energy = 0 := by
  rw [Band.energy,a.D]
  change _ + ∑ c, ‖(μ.B k).cls ((μ.B k).axis a.i (a.single c))‖^2 = 0
  simp [cls_eq]

lemma hot (s : Scale) (h : s 10000 ≤ a.T) : a.band.Hot s a.i :=
  ⟨a.good,rfl,h.trans_eq a.cost.symm,
    a.leak.trans_le (s.pos _).le,
    a.energy.trans_le (mul_pos a.good.pos (s.pos _)).le⟩

lemma apart {b : Arc μ k} (h : b.Framed) : b.band.D ⊓ a.band.D = 0 := by
  have nn : 0 ≤ a.band.D := Finset.sum_nonneg fun c _ => (a.good.slot c).nonneg
  apply (μ.B k).extDiv
  · rw [map_inf,h.D,a.D,age_rel,age_axis,map_zero]
    exact inf_eq_right.mpr (h.nn _)
  · intro i
    rw [map_inf,h.D,side_rel,map_zero]
    exact inf_eq_left.mpr (((μ.B k).side i).nonneg nn)

lemma cross (b : Band (μ.B k)) (e : b.i = !a.i) :
    (μ.B k).cross b.D a.band.D = b.T * a.band.T := by
  rw [cross_eq,a.cost,a.D,deg_axis,a.mass,Band.T,e,cls_eq (μ.B k) ((μ.B k).axis _ _),
    age_axis,map_zero,inner_zero_right]
  cases a.i <;> simp [Section.wp]

end Pole

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
