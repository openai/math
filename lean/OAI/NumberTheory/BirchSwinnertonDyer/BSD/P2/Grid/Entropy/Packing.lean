module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Conic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Mission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Compression
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal
namespace BSD.P2.Grid.Entropy
open Probe RAb SharedCat

open Radiant
open scoped Rate
open Filter Topology

variable {Q : Probe.{0}} {s : Radiant Q} {S : Type*}

open Conic
variable {c : Conic s S} {I O : Type} [Fintype I] [Fintype O] [LinearOrder O]

namespace Mission

variable (m : Mission c I O)

def towerSlot (i : I) := c.slot m.J 0 (m.A i)

def input : (pi (fun _ : I ↦ s.X.prod (s.X.prod s.X))).Part :=
  Part.pi (fun i ↦ (m.towerSlot i).part.prod
    ((s.piece (m.root i) c.V).part.prod (s.piece m.L c.V).part))

def Trial (U : Q.C) := {z // m.input.has (U := U) z}

namespace Trial

variable {m} {U W : Q.C} (z : m.Trial U) (f : W ⟶ U)

def res : m.Trial W := ⟨_,m.input.res f z.2⟩

def tower (i) := (z.1 i).1
def u (i) := (z.1 i).2.1
def v (i) := (z.1 i).2.2

section
omit [Fintype O]

lemma mem (i) : (m.towerSlot i).part (z.tower i) ∧
    (s.piece (m.root i) c.V).part (z.u i) ∧
    (s.piece m.L c.V).part (z.v i) := by
  have h := z.2
  simp only [input,Part.pi_apply,Part.prod_apply] at h
  exact h i

def seed := ∑ i, z.u i

lemma proj_u (i) : s.Here (m.root i) (z.u i) ∧ c.V.part (z.u i) := by
  exact piece_mem.mp (z.mem i).2.1

lemma low (i) : s.Below 1 (z.v i) :=
  (piece_mem.mp (z.mem i).2.2).1.below

lemma seed_mem : (s.piece m.tiny c.V).part z.seed :=
  ((s.piece m.tiny c.V).isGroup_part.subgroup U).sum_mem fun i _ ↦
    piece_mem.mpr ⟨(z.proj_u i).1.mono (m.small i),(z.proj_u i).2⟩

lemma tower_mem (i) : (c.slot m.J 0 (m.A i)).part (z.tower i) := by
  exact (z.mem i).1

def M : c.Stage m.total U :=
  ⟨z.seed,part_mono (inf_le_inf_right _ (s.region_mono m.tiny_le)) z.seed_mem⟩

def x (i : I) : c.Stage m.total U :=
  ⟨z.tower i + z.v i,
   (s.piece ..).isGroup_part.add
     (part_mono (inf_le_inf (s.region_mono (m.j.trans m.octave_le)) joint_base) (z.tower_mem i))
     (part_mono (inf_le_inf_right _ (s.region_mono m.L_le)) (z.mem i).2.2)⟩

lemma M_res : Stage.res f z.M = (z.res f).M :=
  Stage.ext _ _ (map_sum (s.restrict f) z.u _)

lemma x_res (i) : Stage.res f (z.x i) = (z.res f).x i := by
  apply Stage.ext
  exact (s.restrict f).map_add (z.tower i) (z.v i)

def error (i) := z.x i * z.x i - z.M * z.x i

lemma product_mem (w y : c.Stage m.total U) :
    (s.piece ((2:Rate) • m.L) c.V).part (w*y).val := by
  refine piece_mem.mpr ⟨⟨?_,?_⟩,(w*y).inV⟩
  · have l : ((2:Rate) • m.L).lo = m.total.lo + m.total.lo := by
      rw [Span.lo_smul, Rate.two, two_mul]; rfl
    rw [l,Stage.val_mul]
    exact Above.low (s.above_mul w.here.above y.here.above) _
  · have r : ((2:Rate) • m.L).hi = m.total.hi := by
      rw [Span.hi_smul, Rate.two]; exact mul_one _
    rw [r]; exact (w*y).here.below

lemma error_mem (i) : (s.piece ((2:Rate) • m.L) c.V).part (z.error i).val :=
  (s.piece ..).isGroup_part.sub (product_mem _ _) (product_mem _ _)

lemma error_map (i) : Stage.res f (z.error i) = (z.res f).error i := by
  simp [error,x_res,M_res]

def Sol := ∀ i, z.x i * z.x i = z.M * z.x i

lemma sol_iff : z.Sol ↔ ∀ i, (z.error i).val = 0 :=
  ⟨fun h i ↦ by rw [error,h i,sub_self]; rfl,
   fun h i ↦ sub_eq_zero.mp (Stage.ext (z.error i) 0 (h i))⟩

lemma Sol.res {z : m.Trial U} (h : z.Sol) : (z.res f).Sol := by
  intro i
  rw [← x_res,← map_mul,h i,map_mul,M_res]

def game (h : z.Sol) : Cube I (c.Stage m.total U) := ⟨z.M,z.x,h⟩

lemma valid (h : z.Sol) : m.Valid (z.game h) where
  mask e := part_mono (m.cheap e) z.seed_mem
  high i e he := by
    obtain ⟨sup,_,pin⟩ := c.slot_mem.mp (z.tower_mem i)
    change (c.level e 0).part (_ + _ - s.low 1 (z.tower i + z.v i))
    simp [(sup.above.mono (show 1 ≤ _ from m.j.1)).eq,(z.low i).eq,pin e he]

def signal (h : z.Sol) (o) := (m.out (z.game h) o).high

lemma signal_map (h : z.Sol) (o) :
    (z.res f).signal (h.res f) o = s.X.res f (z.signal h o) := by
  rw [signal, signal, ← Stage.high_res,out,out]
  rw [(z.game h).natural ((z.res f).game (h.res f)) _ (z.M_res f) (z.x_res f)]

lemma margin (i) (dec : s.Below 1 (power z.M m.p * z.x i).val) :
    power z.seed m.p * z.tower i = 0 := by
  let a := power z.seed m.p
  have ha : s.Here (steps m.p • m.tiny) a :=
    (piece_mem.mp z.seed_mem).1.power m.p_pos
  have hv : s.Below m.J.lo (a * z.v i) :=
    Below.mono (s.below_mul ha.below (z.low i)) m.shift_lo
  have ht := ha.mul (c.slot_mem.mp (z.tower_mem i)).1
  have hub : m.J.lo ≤ m.total.hi := m.J.valid.trans m.j.2
  rw [Stage.val_mul,Stage.val_power _ _ m.p_pos,s.low_cancel] at dec
  change s.Below 1 (s.low m.total.hi (a*(z.tower i + z.v i))) at dec
  have hv' := (hv.mono hub).eq
  have ht' : s.Below m.total.hi (a*z.tower i) := ht.below.mono m.shift_hi
  rw [mul_add,(s.low _).app_add,ht'.eq,hv'] at dec
  have hi : s.Above m.J.lo (a*z.tower i) :=
    ht.above.mono (by rw [Span.lo_add]; exact le_add_of_nonneg_left (Span.pos _).le)
  have e := (dec.mono m.j.1).eq
  rw [(s.low _).app_add,hi.eq,hv.eq] at e
  exact (add_right_cancel e).symm

lemma u_zero (seed : z.seed = 0) (i) : z.u i = 0 := by
  have kill (j : I) (ne : i ≠ j) : s.cut (m.root i) (z.u j) = 0 := by
    let R := m.root j
    have w : s.Here R (s.cut (m.root i) (z.u j)) :=
      region_mem.mp ((s.radial_region R).cut _ (region_mem.mpr (z.proj_u j).1))
    rcases m.separates ne with h|h
    · exact (s.here_cut ..).zero w h
    · exact w.zero (s.here_cut ..) h
  have e := congrArg (fun x ↦ s.cut (m.root i) x) seed
  simp [Trial.seed] at e
  rw [Finset.sum_eq_single i (fun j _ ne ↦ kill j ne.symm) (by simp),
    (z.proj_u i).1.eq] at e
  exact e

def diff (i) := power (z.u i) (m.k i) - z.tower i

def Root := ∀ i, z.diff i = 0

lemma diff_mem (i) : (s.piece m.J c.V).part (z.diff i) := by
  apply (s.piece ..).isGroup_part.sub
  · rw [← m.dil i]
    exact c.whole_power (z.mem i).2.1 (m.pos i)
  · obtain ⟨a,b,_⟩ := c.slot_mem.mp (z.tower_mem i)
    exact piece_mem.mpr ⟨a,b⟩

lemma diff_res (i) : (z.res f).diff i = s.X.res f (z.diff i) := by
  rw [diff,diff,s.X.res_sub,res_power]; rfl

lemma Root.res {z : m.Trial U} (h : z.Root) : (z.res f).Root := by
  intro i
  rw [diff_res, h i, s.X.res_zero]

lemma tower_zero (r : z.Root) (seed : z.seed = 0) (i) : z.tower i = 0 := by
  rw [← sub_eq_zero.mp (r i), z.u_zero seed]
  suffices ∀ n : ℕ, power (0 : s.X U) n = 0 from this _
  rintro (_|_|_) <;> simp [power]

lemma v_zero (r : z.Root) (seed : z.seed = 0) (h : z.Sol) (i) : z.v i = 0 := by
  have tt := z.tower_zero r seed i
  have e := congrArg Stage.val (h i)
  rw [Stage.val_mul,Stage.val_mul] at e
  change s.low m.total.hi ((z.tower i+z.v i)*(z.tower i+z.v i)) =
      s.low _ (z.seed*_) at e
  have b : s.Below m.total.hi (z.v i * z.v i) := by
    rw [show m.total.hi = 1+1 by simp [total]; norm_num]
    exact s.below_mul (z.low i) (z.low i)
  exact s.square (by simpa [tt,seed,b.eq] using e)

def cost := (0 : (pi (fun _ : I ↦ s.X.prod (s.X.prod s.X))).Part).cost z.1

lemma charge {Y : Q.RAb} {D : Y.Part} {y : Y U} {r : ℝ≥0∞} (hy : D y)
    (rest : ∀ {W} (f : W ⟶ U), Y.res f y = 0 → (z.res f).cost ≤ r) :
    z.cost ≤ h D 0 + r := by
  refine le_trans ?_ (add_le_add (cost_le_h _ hy) le_rfl)
  apply cost_bind
  intro W f e
  refine le_trans ?_ (rest f e)
  apply cost_mono
  intro V g h
  simpa using! h

lemma charge_all {D : Subobject s.X} (y : I → s.X U) {r : ℝ≥0∞} (hy : ∀ i, D.part (y i))
    (rest : ∀ {W} (f : W ⟶ U), (∀ i, s.X.res f (y i) = 0) → (z.res f).cost ≤ r) :
    z.cost ≤ (∑ _ : I, esize D) + r := by
  have hit : Part.pi (fun _ : I ↦ D.part) y := by
    rw [Part.pi_apply]; exact hy
  simp_rw [esize_eq, ← h_pi_finite, Part.pi_zero]
  exact z.charge hit (fun f e ↦ rest f (congrFun e))

variable [Length.Complete (LengthInf.Fin Q.RAb)]

lemma finish (r : z.Root) (h : z.Sol) (done : ∀ o, z.signal h o = 0) :
    z.cost = 0 := by
  have e i := z.margin i ((z.valid h).decoded done i)
  have kill i : z.seed * z.u i = 0 := by
    have a := power_mul_eq_zero (fun _ ↦ s.square) m.p_pos (e i)
    rw [← sub_eq_zero.mp (r i)] at a
    rw [mul_comm]
    exact power_mul_eq_zero (fun _ ↦ s.square) (m.pos i) ((mul_comm ..).trans a)
  have seed : z.seed = 0 := by
    apply s.square
    change z.seed * ∑ i, z.u i = _
    rw [Finset.mul_sum]; simp [kill]
  have van : z.1 = 0 := funext fun i ↦ Prod.ext (z.tower_zero r seed i)
    (Prod.ext (z.u_zero seed i) (z.v_zero r seed h i))
  rw [cost,van]
  simp

lemma finish_some (r : z.Root) (h : z.Sol) (R : Finset O)
    (done : ∀ o, o ∉ R → z.signal h o = 0) :
    z.cost ≤ ∑ o ∈ R, esize (c.slot octave m.t (m.B o)) := by
  induction R using Finset.induction_on_min generalizing U with
  | empty =>
    rw [z.finish r h (fun o ↦ done o (by simp)),Finset.sum_empty]
  | insert o R least ih =>
    have prev j (l : j < o) : z.signal h j = 0 :=
      done j (by simp [l.ne]; exact fun g ↦ l.not_gt (least _ g))
    have hit : (c.slot octave m.t (m.B o)).part (z.signal h o) :=
      (z.valid h).target o prev
    rw [Finset.sum_insert (fun g ↦ lt_irrefl _ (least o g)),esize_eq]
    refine z.charge hit (fun f e ↦ ih _ (r.res f) (h.res f) ?_)
    intro j hj
    rw [signal_map]
    obtain rfl|ne := eq_or_ne j o
    · exact e
    · rw [done j (by simp [ne,hj])]
      simp

end

variable [Length.Complete (LengthInf.Fin Q.RAb)]

lemma boolean_bound (r : z.Root) :
    z.cost ≤ (∑ _ : I, esize (s.piece ((2:Rate) • m.L) c.V)) +
      ∑ o, esize (c.slot octave m.t (m.B o)) := by
  refine z.charge_all (fun i ↦ (z.error i).val) z.error_mem ?_
  intro W f e
  apply (z.res f).finish_some (r.res f) _ _ (by simp)
  rw [sol_iff]
  intro i
  rw [← error_map]
  exact e i

lemma bound :
    z.cost ≤ (∑ _ : I, esize (s.piece m.J c.V)) +
      ((∑ _ : I, esize (s.piece ((2:Rate) • m.L) c.V)) +
       ∑ o, esize (c.slot octave m.t (m.B o))) := by
  exact z.charge_all z.diff z.diff_mem (fun f h ↦
    (z.res f).boolean_bound (fun i ↦ by rw [diff_res,h]))

end Trial

variable [Length.Complete (LengthInf.Fin Q.RAb)]

lemma paid :
    ∑ i, c.weight m.J 0 (m.A i) ≤ ∑ o, c.weight octave m.t (m.B o) := by
  have mass : h m.input 0 =
      ∑ i, (esize (m.towerSlot i) +
            (esize (s.piece (m.root i) c.V) + esize (s.piece m.L c.V))) := by
    unfold input
    simp_rw [esize_eq, ← h_prod]
    rw [← h_pi_finite]
    simp
  have bound : h m.input 0 ≤
      (∑ _ : I, esize (s.piece m.J c.V)) +
      ((∑ _ : I, esize (s.piece ((2:Rate) • m.L) c.V)) +
       ∑ o, esize (c.slot octave m.t (m.B o))) :=
    h_le fun _ _ hx ↦ Trial.bound ⟨_,hx⟩
  have keep (q : Rate) (I) : esize (s.piece (q • I) c.V) = esize (s.piece I c.V) := by
    rw [← ofReal_rsize (c.finite _),← ofReal_rsize (c.finite I), c.total_scale]
  have roots (i) : esize (s.piece (m.root i) c.V) = esize (s.piece m.J c.V) := by
    rw [← m.dil i, keep]
  rw [mass, keep] at bound
  simp_rw [roots, Finset.sum_add_distrib] at bound
  rw [add_comm, add_assoc] at bound
  have fin (J) : (∑ _ : I, esize (s.piece J c.V)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun _ _ ↦ c.finite _)
  rw [ENNReal.add_le_add_iff_left (fin _), ENNReal.add_le_add_iff_left (fin _)] at bound
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ c.weight_nonneg ..)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ c.weight_nonneg ..),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ c.weight_nonneg ..)]
  simp_rw [weight,ofReal_rsize (c.finite_slot _ _ _)]
  exact bound

end Mission

public theorem Conic.entropy (c : Conic s S) [Length.Complete (LengthInf.Fin Q.RAb)] (I : Span) :
    EntropyIneq (c.weight I 0) := by
  apply compression.upgrade
  refine c.bits_span ?_ I
  intro _ _ _ _ _ A B code
  apply c.pay
  intro J lo hi t nt
  obtain ⟨m,a,b,j,u⟩ := Mission.exists_mission c code lo hi nt
  rw [← a,← b,← j,← u]
  exact m.paid

end BSD.P2.Grid.Entropy

end OAI.NumberTheory.BirchSwinnertonDyer
