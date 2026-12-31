module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Run
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Ready
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Equation
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# Passing to the limit in trials
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Run

open Filter

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    (s : Run ι C T)

@[expose] def pre : PreSolution s.R C T s.D.s.index where
  d := s.q fun i => (s.t i).d
  shift := 0
  cut := s.cut
  above := s.above
  below := s.below
  box := s.box
  atom a := s.q fun i => s.O.M.actor a * (s.t i).d
  var v := s.q fun i => (s.t i).x v

theorem rep_d : s.P.Rep s.pre.d (fun i => (s.t i).d) := Photo.rep_id _

theorem rep_atom (a) : s.P.Rep (s.pre.atom a) (fun i => s.O.M.actor a * (s.t i).d) :=
  Photo.rep_id _

theorem rep_var (v) : s.P.Rep (s.pre.var v) (fun i => (s.t i).x v) := Photo.rep_id _

theorem rep_num (t k) : s.P.Rep (s.pre.d^k * s.pre.numer t)
    (fun i => num s.O.M (s.t i).d (s.t i).x t k) :=
  (s.rep_d.pow k).mul (Photo.numer_term s.rep_atom (fun b _ _ r => s.cut_rep r b)
    s.rep_var s.rep_d t)

theorem equation (w) (hw : w ∈ s.E) :
    Word.numer s.pre.d s.pre.atom w = 0 := by
  let f a := s.q fun _ => s.O.M.actor a
  have e : w.eval f = 0 :=
    ((Photo.eval_word (atom := f) (atoms := fun _ => s.O.M.actor) (fun _ => Photo.rep_id _) w).eq
      s.P.zero).mpr (Eventually.of_forall fun _ => s.O.valid.solves w hw)
  rw [← RingHom.id_apply (Word.numer ..), Homog.cleared _ _ _ f, e, mul_zero]
  · exact fun x => mul_comm _ _
  · intro t _
    change s.q _ = s.q _ * s.q _
    rw [mul_comm,← map_mul]; rfl

theorem d_lo : s.pre.d ∈ s.below 0 := by
  rw [s.mem_below s.rep_d]
  intro c pos
  filter_upwards [s.sq_le c pos] with i h
  rw [zero_add]
  exact (s.t i).low.mono h

theorem d_pow {k} (hk : 0 < k) : s.pre.d^k ∈ s.below 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k with
  | zero => rw [pow_one]; exact s.d_lo
  | succ k ih => rw [pow_succ]; simpa using s.below_mul ih s.d_lo

theorem atom_lo (a) : s.pre.atom a ∈ s.below 0 := by
  rw [s.mem_below (s.rep_atom a)]
  exact fun c pos => ((s.mem_below s.rep_d).mp s.d_lo c pos).mono fun _ hi =>
    (s.O.valid.static a _ _).trans (congrArg (_ * ·) hi.eq)

theorem d_box : s.pre.d ∈ s.box 0 := by
  rw [← map_zero s.F.j]
  exact s.box_plain s.rep_d _ fun i => ⟨(s.t i).d_pos, by simpa using (s.t i).cheap⟩

theorem atom_box (a) : s.pre.atom a ∈ s.box (s.charge a + 0) := by
  rw [s.mem_box (s.rep_atom a)]
  intro c pos
  filter_upwards [(s.mem_box s.rep_d).mp s.d_box c pos] with i h
  rw [add_assoc]
  exact s.up.shift a h

theorem gaps {b} (hb : 0 < b) (t k) :
    ∀ᶠ i in s.l, EmptyGap s.B.toSpectrum b (s.t i).u
      (num s.O.M (s.t i).d (s.t i).x t k) :=
  (s.demand ⟨t,k,b,hb⟩).mono fun i => (s.t i).gap _

theorem clear {b} (hb : 0 < b) (t k) :
    s.cut b (s.pre.d^k * s.pre.numer t) = s.pre.d^k * s.cut b (s.pre.numer t) := by
  rcases k.eq_zero_or_pos with rfl|hk
  · rw [pow_zero,one_mul,one_mul]
  have rn := s.rep_num t 0
  rw [pow_zero,one_mul] at rn
  have rp := s.rep_d.pow k
  rw [(s.cut_rep (rp.mul rn) b).eq (rp.mul (s.cut_rep rn b))]
  filter_upwards [s.bound rp (s.d_pow hk), s.gaps hb t 0] with i h g
  rw [zero_add] at h
  exact g.clear (s.t i).pos h

theorem on_lo {b} (hb : 0 < b) (t k) (h : s.pre.d^k * s.pre.numer t ∈ s.below b) :
    s.cut b (s.pre.d^k * s.pre.numer t) = s.pre.d^k * s.pre.numer t := by
  rw [(s.cut_rep (s.rep_num t k) b).eq (s.rep_num t k)]
  filter_upwards [s.bound (s.rep_num t k) h, s.gaps hb t k] with i h g
  exact (g.eq (s.t i).pos).trans h.eq

theorem valid [IsOrderedAddMonoid C] : s.pre.Valid s.charge s.E where
  sq := s.sq
  above_zero := s.above_zero
  above_anti := fun _ => s.above_anti
  below_mono := fun _ => s.below_mono
  box_mono := s.box_mono
  box_inter := s.box_inter
  above_mul := fun _ _ => s.above_mul
  below_mul := fun _ _ => s.below_mul
  box_mul := s.box_mul
  cut_nonpos := s.cut_nonpos
  cut_lo := fun _ => s.cut_lo
  cut_hi := fun _ => s.cut_hi
  cut_box := fun b _ _ => s.cut_box b
  d_lo := s.d_lo
  d_box := s.d_box
  atom_lo := s.atom_lo
  atom_box := s.atom_box
  equation := s.equation
  clear_cut := s.clear
  on_lo := s.on_lo
  on_hi := fun _ _ _ => s.on_hi

theorem rep_upper (P : Rect ι) (v) : s.P.Rep (upper s.pre P v)
    (fun i => s.B.slice P.band ((s.t i).x v)) :=
  (s.cut_rep (s.rep_var v) _).sub (s.cut_rep (s.rep_var v) _)

theorem input (v) : Input s.F s.pre v (s.D.k v) := by
  have h := fun i => (s.t i).input v
  have r := s.rep_var v
  revert h
  cases s.D.k v with
  | rect P => exact fun h => ((s.rep_upper P v).eq r).mpr (Eventually.of_forall h)
  | bit _ b =>
    intro h
    refine ⟨((s.cut_rep r 1).eq r).mpr (Eventually.of_forall fun i => (h i).1), ?_, ?_⟩
    · exact ((s.cut_rep (r.mul r) 1).eq (s.cut_rep (s.rep_d.mul r) 1)).mpr
        (Eventually.of_forall fun i => (h i).2.1)
    intro a ha ha'
    rw [← map_smul]
    apply s.box_plain (s.cut_rep r a)
    intro i
    obtain ⟨I,hi,hx⟩ := (s.t i).x_pos v
    exact ⟨⟨I,hi,s.B.cut_mem_part a hx⟩,(h i).2.2 a ha ha'⟩

theorem active : ¬ ∀ v, s.pre.d * upper s.pre (s.D.k v).P v = 0 := by
  intro g
  have : ∀ᶠ i in s.l, ∀ v,
      (s.t i).d * s.B.slice (s.D.k v).P.band ((s.t i).x v) = 0 := by
    rw [eventually_all]
    exact fun v => ((s.rep_d.mul (s.rep_upper _ _)).eq s.P.zero).mp (g v)
  obtain ⟨i,h⟩ := this.exists
  exact (s.t i).active h

theorem ready [IsOrderedAddMonoid C] : Ready s.F s.charge s.E s.D s.pre where
  valid := s.valid
  shift := rfl
  kill := s.kill
  input := s.input
  active := s.active
  box v := by
    apply s.box_plain (s.rep_upper _ _)
    intro i
    refine ⟨⟨(s.D.k v).P.band,(s.D.k v).P.pos,s.B.slice_mem_part ..⟩, s.B.box_mono ?_ ((s.t i).box v)⟩
    exact le_add_of_nonneg_right fun _ => ⟨sq_nonneg _,sq_nonneg _⟩
  target j k pos := by
    dsimp only
    intro hi lo hb
    have r := s.rep_num (s.D.term j) k
    rw [r.eq s.P.zero]
    filter_upwards [(s.mem_above r).mp hi,s.bound r lo,(s.mem_box r).mp hb 1 one_pos]
      with i hi lo hb
    refine (s.t i).target j k pos ⟨hi,lo,?_⟩
    have h := (s.D.Q j).pos
    have le := le_trans (s.D.Q j).le (le_add_of_nonneg_right (s.t i).pos.le)
    let I : Band := ⟨_,_,h.le,le,h.trans_le le⟩
    rw [one_mul, ← map_add] at hb
    exact (s.up.plain I h _ (s.B.mem_part_iff.mpr ⟨lo,hi⟩) _).mp hb
  silent t k b hb := by
    dsimp only
    intro m pos e
    have r := s.rep_num t k
    have rd := s.rep_d.pow m
    apply ((s.cut_rep r b).eq r).mpr
    filter_upwards [((r.mul r).eq (rd.mul r)).mp e, s.bound rd (s.d_pow pos),
      s.gaps hb t k, s.small _ (half_pos hb)] with i e h g small
    exact g.silent s.O.valid.reduced (s.t i).pos ((s.t i).bounded t k)
      (h.mono (by linarith)) e

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Run
