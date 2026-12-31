module

public import OAI.Geometry.Langlands.EF.Currency.Pattern
public import OAI.Geometry.Langlands.EF.World
public import OAI.Geometry.Langlands.EF.Compactor
import OAI.Geometry.Langlands.EF.Currency.Pattern.Offers
import OAI.Geometry.Langlands.EF.Currency.Collection
import OAI.Geometry.Langlands.EF.Currency.Codec.Compact
import OAI.Geometry.Langlands.EF.Currency.Totals
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Ring

/-!
Amplifying fixed batches, completing the pattern interface.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template

namespace Pattern

variable {V D J : Type} {p : Pattern V D J}

namespace Batch

variable {U m : ℕ} {ε : ℝ} {a : p.Batch U ε m} {r d : ℕ}
    {x : D → ℕ}

def Rig.Fast (g : Rig a r x) (cost : ℕ) : Prop :=
  ∀ c e, TC cost (g.codec c e).pack ∧ TC cost (g.codec c e).unpack

lemma fast (q : Compactor) (h : a.Fits r d)
    (hx : ∀ i, x i ≤ r*m*p.want i) :
    ∃ g : Rig a r x, g.Fast (Codec.pace q (m*U) m * (r*d)) := by
  have bound : r*(m*U) ≤ 2^d := by
    rw [← mul_assoc, mul_comm _ U]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right U 2)).trans h.bound.le
  choose codec hc using fun (c : p.Bin U) e =>
    Codec.exists_codec (w := scale (r*m) c.widths e) (fun t => (a.ticket t).load e) q
      (Nat.le_mul_of_pos_right _ (c.positive e)) h.dpos bound
  choose cut rew inj using fun i =>
    Rewire.exists_injective (α := Slot (x i)) (β := Fin r → Slot (scale m p.want i))
      (by
        rw [width_fun, width_fun, width_fun]
        simpa [scale, mul_assoc] using hx i)
  exact ⟨⟨cut, inj, rew, codec⟩, hc⟩

variable [Finite V] [Finite D] [Finite J] (g : Rig a r x)
    (c : p.Bin U) (v : V) {cost : ℕ}

open Rig

abbrev Data (p : Pattern V D J) (m U : ℕ) :=
  BitVec m × Pegs (scale m p.want) × Pegs (fun _ : Links V J => m*U)

def validations (V J : Type) (m U pace : ℕ) :=
  markCost V J m + Nat.card (Links V J) * (Nat.card Bool * (m + (pace + m*(U+2))))

abbrev Frame (c : p.Bin U) (x : D → ℕ) (m r d : ℕ) :=
  Shift d × Pegs x × Pegs (scale (r*m) c.widths)

lemma read_meta : Rewire (metadata (J := J) (r := r) (m := m) (U := U) v) :=
  (((wires (Box V J r m U)).cget (.inr (v,v))).cget false).cfst

lemma tv_valid (h : a.Fits r d) (fast : g.Fast (cost*(r*d))) :
    TV (validations V J m U cost * (r*d))
      (fun t : Frame c x m r d × Box V J r m U => iv (g.Valid c t.1.1 v t.1.2.2 t.2)) := by
  rw [validations, add_mul, mul_assoc (Nat.card _), mul_assoc (Nat.card Bool)]
  refine tv_and ((a.tv_check c h).rewire
    (.pair (.comp .fst .fst) ((read_meta v).comp .snd)))
    (tv_all fun e => tv_all fun b => ?_)
  by_cases hv : p.supply e b = v
  · simp only [hv, forall_const]
    rw [add_mul]
    let A := Frame c x m r d × Box V J r m U
    have get : Rewire (fun t : A => t.2 e b) :=
      ((wires A).csnd.cget e).cget b
    have got : Rewire (fun t : A => t.1.2.2 e b) :=
      ((wires A).cfst.csnd.csnd.cget e).cget b
    have dmore := Nat.le_mul_of_pos_right r h.dpos
    refine tv_and ((tv_same get.cfst ((read_meta v).comp .snd)).mono ?_)
      ((tv_eq (tc_pre (fast c e).1 get) got).mono ?_)
    · simp only [MetaRows, width_fun, width_bitVec, Nat.card_fin]
      rw [mul_comm r]
      exact Nat.mul_le_mul_left _ dmore
    · rw [width_fun, Nat.card_fin, width_bool, mul_one, scale]
      rw [add_mul]
      refine Nat.add_le_add_left ?_ _
      rw [mul_assoc r, mul_comm (m*(U+2))]
      exact Nat.mul_le_mul dmore (Nat.mul_le_mul_left m (c.le e))
  · simp only [hv, IsEmpty.forall_iff, iv_true]
    exact TV.one.mono (Nat.zero_le _)

def effort (p : Pattern V D J) (m U cost : ℕ) :=
  validations V J m U cost + lookup (width (Data p m U)) +
    Nat.card (Links V J) * (Nat.card Bool * cost)

lemma tv (h : a.Fits r d) (fast : g.Fast (cost*(r*d))) :
    TV (effort p m U cost * (r*d))
      (fun x : Frame c x m r d => (g.gates c x.1).table v x.2.1 x.2.2) := by
  rw [effort, add_mul, mul_assoc (Nat.card _), mul_assoc (Nat.card Bool)]
  let decode : Frame c x m r d → Box V J r m U := fun x => g.decode c x.2.2
  have tc : TC (Nat.card (Links V J) * (Nat.card Bool * (cost*(r*d)))) decode :=
    tc_family fun e => tc_family fun b => tc_pre (fast c e).2
      (.comp (.eval b) (.comp (.eval e) (.comp .snd .snd)))
  let A := Frame c x m r d × Box V J r m U
  refine TV.comp (T := fun t : A => g.localEntry c t.1.1 v t.1.2.1 t.1.2.2 t.2) ?_
    (tc_pairId tc)
  rw [add_mul]
  refine (tv_valid g c v h fast).mul ?_
  let table (z : Data p m U) := (a.ticket z.1).gates.table v z.2.1 z.2.2
  let arg i (t : A) : Data p m U :=
    (metadata v t.2 i, g.slice t.1.2.1 i, slots t.2 i)
  have rewire i : Rewire (arg i) := by
    have u : Rewire (fun t : A => t.1.2.1) := .comp .fst (.comp .snd .fst)
    refine .pair (((read_meta v).comp (wires A).csnd).cget i) (.pair ?_ ?_)
    · exact .pi fun e => .pi fun b => ((g.rewire e).comp ((u.cget e).cget b)).cget i
    · exact .pi fun e => .pi fun b => (((wires A).csnd.cget e).cget b).csnd.cget i
  have ht := tv_lookup (f := table) (fun _ => Gates.bound ..)
  refine (tv_prod fun i => ht.rewire (rewire i)).mono ?_
  rw [Nat.card_fin, mul_comm r]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h.dpos)

lemma ready [Nonempty V] (a : p.Batch U ε m) (q : Compactor) (hm : 0 < m) :
    ∃ C, 0 < C ∧ p.Ready U ε m C := by
  let K := effort p m U (Codec.pace q (m*U) m)
  let top := ∑ᶠ t, level (a.ticket t).shift
  let C := U + 2 + top + K
  have hc : 0 < C := by unfold C; omega
  have u : U+2 ≤ C := by unfold C; omega
  have k : K ≤ C := Nat.le_add_left ..
  have t : top ≤ C := by unfold C; omega
  refine ⟨C, hc, ?_⟩
  intro n d hn hd h x hx
  obtain ⟨r, hr⟩ := hd
  rw [mul_comm] at hr
  subst n
  have n : r ≤ r*m := Nat.le_mul_of_pos_right _ hm
  have fit : a.Fits r d := by
    refine ⟨hn, ?_, (Nat.mul_le_mul_right _ u).trans_lt h, fun μ => ?_⟩
    · by_contra! hn'
      rw [Nat.eq_zero_of_le_zero hn', pow_zero] at h
      exact (not_lt.mpr (Nat.mul_pos hc hn)) h
    · simp only [level, totalShift, FS.fst_sum, FS.snd_sum, ← FS.sum_add]
      have each i : level (a.ticket (μ i)).shift ≤ C :=
        (FS.single_le_sum (fun _ => Nat.zero_le _) (μ i)).trans t
      refine (FS.sum_le each).trans_lt ?_
      rw [FS.sum_const, smul_eq_mul, Nat.card_fin, mul_comm r C]
      exact (Nat.mul_le_mul_left _ n).trans_lt h
  obtain ⟨g, fast⟩ := fast q fit hx
  exact ⟨⟨g.gates, (fun z => g.identity z hn fit.level),
    (fun b v => (tv g b v fit fast).mono (Nat.mul_le_mul k (Nat.mul_le_mul_right _ n))),
    fun b _ => g.charge b⟩⟩

end Batch

public theorem amplifies [Finite V] [Finite D] [Finite J] [Nonempty V]
    [Compactor.API] (W : World) (tpl : TemplatePrinciple (@W.Has)) (test : p.Test W.Has) :
    p.Amplifies := by
  obtain ⟨q⟩ := Compactor.API.exists_compactor
  obtain ⟨U, h⟩ := p.obtain_batch W test tpl
  refine ⟨U, fun ε hε => ?_⟩
  obtain ⟨m, hm, ⟨a⟩⟩ := h ε hε
  obtain ⟨C, hc, r⟩ := a.ready q hm
  exact ⟨m, C, hm, hc, r⟩

end Pattern

end OAI.Geometry.Langlands.EF.Currency
