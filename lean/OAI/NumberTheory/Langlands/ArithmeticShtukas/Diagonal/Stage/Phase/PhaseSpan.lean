module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Phase
public import OAI.NumberTheory.Langlands.Wires.Lattice
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Two-slot filtration on passive day
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}] {k : Sky s G H}
    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K}
    {O : Orchestra σ G H} {p : s.Score O.motif} {d : ℝ} {ζ : Tie G H}

namespace Phase
variable (r : Phase k g d t p ζ) {a b : ℝ}
local notation "A" => t + 2*d

def check (a : ℝ) : s.D.W.Mat r.pool r.pool :=
  aid _ - s.D.W.wire.map (r.D.rail.read a) ≫ₐ r.D.y.place a

def test (a : ℝ) : s.D.W.Mat r.small r.pool :=
  r.D.x.place d ≫ₐ r.check a

def shade (a : ℝ) (X : K) : Sb (s.slip t r.small X) :=
  (s.actSlot t X (r.test a)).ker

def slipIn (X : K) : Mor (s.slip t r.small X) (s.slip t r.pool X) :=
  s.actSlot t X (r.D.x.place d)

theorem quiet_check (ha : a ∈ Set.Icc 0 A) : s.D.R.stored.Supports ⊥ (r.check a) :=
  Stored.Supports.sub (by intro; simp)
    (Stored.Supports.seq (by intro; simp) (r.ok.y.place_empty ha))

theorem quiet_test (ha : a ∈ Set.Icc 0 A) : s.D.R.stored.Supports ⊥ (r.test a) :=
  (r.ok.x.place_empty r.atSmall).seq (r.quiet_check ha)

theorem check_eq (a) (X : K) :
    s.actSlot t X (r.check a) = aid _ -
      s.projectSlot t X (r.D.rail.read a) ≫ₐ s.actSlot t X (r.D.y.place a) := by
  rw [check, ← actSlot_wire, ← actSlot_seq, ← actSlot_aid t X]
  rw [sub_eq_add_neg,sub_eq_add_neg]
  unfold actSlot
  rw [Active.wl_add, Active.wl_neg, Wires.coeff_add,Wires.coeff_neg]

theorem check_ker (ha : a ∈ Set.Icc 0 A) (X : K) :
    (s.actSlot t X (r.check a)).ker = r.D.y.endpt a X := by
  ext x
  rw [r.check_eq,Mor.mem_ker,Mor.sub_apply,sub_eq_zero,Mor.seq_apply,Mor.aid_apply]
  refine ⟨fun h => ?_, fun h => (r.ok.y.proj_place ha h).symm⟩
  rw [← r.ok.y.endpt ha]
  exact ⟨_,h.symm⟩

theorem check_closed (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A)
    {x} (hx : x ∈ r.D.y.endpt b X) :
    s.actSlot t X (r.check a) x ∈ r.D.y.endpt b X := by
  rw [r.check_eq,Mor.sub_apply,Mor.seq_apply,Mor.aid_apply]
  apply Sb.sub_mem _ hx
  apply r.ok.y.mono ha hab hb (⊤ : P.pred X)
  change _ ∈ r.D.y.endpt a X
  rw [← r.ok.y.endpt ⟨ha,hab.trans hb⟩]
  exact ⟨_,rfl⟩

theorem check_proj (ha : a ∈ Set.Icc 0 A) (X : K) :
    s.actSlot t X (r.check a) ≫ₐ s.projectSlot t X (r.D.rail.read a) = 0 := by
  rw [r.check_eq,Mor.sub_seq,Mor.seq_assoc,r.ok.y.place_proj ha,Mor.aid_seq,
      Mor.seq_aid,sub_self]

theorem shade_eq (ha : a ∈ Set.Icc 0 A) (X : K) :
    r.shade a X = (r.slipIn X).pull (r.D.y.endpt a X) := by
  rw [shade,test,actSlot_seq,Mor.ker_seq,r.check_ker ha]
  rfl

include r in
theorem posA : 0 < A := r.ht.trans_le r.ht'

theorem shade_bot (X : K) : r.shade 0 X = ⊥ := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 A := ⟨le_rfl,r.posA.le⟩
  have e : r.D.y.endpt 0 X = ⊥ := by
    symm
    apply same bot_le
    rw [Pocket.endpt, ← r.ok.y.projected_len h0, Length.sb_bot]
    refine ((len s.D.C).sb_mono le_top).trans ?_
    rw [Length.sb_top, slip,Wires.len_eval, rightWire,s.D.R.rank_tensor,
      r.ok.rail.size h0,zero_div,mul_zero,mul_zero]
  rw [r.shade_eq h0,e]
  rw [Mor.pull_bot]
  exact Mor.monic_iff_ker.mp (r.ok.x.monic r.atSmall _)

theorem shade_top (X : K) : r.shade A X = ⊤ := by
  rw [r.shade_eq ⟨r.posA.le,le_rfl⟩]
  apply top_unique
  rw [← Mor.push_le_iff]
  apply le_trans _ (r.ok.crossing (⊤ : P.pred X))
  change _ ≤ r.D.x.endpt d X
  rw [← r.ok.x.endpt r.atSmall]
  exact Mor.push_le_range _ _

/-- Map reading a thickness step. -/
structure Step (a b : ℝ) where
  V : s.D.N
  P : s.D.W.Mat r.pool V
  quiet : s.D.R.stored.Supports ⊥ P
  mass : s.D.W.rank V = (b-a)/t
  grade (X : K) : r.D.y.endpt b X ⊓ (s.actSlot t X P).ker = r.D.y.endpt a X

def Step.port {r : Phase k g d t p ζ} (q : r.Step a b) : s.D.W.Mat r.small q.V :=
  r.D.x.place d ≫ₐ q.P

theorem step_exists (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) :
    Nonempty (r.Step a b) := by
  have h0 : a ∈ Set.Icc 0 A := ⟨ha,hab.trans hb⟩
  have h1 : b ∈ Set.Icc 0 A := ⟨ha.trans hab,hb⟩
  obtain ⟨p,hp,V,q,hq,i,j,e⟩ := r.ok.rail.grade ha hab hb
  refine ⟨V, r.check a ≫ₐ s.D.W.wire.map (r.D.rail.read b ≫ₐ q),
    (r.quiet_check h0).seq (by intro; simp), hq, ?_⟩
  intro X
  let C := s.actSlot t X (r.check a)
  let F := (tLeft (s.root X)).seq (s.D.W.eval t)
  rw [actSlot_seq,actSlot_wire]
  change _ ⊓ (C ≫ₐ F.map _).ker = _
  apply le_antisymm
  · intro x hx
    let y := C x
    have eyq : F.map (r.D.rail.read b ≫ₐ q) y = 0 := by
      change F.map _ (C x) = _
      rw [← Mor.seq_apply]
      exact hx.2
    have eyp : F.map (r.D.rail.read b ≫ₐ p) y = 0 := by
      rw [hp]
      change s.projectSlot t X _ (s.actSlot _ _ (r.check a) x) = _
      rw [← Mor.seq_apply,r.check_proj h0,Mor.zero_apply]
    have ey : s.projectSlot t X (r.D.rail.read b) y = 0 := by
      have e' : (r.D.rail.read b ≫ₐ p) ≫ₐ i +
          (r.D.rail.read b ≫ₐ q) ≫ₐ j = r.D.rail.read b := by
        rw [Mor.seq_assoc,Mor.seq_assoc, ← Mor.seq_add,e,Mor.seq_aid]
      change F.map (r.D.rail.read b) y = _
      rw [← e',F.map_add,F.map_seq,F.map_seq (r.D.rail.read b ≫ₐ q),
        Mor.add_apply,Mor.seq_apply,Mor.seq_apply,eyp,eyq]
      simp
    have hy : y ∈ r.D.y.endpt b X := r.check_closed ha hab hb hx.1
    rw [← r.check_ker h0, Mor.mem_ker]
    change y = 0
    rw [← r.ok.y.proj_place h1 hy,ey,Mor.map_zero]
  · refine le_inf (r.ok.y.mono ha hab hb _) ?_
    rw [← r.check_ker h0]
    intro x hx
    rw [Mor.mem_ker,Mor.seq_apply,show C x = 0 from hx,Mor.map_zero]

variable {r}

theorem Step.shade (q : r.Step a b)
    (ha : a ∈ Set.Icc 0 A) (hb : b ∈ Set.Icc 0 A) (X : K) :
    r.shade b X ⊓ (s.actSlot t X q.port).ker = r.shade a X := by
  rw [r.shade_eq ha,r.shade_eq hb, ← q.grade X,Mor.pull_inf,
      port, actSlot_seq, Mor.ker_seq]
  rfl

section
variable (r)

def tick (_r : Phase k g d t p ζ) (n : ℕ) : ℝ := (t + 2*d) / (n+1)

def dial (n j : ℕ) : ℝ := (min j (n+1) : ℕ) * r.tick n

@[simp] theorem dial_zero (n) : r.dial n 0 = 0 := by simp [dial]

@[simp] theorem dial_top (n) : r.dial n (n+1) = A := by
  simp only [dial,min_self,tick]
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

theorem tick_pos (n) : 0 < r.tick n :=
  div_pos r.posA (by positivity)

theorem dial_mono (n) : Monotone (r.dial n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_min_right _ h)) (r.tick_pos n).le

theorem dial_mem (n j) : r.dial n j ∈ Set.Icc 0 A := by
  refine ⟨by simpa using r.dial_mono n (Nat.zero_le j),?_⟩
  refine le_trans ?_ (r.dial_top n).le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp))
    (r.tick_pos n).le

theorem dial_pos (n j) : 0 < r.dial n (j+1) :=
  mul_pos (Nat.cast_pos.mpr (lt_min (Nat.succ_pos j) (Nat.succ_pos n))) (r.tick_pos n)

theorem dial_sub (n j) (hj : j < n+1) : r.dial n (j+1) - r.dial n j = r.tick n := by
  simp only [dial,min_eq_left hj.le,min_eq_left (show j+1 ≤ n+1 from hj)]
  push_cast
  ring

theorem tick_zero : Tendsto r.tick atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)

def step (n j : ℕ) : r.Step (r.dial n j) (r.dial n (j+1)) :=
  (r.step_exists (r.dial_mem _ _).1 (r.dial_mono _ (Nat.le_succ j))
    (r.dial_mem _ _).2).some

@[instance_reducible]
def span (n : ℕ) : Span s.D r.small where
  n := n+1
  tail _ := r.pool
  high j := r.test (r.dial n j)
  V j := (r.step n j).V
  port j := (r.step n j).port

theorem span_onLeft (n j : ℕ) (X : K) :
    (r.span n).onLeft t (s.root X) j = r.shade (r.dial n j) X := rfl

private def unit (L : s.D.N) (_r : Phase k g d t p ζ) :
    IsoA (s.slip t L (tUnit K)) (s.D.W.eval t L) :=
  (s.D.W.eval t).iso (tLUnit L)

private theorem pull_unit {L L' : s.D.N} (f : s.D.W.Mat L L') :
    (unit L r).hom.pull (s.D.W.coeff f t).ker =
      (s.actSlot t (tUnit K) f).ker := by
  have e : (unit L r).hom ≫ₐ s.D.W.coeff f t =
      s.actSlot t (tUnit K) f ≫ₐ (unit L' r).hom := by
    rw [actSlot,s.D.R.coeff_wl]
    exact ((s.D.R.activeAt t).wl_unit _).symm
  rw [← Mor.ker_seq, e]
  exact (unit L' r).hom_monic.ker_seq _

private theorem pull_cut (n j) :
    (unit _ r).hom.pull ((r.span n).cut t j) =
      r.shade (r.dial n j) (tUnit K) :=
  pull_unit r (r.test (r.dial n j))

theorem span_fair (n) : (r.span n).Fair t d where
  low := by
    apply (unit _ r).hom_epic.pull_injective
    rw [pull_cut,r.dial_zero,r.shade_bot, Mor.pull_bot]
    exact (Mor.monic_iff_ker.mp (unit _ r).hom_monic).symm
  top := by
    apply (unit _ r).hom_epic.pull_injective
    rw [pull_cut,show (r.span n).n = n+1 from rfl,r.dial_top,r.shade_top,
        Mor.pull_top]
  grade_mono j _ := by
    apply (unit _ r).hom_epic.pull_injective
    rw [Mor.pull_inf,pull_cut,pull_unit,pull_cut]
    exact (r.step n j).shade (r.dial_mem _ _) (r.dial_mem _ _) _
  high_supports j := r.quiet_test (r.dial_mem n j)
  port_supports j := (r.ok.x.place_empty r.atSmall).seq (r.step n j).quiet
  mass := by
    change ∑ j ∈ Finset.range (n+1), s.D.W.rank (r.step n j).V = _
    simp only [Step.mass, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_range_sub (r.dial n),
      r.dial_zero, r.dial_top, sub_zero]
    rw [add_mul, mul_inv_cancel₀ r.ht.ne']

end
end Phase
end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
