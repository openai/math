module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Tied
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Excess
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Positivity

/-!
# Finish active promotion
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K} {s : Stage σ S}
  {G H : Stock K S} {O : Orchestra σ G H} {t d : ℝ} {X Y Z : K}
variable {b : s.Floor H.F} {p : s.Score O.motif} {j : s.Day t} {u : Filter (Key H)}

local notation "A" => s.D
local notation "W" => s.D.W
local notation "act" => s.D.R.active
local notation "r" => s.root
local notation "cf" f:max => s.D.W.coeff f t

namespace Clock

variable (c : Clock b p j d u)
include c

/-- All library entries occur (not merely after opening). -/
private theorem contains (f : O.Arrow X Y) :
    ∃ g h, Sun b j (p.fixed f) g h := by
  obtain ⟨l,g,h,a⟩ := c.dawn.contains f
  have m := (Sun.fixed (l.ascend X).hom).seq
      ((Sun.pale (b := b) a).seq (.fixed (l.ascend Y).inv))
  rw [Mor.seq_assoc, Mor.seq_assoc, ← fixed_seq c (l.ascend Y).hom, IsoA.hom_inv,
    fixed_aid c, Mor.seq_aid, ← Mor.seq_assoc, ← fixed_seq c (l.ascend X).hom,
    IsoA.hom_inv, fixed_aid c, Mor.aid_seq] at m
  exact ⟨_,_,m⟩

private theorem extracts [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {k : Sky s G H} {q : Tie G H} (cover : p.Covered q k) :
    c.day.Extracts k.exp := by
  intro X Y m
  obtain ⟨a,b,h,e⟩ := p.fraction X Y m
  exact ⟨_,_,h,(congrArg _ e).trans (cover.repeat_mat _ _ _),fun i => c.contains (b i)⟩

private theorem spans : c.day.Spans d := by
  obtain ⟨w,hw,test⟩ := c.dawn.spans
  refine ⟨w,hw,?_⟩
  intro X Y f g h hs
  have := c.ne
  obtain ⟨l,f',g',h',hs',a,_,b⟩ := (c.open_sun hs).exists
  obtain ⟨filt,fog⟩ := test hs'
  refine ⟨fun n => filtered (hw n) b (filt n), fog.congr fun n => ?_⟩
  exact Finset.sum_congr rfl fun k _ => (flaw (hw n) a b k).symm

private theorem laws {q : Tie G H} (laws : O.Laws q) (hd : 0 < d) (ht : d < t) :
    c.day.Laws d := by
  apply c.laws_of_filtration
  intro X Y f g h hs ε he
  obtain ⟨w,hw,test⟩ := c.spans
  have ht0 := hd.trans ht
  let m := 1 + 2 * d / t
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨a,zero,cost⟩ := laws.period hd ht (div_pos (half_pos he) hm)
  have e (z) : (W).crk z (p.fixed a) = O.cost a z := p.base.cost a z
  rw [← e] at zero cost
  have delay : (W).Delay (p.fixed a) d := (len_faithful _).rk_eq_zero.mp zero
  obtain ⟨_,_,ha⟩ := c.contains a
  have silent := c.silence ha delay
  obtain ⟨filt,fog⟩ := test hs
  obtain ⟨n,hf,hg⟩ := ((fog.eventually (gt_mem_nhds he)).and
    ((test ha).2.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨w n, { hw n with filtered := filt n, excess := ?_, flaw := hf }⟩
  -- bound grade excess by the flaw on the near-optimal period.
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ =>
    excess (w n) _ _ silent hd.le ht.le delay cost k) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (hw n).mass, div_mul_cancel₀ _ hm.ne']
  exact lt_of_lt_of_eq (add_lt_add_left hg _) (add_halves ε)

end Clock

public theorem proved : BlueHourKit := by
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ laws cover _ _ hd ht _ dawn
  obtain ⟨_,hu,unlock⟩ := dawn.unlocks
  have c := Clock.mk cover.laws.floor dawn hu unlock
  exact ⟨_, c.laws laws hd ht, c.horizontal, c.extracts cover⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
