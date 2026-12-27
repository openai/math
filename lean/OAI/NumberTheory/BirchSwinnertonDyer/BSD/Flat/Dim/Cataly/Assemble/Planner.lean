module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
### Updating the planner

The new path takes the old path, together with all the reports used
by this transition. Thus to describe the new planning function, we
take one copy of the old description, then use the output and the
reports to determine the new plan's outputs.

`step` wraps up one transition (given a layer device); it will be
applied in the iteration.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble

noncomputable section

/-! ### Arithmetic -/

section
variable {Ω α β : Type} [View α] [View β] {x : Ω → α} {c d w : ℕ}

lemma reads_congr {p q : Ω → β} (h : Reads c x p) (e : ∀ ω, p ω = q ω) :
    Reads c x q := funext e ▸ h

public lemma reads_comap {γ : Type} (e : γ → β) (he : Function.Injective e) {y : Ω → γ}
    (h : Reads c x (fun ω => e (y ω))) : letI := View.comap e he; Reads c x y := by
  let := View.comap e he
  change Reads c x y
  refine Tests.weaken h fun f hf => ⟨fun ω k => ?_,fun _ r => r⟩
  rintro _ ⟨t,u,rfl⟩
  exact hf ω k t u

lemma reads_and {p q : Ω → Bool} (h : Reads c x p) (k : Reads d x q) :
    Reads (c+d+1) x (fun ω => p ω && q ω) :=
  (h.pair k).trans (Honors.binary (fun z => z.1 && z.2) _).reads

lemma reads_all {I : Type} [Fintype I] [DecidableEq I]
    {p : Ω → I → Prop} [∀ ω i, Decidable (p ω i)]
    (h : ∀ i, Reads c x (fun ω => decide (p ω i))) :
    Reads (Fintype.card I*c + 2*(Fintype.card I*1)) x (fun ω => decide (∀ i, p ω i)) := by
  have v := (Reads.pi_const h).pair (Reads.const x (fun _ : I => true))
  refine reads_congr (v.trans (Honors.eq ((Thin.pi fun _ => Thin.bool).fits _)).reads) ?_
  intro ω
  simp [funext_iff]

structure Bits (w c : ℕ) (x : Ω → α) (p : Ω → ℕ) : Prop where
  small (ω) : p ω < 2^w
  reads : Reads c x p

namespace Bits
variable {p q : Ω → ℕ}

lemma add (h : Bits w c x p) (k : Bits w d x q) :
    Bits (w+1) (c+d+64*(w+1)) x (fun ω => p ω + q ω) :=
  ⟨fun ω => by simpa [pow_succ,mul_two] using Nat.add_lt_add (h.small ω) (k.small ω),
    (h.reads.pair k.reads).trans (Honors.nat_add h.small k.small).reads⟩

lemma sub (h : Bits w c x p) (k : Bits w d x q) :
    Bits w (c+d+64*(w+1)) x (fun ω => p ω - q ω) :=
  ⟨fun ω => lt_of_le_of_lt (Nat.sub_le ..) (h.small ω),
    (h.reads.pair k.reads).trans (Honors.nat_sub h.small k.small).reads⟩

lemma le (h : Bits w c x p) (b : ℕ) :
    Reads (c+64*(w+1)) x (fun ω => decide (p ω ≤ b)) := by
  rcases lt_or_ge b (2^w) with r | r
  · exact (h.reads.pair (.const x b)).trans (Honors.nat_le h.small (fun _ => r)).reads
  · refine reads_congr ((Reads.const x true).mono (Nat.zero_le _)) ?_
    intro ω
    simp [(h.small ω).le.trans r]

lemma cap (h : Bits w c x p) (b : ℕ) :
    Reads (c+c+128*(w+1)) x (fun ω => min (p ω) b) := by
  rcases lt_or_ge b (2^w) with r | r
  · have k : Bits w 0 x (fun _ => b) := ⟨fun _ => r,.const x b⟩
    exact reads_congr ((h.sub (h.sub k)).reads.mono (by omega)) (fun _ => by omega)
  · exact reads_congr (h.reads.mono (by omega)) fun ω => (min_eq_left ((h.small ω).le.trans r)).symm

lemma diff (h : Bits w c x p) (k : Bits w d x q) :
    Reads ((c+d+64*(w+1)) + (d+c+64*(w+1))) x (fun ω => (p ω : ℤ) - q ω) := by
  refine reads_comap (fun z : ℤ => (z.toNat, (-z).toNat))
    (by intro a b e; obtain ⟨_,_⟩ := Prod.mk.inj e; omega)
    (reads_congr ((h.sub k).reads.pair (k.sub h).reads) ?_)
  intro ω
  exact Prod.ext (by omega) (by omega)

end Bits

lemma wired_sign : Wired (fun z : ℤ => (z.toNat, (-z).toNat)) :=
  Wired.comap _ fun _ _ h => by obtain ⟨_,_⟩ := Prod.mk.inj h; omega

end

/-! ### Signals for the update -/

variable {s : Size} {i : ℕ} {p : Port s} {h : Hard p i}

namespace Plan
variable (q : Plan h)

abbrev Y := q.Path × s.Report i

lemma box_Y (g : s.Going i) : Box ((i+1+1)*s.T^500) q.Y := by
  refine (q.box.prod g.report_box).mono ?_
  rw [Nat.succ_mul (i+1)]
  exact Nat.add_le_add_left (by trop [s.Tbig]) _

def key (y : q.Y) := ((q.act y.1,q.exp y.1,q.record y.1),y.2)

lemma runs_key : Runs ((i+1)*s.T^500) q.key := by
  have pr : Reads ((i+1)*s.T^500) id
      (fun y : q.Y => (q.act y.1,q.exp y.1,q.record y.1)) :=
    ((Reads.wired id Wired.id.fst).trans (q.run.reads Prod.fst)).mono (by simp)
  exact pr.pair (Reads.wired id Wired.id.snd)

section
variable (g : s.Going i)
include g

lemma budget_bits : s.n * s.W i < 2^s.T := by trop [g.ok.vol,s.highT,s.basic]

lemma pos_bits : Bits s.T 0 q.key (fun y => (q.exp y.1).toNat) :=
  ⟨fun y => by have := lt_of_le_of_lt (q.bound y.1) (budget_bits g); omega,
   .wired _ (wired_sign.fst.comp Wired.id.fst.snd.fst)⟩

lemma neg_bits : Bits s.T 0 q.key (fun y => (-q.exp y.1).toNat) :=
  ⟨fun y => by have := lt_of_le_of_lt (q.bound y.1) (budget_bits g); omega,
   .wired _ (wired_sign.snd.comp Wired.id.fst.snd.fst)⟩

abbrev Field (s : Size) (i : ℕ) :=
  (s.cfg i).Msg → Fin ((s.cfg i).n * (s.cfg i).w + 1)

lemma bits_fields {I : Type} [Fintype I] (a : I → s.Cell i)
    (l : Fintype.card I ≤ Fintype.card (s.Cell i)) {f : Field s i} (w : Wired f) :
    Bits s.T (s.T^3) q.key (fun y => ∑ j, (f (y.2 (a j))).val) := by
  have b (y : q.Y) : ∑ j, (f (y.2 (a j))).val < 2^s.T := by
    refine lt_of_le_of_lt ((Finset.sum_le_sum
      (fun j _ => Nat.le_of_lt_succ (f (y.2 (a j))).isLt)).trans ?_) (budget_bits g)
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_left_comm,s.cfg_n,← g.cfg_W]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)
  refine ⟨b, ((Reads.wired q.key (.pi fun j => Wired.finVal.comp
    (w.comp (Wired.id.snd.app (a j))))).trans (Honors.nat_sum b).reads).mono ?_⟩
  trop [g.cells_small,s.Tbig]

lemma bits_total {f : Field s i} (w : Wired f) :
    Bits s.T (s.T^3) q.key (fun y => ∑ c, (f (y.2 c)).val) :=
  q.bits_fields g id le_rfl w

lemma reads_cut : Reads (s.T^4) q.key (fun y => decide ((s.cfg i).Cut y.2)) := by
  have p : 0 < (s.cfg i).B^200 := by rw [s.cfg_B]; trop [s.basic]
  have t (j : Layer.Four) : Reads (s.T^3 + 64*(s.T+1)) q.key
      (fun y => decide ((s.cfg i).B^200 * ∑ c, (y.2 c).f j ≤ (s.cfg i).W (s.Cell i))) := by
    refine reads_congr ((q.bits_total g (Wired.id.snd.snd.snd.app j)).le
      ((s.cfg i).W (s.Cell i) / (s.cfg i).B^200)) ?_
    intro y
    simp only [Nat.le_div_iff_mul_le p]
    rw [mul_comm]
  unfold Layer.Config.Cut
  refine (reads_all t).mono ?_
  rw [show Fintype.card Layer.Four = 4 by decide]
  trop [s.Tbig]

lemma reads_light : Reads (s.T^4) q.key (fun y => decide (s.Light i y.2)) := by
  have p : 0 < 4 * s.R (i+1) := by trop [(s.dyrVol (i+1)).pos]
  have t := (q.bits_total g Wired.id.fst).le (s.Z * s.W i / (4 * s.R (i+1)))
  refine reads_congr (t.mono (by trop [s.Tbig])) ?_
  intro y
  simp only [Nat.le_div_iff_mul_le p]
  rw [← mul_assoc, mul_comm _ 4]
  rfl

lemma reads_clip : Reads (s.T^4) q.key (fun y => decide (s.InClip i (q.exp y.1))) := by
  have t := ((q.pos_bits g).add (q.neg_bits g)).le (s.B^500 * s.W i)
  refine reads_congr (t.mono (by trop [s.Tbig])) ?_
  intro y
  simp [Size.InClip]

lemma reads_keep : Reads (s.T^5) q.key (fun y => decide (q.Keep y.1 y.2)) := by
  have u := reads_and (Reads.wired q.key Wired.id.fst.fst) (q.reads_clip g)
  have t := reads_and (reads_and u (q.reads_cut g)) (q.reads_light g)
  refine reads_congr (t.mono (by trop [s.Tbig])) ?_
  intro y
  simp [key,Keep,Use]

lemma reads_exp : Reads (s.T^5) q.key (fun y => s.expStep i (q.exp y.1) y.2) := by
  have a := (q.pos_bits g).add (q.bits_total g Wired.id.snd.fst)
  have b := (q.neg_bits g).add (q.bits_total g Wired.id.snd.snd.fst)
  refine reads_congr ((a.diff b).mono (by trop [s.Tbig])) ?_
  intro y
  simp only [Nat.cast_add,Nat.cast_sum,Size.expStep,Layer.Report.exponent,Finset.sum_sub_distrib,
    Layer.Report.pos,Layer.Report.neg]
  omega

end

lemma reads_mass (j : Join h) (b : s.Blk (i+1)) :
    Reads (s.T^4) q.key (fun y => j.mass (fun c => y.2 (b,c))) := by
  have sz : Fintype.card (s.Grid i) ≤ Fintype.card (s.Cell i) := by
    rw [s.card_Cell,s.card_Grid]
    exact Nat.le_mul_of_pos_left _ j.g.next.dy_r.pos
  exact ((q.bits_fields j.g (Prod.mk b) sz Wired.id.fst).cap _).mono (by trop [s.Tbig])

end Plan

/-! ### New plan -/

namespace Layout
variable {q : Plan h} (l : Layout q) (j : Join h)

def opt (y : q.Y) (b : s.Blk (i+1)) : h.Opt :=
  (l.base y.1 b,fun c => y.2 (b,c))

def mass (q : Plan h) (j : Join h) (y : q.Y) (b : s.Blk (i+1)) :=
  j.mass (fun c => y.2 (b,c))

lemma reads_sorted : Reads (s.T^100) q.key
    (fun y a => q.record y.1 (l.old y.1 a)) :=
  ((Reads.wired q.key Wired.id.fst.snd.snd).trans (l.sort.pull Prod.fst)).mono (by simp)

lemma reads_opt (b : s.Blk (i+1)) :
    Reads (s.T^100) q.key (fun y => l.opt y b) := by
  have a : Reads (s.T^100) q.key (fun y => l.base y.1 b) :=
    l.reads_sorted.map (.pi fun c => .pi fun t => (Wired.id.app ((b,c),t)).snd.fst)
  exact a.pair (Reads.wired q.key (.pi fun c => Wired.id.snd.app (b,c)))

lemma reads_atW (b : s.Blk (i+1)) :
    Reads (s.T^100) q.key (fun y => l.atW y.1 b) :=
  l.reads_sorted.map
    (.pi fun t : h.Pos => (Wired.id.app ((b,t.1),t.2.1)).snd.snd.app t.2.2)

abbrev records (y : q.Y) (b : s.Blk (i+1)) := (mass q j y b,l.opt y b,l.atW y.1 b)

lemma reads_records : Reads (s.T^103) q.key (l.records j) := by
  refine (Reads.pi_const fun b => (q.reads_mass j b).pair
    ((l.reads_opt b).pair (l.reads_atW b))).mono ?_
  rw [s.card_Blk]
  trop [j.g.next.shape,s.Tbig]

lemma runs : Runs ((i+1+1)*s.T^500) (fun y : q.Y =>
    (decide (q.Keep y.1 y.2),s.expStep i (q.exp y.1) y.2,l.records j y)) := by
  have a := (q.reads_keep j.g).pair ((q.reads_exp j.g).pair (l.reads_records j))
  rw [Nat.succ_mul]
  exact Reads.trans q.runs_key (a.mono (by trop [s.Tbig]))

def next : Plan j.next where
  Path := q.Y
  act y := decide (q.Keep y.1 y.2)
  exp y := s.expStep i (q.exp y.1) y.2
  opt := l.opt
  atW y := l.atW y.1
  mass := mass q j
  box := q.box_Y j.g
  run := l.runs j
  perm y := l.perm y.1
  bound y := j.g.exp_bound (q.bound y.1) y.2
  cap _ _ := min_le_right _ _
  supports y b := j.supports (l.opt y b)
  load y act := j.load y.2 (of_decide_eq_true act).2

lemma term_next (y : q.Y) (w : Fin s.T → p.W) :
    (l.next j).term y w = l.kept j y.1 y.2 w := by
  change (if decide (q.Keep y.1 y.2) then l.value j y.1 y.2 w else 0) = _
  simp [kept]

lemma val_next : (l.next j).val = l.nextVal j := by
  funext w
  change ∑ y : q.Y, (l.next j).term y w = _
  simp_rw [term_next]
  exact Fintype.sum_prod_type _

end Layout

public theorem step (q : Plan h) (g : s.Going i) (box : Layer.Device (s.cfg i)) :
    ∃ h' : Hard p (i+1), ∃ q' : Plan h', ∀ v : Fin s.T → p.A,
      s.Err (s.T^600) (fun x => q.val (p.deal v x)) (fun x => q'.val (p.deal v x)) := by
  obtain ⟨j⟩ := exists_join h g box
  obtain ⟨l⟩ := exists_layout q g
  refine ⟨j.next,l.next j,fun v => ?_⟩
  rw [l.val_next j]
  exact l.approximate j v

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble
