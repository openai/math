module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Float
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Services
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Watch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Assembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mesh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound


/-!
# Two axes: exponential and transport syntax
-/
open LegTwist Real Time QSlot
open scoped Cut

structure Lane {C : Context} (W : WX C) where
  x : W.I
  y : W.I
  ne : y ≠ x
  light : W.b.Light

abbrev strip {α : Type} {u : α → ℝ} (p : Edge u) (i : α) : Cut Seam :=
  ⟨p.val i,p.property i⟩

abbrev tplus : Letter := .plus .tate

abbrev pack {I α : Type} (x : I) (a : α → ℝ) (w : α → Wrd I) (i : α) :=
  Wrd.ins tplus x (a i) * w i

variable {C : Context} {W : WX C}
variable {w : W.α → Wrd W.I}
variable {p : Edge W.b.u} {a b N : W.α → ℝ}
variable {w' : W.α → Wrd W.I}

section
variable (N)
abbrev run (ps) (d) (f : ∀ i, WOp (w i) (w' i)) : Oar N w w' ps d :=
  sail N (W.evalG (.rat _) ps d f)
end

lemma valid_plus (light : W.b.Light) (x : W.I) (ha : Lin W.b.u a) :
    W.Valid (fun i => Wrd.ins tplus x (a i)) :=
  .ins light W.allows (C.model.mem_alphabet _) _ ha

lemma valid_pack (light : W.b.Light) (x : W.I) (ha : Lin W.b.u a) (hw : W.Valid w) :
    W.Valid (pack x a w) :=
  (valid_plus light x ha).mul hw

namespace Lane
variable (m : Lane W)

abbrev e (p : Edge W.b.u) : Cut W.T := edgeCut m.y m.x p
abbrev gate (p : Edge W.b.u) : Gate W.b W.I := .edge m.y m.x p

/-- Actual exponential prescription, at rate `a` in (y−x).
In particular `a = -1` for descent x→y on Tate. -/
abbrev steam (a : ℝ) (Y : Daylit W) : Y ⟶ Y :=
  xp Y m.x (-a) ≫ xp Y m.y a

lemma steam_nat (a) {Y Z : Daylit W} (s : Sunlit Y) (b : Watches Y m.y m.x)
    (t : Sunlit Z) (c : Watches Z m.y m.x) (f : Y ⟶ Z) :
    m.steam a Y ≫ f = f ≫ m.steam a Z := by
  rw [steam,steam,Category.assoc,s.xp_natural t b.xmark c.xmark,
    s.xp_natural_assoc t b.ymark c.ymark]

lemma steam_flip {Y : Daylit W} (s : Sunlit Y) (b : Watches Y m.y m.x) (a) :
    m.steam (-a) Y = xp Y m.y (-a) ≫ xp Y m.x a := by
  rw [steam,neg_neg,s.xp_natural s b.ymark b.ymark]

lemma steam_neg {Y : Daylit W} (s : Sunlit Y) (b : Watches Y m.y m.x) (a) :
    m.steam a Y ≫ m.steam (-a) Y = 𝟙 _ := by
  rw [steam_flip m s b,steam,Category.assoc,s.xp_neg_assoc b.xmark]
  simpa using s.xp_neg b.ymark (-a)

/-- Transport syntax. -/
abbrev swing (a b : W.α → ℝ) (w : W.α → Wrd W.I)
    (p : Edge W.b.u) (t : Bool) (z : Cut W.P) (i) :
    WOp (pack m.x a w i) (pack m.y b w i) :=
  Ratio.hop (w i) m.y m.x (b i) (a i) (strip p i) t (z.val i)

/-- Conditions to transport. -/
structure Ticket (a b : W.α → ℝ) (p : Edge W.b.u) (t : Bool) (z : Cut W.P)
    (d : W.T) : Prop where
  start : Lin W.b.u a
  finish : Lin W.b.u b
  short : Seam.Short W.b.u p.val.val
  forward : ∀ i, Forward (p.val i) (b i) (a i)
  pays : ∀ i, Pays Primary.tate (p.val i) t (z.val i)
  cost : (pinCut (if t then m.y else m.x) z).val ≤ d

abbrev cross (a b : W.α → ℝ) (w : W.α → Wrd W.I)
    (p : Edge W.b.u) (t : Bool) (z : Cut W.P) (d : W.T) (N) :=
  run N [m.e p] d (m.swing a b w p t z)

namespace Ticket
variable {m} {t : Bool} {z : Cut W.P} {d : W.T}

lemma works (k : m.Ticket a b p t z d) (hw : W.Valid w) :
    W.station.Works (m.gate p) d (m.swing a b w p t z) :=
  ((Station.Transport.tranSign (S := W.station) tplus m.y m.x b a p t z.val
    ⟨m.ne,k.short⟩ k.forward k.pays (valid_plus m.light _ k.finish)
    (valid_plus m.light _ k.start)).right hw).relax k.cost

end Ticket

abbrev X (a : W.α → ℝ) (w : W.α → Wrd W.I) := pack m.x a w
abbrev Y (w : W.α → Wrd W.I) := pack m.y 0 w

lemma validX (ha : Lin W.b.u a) (hw : W.Valid w) : W.Valid (m.X a w) :=
  valid_pack m.light _ ha hw
lemma validY (hw : W.Valid w) : W.Valid (m.Y w) :=
  valid_pack m.light _ (.const ..) hw

abbrev flip (m : Lane W) : Lane W :=
  ⟨m.y,m.x,m.ne.symm,m.light⟩

abbrev pinHom (x : W.I) : Cut W.P →+o Cut W.T :=
  cutMap (plain.comp (Twist.unaryHom x))

abbrev eHom : Cut W.S →+o Cut W.T :=
  cutMap (plain.comp (Twist.pairHom m.y m.x))

lemma e_mono : Monotone m.e := OrderHomClass.mono m.eHom

lemma e_add (p q) : m.e (p+q) = m.e p + m.e q :=
  map_add m.eHom p q

lemma thinTo {q} (l : q ≤ p) : Press [m.e p] [m.e q] :=
  .single (m.e_mono l)

/-- At hard precision: the operation is transport followed by
time correction (individual fees adding up to at most the
operation's given price). Here we are on the edge slot; at this
point actual time operators don't need to exist there. Instead
we prescribe what must happen when we pass to a joint test with
clocks on both axes. See Time/Assembly. -/
def Spliced {d} (f : Oar N (pack m.x a w) (pack m.y b w) [m.e p] d) : Prop :=
  ∃ v u : Cut W.T, ∃ t z, m.Ticket a b p t z v.val ∧
    ∃ g : Oar N (pack m.y b w) (pack m.y b w) [m.e p] u.val,
      Performs (N:=N) m.y m.x (m.steam (-1)) u
        (X:= (sky W (pack m.y b w)).slot _) g ∧
      Trail d f ((m.cross a b w p t z v.val N).comp g)

end Lane

lemma logp (p : Nat.Primes) : 0.66 < log p.val := by
  have k := lt_log_one_add_of_pos (show (0:ℝ) < 1 by norm_num)
  norm_num at k
  exact lt_of_lt_of_le (by linarith) (log_le_log (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast p.property.two_le))

lemma pays_piece {D : ℝ} {p : Seam} {t : Bool}
    (d : 0 ≤ D) (h : ∀ z, edgeOrient p t z ≤ D) (s : HasSpan p 0.61) :
    Pays Primary.tate p t (D • Pole.H) := by
  refine ⟨_,_,smul_nonneg d Pole.H_nonneg,Pole.isPin_H.smul _,by norm_num,d,s,h,
    Or.inr (smul_le_smul_of_nonneg_right (by linarith) Pole.H_nonneg),fun q => ?_⟩
  exact Or.inl ⟨Coeff.GoodAt.tate _, s.singleWinding (by linarith [logp q])⟩

section
variable {α : Type} {u : α → ℝ}

/-- Edge on which we prescribe transport. -/
structure Piece (a b : α → ℝ) (p : Edge u) : Prop where
  forward (i) : Forward (p.val i) (b i) (a i)
  little : ∃ s, Lin u s ∧ ∀ i, (p.val i).times ⊆ Set.Icc (s i) (s i + 0.6)

namespace Piece

variable {a b : α → ℝ} {p : Edge u}

lemma short (h : Piece a b p) : Seam.Short u p.val.val := by
  obtain ⟨s,l,k⟩ := h.little
  refine ⟨_,l.abs.add (.const _ 0.6),fun i z e => ?_⟩
  obtain ⟨lo,hi⟩ := k i (Seam.mem_times (lt_of_le_of_ne (p.property i z) e.symm))
  rw [abs_le]
  constructor <;> linarith [le_abs_self (s i),neg_le_abs (s i)]

lemma height (h : Piece a b p) (i z) : p.val i z ≤ exp (b i) := by
  rcases le_or_gt (p.val i z) 0 with e|e
  · exact e.trans (exp_nonneg _)
  · exact (h.forward i z e).1

lemma span (h : Piece a b p) (i) : HasSpan (p.val i) 0.61 := by
  obtain ⟨s,-,k⟩ := h.little
  intro x y hx hy
  linarith [(k i (Seam.mem_times hx)).2,(k i (Seam.mem_times hy)).1]

lemma pays (h : Piece a b p) (i) :
    Pays Primary.tate (p.val i) true (exp (b i) • Pole.H) :=
  pays_piece (exp_nonneg _) (h.height i) (h.span i)

lemma mono (h : Piece a b p) {c d} (ha : c ≤ a) (hb : b ≤ d) :
    Piece c d p :=
  ⟨fun i => (h.forward i).mono le_rfl (hb i) (ha i),h.little⟩

end Piece
end

structure Pattern {α : Type} (u : α → ℝ) (ι : Type) where
  a : α → ℝ
  b : α → ℝ
  lo : α → ℝ
  t : α → ℝ
  N : α → ℝ
  ε : ℝ
  p : ι → Edge u
  s : ι → α → ℝ
  last : ι
  ha : Lin u a
  hb : Lin u b
  hlo : Lin u lo
  ht : Lin u t
  hs j : Lin u (s j)
  hN : ExpLin u N
  nn i : 0 ≤ N i
  pos : 0 < ε
  forward j i : Forward ((p j).val i) (b i) (a i)
  times j i : ((p j).val i).times ⊆ Set.Icc (s j i) (s j i + 0.6)
  bounds i : lo i ≤ t i
  lower j i : lo i ≤ s j i
  upper j i : j ≠ last → s j i + 1 ≤ t i
  late i : t i + 3 ≤ s last i
  gap j k i : j ≠ k → 3 ≤ |s j i - s k i|
  thin i z : (p last).val i z ≤ ε / (100000 * (N i + 1))
  align (i) (q : Nat.Primes) : ∃ J : ι → ℕ,
    (∀ j, J j * log q.val ≤ 2 * (s last i + 1 - lo i)) ∧
    ∀ j k, ∀ x ∈ ((p j).val i).times, ∀ y ∈ ((p k).val i).times,
      |x + J j * log q.val - (y + J k * log q.val)| < log q.val

namespace Pattern

variable {α ι : Type} {u : α → ℝ} (h : Pattern u ι)

lemma piece (j) : Piece h.a h.b (h.p j) := ⟨h.forward j,_,h.hs j,h.times j⟩
lemma short (j) : Seam.Short u (h.p j).val.val := (h.piece j).short
lemma span (j i) : HasSpan ((h.p j).val i) 0.61 := (h.piece j).span i
lemma height (j i z) : (h.p j).val i z ≤ exp (h.b i) := (h.piece j).height i z

variable [Fintype ι]

abbrev total : Edge u := ∑ j, h.p j

lemma le_total (j) : h.p j ≤ h.total :=
  Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

/-- Fee on x. -/
def price (i : α) : ℝ :=
  100000 * (Fintype.card ι + 1) * (exp (h.t i) * exp (h.b i)) * (h.N i + 1)

end Pattern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
