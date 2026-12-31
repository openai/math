module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Mint.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Repack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Payload

/-!
# Preparing a perturbation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter NumberField Thin Film
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

structure Ostinato extends Mesa where
  a : ℝ
  b : ℝ
  ha : 0 < a
  ab : a < b
  ba : b ≤ 1.85*a
  k : ℕ
  many : 0 < k
  r : ℕ
  n : ℕ
  t : ℕ
  two : 0 < t → q.val = 2
  D : ℕ
  pd : 0 < D
  g : ℝ
  W : ℝ
  ww : 0 ≤ W
  payload : Film.Payload toMesa.params k r n t D g W

namespace Ostinato
variable (s : Ostinato)

/-- Original side. -/
def N := s.q.val^(s.k*s.n+s.t)
/-- Width multiplier. -/
def stretch := 2*⌈exp s.W⌉₊ + 1

def high : Leaf := ⟨s.P,s.o,s.C,s.k*s.r,
  (s.k*s.r : ℕ)*s.a,(s.k*s.r : ℕ)*s.b,s.N⟩

def final : Leaf := { s.high with N := s.stretch*s.N }

def low : Leaf := ⟨s.P,s.o,s.C,s.r,
  s.r*s.a*exp (-exp (-s.g)),s.r*s.b*exp (exp (-s.g)),s.q.val^s.n⟩

lemma posN : 0 < s.N := pow_pos s.q.prop.pos _
lemma stretch_pos : 0 < s.stretch := Nat.succ_pos _

lemma stretch_le : log s.stretch ≤ s.W + 5 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast s.stretch_pos), Real.exp_add, stretch]
  push_cast
  nlinarith [Nat.ceil_lt_add_one (Real.exp_pos s.W).le,
    Real.one_le_exp s.ww, Real.add_one_le_exp 5]


abbrev Keys := Option (Fin slotCount)

set_option backward.isDefEq.respectTransparency.types false in
def mint : Mint Keys where
  P := s.P
  o := s.o
  C := s.C
  root := none
  a i := i.elim (start s.a 1 / 2) (fun k => start s.a (k.val+1))
  n i := i.elim (10*s.D) (fun _ => s.D)
  hn := by
    have := s.pd
    rintro (_|_) <;> simp <;> positivity
  ha := by
    have := s.ha
    rintro (_|_) <;> simp [start,slotCount] <;> positivity
  lt := by
    rintro (_|k) h
    · exact (h rfl).elim
    · simp [start,slotCount]; nlinarith [s.ha, Nat.cast_nonneg' k.val (α := ℝ)]

lemma scaleOK : s.mint.ScaleOK (s.D * log 2) := by
  have half : 1/2 ≤ s.D * log 2 := by
    have h : 1 ≤ (s.D : ℝ) := by exact_mod_cast s.pd
    nlinarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have mx : max 1 (s.D * log 2) ≤ 2 * (s.D * log 2) := max_le (by linarith) (by linarith)
  refine ⟨le_max_left _ _,?_,?_⟩
  · rw [Mint.mark_z]; simp [mint,Mint.Z,Mint.mark]; linarith
  rintro (_|k) h
  · exact (h rfl).elim
  · rw [Mint.mark_z,Mint.mark_z]; simp [mint,Mint.Z,Mint.mark]; linarith

abbrev Rows := Fin s.k
abbrev Col := Columns s.params s.t

lemma cols_two (i : s.Col) : s.q.val = 2 := s.two (Fin.pos i.2)

@[ext]
structure Data where
  first : s.O
  tile : s.Rows → s.P.Die s.low.N
  chip : s.Col → Mint.Coin Keys

def up := Data.first (s := s)
def down (i : s.Rows) (x : s.Data) : s.O := (x.tile i).val
def cash (j) (x : s.Data) := x.chip j

abbrev Base := s.toMesa.Base s.Data
def chipPin (j : s.Col) : Film.Pin s.Base s.O where
  bit z := Mint.bit (s.cash j z.1)
  noise i z := Mint.noise (some i) (s.cash j z.1)
  bit_is z := by unfold Mint.bit; cases (s.cash j z.1).1 <;> simp
  noise_is i z := by unfold Mint.noise; cases (s.cash j z.1).2 (some i) <;> simp

variable {L : Type}

lemma data_code (x : L → s.Data) :
    info x = info (s.up ∘ x) ⊔
      ((⨆ i, info (s.down i ∘ x)) ⊔ ⨆ j, info (s.cash j ∘ x)) := by
  refine le_antisymm ((info_le_sup ..).mpr ?_)
    (sup_le (info_map_le ..) (sup_le (iSup_le fun _ => info_map_le ..)
      (iSup_le fun _ => info_map_le ..)))
  intro a b h k
  exact Data.ext h (funext fun i => Subtype.ext ((Code.rel_iSup ..).mp k.1 i))
    (funext fun j => (Code.rel_iSup ..).mp k.2 j)

/-- Collective inputs excluding high. -/
def rest (x : L → s.Data) :=
  (⨆ i, info (s.down i ∘ x)) ⊔ ⨆ j, info (s.cash j ∘ x)


def limit (y : s.Base → s.O) := s.P.frame.Bound y (s.N * exp s.W)

lemma box_out {y} (hy : s.limit y) {x : L → s.O} (hx : s.P.Box x s.N) (z : L → s.Base) :
    s.P.Box (x + y ∘ z) s.final.N := by
  intro i
  obtain ⟨c,h⟩ := hx i
  refine ⟨c - (⌈exp s.W⌉₊:ℤ)*s.N,fun l => ?_⟩
  have k : |s.P.basis.repr (y (z l)) i| ≤ (⌈exp s.W⌉₊:ℤ)*s.N := by
    rw [← Int.cast_le (R := ℝ)]
    push_cast
    rw [mul_comm]
    exact (hy (z l) i).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  simp only [Pi.add_apply,Function.comp_apply,map_add,Finsupp.add_apply,
    final,stretch,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  obtain ⟨a,b⟩ := h l
  obtain ⟨p,q⟩ := abs_le.mp k
  constructor <;> linarith

def assay (y : s.Base → s.O) (t : Test s.params s.Base) (Q : Prop) :=
  (∀ i, t.Low s.r s.a s.b s.g (s.down i ∘ Prod.fst)) →
  (∀ j, t.Ready s.a s.D (s.chipPin j)) →
  t.Good y ∧ t.Tagged s.high.a s.high.b s.high.m y ∧
    (t.Quiet y ↔ (∀ i, t.Quiet (s.down i ∘ Prod.fst)) ∧
      ∀ j, t.Quiet (s.chipPin j).bit) ∧ (t.Quiet y → Q)


def loss := s.k * exp (-s.g)

lemma build :
    Build (Plan.machine s.params s.Data s.hm) s.loss s.limit s.assay := by
  unfold limit
  rw [N,Nat.cast_pow]
  exact s.payload s.ha s.ab s.ba (.make s.Data s.hm) (fun i => s.down i ∘ Prod.fst) s.chipPin
    (fun i z => (z.1.tile i).property)

variable [VerticalSystem] {V : Venue} [Finite L] [Nonempty L]

structure Notes (r : Raster V L) (x : L → s.Data) : Prop where
  top : s.high.Writes r (s.up ∘ x)
  row (i) : s.low.Writes r (s.down i ∘ x)
  stamp (j) : s.mint.Stamp r (s.cash j ∘ x)

variable [SaveAPI] {s} {w : View V} {r : Raster V L} {z : L → s.Base}
  {t : Test s.params s.Base}

lemma Notes.ready (h : s.Notes r (Prod.fst ∘ z)) (k : s.Shows w r z t) (j : s.Col) :
    t.Ready s.a s.D (s.chipPin j) where
  bit := (k.good _).mpr (((h.stamp j).typed w).mono (info_map_le _
    (fun c => (Mint.bit c : s.O))))
  noise i := (k.good _).mpr (((h.stamp j).typed w).mono (info_map_le _
    (fun c => (Mint.noise (some i) c : s.O))))
  quiet i := (k.quiet _).mpr fun hp =>
    ((h.stamp j).quiet_noise (w := w) (hp ▸ s.cols_two j) (some i)).mono
      (info_map_le _ (fun a : ℤ => (a : s.O)))
  tag i := (k.tag ..).mpr ((h.stamp j).tag w (some i))

lemma Notes.bit (h : s.Notes r (Prod.fst ∘ z)) (k : s.Shows w r z t)
    (hp : w.p = s.q) (j : s.Col) :
    t.Quiet (s.chipPin j).bit ↔ w.Quiet r s.o (info (s.cash j ∘ (Prod.fst ∘ z))) := by
  rw [k.quiet]
  constructor
  · intro g
    apply (h.stamp j).quiet (hp ▸ s.cols_two j)
    exact (g hp).mono (fun a b e => Int.cast_injective (α := s.O) e)
  · exact fun g _ => g.mono (info_map_le _ (fun c => (Mint.bit c : s.O)))

lemma Notes.syncope (h : s.Notes r (Prod.fst ∘ z)) (k : s.Shows w r z t)
    {y Q} (assay : s.assay y t Q)
    (patch : w.p = s.q → Q → w.Quiet r s.o (info (Prod.fst ∘ z)) →
      w.Quiet r s.o (info z)) :
    let x := Prod.fst ∘ z
    let low := y ∘ z
    let high := s.up ∘ x
    w.Typed r s.o s.C (info (high+low)) ∧
    w.Tag r s.P s.o s.high.a s.high.b s.high.m (high+low) ∧
    (w.p = s.q → w.Quiet r s.o (info (high+low)) →
      w.Quiet r s.o (info high) ∨ w.Quiet r s.o (s.rest x) →
        w.Quiet r s.o (info z)) := by
  intro x low high
  obtain ⟨good,tag,iffQ,repair⟩ := assay
    (fun i => ⟨(k.good _).mpr ((h.row i).typed w), (k.tag ..).mpr ((h.row i).tag w)⟩)
    (h.ready k)
  refine ⟨((h.top.typed w).sup ((k.good _).mp good)).mono (info_add_le ..),
    (h.top.tag w).add ((k.tag ..).mp tag), ?_⟩
  intro hp sum either
  have q : t.Quiet y := by
    rcases either with g|g
    · refine (k.quiet _).mpr fun _ => (sum.sup g).mono ?_
      simpa [low] using info_sub_le (high+low) high
    · exact iffQ.mpr
        ⟨fun i => (k.quiet _).mpr fun _ =>
          g.mono ((le_iSup (fun i => info (s.down i ∘ x)) i).trans le_sup_left),
          fun j => (h.bit k hp j).mpr (g.mono ((le_iSup (fun j => info (s.cash j ∘ x)) j).trans le_sup_right))⟩
  have eq : high = high+low - low := (add_sub_cancel_right ..).symm
  have hi : w.Quiet r s.o (info high) :=
    eq.symm ▸ (sum.sup ((k.quiet _).mp q hp)).mono (info_sub_le (high+low) low)
  apply patch hp (repair q)
  rw [s.data_code]
  exact hi.sup ((View.Quiet.iSup (fun i => (k.quiet _).mp ((iffQ.mp q).1 i) hp)).sup
    (View.Quiet.iSup (fun j => (h.bit k hp j).mp ((iffQ.mp q).2 j))))

variable (s)


section Choir

variable {n : ℕ}

structure Book (r : Raster V L) (x : L → Fin n → s.Data) : Prop where
  top : s.high.Written r (choir s.up ∘ x)
  row (i) : s.low.Written r (choir (s.down i) ∘ x)
  stamp (j) : s.mint.Stamps r (choir (s.cash j) ∘ x)

omit [SaveAPI] in
lemma Book.notes {s : Ostinato} {x : L → Fin n → s.Data} (h : s.Book r x) (l) :
    s.Notes r (col x l) :=
  ⟨h.top.lane l, fun i => (h.row i).lane l, fun j => h.stamp j l⟩

omit [SaveAPI] in
lemma Book.keeps {s : Ostinato} {x : L → Fin n → s.Data} (h : s.Book r x)
    {M : Type} [Finite M] [Nonempty M] {v : Raster V M}
    {f} (k : Keeps r v f (info x)) :
    s.Book v (x ∘ f) :=
  ⟨h.top.keep (k.mono (info_map_le ..)),fun i => (h.row i).keep (k.mono (info_map_le ..)),
    fun j => (h.stamp j).keeps (k.mono (info_map_le ..))⟩


/-- Aggregate residual. -/
def bank (x : L → Fin n → s.Data) :=
  (⨆ i, info (choir (s.down i) ∘ x)) ⊔ ⨆ j, info (choir (s.cash j) ∘ x)

omit [SaveAPI] [VerticalSystem] [Finite L] [Nonempty L] in
lemma bank_lanes (x : L → Fin n → s.Data) :
    s.bank x = ⨆ l, s.rest (col x l) := by
  unfold bank rest
  rw [iSup_sup_eq,iSup_comm (f := fun l i => info (s.down i ∘ col x l)),
    iSup_comm (f := fun l i => info (s.cash i ∘ col x l))]
  exact congrArg₂ (· ⊔ ·) (iSup_congr (fun _ => info_col _)) (iSup_congr (fun _ => info_col _))

omit [SaveAPI] [VerticalSystem] [Finite L] [Nonempty L] in
lemma ensemble (x : L → Fin n → s.Data) :
    info x = info (choir s.up ∘ x) ⊔ s.bank x := by
  rw [info_col x,info_col (choir s.up ∘ x),bank_lanes,← iSup_sup_eq]
  exact iSup_congr fun l => s.data_code (col x l)

/-- Closing condition: quiet exhaustion at pivot. -/
def Close (r : Raster V L) (z : Code L) (x : L → Fin n → s.Data) (y : L → Fin n → s.O) : Prop :=
  ∀ v ≥ r, ∀ w : View V, w.p = s.q → w.Quiet v s.o (info y) →
    w.Quiet v s.o (info (choir s.up ∘ x)) ∨ w.Quiet v s.o (s.bank x) →
      w.Quiet v s.o z

lemma prepare (look : s.Look V)
    {A : Stack V L} {T : Teller V} {x : L → Fin n → s.Data} {d c}
    (h : s.Book (focus A d) x) (p : Till T A ⟨d,s.o⟩ (info x) c) :
    ∃ (N : Type) (_ : Finite N) (_ : Nonempty N) (B : Stack V N) (g : Clock)
      (j : N → L) (z : Code N) (y : N → Fin n → s.O),
      s.Book (focus B g) (x ∘ j) ∧ s.final.Written (focus B g) y ∧
      Till T B ⟨g,s.o⟩ z c ∧ info (x ∘ j) ≤ z ∧ info y ≤ z ∧
      s.Close (focus B g) z (x ∘ j) y ∧
      energy A ⟨d,s.o⟩ (info x) ≤ energy B ⟨g,s.o⟩ z + n * s.loss * s.C.arch ∧
      ∀ v ≤ info x, energy B ⟨g,s.o⟩ (v.pull j) ≤ energy A ⟨d,s.o⟩ v := by
  obtain ⟨y,hy,N,_,_,B,g,j,z,e,t,k,b,dn,eff⟩ := s.run s.build look p
  have r := h.keeps k
  rw [← e] at r
  refine ⟨_,inferInstance,inferInstance,B,g,j,info z,
    choir (fun b => s.up b.1 + y b) ∘ z,?_⟩
  rw [← e]
  refine ⟨r,.join ?_,t,info_map_le ..,info_map_le ..,?_,b,dn⟩
  · intro l
    have a : s.Notes (focus B g) (Prod.fst ∘ col z l) := r.notes l
    refine ⟨s.box_out hy a.top.box (col z l), ?_,?_⟩
    · intro w; obtain ⟨_,_,k,h,p⟩ := eff l _ le_rfl w; exact (a.syncope k h p).1
    · intro w; obtain ⟨_,_,k,h,p⟩ := eff l _ le_rfl w; exact (a.syncope k h p).2.1
  · intro v hv w hp sum either
    rw [info_col z]
    refine .iSup fun l => ?_
    have a : s.Notes v (Prod.fst ∘ col z l) := (r.keeps (.more hv)).notes l
    obtain ⟨_,_,k,h,p⟩ := eff l _ hv w
    refine (a.syncope k h p).2.2 hp (sum.mono (col_le _ l)) ?_
    rw [s.bank_lanes] at either
    exact either.imp (fun h => h.mono (col_le _ l))
      (fun h => h.mono (le_iSup (fun l => s.rest (Prod.fst ∘ col z l)) l))

end Choir

end Ostinato

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
