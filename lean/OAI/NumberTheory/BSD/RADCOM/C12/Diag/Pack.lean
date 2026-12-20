module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter Topology

variable {W V D : Coh}
variable {ι : Type*} {U : Ultrafilter ι}

/-- Compatibility of the termwise representatives: neutral W
terms, presenting the generic objects of the V terms after extension.
Encoded with extra (derived) constructors, to make pack operations
total without using service hypotheses. -/
inductive Fit [W.Strict] [V.Strict] (F : W.Strong V) (U : Ultrafilter ι)
    : (ι → W.C.Ob) → (ι → V.C.Ob) → Prop where
  | of_ae {n b} (h : ∀ᶠ i in U, W.Neutral (n i) ∧
      V.η.ob (b i) = F.g.ob (W.η.ob (n i))) : Fit F U n b
  | zero : Fit F U 0 0
  | one : Fit F U 1 1
  | mul {n n' b b'} : Fit F U n b → Fit F U n' b' → Fit F U (n*n') (b*b')
  | plus {n n' b b'} : Fit F U n b → Fit F U n' b' →
      Fit F U (fun i => n i ⊞ n' i) (fun i => b i ⊞ b' i)
  | line (v : V.Place) (t : ℝ) : Fit F U 1 (fun _ => v.line t)

variable [Small.{1} ι] [UPTheory]

/-- Abbreviation: unrestricted ultralimit over constant system. -/
abbrev Joint (U : Ultrafilter ι) (V D : Coh) := Limit U (fun _ => V) D

class Shifted [V.Here] [D.Here] (L : Joint U V D) : Prop where
  lines : L.Lines (fun _ => V.place none) (D.place none)

section

variable [W.Strict] [V.Strict]

/-- A bundle of D with its termwise bundle presentation, and
additional presentation of its generic object by W-neutrals. -/
structure Pack (F : W.Strong V) (L : Joint U V D) where
  b : L.BLink
  n : ι → W.C.Ob
  fit : Fit F U n b.src

namespace Pack
variable {F : W.Strong V} {L : Joint U V D} (P Q : Pack F L)

theorem ext {P Q : Pack F L} (hb : P.b = Q.b) (hn : P.n = Q.n) : P = Q := by
  cases P; cases Q; cases hb; cases hn; rfl

abbrev src : ι → V.C.Ob := P.b.src
abbrev tgt : D.C.Ob := P.b.tgt
abbrev g : L.g.UPLink := P.b.g
abbrev base : D.G.Ob := D.η.ob P.tgt

lemma bundle : D.Bundle P.tgt := P.b.bundle_tgt

instance : Zero (Pack F L) := ⟨⟨0,0,.zero⟩⟩
instance : One (Pack F L) := ⟨⟨1,1,.one⟩⟩
instance : Inhabited (Pack F L) := ⟨0⟩

instance : Mul (Pack F L) where
  mul P Q := ⟨P.b * Q.b, P.n * Q.n, P.fit.mul Q.fit⟩

instance : Add (Pack F L) where
  add P Q := ⟨P.b.plus Q.b, _, P.fit.plus Q.fit⟩

@[simp] lemma b_zero : (0 : Pack F L).b = 0 := rfl
@[simp] lemma b_one : (1 : Pack F L).b = 1 := rfl
@[simp] lemma b_mul : (P*Q).b = P.b * Q.b := rfl
@[simp] lemma b_plus : (P + Q).b = P.b.plus Q.b := rfl
@[simp] lemma n_zero : (0 : Pack F L).n = 0 := rfl
@[simp] lemma n_one : (1 : Pack F L).n = 1 := rfl
@[simp] lemma n_mul : (P*Q).n = P.n * Q.n := rfl
@[simp] lemma n_plus : (P + Q).n = fun i => P.n i ⊞ Q.n i := rfl
@[simp] lemma tgt_zero : (0 : Pack F L).tgt = 0 := rfl
@[simp] lemma tgt_one : (1 : Pack F L).tgt = 1 := rfl
@[simp] lemma tgt_mul : (P*Q).tgt = P.tgt * Q.tgt := rfl
@[simp] lemma tgt_plus : (P + Q).tgt = P.tgt ⊞ Q.tgt := rfl

instance : Monoid (Pack F L) where
  mul_assoc P Q R := ext (mul_assoc P.b Q.b R.b) (mul_assoc P.n Q.n R.n)
  one_mul P := ext (one_mul P.b) (one_mul P.n)
  mul_one P := ext (mul_one P.b) (mul_one P.n)

/-- The neutral case: sources are the neutral terms themselves (pushed). -/
structure NL : Prop where
  eq : ∀ᶠ i in U, P.src i = F.c.ob (P.n i)

/-- Explicit representatives quoting a given price. -/
structure Quote (xs : ι → W.G.Cut) (x : D.G.Cut) (t : ℝ) : Prop where
  clear : ∀ᶠ i in U, W.Clear (P.n i) (xs i)
  reg : ∀ᶠ i in U, V.Reg (P.src i) (F.g.cut (xs i))
  cut : P.g.Cut (fun i => F.g.cut (xs i)) x
  lim : Tendsto (fun i => V.deg (P.src i) (F.g.cut (xs i))) U (𝓝 t)

/-- Price witness (lower bound). -/
structure Price (x : D.G.Cut) (t : ℝ) : Prop where
  exists_quote : ∃ xs u, P.Quote xs x u ∧ t ≤ u

/-- Exact witness. In the neutral case, also called Out. -/
structure Wit (x : D.G.Cut) : Prop where
  price : P.Price x (D.deg P.tgt x)

/-- Witnessed generic arrow. In the neutral case, these are
the arrows with Out graph. -/
structure Graph (f : D.G.Arr) : Prop where
  integral : D.Integral P.tgt Q.tgt f
  wit : (P + Q).Wit f.graph

/-- Witnessed arrow. -/
structure Arr (f : D.C.Arr) : Prop where
  on : f :ₒ P.tgt ⟶ Q.tgt
  graph : P.Graph Q (D.η.arr f)

/-- Same target and witnessed identity arrow. Does not imply
equality of packs! -/
structure Same : Prop where
  eq : P.tgt = Q.tgt
  graph : P.Graph Q P.base.id

variable {P Q}
variable {xs : ι → W.G.Cut} {x : D.G.Cut} {t u : ℝ}

lemma Graph.on {f} (h : P.Graph Q f) : f :ₒ P.base ⟶ Q.base :=
  h.integral.on

lemma Same.base (h : P.Same Q) : P.base = Q.base :=
  congrArg D.η.ob h.eq

lemma Quote.price (h : P.Quote xs x t) : P.Price x t :=
  ⟨_, _, h, le_rfl⟩

lemma Price.mono (h : P.Price x t) (hl : u ≤ t) : P.Price x u :=
  let ⟨_, _, hq, hu⟩ := h.exists_quote
  ⟨_, _, hq, hl.trans hu⟩

lemma Quote.lower (h : P.Quote xs x t) :
    D.Reg P.tgt x ∧ t ≤ D.deg P.tgt x :=
  P.b.relax.lower h.cut h.reg h.lim

lemma Price.lower (h : P.Price x t) :
    D.Reg P.tgt x ∧ t ≤ D.deg P.tgt x :=
  let ⟨_, _, hq, hu⟩ := h.exists_quote
  ⟨hq.lower.1, hu.trans hq.lower.2⟩

lemma Price.reg (h : P.Price x t) : D.Reg P.tgt x := h.lower.1
lemma Price.le (h : P.Price x t) : t ≤ D.deg P.tgt x := h.lower.2
lemma Price.host (h : P.Price x t) : x ≤ P.base.full := h.reg.le

lemma Wit.reg (h : P.Wit x) : D.Reg P.tgt x := h.price.reg
lemma Wit.le (h : P.Wit x) : x ≤ P.base.full := h.reg.le

lemma Price.wit (h : P.Price x t) (hl : D.deg P.tgt x ≤ t) :
    P.Wit x := ⟨h.mono hl⟩

lemma Wit.exists_quote (h : P.Wit x) : ∃ xs, P.Quote xs x (D.deg P.tgt x) :=
  let ⟨_, _, hq, hu⟩ := h.price.exists_quote
  ⟨_, hu.antisymm hq.lower.2 ▸ hq⟩

theorem wit_iff :
    P.Wit x ↔ ∃ xs : ι → W.G.Cut, (∀ᶠ i in U, W.Clear (P.n i) (xs i)) ∧
      P.b.Recover (fun i => F.g.cut (xs i)) x := by
  constructor
  · intro h
    obtain ⟨xs, hq⟩ := h.exists_quote
    exact ⟨xs, hq.clear, hq.cut, h.reg, hq.reg, hq.lim⟩
  · rintro ⟨xs, hc, h⟩
    exact ⟨(Quote.price (xs := xs) ⟨hc,h.ev,h.cut,h.lim⟩)⟩

variable (P)

/- Chosen packs on saturation sequence and after transport.
No literal compatibility expected; use also on NL. -/

def pre (x : D.G.Cut) : Pack F L :=
  Classical.epsilon fun S =>
    S.tgt = D.pre P.tgt x ∧
    S.Graph P (P.base.incl x) ∧
    (P.NL → S.NL)

def post (x : D.G.Cut) : Pack F L :=
  Classical.epsilon fun S =>
    S.tgt = D.post P.tgt x ∧
    P.Graph S (P.base.proj x) ∧
    (P.NL → S.NL)

def transport (f : D.G.Arr) : Pack F L :=
  Classical.epsilon fun S =>
    S.tgt = D.transport P.tgt f ∧
    P.Graph S f ∧
    (P.NL → S.NL)

end Pack
end

namespace Pack

variable [W.Strict] [V.Here] [D.Here]
variable (F : W.Strong V) (L : Joint U V D) [Shifted L]

def line (t : ℝ) : Pack F L where
  b := (Shifted.lines (L := L)).line t
  n := 1
  fit := .line (V.place none) t

variable {F L}

def shift (t : ℝ) (P : Pack F L) : Pack F L := line F L t * P

variable (t : ℝ) (P : Pack F L)

lemma b_shift : (P.shift t).b = (Shifted.lines (L := L)).shift t P.b := rfl
@[simp] lemma tgt_shift : (P.shift t).tgt = (D.place none).shift t P.tgt := rfl
@[simp] lemma n_shift : (P.shift t).n = P.n := one_mul P.n

end Pack
end OAI.NumberTheory.BSD.RADCOM.Diag
