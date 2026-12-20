module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Almanac
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Geometry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)

section Shuffle

variable {X I B : Type}

def shuffle (L : Layout (Ray × I) X) (p : Ray → Equiv.Perm B)
    (x : B → X) (b : B) : X :=
  (L.glue (x b) (fun s => x (p s.1 b))).choose

lemma shuffle_rel (L : Layout (Ray × I) X) (p : Ray → Equiv.Perm B)
    (x : B → X) (b : B) (s : Ray × I) :
    L.rel s (shuffle L p x b) (x (p s.1 b)) :=
  (L.glue (x b) (fun i => x (p i.1 b))).choose_spec s

end Shuffle

variable {K S : Type} [Field K] [MetricSpace S] [Zero S] [SMul ℝ S]

/-- Folding geometry with exact arithmetic cold price. -/
structure Parent (S K : Type) [MetricSpace S] [Zero S] [SMul ℝ S] [Field K] where
  Y : Type
  [metric : MetricSpace Y]
  [smul : SMul ℝ Y]
  [zero : Zero Y]
  J : Type
  [fintype : Fintype J]
  [nonempty : Nonempty J]
  base : S → Y
  fold : J → Duet S ℝ → Y
  cone (j) : ConeMap (fold j)
  common (j x) : fold j (WithLp.toLp _ (x,0)) = base x
  H : Frost Y K
  lists : Lists (dist 0) H.ice

attribute [instance] Parent.metric Parent.smul Parent.zero Parent.fintype Parent.nonempty

def Parent.site (P : Parent S K) (j : P.J) (x : Pages S) : P.Y :=
  P.fold j x.2

structure Bench (P : Parent S K) where
  D : Type
  B : D → Type
  A : Type
  [fD : Fintype D]
  [fB : ∀ d, Fintype (B d)]
  [nB : ∀ d, Nonempty (B d)]
  [fA : Fintype A]
  [nA : Nonempty A]
  j : D → P.J
  perm : ∀ (_ : A) (d : D), Ray → Equiv.Perm (B d)

attribute [instance] Bench.fD Bench.fB Bench.nB Bench.fA Bench.nA

def logsize (X : Type) := Real.log (Nat.card X)

def overhead (n : ℕ) := 1 + Real.log (n+1)

namespace Bench

variable {P : Parent S K} (t : Bench P) {X : t.D → Type}

abbrev Zone (X : t.D → Type) := ∀ d, t.B d → X d

abbrev lay (L : ∀ d, Layout (Pages S) (X d)) : Layout P.Y (t.A × t.Zone X) :=
  (Layout.atom 0 _).prod (.pi fun d => .pi fun _ => (L d).map (P.site (t.j d)))

def twist {I : Type} (L : ∀ d, Layout (Ray × I) (X d)) (T : ∀ d, X d → K) :
    t.A × t.Zone X → K :=
  fun x => ∏ d, ∏ b, T d (shuffle (L d) (t.perm x.1 d) (x.2 d) b)

/-- Price in the parent. -/
def play [∀ d, Finite (X d)] (L : ∀ d, Layout (Pages S) (X d)) (T : ∀ d, X d → K) :=
  P.H.ice.real (t.lay L) (t.twist L T)

def ω (x : t.D → Obj K (Pages S)) : ℝ :=
  let r (d) := (x d).exists_rep.choose
  t.play (fun d => (r d).lay) (fun d => (r d).val)

def sum (f : t.D → ℝ) : ℝ := ∑ d, ∑ _ : t.B d, f d

def copies (l : t.D → ℕ) : ℝ := t.sum (fun d => l d)

def fee (l : t.D → ℕ) :=
  logsize t.A + Nat.card P.J * t.sum (fun d => overhead (l d))

end Bench

/-- A certificate for a rate upper bound. -/
def Cert (x : Obj K (Pages S)) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃P : Parent S K⦄ (t : Bench P) (l : t.D → ℕ),
    t.ω (fun d => x ^ l d) ≤ t.copies l * b + C * t.fee l

def rate (x : Obj K (Pages S)) : ℝ := sInf {b | Cert x b}

/-- The interpage contact construction. -/
def Bonus : Prop :=
  ∀ (K S : Type) [Field K] [NumberField K] [MetricSpace S] [Zero S] [SMul ℝ S],
    Charts S → Rich S K →
    ∀ b, Cert (target K S) b → Nat.card Edge * (2 * Real.log 2) ≤ b

end OAI.NumberTheory.BSD.RADCOM.TPM
