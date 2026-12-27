module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read.Universal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Cert

/-!
# Compiling the group law test
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read
open Data FP

/-! ## Tuples of expressions

Intended length n+1. Reading at an arbitrary natural index
aliases the last index if necessary.
-/

abbrev Row := List E

def build (n : ℕ) (f : ℕ → E) : Row := (List.range (n+1)).map f

def get (n : ℕ) (x : Row) (i : ℕ) := x.getD (min i n) (const 0)

def vars (n k : ℕ) := build n (fun i => sym (k,i))

def allN (n : ℕ) (f : ℕ → Form) : Form := every ((List.range n).map f)

def eqV (n : ℕ) (x y : Row) : Form :=
  allN (n+1) fun i => eqn (get n x i) (get n y i)

variable {A : Type} [CommRing A] (w : Sym → A)

def point (n : ℕ) (x : Row) : Vec n A := fun i => val w (x.getD i.val (const 0))

@[simp] lemma val_get (n x i) : val w (get n x i) = point w n x (var n i) := rfl

lemma point_build (n f) (i) :
    point w n (build n f) i = val w (f i.val) := by
  simp [point,build,i.isLt]

@[simp] lemma point_nil (n) : point w n [] = 0 := by ext; simp [point]

@[simp] lemma yes_allN (n f) : Yes w (allN n f) ↔ ∀ i : Fin n, Yes w (f i.val) := by
  simp [allN,Fin.forall_iff]

@[simp] lemma yes_eqV (n x y) : Yes w (eqV n x y) ↔ point w n x = point w n y := by
  simp [eqV,funext_iff]

def pack (l : List (ℕ → A)) : Sym → A := fun p => l.getD p.1 0 p.2

def pad {n : ℕ} (x : Vec n A) : ℕ → A := x ∘ var n

def clip (n : ℕ) (f : ℕ → A) : Vec n A := fun i => f i

omit [CommRing A] in
@[simp] lemma clip_pad {n} (x : Vec n A) : clip n (pad x) = x := by
  ext; simp [clip,pad]

@[simp] lemma point_pack (l : List (ℕ → A)) (n k) :
    point (pack l) n (vars n k) = clip n (l.getD k 0) := by
  ext; rw [vars,point_build,val_sym]; rfl

@[simp] lemma pack_apply (l : List (ℕ → A)) (k i) :
    pack l (k,i) = l.getD k 0 i := rfl

variable {α : Type} [Code α]

@[fun_prop] lemma r_build {n : α → ℕ} {f : α → ℕ → E}
    (hn : R n) (hf : R (fun x : α × ℕ => f x.1 x.2)) :
    R (fun x => build (n x) (f x)) := by
  unfold build; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_allN {n : α → ℕ} {f : α → ℕ → Form}
    (hn : R n) (hf : R (fun x : α × ℕ => f x.1 x.2)) :
    R (fun x => allN (n x) (f x)) := by
  unfold allN; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_get : R (fun x : ℕ × Row × ℕ => get x.1 x.2.1 x.2.2) := by
  unfold get; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_vars : R (fun x : ℕ × ℕ => vars x.1 x.2) := by
  unfold vars; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_eqV : R (fun x : ℕ × Row × Row => eqV x.1 x.2.1 x.2.2) := by
  unfold eqV; with_reducible_and_instances fun_prop


/-! ## Basic evaluations -/

def invEq (N : ℕ) (z : E) : Form := eqn (mul z (num N)) (const 1)

def coeff (z : E) (a : Ink) := mul (const a.1) (pow z a.2)

def markE (n : ℕ) (z : E) (s : Script) (x : Row) : E :=
  sum (s.map fun t => mul (coeff z t.1) (prod (t.2.map (get n x))))

def evalE (M : Data) (e : Equation) (x : Row) : E :=
  sum ((ofDegree e.1 e.2).map fun t => mul (const t.1) (prod (t.2.map (get M.n x))))

def lies (M : Data) (x : Row) : Form := every (M.eqns.map (fun e => zero (evalE M e x)))

def ok (M : Data) (x : Row) : Form := both (neg (eqV M.n x [])) (lies M x)

@[simp] lemma yes_invEq (N z) : Yes w (invEq N z) ↔ val w z * N = 1 := by simp [invEq]

@[simp] lemma val_coeff (z a) : val w (coeff z a) = ink (val w z) a := by simp [coeff,ink]

@[simp] lemma val_markE (n z s x) :
    val w (markE n z s x) = mark (val w z) s (point w n x) := by
  simp [markE,mark,evalTerms,Function.comp_def]

@[simp] lemma val_evalE (M e x) :
    val w (evalE M e x) = M.eval e (point w M.n x) := by
  simp [evalE,Data.eval,evalTerms,Function.comp_def]
  rfl

@[simp] lemma yes_lies (M x) : Yes w (lies M x) ↔ M.Lies (point w M.n x) := by
  simp [lies,Lies]

@[simp] lemma yes_ok (M x) : Yes w (ok M x) ↔ M.OK (point w M.n x) := by
  simp [ok,OK]

@[fun_prop] lemma r_invEq : R (fun x : ℕ × E => invEq x.1 x.2) := by
  unfold invEq; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_coeff : R (fun x : E × Ink => coeff x.1 x.2) := by
  unfold coeff; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_markE : R (fun x : ℕ × E × Script × Row => markE x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold markE; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_evalE : R (fun x : Data × Equation × Row => evalE x.1 x.2.1 x.2.2) := by
  unfold evalE; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_lies : R (fun x : Data × Row => lies x.1 x.2) := by
  unfold lies; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_ok : R (fun x : Data × Row => ok x.1 x.2) := by
  unfold ok; with_reducible_and_instances fun_prop


/-! ## Group test -/

section

variable (M : Data) (T : Table) (z : E)

def startV : Row :=
  build M.n fun j => coeff z (T.1.getD j (0,0))

def formulaV (c : LC) (x y : Row) : Row :=
  build M.n fun j => sum ((ofDegree M.d (c.getD j [])).map fun t =>
    mul (coeff z t.1)
      (prod (t.2.map fun p => mul (get M.n x p.1) (get M.n y p.2))))

def gives (x y v : Row) : Form :=
  both (ok M x) <| both (ok M y) <| both (neg (eqV M.n v []))
    (someOf (T.2.map fun c => eqV M.n (formulaV M z c x y) v))

def alignV (x y : Row) : Form :=
  allN (M.n+1) fun i => allN (M.n+1) fun j =>
    eqn (mul (get M.n x i) (get M.n y j)) (mul (get M.n y i) (get M.n x j))

def coherent (x y a b : Row) : Form :=
  both (ok M (startV M T z)) <| both
    (imp (ok M x) <| imp (ok M y)
      (someOf (T.2.map fun c => neg (eqV M.n (formulaV M z c x y) []))))
    (imp (gives M T z x y a) <| imp (gives M T z x y b) (both (ok M a) (alignV M a b)))

def laws (x y t a b u v : Row) : Form :=
  let e := startV M T z
  both (imp (gives M T z x e a) (alignV M a x)) <|
  both (imp (gives M T z x x a) (alignV M a e)) <|
  both (imp (gives M T z e x a) (imp (gives M T z e a b) (alignV M b x))) <|
    imp (gives M T z x y a) <| imp (gives M T z a t u) <|
    imp (gives M T z x t b) <| imp (gives M T z b y v) (alignV M u v)

local notation "p" => point w M.n

@[simp] lemma point_startV :
    p (startV M T z) = M.start T (val w z) := by
  ext; simp [startV,point_build,start]

@[simp] lemma point_formulaV (c x y) :
    p (formulaV M z c x y) = M.formula (val w z) c (p x) (p y) := by
  ext; simp [formulaV,point_build,formula,evalTerms,Function.comp_def]; rfl

@[simp] lemma yes_gives (x y v) :
    Yes w (gives M T z x y v) ↔ M.Gives T (val w z) (p x) (p y) (p v) := by
  simp [gives,Gives]

@[simp] lemma yes_alignV (x y) :
    Yes w (alignV M x y) ↔ M.Align (p x) (p y) := by
  simp [alignV,Align]

@[simp] lemma yes_coherent (x y a b) :
    Yes w (coherent M T z x y a b) ↔ M.Coherent T (val w z) (p x) (p y) (p a) (p b) := by
  simp [coherent,Coherent]

@[simp] lemma yes_laws (x y t a b u v) :
    Yes w (laws M T z x y t a b u v) ↔
      M.Laws T (val w z) (p x) (p y) (p t) (p a) (p b) (p u) (p v) := by
  simp [laws,Laws]

end

def groupTest (M : Data) (N : ℕ) (T : Table) : Form :=
  let z := sym (0,0)
  imp (invEq N z) <| both
    (coherent M T z (vars M.n 1) (vars M.n 2) (vars M.n 3) (vars M.n 4))
    (laws M T z (vars M.n 1) (vars M.n 2) (vars M.n 3) (vars M.n 4)
      (vars M.n 5) (vars M.n 6) (vars M.n 7))

@[fun_prop] lemma r_startV : R (fun x : Data × Table × E => startV x.1 x.2.1 x.2.2) := by
  unfold startV; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_formulaV : R (fun x : Data × E × LC × Row × Row => formulaV x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold formulaV; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_gives : R (fun x : Data × Table × E × Row × Row × Row => gives x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold gives; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_alignV : R (fun x : Data × Row × Row => alignV x.1 x.2.1 x.2.2) := by
  unfold alignV; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_both' {p q : α → Form} (hp : R p) (hq : R q) :
    R (fun x => both (p x) (q x)) := r_both.comp (hp.pair hq)

@[fun_prop] lemma r_imp' {p q : α → Form} (hp : R p) (hq : R q) :
    R (fun x => imp (p x) (q x)) := r_imp.comp (hp.pair hq)

@[fun_prop] lemma r_groupTest : R (fun x : Data × ℕ × Table => groupTest x.1 x.2.1 x.2.2) := by
  dsimp only [groupTest,coherent,laws]
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_Printed : R (fun x : Data × ℕ × Table => x.1.Printed x.2.1 x.2.2) := by
  unfold Printed chartQ ink
  with_reducible_and_instances fun_prop

lemma GroupTest_iff (M N T) :
    M.Printed N T ∧ Fields (groupTest M N T) ↔ Data.GroupTest M N T := by
  simp only [Fields,groupTest,yes_imp,yes_invEq,yes_both,yes_coherent,yes_laws,val_sym,Data.GroupTest]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h B _ z hz
    constructor
    · intro x y a b
      have := h B (pack [fun _ => z,pad x,pad y,pad a,pad b]) hz
      simpa using this.1
    · intro x y t a b u v
      have := h B (pack [fun _ => z,pad x,pad y,pad t,pad a,pad b,pad u,pad v]) hz
      simpa using this.2
  · intro h B _ v hz
    obtain ⟨co,la⟩ := h B _ hz
    exact ⟨co ..,la ..⟩

@[fun_prop] theorem re_GroupTest :
    RE (fun x : Data × ℕ × Table => x.1.GroupTest x.2.1 x.2.2) := by
  simp_rw [← GroupTest_iff]
  with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read
