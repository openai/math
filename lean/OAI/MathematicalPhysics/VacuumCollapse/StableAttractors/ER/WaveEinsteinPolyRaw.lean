module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinNumerator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyRel

/-!
# Polynomiality and homogeneity of `Raw` formulas

Here we supply `polyrel` rules for the algebra library (`ER`).
They are stated on each component; weight signatures in the file.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped PolyRel.Tactic

variable {X R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S)

/-- Generate a rule "if the inputs satisfy `P.rel` at the indicated
weights, then so does the output". For array arguments this is
componentwise (index `i0` etc.). The arities of all arrays are read off
the declaration. Left inputs l0... are X-indexed families, right inputs
r0... ordinary; hypotheses h0...
Convention-dependent (uses the literal names X, R, S, P, and binder
names x, i0, l0, r0, h0, etc.).
-/
scoped syntax "polyweights" ident ident* "[" term,* "]" " : " term (" := " term)? : command

open Lean Meta Elab Command in
elab_rules : command
| `(polyweights $f $vars* [$args,*] : $ret $[ := $pf]?) => do
  let args := args.getElems
  -- Infer arities (explicit arguments). The trailing arguments are
  -- taken as indices of the output, not inputs with weights.
  let (ins, out) ← liftTermElabM do
    let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo f)
    forallTelescopeReducing (← inferType e) fun xs _ => do
      let ys ← xs.filterM (fun x => do return (← x.fvarId!.getDecl).binderInfo.isExplicit)
      if ys.size < args.size then throwErrorAt f "too many input weights"
      let ins ← (ys.take args.size).mapM (fun x => do
        forallTelescopeReducing (← inferType x) fun zs _ => pure zs.size)
      return (ins, ys.size - args.size)
  -- Syntax for the lemma. E.g., each scalar input at weight d gives
  -- (l0 : X → R) (r0 : S) (h0 : P.rel d (fun x => l0 x) r0).
  let ar (n : Nat) (endpt : Ident) : CommandElabM Term := do
    (Array.range n).foldlM (fun t _ => `(_ → $t)) (← `($endpt))
  let P := mkIdent `P
  let X := mkIdent `X
  let x := mkIdent `x
  let relate (w l r : Term) (n : Nat) : CommandElabM Term := do
    let is := (Array.range n).map fun i => mkIdent (.mkSimple s!"i{i}")
    let t ← `(PolyRel.rel $P $w (fun $x => $l $is*) ($r $is*))
    if n == 0 then return t else `(∀ $is:ident*, $t)
  let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  for v in vars do
    binders := binders.push (← `(bracketedBinder| ($v : ℤ)))
  let mut ls := #[]
  let mut rs := #[]
  for w in args, n in ins, k in [:args.size] do
    let l := mkIdent (.mkSimple s!"l{k}")
    let r := mkIdent (.mkSimple s!"r{k}")
    let h := mkIdent (.mkSimple s!"h{k}")
    binders := binders.push (← `(bracketedBinder| ($l : $X → $(← ar n (mkIdent `R)))))
    binders := binders.push (← `(bracketedBinder| ($r : $(← ar n (mkIdent `S)))))
    let lx ← `($l $x)
    binders := binders.push (← `(bracketedBinder| ($h : $(← relate w lx r n))))
    ls := ls.push lx
    rs := rs.push r
  let res ← relate ret (← `($f $ls*)) (← `($f $rs*)) out
  let pf ← match pf with
    | some p => pure p
    | none => `(by delta $f:ident; polyrel)
  let name := mkIdentFrom f (f.getId.str "polyrel")
  elabCommand (← `(theorem $name:ident $binders* : $res := $pf))

/-! ## Raw -/

polyweights half [] : 0
polyweights unpack a [a] : a

polyweights pack a [a] : a := by
  refine fun p => Sym2.inductionOn p (fun i j => ?_)
  change P.rel a
    (fun x => half * (l0 x i j + l0 x j i)) (half * (r0 i j + r0 j i))
  polyrel

polyweights Raw.aux a [a, a, a, a] : a := by
  intro i
  cases i <;> simp only [Raw.aux] <;> polyrel

polyweights Raw.z a [a] : a
polyweights Raw.conn a [a] : a
polyweights Raw.T a [a] : a
polyweights Raw.b a [a] : a
polyweights Raw.mv a b [a, b] : a+b
polyweights Raw.tr a b [a, b] : a+b
polyweights Raw.raiseBoth a b [a, b] : 2*a+b
polyweights Raw.rev a b [a, -a, b] : b
polyweights Raw.symMul a b [a, b] : a+b

theorem Raw.wave.polyrel (a b : ℤ) {ι : Type*}
    (u : X → Ten R) (v : Ten S)
    (hu : ∀ i, P.rel a (fun x => u x i) (v i))
    (p : X → Four (Four (ι → R))) (q : Four (Four (ι → S)))
    (hp : ∀ i j k, P.rel b (fun x => p x i j k) (q i j k)) :
    ∀ i, P.rel (a+b) (fun x => wave (u x) (p x) i) (wave v q i) := by
  delta wave
  polyrel

polyweights Raw.div a b d [a, d, b, b+d] : a+b+d
polyweights Raw.lorenz a b [a, b] : a+b
polyweights Raw.gamma a b [a, b] : a+b
polyweights Raw.quadratic a b [a, b] : 2*(a+b)
polyweights Raw.dLorenz a d [-a, a+d, a+2*d] : 2*d
polyweights Raw.ric a d [-a, a+d, a+2*d] : 2*d
polyweights Raw.physD a d [a, a+d, d] : a+d
polyweights Raw.physDDlow a d [a, a+d, d, 2*d] : a+2*d
polyweights Raw.ricPhys a d [a, -a, a+d, a+2*d, d, 2*d] : 2*d
polyweights Raw.einPhys a d [a, -a, a+d, a+2*d, d, 2*d] : 2*d

polyweights Raw.gSourceUpper d [0, d] : d
polyweights Raw.gSource d [0, 0, d] : d
polyweights Raw.dGSource d e [0, 0, d, e, d+e] : d+e
polyweights Raw.C d [0, 0, d, d] : d
polyweights Raw.dC d [0, 0, d, 2*d, d, 2*d] : 2*d
polyweights Raw.B d c [0, 0, d, c, c+d] : c+d
polyweights Raw.stress d [0, 0, d, 2*d, d, 2*d, 2*d, 2*d] : 2*d
polyweights Raw.low d [0, 0, d, d, 2*d, 2*d, 2*d] : 2*d
polyweights Raw.reduced d [0, 0, d, 2*d, d, 2*d, 2*d, 2*d] : 2*d
polyweights Raw.J a d b [a, a+d, d, b, b+d] : a+b+d

polyweights Raw.xFirst d b [0, d, d, b] : d+b
polyweights Raw.xPot d b [0, d, 2*d, 2*d, b] : 2*d+b
polyweights Raw.trConn d [0, d, d] : d
polyweights Raw.connAct d b [d, b] : d+b
polyweights Raw.cFirst d b [0, 0, d, d, b] : d+b
polyweights Raw.cPot d b [0, 0, d, d, 2*d, b] : 2*d+b
polyweights Raw.correction d b [0, 0, d, d, b] : d+b
polyweights Raw.boxFirst a d b [a, d, d, b] : a+d+b
polyweights Raw.eFirst d b [0, 0, d, d, b] : d+b

/-! ## Input -/

polyweights Inp.ein d [d * IdI.weight i0, 0] : 2*d
polyweights Inp.C d [d * IdI.weight i0, 0] : d
polyweights Inp.dC d [d * IdI.weight i0, 0] : 2*d
polyweights Inp.stress d [d * IdI.weight i0, 0] : 2*d
polyweights Inp.reduced d [d * IdI.weight i0, 0] : 2*d
polyweights Inp.F d e [d * IdI.weight i0, 0, e] : 2*d+e

polyweights Inp.xLow d b [d * IdI.weight i0, 0, b, b+d] : b+2*d
polyweights Inp.cLow d b [d * IdI.weight i0, 0, b, b+d] : b+2*d
polyweights Inp.xF d b [d * IdI.weight i0, 0, 0, b, b+d, b+2*d] : b+2*d
polyweights Inp.cF d b [d * IdI.weight i0, 0, 0, b, b+d, b+2*d] : b+2*d
polyweights Inp.scale a d e [a, d * IdI.weight i0+e] : (a+d) * IdI.weight i0+e

/-! ## Symbols -/

polyweights Raw.bil a b c [a, b, c] : a+b+c
polyweights Raw.quad a b [a, b] : a+2*b
polyweights Raw.pair a b c [a, b, c] : 2*a+b+c
polyweights Raw.deWitt a b c [a, b, c] : 2*a+b+c
polyweights Raw.symC a b c [a, b, c] : a+b+c
polyweights Raw.symJ a b c [a, b, c] : a+b+c
polyweights Raw.symEin f a c [-a, a, f, c] : 2*f+a+c
polyweights Raw.partner f a [a, f, -a-f] : -a-f
polyweights Raw.liftC f a c [-a, a, f, -a-f, c] : c-a-f
polyweights Raw.readX f a c [a, f, -a-f, c] : a-f+c
polyweights Raw.projTT f a c [-a, a, f, -a-f, c] : c

polyweights Raw.readTT a b [a, b] : 2*a+b := by
  simp only [Fin.forall_fin_two, Raw.readTT, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> polyrel

polyweights Raw.liftTT a b c [a, b, c] : 2*(a+b)+c

theorem Extensions.dotProduct.polyrel (a b : ℤ) {ι : Type*} [Fintype ι]
    (l l' : X → ι → R) (r r' : ι → S)
    (h : ∀ i, P.rel a (fun x => l x i) (r i))
    (h' : ∀ i, P.rel b (fun x => l' x i) (r' i)) :
    P.rel (a+b) (fun x => l x ⬝ᵥ l' x) (r ⬝ᵥ r') := by
  delta dotProduct
  polyrel

polyweights Raw.adapt a b c [a, b, -a-b, c] : c
polyweights Raw.eDrift d f b [0, 0, d, d, f, b] : d+f+b
polyweights Raw.xDrift d f b [0, d, d, f, b] : d+f+b
polyweights Raw.cDrift d f b [0, 0, d, d, f, b] : d+f+b
polyweights Raw.gDrift a b c [a, b, c] : a+b+c
polyweights Raw.freqDrift a b c [a, b, c] : 2*(a+c)+b
polyweights Raw.spin d f [0, 0, d, f, 0, d+f] : d+f

polyweights Raw.ttDrift a b [a, b] : a+b := by
  simp only [Fin.forall_fin_two, Raw.ttDrift, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> polyrel

/-! ## Dual numbers -/

open DualNumber

/-- Induced relation on dual numbers, adding e to weight of tangent. -/
@[expose] def PolyRel.dual (P : PolyRel X R S) (e : ℤ) : PolyRel X R[ε] S[ε] where
  rel d f a :=
    P.rel d (fun x => (f x).fst) a.fst ∧ P.rel (d+e) (fun x => (f x).snd) a.snd
  zero _ := ⟨P.zero _, P.zero _⟩
  rat q := ⟨P.rat q, P.zero _⟩
  add hf hg := ⟨P.add hf.1 hg.1, P.add hf.2 hg.2⟩
  mul hf hg := ⟨P.mul hf.1 hg.1,
    P.add (P.cast (add_assoc ..) (P.mul hf.1 hg.2)) (P.cast (add_right_comm ..) (P.mul hf.2 hg.1))⟩

variable {ι : Type*}

theorem getVar.polyrel (d e : ℤ)
    (f : X → ι → R[ε]) (g : ι → S[ε]) (i : ι)
    (h : (P.dual e).rel d (fun x => f x i) (g i)) :
    P.rel (d+e) (fun x => getVar (f x) i) (getVar g i) :=
  h.2

theorem withVar.polyrel (d e : ℤ)
    (f f' : X → ι → R) (g g' : ι → S) (i : ι)
    (h : P.rel d (fun x => f x i) (g i))
    (h' : P.rel (d+e) (fun x => f' x i) (g' i)) :
    (P.dual e).rel d (fun x => withVar (f x) (f' x) i) (withVar g g' i) :=
  ⟨h, h'⟩

theorem withU.polyrel (e : ℤ)
    (f f' : X → Ten R) (g g' : Ten S)
    (h : ∀ i, P.rel 0 (fun x => f x i) (g i))
    (h' : ∀ i, P.rel e (fun x => f' x i) (g' i)) :
    ∀ i, (P.dual e).rel 0 (fun x => withU (f x) (f' x) i) (withU g g' i) := by
  delta withU
  polyrel

theorem withR.polyrel (e : ℤ)
    (f f' : X → Ten R) (g g' : Ten S) (r : X → R) (s : S)
    (h : ∀ i, P.rel 0 (fun x => f x i) (g i))
    (h' : ∀ i, P.rel e (fun x => f' x i) (g' i))
    (hr : P.rel 0 r s) :
    (P.dual e).rel 0 (fun x => withR (f x) (r x) (f' x)) (withR g s g') := by
  refine ⟨hr, ?_⟩
  simp only [withR, TrivSqZeroExt.snd]
  polyrel

polyweights Inp.linC d e [d * IdI.weight i0, 0, d * IdI.weight i0+e] : d+e
polyweights Inp.linEin d e [d * IdI.weight i0, 0, d * IdI.weight i0+e] : 2*d+e
polyweights Inp.linStress d e [d * IdI.weight i0, 0, d * IdI.weight i0+e] : 2*d+e
polyweights Inp.linReduced d e [d * IdI.weight i0, 0, d * IdI.weight i0+e] : 2*d+e
polyweights Inp.linF d e [d * IdI.weight i0, 0, 0, d * IdI.weight i0+e] : 2*d+e

/-! ## Numerator (matrix operations on weight-zero inputs) -/

theorem PolyRel.prod0 (s : Finset ι)
    (f : ι → X → R) (g : ι → S)
    (h : ∀ i, P.rel 0 (f i) (g i)) :
    P.rel 0 (fun x => ∏ i ∈ s, f i x) (∏ i ∈ s, g i) := by
  rw [← Finset.prod_fn]
  exact Finset.prod_hom_rel P.one fun i _ _ => P.mul (h i)

theorem Extensions.Matrix.det.polyrel [DecidableEq ι] [Fintype ι]
    (f : X → Matrix ι ι R) (g : Matrix ι ι S)
    (h : ∀ i j, P.rel 0 (fun x => f x i j) (g i j)) :
    P.rel 0 (fun x => (f x).det) g.det := by
  simp only [Matrix.det_apply']
  apply P.sum
  intro σ
  refine P.mul (d := 0) (e := 0) ?_ ?_
  · simpa only [map_intCast] using P.rat (↑(σ.sign.val : ℤ))
  · exact P.prod0 _ _ _ fun i => h _ _

theorem Extensions.Matrix.adjugate.polyrel [DecidableEq ι] [Fintype ι]
    (f : X → Matrix ι ι R) (g : Matrix ι ι S)
    (h : ∀ i j, P.rel 0 (fun x => f x i j) (g i j)) (i j : ι) :
    P.rel 0 (fun x => (f x).adjugate i j) (g.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply Matrix.det.polyrel
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  polyrel

polyweights Raw.matrix a [a] : a := by
  simp only [Raw.matrix, Matrix.of_apply]
  polyrel

polyweights Raw.det [0] : 0
polyweights Raw.adj [0] : 0
polyweights Inp.homogen d [d * IdI.weight i0, 0, 0] : 2*d
polyweights Inp.num d [d * IdI.weight i0] : 2*d
polyweights Inp.den d [d * IdI.weight i0] : 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
