module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Chamber.Mail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Going
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Warm


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


open SharedCat Log Motion

/-- In a projector corner. -/
structure Nail {R : Type*} [Mul R] (p x : R) : Prop where
  left : p * x = x
  right : x * p = x

def Nailed {I : Type*} {b : PBase W I} (p : I → End W) (X : PCat b) : Prop :=
  ∀ i y z, Nail (p i) (X.e i y z)

/-! ## Negative factor and equations (one triple) -/

section

variable {b l c bl lc z : Region W}

abbrev CX (b : Region W) := CochainComplex (PCat b.stage) ℤ

/-- The negative terms in a factorization and compatibility equations.
`e` and `η` are evaluation and coevaluation, `back` is the signed
negative differential.

Here region names indicate the factors within one triple.
`B`, `F` are the positive complexes on the B and C factors
respectively. -/
structure Tie (h : b.Joint l bl) (j : l.Joint c lc)
    (V : bl.Vacuum Place.cost) (U : lc.Vacuum Place.cost)
    {B : CX b} {F : CX c} (g : Going B) (d : Going F) where
  L : ℤ → PCat l.stage
  thin (n i) : ((L n).l i).Thin
  back (n) : l.soft (L (n+1)) ⟶ l.soft (L n)
  η (n) : V.softD ⟶ h.k.obj (b.soft (B.X n)) (l.soft (L n))
  e (n) : j.k.obj (l.soft (L n)) (c.soft (F.X n)) ⟶ U.softD
  chain_η (n) :
    η n ≫ h.k.map (b.read (g n (n+1))) (𝟙 _) =
      η (n+1) ≫ h.k.map (𝟙 _) (back n)
  chain_e (n) :
    j.k.map (𝟙 _) (c.read (d n (n+1))) ≫ e (n+1) =
      j.k.map (back n) (𝟙 _) ≫ e n
  adj_back (n) :
    l.ι (L (n+1)) ≫ l.up.map (back n) = back n ≫ l.ι (L n)
  adj_η (n) :
    h.upCo (η n) ≫ h.k.map (b.π (B.X n)) (𝟙 _) =
      η n ≫ h.k.map (𝟙 _) (l.ι (L n))
  adj_e (n) :
    j.k.map (l.ι (L n)) (𝟙 _) ≫ j.upEv (e n) =
      j.k.map (𝟙 _) (c.π (F.X n)) ≫ e n
  square (n) : back (n+1) ≫ back n = 0
  bounded (i) : RList.Bounded (fun n => (L n).l i)
  warm_back (n) : (l.pm false).Warm (back n)
  warm_η (n) : (bl.pm false).Warm (η n)
  warm_e (n) : (lc.pm false).Warm (e n)

namespace Tie

variable {h : b.Joint l bl} {j : l.Joint c lc}
  {V : bl.Vacuum Place.cost} {U : lc.Vacuum Place.cost}
  {B : CX b} {F : CX c} {g : Going B} {d : Going F}
  (T : Tie h j V U g d)

/-- Snake, between tensor products with vacuums. -/
def cross (r : bl.Joint c z) (s : b.Joint lc z) (n) :
    r.k.obj V.softD (c.soft (F.X n)) ⟶ s.k.obj (b.soft (B.X n)) U.softD :=
  r.k.map (T.η n) (𝟙 _) ≫
    (h.k.assoc r.k j.k s.k ..).hom ≫
    s.k.map (𝟙 _) (T.e n)

/-- Snake, between extended endpoints. -/
def snake {p p' : Place → End W}
    (r : c.Adds V z p) (s : b.Adds U z p') (n) :
    z.soft (r.extend.obj (F.X n)) ⟶ z.soft (s.extend.obj (B.X n)) :=
  (r.leftSoft _).iso.inv ≫
    T.cross r.joint.swap s.joint n ≫
    (s.unitSoft _).hom

/-- Motion data for the tie. -/
structure Signal (R : Ray W) (a : ∀ n, R.On b (B.X n)) (u : ∀ n, R.On c (F.X n))
    (v : R.Wire V) (w : R.Wire U) where
  act (n) : R.On l (T.L n)
  co (n) : R.Co h (a n) (act n) v (T.η n)
  ev (n) : R.Ev j (act n) (u n) w (T.e n)

end Tie

end

/-! ## Chamber -/

namespace Chamber

section
variable {I : Type*} {u : I → ℝ} (D : Chamber W u)

abbrev region (s : Scope) : Region W := ⟨D.S s, D.closed s⟩

abbrev vac (s : Scope) : (D.region s).Vacuum u where
  p := D.p s
  mem := D.mem s
  idem := D.idem s
  weight := D.weight s

variable {s t z : Scope}

omit [CostLinear ℝ C]
lemma joint (h : Split s t z) :
    (D.region s).Joint (D.region t) (D.region z) :=
  ⟨D.mono h.left, D.mono h.right, fun _ hx _ hy => D.comm h.disjoint hx hy⟩

lemma joinVac (h : Split s t z) :
    Region.VacJoin (D.vac s) (D.vac t) (D.vac z) :=
  ⟨D.joint h, fun i => (D.union s t i).symm.trans (congrArg (fun x => D.p x i) h.union)⟩

lemma adds (h : Split s t z) :
    (D.region s).Adds (D.vac t) (D.region z) (D.p (z \ s)) :=
  ⟨D.joint h, fun i => congrArg (fun x => D.p x i) h.sdiff⟩

end

variable (D : Chamber W Place.cost)

/-- Complex at the target point. -/
abbrev PointX := CochainComplex (PCat ((D.region VX).base (fun _ : Unit => 0))) ℤ

abbrev homeF (q : Fresh) := home (.made q)

/-- Positive data on the auxiliary blocks. -/
structure Fleet (k : ℤ) where
  A (q) : D.C (homeF q)
  go (q) : Going (A q)
  thin (j n i) : (((A (.b j)).X n).l i).Thin
  post (q r : Fresh) :
    D.Morl k (pairL (.made q) (.made r)) (pairR ..) (A q) (A r)
  delay (q r) : (post q r).Delayed 10
  nailed (q n) : Nailed (D.p (homeF q)) ((A q).X n)
  bright (q i n) : Bright ((D.atZone i (A q)).d n (n+1))
  bounded (q i) : RList.Bounded (fun n => ((A q).X n).l i)

namespace Fleet

variable {D} {k : ℤ} (F : D.Fleet k)

/-- Pointwise positive complexes including target. -/
@[instance_reducible]
def allPos (X : D.PointX) (i : Place) : ∀ q, (D.atIndex i).C (home q)
  | .x => X
  | .made q => D.atZone i (F.A q)

/-- Pointwise transfers and triangle comparisons. -/
structure Meet (X : D.PointX) (p : PMor k X X) (i : Place) where
  move (q r : PosLabel) :
    (D.atIndex i).Morl k (pairL q r) (pairR ..) (F.allPos X i q) (F.allPos X i r)
  target : move .x .x = (D.atIndex i).appear (pairL .x .x) p
  pure (q r) : move (.made q) (.made r) = D.atMorl i (F.post q r)
  delay (q r) : (move q r).Delayed 10
  triangle (s : Scope) (a b c : PosLabel)
    (ha : home a ⊆ s) (hb : home b ⊆ s) (hc : home c ⊆ s) :
    PMor.DelEq 10
      (((D.atIndex i).lend (pair_sub ha hb) (move a b)).comp
        ((D.atIndex i).lend (pair_sub hb hc) (move b c)))
      ((D.atIndex i).lend (pair_sub ha hc) (move a c))

variable {s : Scope}

/-- Extend to larger scope and cut. -/
abbrev out (a : Fresh) (ha : homeF a ⊆ s) :
    CochainComplex ((D.region s).pm false).Cat ℤ :=
  ((F.go a).map (D.extend ha)).cut (D.base s).Dcut

/-- Extend transfer and cut. -/
def cutPost (a b : Fresh) (ha : homeF a ⊆ s) (hb : homeF b ⊆ s) :
    PMor k (F.out a ha) (F.out b hb) :=
  ((F.go a).map (D.extend ha)).transmit ((F.go b).map (D.extend hb))
    (D.base s).Dcut _ (D.delayed_lend (pair_sub ha hb) (F.delay a b))

/-- Negative/factorization data per triple. -/
abbrev Link (j : Tri) :=
  Tie (D.joint (splitBL j)) (D.joint (splitLC j))
    (D.vac _) (D.vac _) (F.go (.b j)) (F.go (.c j))

variable (j : Tri)

def Sunk (T : F.Link j) : Prop :=
  ∀ n, Nailed (D.p (VL j)) (T.L n)

/-- Snake relation. -/
def Snakes (T : F.Link j) : Prop :=
  ∃ f : PMor k (F.out (.c j) (splitBL_C j).right) (F.out (.b j) (splitB_LC j).left),
    (∀ n, f.f n =
      T.snake (D.adds (splitBL_C j).swap) (D.adds (splitB_LC j)) n) ∧
    ((F.cutPost (.b j) (.c j) (splitB_LC j).left (splitBL_C j).right).classOf ≫
        f.classOf) =
      (F.cutPost (.b j) (.b j) (splitB_LC j).left (splitB_LC j).left).classOf

end Fleet

variable (R : Ray W)

/-- Wire actions only needed within the auxiliary scope. -/
structure Wires where
  wire (s : Scope) (hs : s ⊆ aux) : R.Wire (D.vac s)
  inside (s hs) : R.Inside (wire s hs)

variable {D R}

/-- Extend an action along a scope inclusion. -/
def Wires.widen (w : D.Wires R) {s t : Scope} (h : s ⊆ t) (ht : t ⊆ aux)
    {X : PCat (D.base s)} (a : R.On (D.region s) X) :
    R.On (D.region t) ((D.extend h).obj X) :=
  R.extend (D.adds (.of_subset h)) a (w.wire _ (Finset.sdiff_subset.trans ht))

/-- Only these transfers used in the equivariant formulas. -/
inductive Crosses : Fresh → Fresh → Prop
  | bb {i j} (h : i ≠ j) : Crosses (.b i) (.b j)
  | bc {i j} (h : i ≠ j) : Crosses (.b i) (.c j)

namespace Fleet

variable {k : ℤ} (F : D.Fleet k)

/-- Cut of a transfer term. -/
def sendPost (q r : Fresh) (n) :
    (D.region _).soft ((D.extend (pairL (.made q) (.made r))).obj ((F.A q).X n)) ⟶
      (D.region _).soft ((D.extend (pairR ..)).obj ((F.A r).X n)) :=
  (D.region _).read (GoingMap.ten (F.delay q r) n)

/-- Actions on positive terms and equivariance of relevant transfers. -/
structure Race (w : D.Wires R) where
  act (q n) : R.On (D.region (homeF q)) ((F.A q).X n)
  safe (q r : Fresh) (h : Crosses q r) (n) :
    R.Safe (D.region (pair (.made q) (.made r)))
      (w.widen (pairL ..) (pair_sub (aux_fresh _) (aux_fresh _)) (act q n))
      (w.widen (pairR ..) (pair_sub (aux_fresh _) (aux_fresh _)) (act r n))
      (F.sendPost q r n)

variable {F} {w : D.Wires R}

/-- Equivariance of a link, given positive actions. -/
abbrev Race.Safe (U : F.Race w) (j) (T : F.Link j) : Prop :=
  Nonempty (T.Signal R (U.act (.b j)) (U.act (.c j))
    (w.wire _ ((splitBL_C j).left.trans (aux_triple j)))
    (w.wire _ ((splitB_LC j).right.trans (aux_triple j))))

variable (F)

/-- Motion condition for this collection of data. -/
def Runs (T : ∀ j, F.Link j) (R : Ray W) : Prop :=
  ∃ (w : D.Wires R) (U : F.Race w), ∀ j, U.Safe j (T j)

end Fleet
end Chamber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
