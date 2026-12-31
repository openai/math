module

public import OAI.NumberTheory.Langlands.DG.AnchorSpot
public import OAI.NumberTheory.Langlands.DG.Shape.ShapePivot
public import OAI.NumberTheory.Langlands.Fock.GridPractice
public import OAI.NumberTheory.Langlands.Fock.CellMatch

/-!
# Tokens for coherence test

We relate an object of a diagram category to a family of generators.
This means: a diagram on the token grid restricts to the object, and
its values in each scenario are charted by those generators.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Token

set_option backward.isDefEq.lazyProjDelta false
open DG _root_.CategoryTheory
open DG.Shape
open DG.Anchor
open scoped Ac

variable {I J K : DG.Shape} {E : Ac.{0}} {A X Y Z : DGCat.{0}}
    (j : E ⥤ A.Obj) (a : Anchor X I A)

abbrev Tokens := Finset ℕ

/-- Scenario. -/
abbrev Scenario (E : Ac.{0}) := ℕ → E

abbrev ListOf (E : Ac.{0}) := Scenario E → E

/-- Shape for a token set. -/
abbrev tok (A : DGCat.{0}) (S : Tokens) := powerK A.bar S

@[instance_reducible]
def test (S : Tokens) (ω : Scenario E) : (tok A S).Obj := spot (Touch.ofFunctor j) S ω

/-- Anchor on tokens. -/
abbrev tokA (A : DGCat.{0}) (S : Tokens) := std (tok A S) A

/-- Evaluation in a scenario. -/
abbrev castAt (S : Tokens) (ω : Scenario E) := (tokA A S).pin (test j S ω)

variable {S T U : Tokens}

@[instance_reducible]
def tokSplit (A : DGCat.{0}) (p : Cut S T U) : CutK (tok A S) (tok A T) (tok A U) :=
  grid.cut _ p

theorem test_split (p : Cut S T U) (ω : Scenario E) :
    (tokSplit A p).hom.obj (test j U ω) = (test j S ω, test j T ω) :=
  spot_split ..

structure Tag (S : Tokens) (x : X.Obj) (u : ListOf E) where
  path : I.Hom (tok A S)
  diag : Diag (tok A S) A
  coord : Scenario E → Cord A
  pull : (a.res (tokA A S) path).obj diag = x
  chart (ω) : Chart j (u ω) ((castAt j S ω).obj diag) (coord ω)

theorem tagged (n : ℕ) (x : X.Obj) :
    Nonempty (Tag j a {n} x (fun ω => ω n)) := by
  refine ⟨⟨(a.atObj x).barMap, A.eta, fun ω => plain j (ω n), ?_, ?_⟩⟩
  · apply a.injective
    erw [← atObj, res_atObj]
    exact DGCat.Obj.pull_eta (a.atObj x)
  · intro ω
    exact chart_plain ..

variable {j a} {x y z : X.Obj} {u v w : ListOf E}
    {r : Tag j a S x u} {s : Tag j a S y v} {t : Tag j a S z w}

/-- Arrows upstairs inducing the given generator arrows in coordinates,
and restricting to the given arrow downstairs. -/
def Rel (r : Tag j a S x u) (s : Tag j a S y v) (f : Cord X)
    (g : ∀ ω, Mor (u ω) (v ω)) : Prop :=
  r.path = s.path ∧ ∃ m, Cord.Links m r.diag s.diag ∧
    (a.res (tokA A S) r.path).wire m = f ∧
    ∀ ω, Plots j (r.coord ω) (s.coord ω) (g ω) ((castAt j S ω).wire m)

theorem rel_id (r : Tag j a S x u) :
    Rel r r (.id x) (fun _ => aid _) :=
  ⟨rfl,_,Cord.links_id _, by rw [Strict.wire_id, r.pull],
    fun ω => by rw [Strict.wire_id]; exact (r.chart ω).id⟩

theorem Rel.seq {f g f' g'} (h : Rel r s f g) (k : Rel s t f' g') :
    Rel r t (f ≫ₛ f') (fun ω => g ω ≫ₐ g' ω) := by
  obtain ⟨e,_,l,p,q⟩ := h
  obtain ⟨e',_,l',p',q'⟩ := k
  exact ⟨e.trans e',_,l.seq l', by rw [Strict.wire_seq _ _ _ (l.align l'), p, e, p'],
    fun ω => by rw [Strict.wire_seq _ _ _ (l.align l')]; exact (q ω).seq (q' ω)⟩

/-- Detection assumptions on generators. -/
structure Detects (j : E ⥤ A.Obj) : Prop where
  pure : (Touch.ofFunctor j).PureTest
  noNeg (x y : E) : A.NoNeg (j.obj x) (j.obj y)

theorem Rel.ext [Stable A] {f f' g g'} (h : Rel r s f g) (k : Rel r s f' g')
    (d : Detects j) (e : ∀ ω, g ω = g' ω) : f = f' := by
  obtain ⟨_,m,l,p,q⟩ := h
  obtain ⟨_,m',l',p',q'⟩ := k
  rw [← p, ← p']
  have : Nonempty (Touch.ofFunctor j).Idx := ⟨(0 : E)⟩
  refine congrArg _ (spot_ext _ d.pure (A := A) ?_ l.src l.tgt l'.src l'.tgt ?_)
  · intro i i'
    exact (d.noNeg _ _).of_iso (r.chart i).links.iso (s.chart i').links.iso
  · intro i
    have h := (q i).ext (q' i) (e i)
    rw [castAt, pin_std] at h
    exact h

def pairList (m : BiAF E E E) (u v : ListOf E) : ListOf E := fun ω => m (u ω) (v ω)

def tokBin (m : Bia A A A) (p : Cut S T U) :
    Bia (tok A S ⤇ A) (tok A T ⤇ A) (tok A U ⤇ A) :=
  binary (tokA ..) (tokA ..) (tokA ..) (tokSplit A p).hom m

theorem is_tokBin (m : Bia A A A) (p : Cut S T U) :
    Binary (tokA ..) (tokA ..) (tokA ..) (tokSplit A p).hom m (tokBin m p) :=
  is_binary ..

variable {b : Anchor Y J A} {c : Anchor Z K A} {σ : Spl I J K}
    {m : BiAF E E E} (P : Weft j m) {M : Bia X Y Z}
    (g : Binary a b c σ P.prod M) (p : Cut S T U)

@[instance_reducible]
def join {x y} (r : Tag j a S x u) (s : Tag j b T y v) :
    Tag j c U (M.obj x y) (pairList m u v) where
  path := fused σ (tokSplit A p) r.path s.path
  diag := (tokBin P.prod p).obj r.diag s.diag
  coord ω := P.join (u ω) (v ω) (r.coord ω) (s.coord ω)
  pull := by rw [g.res_obj (is_tokBin ..) (splines_fused ..), r.pull, s.pull]
  chart ω := by
    rw [castAt, (is_tokBin ..).pin_obj (test_split ..)]
    exact P.mul (r.chart ω) (s.chart ω)

theorem Rel.twin {u' v' x x' y y'}
    {r : Tag j a S x u} {r' : Tag j a S x' u'}
    {s : Tag j b T y v} {s' : Tag j b T y' v'}
    {h k f i} (hr : Rel r r' h f) (hs : Rel s s' k i) :
    Rel (join P g p r s) (join P g p r' s') (M.twin h k)
      (fun ω => m.map (f ω) (i ω)) := by
  obtain ⟨er,_,lr,qr,tr⟩ := hr
  obtain ⟨es,_,ls,qs,ts⟩ := hs
  unfold Rel
  dsimp only [join]
  refine ⟨by rw [er,es],_,lr.twin ls _, ?_, ?_⟩
  · rw [g.res_wire (is_tokBin ..) (splines_fused ..), qr, qs]
  · intro ω
    rw [castAt, (is_tokBin ..).pin_wire (test_split ..)]
    exact P.map (tr ω) (ts ω)


variable {P}

theorem rel_braid {τ : Spl J I K} {n} {Q : Weft j n} {N : Bia Y X Z}
    (h : Binary b a c τ Q.prod N)
    (co : Cocomm σ τ) {β d H} (k : BrMatches P Q β d) (ℓ : LiftTwo a b c σ d H)
    {x y} (r : Tag j a S x u) (s : Tag j b T y v) :
    Rel (join P g p r s) (join Q h p.flip s r) (H.point x y)
      (fun ω => (β (u ω) (v ω)).hom) := by
  have tt : Cocomm (tokSplit A p).hom (tokSplit A p.flip).hom := grid.cocomm _ p
  have lift := is_liftTwo (tokA ..) (tokA ..) (tokA ..) (tokSplit A p).hom d
  unfold Rel
  dsimp only [join]
  refine ⟨fused_swap co _ _ tt ..,_,
    (lift.braid tt (is_tokBin ..) (is_tokBin ..) k.valid).link .., ?_, ?_⟩
  · rw [ℓ.res lift (splines_fused ..), r.pull, s.pull]
  · intro ω
    rw [castAt, lift.pin_at (test_split ..)]
    exact k.plots (r.chart ω) (s.chart ω)

theorem rel_assoc {L B N : DG.Shape}
    {C D W : DGCat.{0}} {d : Anchor C L A} {e : Anchor D B A} {f : Anchor W N A}
    {τ : Spl K L N} {υ : Spl J L B} {ϕ : Spl I B N}
    {n l k} {Q : Weft j n} {R : Weft j l} {V : Weft j k}
    {M₂ : Bia Z C W} {M₃ : Bia Y C D} {M₄ : Bia X D W}
    (g₂ : Binary c d f τ Q.prod M₂) (g₃ : Binary b d e υ R.prod M₃)
    (g₄ : Binary a e f ϕ V.prod M₄)
    (co : Coassoc σ τ υ ϕ)
    {α h H} (q : AssMatches P Q R V α h) (ℓ : LiftThree a b d f σ τ h H)
    {A₃ A₂₃ A₁₂₃ : Tokens} (p₂ : Cut U A₃ A₁₂₃) (p₃ : Cut T A₃ A₂₃)
    (p₄ : Cut S A₂₃ A₁₂₃)
    {x y z} (r : Tag j a S x u) (s : Tag j b T y v) (t : Tag j d A₃ z w) :
    Rel (join Q g₂ p₂ (join P g p r s) t) (join V g₄ p₄ r (join R g₃ p₃ s t))
      (H.point x y z) (fun ω => (α (u ω) (v ω) (w ω)).hom) := by
  have tt : Coassoc (tokSplit A p).hom (tokSplit A p₂).hom (tokSplit A p₃).hom
      (tokSplit A p₄).hom := grid.coassoc _ p p₂ p₃ p₄
  have lift := is_liftThree (tokA ..) (tokA ..) (tokA ..) (tokA ..)
    (tokSplit A p).hom (tokSplit A p₂).hom h
  unfold Rel
  dsimp only [join]
  refine ⟨fused_assoc co _ _ _ _ tt ..,_,
    (lift.assoc tt (is_tokBin ..) (is_tokBin ..)
      (is_tokBin ..) (is_tokBin ..) q.valid).link .., ?_, ?_⟩
  · rw [ℓ.res lift (splines_fused ..) (splines_fused ..), r.pull, s.pull, t.pull]
  · intro ω
    rw [castAt, lift.pin_at (test_split ..) (test_split ..)]
    exact q.plots (r.chart ω) (s.chart ω) (t.chart ω)

end OAI.NumberTheory.Langlands.Fock.Token
