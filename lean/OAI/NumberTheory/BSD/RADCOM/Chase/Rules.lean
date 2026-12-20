module
public meta import OAI.NumberTheory.BSD.RADCOM.Chase.Engine

/-!
# Inference rules for sheets

Here we assemble the chase program for the operations in the input.
The proof constructors invoked here are in `OAI.NumberTheory.BSD.RADCOM.Tactic.Chase.RuleFacts`.
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase

open Lean
open GenM

/-- Handle to a graph or cut predicate. -/
structure Handle where
  tab : Tab
  e : Expr
  /-- For cuts: a full cut. For arrows: an object projection. These are
  high-traffic nodes, so often should delay generation of fresh witnesses. -/
  proj : Bool := false
  deriving Inhabited

/-- Object info and proofs `full = e.full`, `proj = e.id`. -/
structure Object where
  e : Expr
  full : Handle
  ef : Expr
  proj : Handle
  ep : Expr
  deriving Inhabited

namespace API

def newCut (c : Ctx) (e : Expr) (proj := false) : GenM Handle := do
  let sg := mkApp2 (mkConst `OAI.NumberTheory.BSD.RADCOM.Sheet.Cut.sg) c.sheet e
  return ⟨← addPred (.mem sg), e, proj⟩

def newGraph (e : Expr) (proj := false) : GenM Handle := do
  return ⟨← addPred (.graph e), e, proj⟩

/-- When there's new input X in predicate p, schedule generating an output of f on X.
If `second`, use Y instead of X. -/
private def demand (c : Ctx) (f p : Handle) (delay : Nat) (second := false) : GenM Unit :=
  later p.tab fun a =>
    let x := if second then a.y else a.x
    ⟨delay, f.tab, x, c.cert `value #[f.e, x.e c], fun y =>
      [emit f.tab ⟨x, y, c.cert `generate #[f.e, x.e c]⟩]⟩

/-- For source/target we pass objects whose `e` fields are syntactically the
source and target expressions. -/
def typing (c : Ctx) (f : Handle) (s t : Object) : GenM Unit := do
  now f.tab fun a =>
    [emit t.full.tab ⟨a.y, 0, c.cert `target #[f.e, t.full.e, t.ef, a.x.e c, a.y.e c, a.pf.get]⟩]
  if s.proj.tab != f.tab then
    demand c f s.full 18
    demand c s.proj f 3
    meet c f.tab s.proj.tab false fun a b =>
      if a.x == b.y then []
      else
        [emit f.tab ⟨b.y, a.y, c.cert `via_proj #[
          f.e, s.proj.e, s.ep, a.x.e c, a.y.e c, b.y.e c, a.pf.get, b.pf.get]⟩]

def proj (c : Ctx) (X : Object) : GenM Unit :=
  now X.full.tab fun a =>
    [emit X.proj.tab ⟨a.x, a.x, c.cert `proj_self #[
      X.e, X.full.e, X.proj.e, X.ef, X.ep, a.x.e c, a.pf.get]⟩]

def distinct (c : Ctx) (X Y : Object) (hne : Expr) : GenM Unit :=
  now Y.full.tab fun a =>
    [emit X.proj.tab ⟨a.x, 0, c.cert `proj_ne #[
      X.e, Y.e, hne, X.proj.e, Y.full.e, X.ep, Y.ef, a.x.e c, a.pf.get]⟩]

def stable (c : Ctx) (X : Object) (u : Handle) : GenM Unit :=
  if u.tab == X.full.tab then pure ()
  else do
    demand c X.proj u (if u.proj then 15 else 6)
    meet c u.tab X.proj.tab false fun a b =>
      if a.x == b.y then []
      else
        [emit u.tab ⟨b.y, 0, c.cert `proj_stable #[
          X.e, X.proj.e, X.ep, u.e, a.x.e c, b.y.e c, a.pf.get, b.pf.get]⟩]

def zero (c : Ctx) (f : Handle) (X Y : Expr) (e : Expr) : GenM Unit :=
  now f.tab fun a =>
    if a.y.zero then []
    else [emit 0 ⟨a.y, 0, c.cert `zero_out #[
      f.e, X, Y, e, a.x.e c, a.y.e c, a.pf.get]⟩]

/--
Composition rules. One forward (h and g imply f), one backward (f and h
imply g). To decompose a known f value, it's enough to generate the h value
in between. And to exploit an occurrence of h (e.g. thinking about `h x = 0`),
we might want to apply g to it.
-/
def comp (c : Ctx) (f g h : Handle) (e : Expr) : GenM Unit := do
  demand c h f (if f.proj then 10 else 1)
  demand c g h (if h.proj then 10 else 4) true
  meet c h.tab g.tab true fun a b =>
    [emit f.tab ⟨a.x, b.y, c.cert `comp_in #[
      f.e, g.e, h.e, e, a.x.e c, a.y.e c, b.y.e c, a.pf.get, b.pf.get]⟩]
  meet c f.tab h.tab false fun a b =>
    [emit g.tab ⟨b.y, a.y, c.cert `comp_out #[
      f.e, g.e, h.e, e, a.x.e c, a.y.e c, b.y.e c, a.pf.get, b.pf.get]⟩]

def neg (c : Ctx) (f g : Handle) (e : Expr) : GenM Unit := do
  let send (t : Tab) (lemmaName : Name) (a : Fact) : List Job :=
    let z := Vec.scale c (-1) a.y
    [emit t ⟨a.x, z, c.cert lemmaName #[
      f.e, g.e, e, a.x.e c, a.y.e c, z.e c, Vec.mixCert c 0 (-1) a.y z, a.pf.get]⟩]
  now g.tab (send f.tab `neg_in)
  now f.tab (send g.tab `neg_out)

/-- Pointwise sum relation: generate any third from two. -/
def sum (c : Ctx) (f g h : Handle) (e : Expr) : GenM Unit := do
  demand c g f (if f.proj then 10 else 1)
  demand c h g (if g.proj then 10 else 4)
  demand c g h (if h.proj then 10 else 4)
  let send (t : Tab) (lemmaName : Name) (k : Int) (a b : Fact) : List Job :=
    let z := Vec.axpy c a.y k b.y
    [emit t ⟨a.x, z, c.cert lemmaName #[
      f.e, g.e, h.e, e, a.x.e c, a.y.e c, b.y.e c, z.e c,
      Vec.mixCert c a.y k b.y z, a.pf.get, b.pf.get]⟩]
  meet c g.tab h.tab false (send f.tab `sum_in 1)
  meet c f.tab g.tab false (send h.tab `sum_right (-1))
  meet c f.tab h.tab false (send g.tab `sum_left (-1))

def inclusion (c : Ctx) (p q : Handle) (le : Expr) : GenM Unit :=
  if p.tab == q.tab then pure ()
  else
    now p.tab fun a =>
      [emit q.tab ⟨a.x, 0, c.cert `incl #[p.e, q.e, le, a.x.e c, a.pf.get]⟩]

def bot (c : Ctx) (p : Handle) (e : Expr) : GenM Unit :=
  now p.tab fun a =>
    [emit 0 ⟨a.x, 0, c.cert `bot_out #[p.e, e, a.x.e c, a.pf.get]⟩]

def inf (c : Ctx) (p u v : Handle) (e : Expr) : GenM Unit := do
  if p.tab != u.tab && p.tab != v.tab then
    meet c u.tab v.tab false fun a b =>
      [emit p.tab ⟨a.x, 0, c.cert `inf_in #[
        p.e, u.e, v.e, e, a.x.e c, a.pf.get, b.pf.get]⟩]
  now p.tab fun a =>
    let send (t : Tab) (n : Name) :=
      emit t ⟨a.x, 0, c.cert n #[p.e, u.e, v.e, e, a.x.e c, a.pf.get]⟩
    [send u.tab `inf_left, send v.tab `inf_right]

/-- For sup, introduce via both injections, and decompose by adding
a witness if necessary. A mark table keeps track of already-introduced
span so as not to add witnesses unnecessarily. Decomposing also yields
an introduction. -/
def sup (c : Ctx) (p u v : Handle) (e : Expr) : GenM Unit := do
  let m ← addPred .mark
  let introRule (n : Name) (a : Fact) :=
    [emit m (.mark a.x),
     emit p.tab ⟨a.x, 0, c.cert n #[p.e, u.e, v.e, e, a.x.e c, a.pf.get]⟩]
  now u.tab (introRule `sup_left)
  now v.tab (introRule `sup_right)
  later p.tab fun a =>
    ⟨if p.proj then 5 else 1, m, a.x, c.cert `splitVal #[u.e, v.e, a.x.e c], fun y =>
      let z := Vec.axpy c a.x (-1) y
      [emit u.tab ⟨z, 0, c.cert `split_left #[
         p.e, u.e, v.e, e, a.x.e c, z.e c, Vec.mixCert c a.x (-1) y z, a.pf.get]⟩,
       emit v.tab ⟨y, 0, c.cert `split_right #[
         p.e, u.e, v.e, e, a.x.e c, a.pf.get]⟩]⟩

/-- For map, similarly need witnesses. -/
def map (c : Ctx) (p f u : Handle) (s : Object) (e : Expr) : GenM Unit := do
  let m ← addPred .mark
  meet c u.tab f.tab false fun a b =>
    [emit m (.mark b.y),
     emit p.tab ⟨b.y, 0, c.cert `map_in #[
        p.e, f.e, u.e, e, a.x.e c, b.y.e c, a.pf.get, b.pf.get]⟩]
  later p.tab fun a =>
    ⟨if p.proj then 5 else 1, m, a.x, c.cert `liftVal #[f.e, u.e, a.x.e c], fun x =>
      [emit s.full.tab ⟨x, 0, c.cert `lift_src #[
        p.e, f.e, u.e, e, s.full.e, s.ef, a.x.e c, a.pf.get]⟩,
       emit u.tab ⟨x, 0, c.cert `lift_mem #[
        p.e, f.e, u.e, e, a.x.e c, a.pf.get]⟩,
       emit f.tab ⟨x, a.x, c.cert `lift_eq #[
        p.e, f.e, u.e, e, a.x.e c, a.pf.get]⟩]⟩
  demand c f u (if u.proj then 9 else 3)

/-- For preimage, the intro rule joins three premises (f graph, source,
target membership); use an auxiliary predicate dropping the source premise. -/
def comap (c : Ctx) (p f u : Handle) (s : Object) (e : Expr) : GenM Unit := do
  let w ← addPred (.mem (c.cert `wide #[f.e, u.e]))
  meet c f.tab u.tab true fun a b =>
    [emit w ⟨a.x, 0, c.cert `wide_in #[f.e, u.e, a.x.e c, a.y.e c, a.pf.get, b.pf.get]⟩]
  meet c w s.full.tab false fun a b =>
    [emit p.tab ⟨a.x, 0, c.cert `comap_in #[
       p.e, f.e, u.e, e, s.full.e, s.ef, a.x.e c, a.pf.get, b.pf.get]⟩]
  now p.tab fun a =>
    [emit s.full.tab ⟨a.x, 0, c.cert `comap_src #[
       p.e, f.e, u.e, e, s.full.e, s.ef, a.x.e c, a.pf.get]⟩]
  meet c p.tab f.tab false fun a b =>
    [emit u.tab ⟨b.y, 0, c.cert `comap_out #[
       p.e, f.e, u.e, e, a.x.e c, b.y.e c, a.pf.get, b.pf.get]⟩]
  demand c f p (if p.proj then 5 else 1)
  demand c f s.full 7

/-- One side of a biproduct (see `Cert.Side`). -/
def side (c : Ctx) (X Z p q i : Handle) (e : Expr) : GenM Unit := do
  demand c p Z 2
  demand c i X 5
  let args := #[X.e, Z.e, p.e, q.e, i.e, e]
  meet c i.tab X.tab false fun a b =>
    [emit p.tab ⟨a.y, a.x, c.cert `diag (args ++ #[a.x.e c, a.y.e c, a.pf.get, b.pf.get])⟩]
  now i.tab fun a =>
    if a.y.zero then []
    else [emit q.tab ⟨a.y, 0, c.cert `off (args ++ #[a.x.e c, a.y.e c, a.pf.get])⟩]
  let k ← addPred (.mem (c.cert `kernel #[q.e]))
  let t ← addPred (.mem (c.cert `onKernel #[q.e, Z.e]))
  meet c q.tab 0 true fun a b =>
    [emit k ⟨a.x, 0, c.cert `kernel_in #[q.e, a.x.e c, a.y.e c, a.pf.get, b.pf.get]⟩]
  meet c k Z.tab false fun a b =>
    [emit t ⟨a.x, 0, c.cert `onKernel_in #[q.e, Z.e, a.x.e c, a.pf.get, b.pf.get]⟩]
  meet c p.tab t false fun a b =>
    [emit i.tab ⟨a.y, a.x, c.cert `inv (args ++ #[a.x.e c, a.y.e c, a.pf.get, b.pf.get])⟩]

end API

end OAI.NumberTheory.BSD.RADCOM.Chase
