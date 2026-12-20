module

public import OAI.NumberTheory.BSD.C06.Forge.Play
public import OAI.NumberTheory.BSD.C06.Forge.Rename
public import OAI.NumberTheory.BSD.C06.Forge.Solder
public import OAI.NumberTheory.BSD.C06.Forge.Swing

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06

namespace Edge

theorem parts (c : Color) :
    FParts₂ (base c).scope (twin c).scope ((base c).scope ∪ (twin c).scope) :=
  .of_disjoint (base_twin_disjoint c)

end Edge

namespace Play

open EP Scene Edge
open scoped ComplexOrder

variable {X : Scope → Type*} {Y : Scope → Type*}

structure Lengths (A : Play X) where
  len {s} : X s → Width → ℝ
  rel {s} {x y : X s} : A.rel x y → len x = len y
  nn {s} (x : X s) (W) : 0 ≤ len x W
  pd {s} (x : X s) {W} (h : GoodWidthIn s W) (hp : W.PD s) :
    len x W = A.poly x W
  join {s t u} (d : FParts₂ s t u) (x y) {W V} (h : GoodWidthIn s W) (k : GoodWidthIn t V) :
    len (A.join d x y) (W+V) = len x W * len y V
  rename {s t f} (h : RenameEq s t f) (x) {W} (hw : GoodWidthIn s W) :
    len (A.rename h x) (pullW (graphW s f) W) = len x W
  rising {s} (x : X s) {W} (hw : GoodWidthIn s W) {c z} (hz : GoodRowIn s c z) :
    Boundary.Rising (fun r => len x (W + (r:ℝ) • FMat.outer z))

variable {A : Play X} {B : Play Y}

private theorem Lengths.actual (a : Lengths A) :
    Actual A.P (A.lift a.len a.rel) where
  nn p W := by
    obtain ⟨_, x, rfl⟩ := A.exists_put p
    rw [lift_put]
    exact a.nn x W
  pd p := by
    obtain ⟨_, x, rfl⟩ := A.exists_put p
    simp only [lift_put, scope_put, P_put]
    intro _; exact a.pd x
  rename {p f} := by
    obtain ⟨_, x, rfl⟩ := A.exists_put p
    rw [scope_put]
    intro h
    rw [A.rename_put h.eqImage, lift_put, lift_put]
    exact fun _ => a.rename _ x
  split {p q} := by
    obtain ⟨_, x, rfl⟩ := A.exists_put p
    obtain ⟨_, y, rfl⟩ := A.exists_put q
    rw [scope_put, scope_put]
    intro d
    rw [A.join_put (.of_disjoint d), lift_put, lift_put, lift_put]
    exact fun _ _ => a.join _ x y
  rising p := by
    obtain ⟨_, x, rfl⟩ := A.exists_put p
    rw [scope_put, lift_put]
    intro _ h _ _; exact a.rising x h

namespace Map
variable (m : Map A B)

def Flexible : Prop :=
  ∀ {s t} (x : X t) {M : Width} {d}, AllDiv s → RealSubst M → M.On s t → CanUse t d →
    ∃ y : Y s, B.poly y = pre M (d • A.poly x) ∧
      ∀ {r u v} (z : X r) (old : FParts₂ t r u) (new : FParts₂ s r v),
        B.poly (B.join new y (m.obj z)) =
          pre (M + projW r) (d • A.poly (A.join old x z))

private def forward : Forwards A.P B.P := ⟨m.hom, B.law, m.eq_poly⟩

private theorem expands (h : m.Flexible) : m.forward.Expands := by
  intro p s M d ds hm shape use
  obtain ⟨t, x, rfl⟩ := A.exists_put p
  rw [scope_put] at shape use
  obtain ⟨y, hy, join⟩ := h x ds hm shape use
  refine ⟨B.put y, B.scope_put y, by rwa [P_put, P_put], ?_⟩
  intro r dt ds
  obtain ⟨_, z, rfl⟩ := A.exists_put r
  have e : m.forward.hom.map (A.put z) = B.put (m.obj z) := m.put z
  simp only [scope_put] at dt ds
  rw [e, B.join_put (.of_disjoint ds), A.join_put (.of_disjoint dt), P_put, P_put, scope_put]
  exact join z _ _

end Map

variable {c : Color}

def twinPoly (A : Play X) (x : X (base c).scope) : Poly :=
  A.poly (A.join (parts c) x (A.rename (stdEq c) x))

def Seeds (A : Play X) : Prop :=
  ∃ r : ℝ, r < 1 ∧ ∀ c, ∃ x : X (base c).scope,
    Forge.Scores c 0 r 1 (A.poly x) (A.twinPoly x)

variable (A) (x : X (base c).scope)

private def seed : A.scene.Pair c .M :=
  .ofEdge (A.put x) (base c) (A.scope_put x) (base_color c)

private theorem fresh :
    let z := A.seed x
    let y := z.fresh z.scope
    y.edge = twin c ∧ A.P (A.scene.join z.p y.p) = A.twinPoly x := by
  intro z y
  have eq : off z.scope z.scope = stdRename c :=
    congrArg (fun u => off u u) (A.scope_put x)
  refine ⟨Edge.ext (congrFun eq z.a) (congrFun eq z.b), ?_⟩
  change A.P (A.scene.join (A.put x) (A.scene.rename (A.put x) (off z.scope z.scope))) = _
  rw [eq, A.rename_put (stdEq c), A.join_put (parts c), P_put]
  rfl

variable {r : ℝ} {A x}

private theorem norm (h : Forge.Scores c 0 r 1 (A.poly x) (A.twinPoly x)) :
    (A.seed x).Normalized A.P := by
  intro a b
  change A.P (A.put x) _ = _
  rw [P_put]
  exact (h.diag a b).trans (one_mul _)

private theorem live {x : X (base .M).scope} (hr : r < 1)
    (h : Forge.Scores .M 0 r 1 (A.poly x) (A.twinPoly x)) :
    pairing (A.seed x).arr.turnBoth (A.seed x).arr A.P < 1 := by
  rw [Pair.pairing_testPhase, (A.fresh x).1, (A.fresh x).2]
  exact (h.phase rfl).trans_lt (by simpa)

private theorem anchor (h : Forge.Scores c 0 r 1 (A.poly x) (A.twinPoly x)) :
    pairing (A.seed x).arr (A.seed x).arr A.P = 1 := by
  apply le_antisymm
  · rw [pairing_def, ← Pair.arr_fresh]
    exact A.law.rawPair_le A.positive (norm h) ((norm h).rename A.law _) ((A.seed x).disjoint _).symm
  · rw [Pair.pairing_testPair, (A.fresh x).1, (A.fresh x).2]
    exact le_trans (by simp) h.pair

private theorem start (h : A.Seeds) : Nonempty (A.scene.Anchor A.P) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨_, hx⟩ := h .E
  obtain ⟨_, hb⟩ := h .M
  exact ⟨⟨A.law, _, _, norm hx, norm hb, anchor hx, anchor hb, live hr hb⟩⟩

structure Complete (a : Lengths A) where
  obj (t : Test) : X t.scope
  through (t) {r s : ℚ} : 0 < r+s → a.len (obj t) (t.diag r s) = (r:ℝ) + s
  single (t) : Single t (A.poly (obj t))
  cycle₂ (t u : Test) (d : Disjoint t.scope u.scope) :
    Cycle₂ t u (A.poly (A.join (.of_disjoint d) (obj t) (obj u)))
  cycle₃ (t u v : Test) (d : Disjoint t.scope u.scope)
      (e : Disjoint (t.scope ∪ u.scope) v.scope) :
    Cycle₃ t u v (A.poly (A.join (.of_disjoint e)
      (A.join (.of_disjoint d) (obj t) (obj u)) (obj v)))

private theorem finish {s : A.scene.Anchor A.P} (h : s.Enough) (a : Lengths A) :
    Nonempty (Complete a) := by
  have m (t : Test) : ∃ x : X t.scope, s.Realizes (A.put x) t := by
    obtain ⟨p, hp⟩ := h.realizes t
    obtain ⟨x, rfl⟩ := A.represents hp.hs
    exact ⟨_, hp⟩
  choose x hx using m
  refine ⟨⟨x, ?_, ?_, ?_, ?_⟩⟩
  · intro t _ _ h
    have g := a.actual.through_test A.positive (hx t) h
    rwa [lift_put] at g
  · intro t
    rw [← P_put]
    exact (hx t).single
  · intro t u d
    rw [← P_put, ← join_put]
    exact (hx t).cycle₂ (hx u) d
  · intro t u v d e
    rw [← P_put, ← join_put, ← join_put]
    exact (hx t).cycle₃ (hx u) (hx v) d e

theorem assemble {Z W : Scope → Type*} {C : Play Z} {D : Play W}
    {f : Map A B} {g : Map B C} {h : Map C D}
    (s : A.Seeds) (mf : f.Flexible) (mg : g.Flexible) (mh : h.Flexible)
    (a : Lengths D) : Nonempty (Complete a) := by
  obtain ⟨t⟩ := start s
  exact finish (Forwards.three t A.positive B.positive C.positive
    (f.expands mf) (g.expands mg) (h.expands mh)) a

end Play
end OAI.NumberTheory.BSD.C06
