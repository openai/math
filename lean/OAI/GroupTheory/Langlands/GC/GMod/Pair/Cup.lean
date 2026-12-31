module

public import OAI.GroupTheory.Langlands.GC.GMod.Cochains
public import OAI.GroupTheory.Langlands.GC.Row.RowPair

/-!
# Cup products in continuous group cohomology
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.GMod.Pair

variable {G J : Type} [Group G] [Group J]
  [TopologicalSpace G] [TopologicalSpace J]
  {A B D : GMod G} (p : Pair A B D)
  {i j k : ℕ}

private theorem cup_mem (h : i+j=k) (x : A.C i) (y : B.C j) :
    Row.cup p.mul h x.1 y.1 ∈ D.homSub (fun a x : G ↦ a*x) k := by
  constructor
  · exact p.cont.comp ((x.2.1.comp (Row.continuous_front h)).prodMk
      (y.2.1.comp (Row.continuous_back h)))
  · intro g t
    unfold Row.cup
    rw [← Row.map_front, ← Row.map_back, c_act, c_act, p.comm]

/-- Cup product on homogeneous cochains. -/
private def cupC (h : i+j=k) : A.C i →+ B.C j →+ D.C k :=
  biadd (fun x y ↦ ⟨_, p.cup_mem h x y⟩)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ AddMonoidHom.map_mul₂ _ _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add _ _ _)

private theorem sign_val (x : D.C k) (i) (t) :
    (sign i x).1 t = sign i (x.1 t) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change -(sign i x).1 t = -sign i (x.1 t)
    rw [ih]

/-- Induced pairing on cochain complexes. -/
def cxPair : Cx.Pair A.cx B.cx D.cx where
  mul h := p.cupC h
  leibniz {i j k} h x y := by
    apply Subtype.ext
    funext t
    let L : i+1+j=k+1 := by omega
    let R : i+(j+1)=k+1 := by omega
    change _ = (p.cupC L (A.cx.d i x) y).1 t + (sign i (p.cupC R x (B.cx.d j y))).1 t
    rw [sign_val]
    exact Row.leibniz p.mul h x.1 y.1 t

theorem cxPair_val (h : i+j=k) (x y) (t) :
    (p.cxPair.mul h x y).1 t =
      p.mul (x.1 (Row.front h t)) (y.1 (Row.back h t)) := by rfl

/-- Cup product in cohomology. -/
abbrev cup (h : i+j=k) : A.H i →+ B.H j →+ D.H k :=
  p.cxPair.cup h

theorem restrict_mul (r : J →ₜ* G) (h : i+j=k) (x y) :
    (D.restrict r).f k (p.cxPair.mul h x y) =
      (p.res r).cxPair.mul h ((A.restrict r).f i x) ((B.restrict r).f j y) := by
  apply Subtype.ext
  funext t
  rw [restrict_val, cxPair_val, cxPair_val, restrict_val, restrict_val,
    Row.map_front, Row.map_back, res_mul]

theorem resH_cup (r : J →ₜ* G) (h : i+j=k) (x y) :
    D.resH r k (p.cup h x y) =
      (p.res r).cup h (A.resH r i x) (B.resH r j y) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  obtain ⟨y,hy,rfl⟩ := B.cx.exists_cls y
  unfold cup resH
  rw [p.cxPair.cup_cls h hx hy, (D.restrict r).h_cls (p.cxPair.cycle h hx hy),
    (A.restrict r).h_cls hx, (B.restrict r).h_cls hy,
    (p.res r).cxPair.cup_cls h ((A.restrict r).cycle hx) ((B.restrict r).cycle hy),
    restrict_mul]

theorem map_cup {A' B' D' : GMod G}
    (q : Pair A' B' D') (f : Hom A A') (g : Hom B B') (e : Hom D D')
    (comm : ∀ x y, e.f (p.mul x y) = q.mul (f.f x) (g.f y))
    (h : i+j=k) (x y) :
    e.H k (p.cup h x y) = q.cup h (f.H i x) (g.H j y) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  obtain ⟨y,hy,rfl⟩ := B.cx.exists_cls y
  unfold cup Hom.H
  rw [p.cxPair.cup_cls h hx hy, e.map.h_cls (p.cxPair.cycle h hx hy),
    f.map.h_cls hx, g.map.h_cls hy,
    q.cxPair.cup_cls h (f.map.cycle hx) (g.map.cycle hy)]
  apply congrArg D'.cx.cls
  exact Subtype.ext (funext fun _ ↦ comm _ _)

end OAI.GroupTheory.Langlands.GC.GMod.Pair
