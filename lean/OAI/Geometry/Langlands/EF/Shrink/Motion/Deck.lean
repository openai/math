module

public import OAI.Geometry.Langlands.EF.Shrink.Frame
public import OAI.Geometry.Langlands.EF.Shrink.Links.LinkOps

/-!
# EF Shrink: deck geometry and coarse patches

Split off a block of upper bits; shear those copies in the remaining bits.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

open Page

def split (u k : ℕ) : Face (u+k) ≃+ Face u × Face k :=
  let e : Fin (u+k) ≃ Fin u ⊕ Fin k := Fintype.equivOfCardEq (by simp)
  { (Equiv.arrowCongr e (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow ..) with
    map_add' := fun _ _ => rfl }

variable {s : Scale} {u k : ℕ}

abbrev Rest (s : Scale) (u : ℕ) := Face (u + s.n^4)
abbrev Shear (s : Scale) (u k : ℕ) := Face k →+ Rest s u

/-- Split off copies to form the next fibration. -/
def cut (f : Fibration s (u+k)) : Fibration s u where
  B := f.B × Face k
  node := {
    toFun y := f.node (y.1.1, (split u k).symm (y.2, y.1.2))
    invFun v :=
      let x := f.node.symm v
      let ca := split u k x.2
      ((x.1, ca.2), ca.1)
    left_inv _ := by simp
    right_inv _ := by simp }

/-- Induced shift. -/
def foldShift (k) (h : Face u × Row s) : Face (u+k) × Row s :=
  ((split u k).symm (h.1, 0), h.2)

theorem cut_node (f : Fibration s (u+k)) (y) :
    (cut f).node y = f.node (y.1.1, (split u k).symm (y.2, y.1.2)) := rfl

theorem twist_cut (f : Fibration s (u+k)) (h) :
    (cut f).twist h = f.twist (foldShift k h) := by
  funext v
  rcases v with ⟨v, r⟩
  obtain ⟨⟨⟨b, a⟩, x⟩, rfl⟩ := (cut f).node.surjective v
  unfold Fibration.twist
  rw [(cut f).node.symm_apply_apply]
  simp only [cut_node, Equiv.symm_apply_apply, foldShift, ← map_add]
  simp

variable (f : Fibration s (u+k))

def bench (n : Node s) : f.B :=
  (f.node.symm n).1

def copy (n : Node s) : Face k :=
  (split u k (f.node.symm n).2).2

theorem bench_twist (h v) :
    bench f (f.twist h v).1 = bench f v.1 := by
  simp [bench, Fibration.twist]

theorem copy_twist (h v) :
    copy f (f.twist h v).1 = copy f v.1 + (split u k h.1).2 := by
  simp [copy, Fibration.twist]

theorem copy_twist_cut (h v) :
    copy f ((cut f).twist h v).1 = copy f v.1 := by
  rw [twist_cut, copy_twist]
  simp [foldShift]

variable (σ : Shear s u k)

/-- Coordinate assembly: shear in the rest, then concatenate. -/
def join : Rest s u × Face k ≃+ Face (u+k) × Row s where
  toFun x :=
    let y := split u (s.n^4) (x.1 + σ x.2)
    ((split u k).symm (y.1, x.2), y.2)
  invFun y :=
    let x := split u k y.1
    ((split u (s.n^4)).symm (x.1, y.2) - σ x.2, x.2)
  left_inv _ := by simp [-map_add]
  right_inv _ := by simp
  map_add' x y := by
    have e : x.1 + y.1 + (σ x.2 + σ y.2) = x.1 + σ x.2 + (y.1 + σ y.2) := add_add_add_comm ..
    simp only [Prod.fst_add, Prod.snd_add, map_add σ, e]
    rw [map_add]
    apply Prod.ext
    · simp only [Prod.fst_add, ← map_add]
      rfl
    · rfl

def arrange : (f.B × Rest s u) × Face k ≃ Cell s where
  toFun x :=
    let y := join σ (x.1.2, x.2)
    (f.node (x.1.1, y.1), y.2)
  invFun v :=
    let y := f.node.symm v.1
    let x := (join σ).symm (y.2, v.2)
    ((y.1, x.1), x.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem arrange_eq (x) : arrange f σ x =
    let y := join σ (x.1.2, x.2)
    (f.node (x.1.1, y.1), y.2) := rfl

theorem join_eq (x) : join σ x =
    let y := split u (s.n^4) (x.1 + σ x.2)
    ((split u k).symm (y.1, x.2), y.2) := rfl

theorem bench_arrange (x) :
    bench f (arrange f σ x).1 = x.1.1 := by
  simp only [bench, arrange_eq, Equiv.symm_apply_apply]

theorem copy_arrange (x) :
    copy f (arrange f σ x).1 = x.2 := by
  simp only [copy, arrange_eq, Equiv.symm_apply_apply, join_eq,
    AddEquiv.apply_symm_apply]

theorem twist_arrange (h x) :
    f.twist (join σ (0, h)) (arrange f σ x) = arrange f σ (x.1, x.2 + h) := by
  have e : join σ (x.1.2, x.2 + h) = join σ (x.1.2, x.2) + join σ (0, h) := by
    rw [← map_add]
    simp
  simp [Fibration.twist, arrange_eq, e]

theorem arrange_shear (x) :
    arrange f σ x = arrange f 0 ((x.1.1, x.1.2 + σ x.2), x.2) := by
  simp only [arrange_eq, join_eq, AddMonoidHom.zero_apply, add_zero]

/-- Origin (copy zero) does not depend on shear. -/
theorem arrange_zero (x) :
    arrange f σ (x, 0) = arrange f 0 (x, 0) := by
  rw [arrange_shear]
  simp

end Motion

/-!
## Scenes

Bundle geometry inputs for a stage; attach the live base vertices.
-/

namespace Motion

open Page

variable {s : Scale} {u k p d : ℕ} {P : Type}

section Shift

variable {S : Type} (f : Fibration s u) (h : S → Face u × Row s)

/-- Links shifting along lanes. -/
def shifts : Links s S where
  pull := {
    toFun x :=
      let y := f.node.symm x.1
      (f.node (y.1, y.2 + (h x.2).1), x.2)
    invFun x :=
      let y := f.node.symm x.1
      (f.node (y.1, y.2 - (h x.2).1), x.2)
    left_inv _ := by simp
    right_inv _ := by simp }
  mask x := (h x.2).2

theorem shifts_src (v i) : (shifts f h).src (v, i) = (f.twist (h i) v, i) := rfl

theorem shifts_symmetric (g) : (shifts f h).Symmetric (f.twist g) := by
  intro v i
  simp [shifts_src, Fibration.twist, add_right_comm]

end Shift

structure Scene (f : Fibration s (u+k)) (p d : ℕ) (P : Type) where
  rack : Rack f p d P
  mark : f.B → Bool
  shear : Shear s u k

variable {f : Fibration s (u+k)}

/-- Liveness of a bench. -/
def onBench (r : Rack f p d P) (b : f.B) : Bool := r.live (f.node (b, 0))

theorem live_eq (r : Rack f p d P) (n) : r.live n = onBench r (bench f n) := by
  obtain ⟨⟨b, c⟩, rfl⟩ := f.node.surjective n
  simpa [Fibration.twist, onBench, bench] using
    r.live_twist (c, 0) (f.node (b, 0), 0)

namespace Scene

variable (M : Scene f p d P)

/-- Live benches. -/
abbrev Z := {b : f.B // onBench M.rack b = true}

/-- Base vertices. -/
abbrev V := M.Z × Rest s u

def loc (x : M.V × Face k) : Cell s :=
  arrange f M.shear ((x.1.1.1, x.1.2), x.2)

theorem bench_loc (x) : bench f (M.loc x).1 = x.1.1.1 := bench_arrange ..

theorem copy_loc (x) : copy f (M.loc x).1 = x.2 := copy_arrange ..

theorem live_loc (x) : M.rack.live (M.loc x).1 = true := by
  rw [live_eq, M.bench_loc]
  exact x.1.1.2

theorem loc_inj : Function.Injective M.loc := by
  rintro ⟨⟨⟨b, h⟩, t⟩, a⟩ ⟨⟨⟨b', h'⟩, t'⟩, a'⟩ e
  cases (arrange f M.shear).injective e
  rfl

theorem exists_loc (v : Cell s) (hv : M.rack.live v.1 = true) : ∃ x, M.loc x = v := by
  obtain ⟨x, rfl⟩ := (arrange f M.shear).surjective v
  rw [live_eq, bench_arrange] at hv
  exact ⟨((⟨x.1.1, hv⟩, x.1.2), x.2), rfl⟩

theorem twist_loc (x h) :
    f.twist (join M.shear (0, h)) (M.loc x) = M.loc (x.1, x.2 + h) :=
  twist_arrange ..

/-- Both directions of travel along rack links. False is backward (pull). -/
def way : Bool → Links s (Fin d)
  | false => M.rack.links
  | true => M.rack.links.flip

theorem undo (b x) : (M.way (!b)).src ((M.way b).src x) = x := by
  cases b
  · exact M.rack.links.flip_src_src x
  · exact M.rack.links.src_flip_src x

theorem symmetric_way (b h) : (M.way b).Symmetric (f.twist h) := by
  have h₁ : M.rack.links.Symmetric (f.twist h) := M.rack.src_twist h
  cases b
  · exact h₁
  · exact h₁.flip

theorem live_way (b v i) :
    M.rack.live ((M.way b).src (v, i)).1.1 = M.rack.live v.1 := by
  have h (x) : M.rack.live ((M.way false).src x).1.1 = M.rack.live x.1.1 :=
    M.rack.lives x.1.1 x.2
  cases b
  · exact h (v, i)
  · rw [← h ((M.way true).src (v, i))]
    rw [show false = !true by rfl, M.undo]

theorem exists_advance (b) (x : M.V × Fin d) :
    ∃ y : (M.V × Fin d) × Face k, ∀ a,
      (M.way b).src (M.loc (x.1, a), x.2) = (M.loc (y.1.1, a + y.2), y.1.2) := by
  generalize e : (M.way b).src (M.loc (x.1, 0), x.2) = z
  rcases z with ⟨v, j⟩
  have hv := M.live_way b (M.loc (x.1, 0)) x.2
  rw [e, M.live_loc] at hv
  change M.rack.live v.1 = true at hv
  obtain ⟨⟨w, c⟩, rfl⟩ := M.exists_loc v hv
  refine ⟨((w, j), c), fun a => ?_⟩
  have he := M.symmetric_way b (join M.shear (0, a)) (M.loc (x.1, 0)) x.2
  rw [e] at he
  simpa only [M.twist_loc, zero_add, add_comm c] using he

def advance (b : Bool) (x : M.V × Fin d) : M.V × Fin d := (M.exists_advance b x).choose.1
def delta (b : Bool) (x : M.V × Fin d) : Face k := (M.exists_advance b x).choose.2

theorem way_loc (b v a i) :
    (M.way b).src (M.loc (v, a), i) =
      (M.loc ((M.advance b (v, i)).1, a + M.delta b (v, i)), (M.advance b (v, i)).2) :=
  (M.exists_advance b (v, i)).choose_spec a

theorem advance_inv (b x) :
    M.advance (!b) (M.advance b x) = x ∧
      M.delta b x + M.delta (!b) (M.advance b x) = 0 := by
  rcases x with ⟨v, i⟩
  have e := M.undo b (M.loc (v, 0), i)
  rw [M.way_loc, M.way_loc, zero_add] at e
  obtain ⟨h, hi⟩ := Prod.mk.inj e
  obtain ⟨hv, hδ⟩ := Prod.mk.inj (M.loc_inj h)
  exact ⟨Prod.ext hv hi, hδ⟩

end Scene

end Motion

/-!
## Coarse patches

At a root cell, expose the small geometry labels reached by all walks of a given
radius. Provide links for gathering cell data from all copies at the endpoints.
-/

namespace Motion

open Page

abbrev Dir (d : ℕ) := Fin d ⊕ Fin d

def dir {d} (b : Bool) (i : Fin d) : Dir d :=
  if b then .inr i else .inl i

abbrev Probe (d k r : ℕ) := Links.Paths (Dir d) r × Face k

def Probe.self {d k r} : Probe d k r := (Links.Paths.nil, 0)

/-- Small labels: live, copy, mark, then for each step the slot and copy at its target. -/
abbrev Label (d k : ℕ) :=
  Bool × Face k × Bool × (Bool → Fin d → Fin d × Face k)

abbrev Patch (d k r : ℕ) :=
  Links.Paths (Dir d) r → Label d k

variable {s : Scale} {u k p d r : ℕ} {P : Type} {f : Fibration s (u+k)}

namespace Scene

variable (M : Scene f p d P)

def jump : Links s (Face k) :=
  shifts f (fun h => join M.shear (0, h))

def walk (r) := ((M.way false).addL (M.way true)).walks r

/-- Walks followed by changing copy. -/
def gather (r) : Links s (Probe d k r) :=
  (M.walk r).chain M.jump

theorem symmetric_walk (r h) : (M.walk r).Symmetric ((cut f).twist h) := by
  rw [twist_cut]
  exact ((M.symmetric_way _ _).addL (M.symmetric_way _ _)).walks _

theorem symmetric_gather (r h) : (M.gather r).Symmetric ((cut f).twist h) := by
  refine (M.symmetric_walk _ _).chain ?_
  rw [twist_cut]
  exact shifts_symmetric _ _ _

def label (n : Node s) : Label d k :=
  (M.rack.live n, copy f n, M.mark (bench f n), fun b i =>
    let y := (M.way b).pull (n, i)
    (y.2, copy f y.1))

theorem label_eq (v : Cell s) : M.label v.1 =
    (M.rack.live v.1, copy f v.1, M.mark (bench f v.1), fun b i =>
      let y := (M.way b).src (v, i)
      (y.2, copy f y.1.1)) := rfl

theorem label_twist (h v) : M.label ((cut f).twist h v).1 = M.label v.1 := by
  have e := M.symmetric_way
  unfold Links.Symmetric at e
  rw [M.label_eq ((cut f).twist h v), M.label_eq v, twist_cut]
  simp only [M.rack.live_twist, copy_twist, bench_twist, e]
  simp [foldShift]

theorem label_loc (v a) : M.label (M.loc (v, a)).1 =
    (true, a, M.mark v.1.1, fun b i => ((M.advance b (v, i)).2, a + M.delta b (v, i))) := by
  rw [M.label_eq (M.loc (v, a))]
  simp only [way_loc, copy_loc, live_loc, bench_loc]

def patch (r) (n : Node s) : Patch d k r :=
  fun w => M.label ((M.walk r).pull (n, w)).1

def land (v : Cell s) (w : Links.Paths (Dir d) r) : Cell s :=
  ((M.walk r).src (v, w)).1

theorem patch_apply (r) (v : Cell s) (w) :
    M.patch r v.1 w = M.label (M.land v w).1 := rfl

theorem patch_twist (r h v) :
    M.patch r ((cut f).twist h v).1 = M.patch r v.1 := by
  funext w
  rw [M.patch_apply r ((cut f).twist h v), M.patch_apply r v]
  unfold land
  rw [M.symmetric_walk r h v]
  exact M.label_twist ..

theorem land_nil (r v) : M.land (r := r) v .nil = v := Links.walk_nil ..

theorem land_cons (v b i) (w : Links.Paths (Dir d) r) :
    M.land v (.cons (dir b i) w) = M.land ((M.way b).src (v, i)).1 w := by
  unfold land walk
  rw [Links.walk_cons]
  cases b <;> rfl

theorem gather_src (r v w h) :
    ((M.gather r).src (v, w, h)).1 = f.twist (join M.shear (0, h)) (M.land v w) := by
  rw [gather, Links.src_chain]
  rfl

theorem gather_self (r v) : ((M.gather r).src (v, .self)).1 = v := by
  rw [Probe.self, gather_src, land_nil]
  rw [show ((0, 0) : Rest s u × Face k) = 0 by rfl, map_zero]
  simp [Fibration.twist]

end Scene

/-- Gather from a specified copy at the endpoint of a walk. -/
def aim (p : Patch d k r) (w : Links.Paths (Dir d) r) (a : Face k) : Probe d k r :=
  (w, a - (p w).2.1)

theorem Scene.gather_aim (M : Scene f p d P)
    {v} {w : Links.Paths (Dir d) r} {y c}
    (e : M.land v w = M.loc (y, c)) (a) :
    ((M.gather r).src (v, aim (M.patch r v.1) w a)).1 = M.loc (y, a) := by
  rw [aim, M.gather_src, M.patch_apply r v, e, M.twist_loc, M.label_loc]
  simp

/-- Two live sites matched on coarse patches. -/
def Match (r : ℕ) (M M' : Scene f p d P)
    (x : M.V × Face k) (x' : M'.V × Face k) : Prop :=
  M.patch r (M.loc x).1 = M'.patch r (M'.loc x').1

variable {M M' : Scene f p d P}

theorem patch_label {v v' : Cell s} (h : M.patch r v.1 = M'.patch r v'.1) :
    M.label v.1 = M'.label v'.1 := by
  have e := congrFun h .nil
  rw [M.patch_apply r v, M'.patch_apply r v', Scene.land_nil, Scene.land_nil] at e
  exact e

theorem patch_live {v v' : Cell s} (h : M.patch r v.1 = M'.patch r v'.1) :
    M.rack.live v.1 = M'.rack.live v'.1 :=
  congrArg Prod.fst (patch_label h)

namespace Match

variable {x : M.V × Face k} {x' : M'.V × Face k}

theorem symm (h : Match r M M' x x') : Match r M' M x' x := Eq.symm h

private theorem labels (h : Match r M M' x x') :
    x.2 = x'.2 ∧ M.mark x.1.1.1 = M'.mark x'.1.1.1 ∧ ∀ b i,
      (M.advance b (x.1, i)).2 = (M'.advance b (x'.1, i)).2 ∧
      M.delta b (x.1, i) = M'.delta b (x'.1, i) := by
  rcases x with ⟨v, a⟩
  rcases x' with ⟨v', a'⟩
  have e := patch_label h
  rw [M.label_loc, M'.label_loc] at e
  obtain ⟨rfl, e⟩ := Prod.mk.inj (Prod.mk.inj e).2
  obtain ⟨hm, e⟩ := Prod.mk.inj e
  refine ⟨rfl, hm, fun b i => ?_⟩
  obtain ⟨hs, hc⟩ := Prod.mk.inj (congrFun (congrFun e b) i)
  exact ⟨hs, add_left_cancel hc⟩

theorem copy (h : Match r M M' x x') : x.2 = x'.2 := h.labels.1

theorem mark (h : Match r M M' x x') : M.mark x.1.1.1 = M'.mark x'.1.1.1 :=
  h.labels.2.1

theorem slot (h : Match r M M' x x') (b i) :
    (M.advance b (x.1, i)).2 = (M'.advance b (x'.1, i)).2 :=
  (h.labels.2.2 b i).1

theorem delta (h : Match r M M' x x') (b i) :
    M.delta b (x.1, i) = M'.delta b (x'.1, i) :=
  (h.labels.2.2 b i).2

theorem step (h : Match (r+1) M M' x x') (b i) :
    Match r M M'
      ((M.advance b (x.1, i)).1, x.2 + M.delta b (x.1, i))
      ((M'.advance b (x'.1, i)).1, x'.2 + M'.delta b (x'.1, i)) := by
  rcases x with ⟨v, a⟩
  rcases x' with ⟨v', a'⟩
  unfold Match at *
  funext w
  have e := congrFun h (.cons (dir b i) w)
  rw [M.patch_apply _ (M.loc (v, a)), M'.patch_apply _ (M'.loc (v', a')),
    M.land_cons, M'.land_cons, M.way_loc, M'.way_loc] at e
  exact e

end Match

end Motion

end OAI.Geometry.Langlands.EF.Shrink
