module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Products
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Detection

/-! The tail equation at one place, componentwise input to the engine. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Gauge

variable {R V : Type} [Ring R] {J : Finset ℕ} {b : Board}

structure Radio (A : Current R V J b) (v : V) (p : ℕ) where
  X : ↥J → Tail R p
  Y : Edge J → Tail R p
  C : Edge J → Tail R p
  r (e) : X e.x →ₗ[R] Y e
  t (e) : X e.y →ₗ[R] Y e
  π (e) : Y e →ₗ[R] C e
  /-- Unobservable. -/
  N (x) : Submodule R (X x)
  O (e) : Submodule R (Y e)
  /-- Into principal parts. -/
  ix (x) : X x →ₗ[R] A.ob (.vertex x)
  iy (e) : Y e →ₗ[R] A.ob (e.long b)

namespace Radio

variable {A : Current R V J b} {v : V} {p : ℕ} (W : Radio A v p)

def leg (e : Edge J) := (W.π e).comp (W.r e)


structure Wired : Prop where
  read (x) : A.read v x = (W.N x).map (W.ix x)
  obs (e) : A.obs v e = (W.O e).map (W.iy e)
  r_ok (e : Edge J) : ∀ s ∈ W.N e.x, W.r e s ∈ W.O e
  t_ok (e : Edge J) : ∀ s ∈ W.N e.y, W.t e s ∈ W.O e
  inj (e) : Injective (W.iy e)
  root (e s) : W.iy e (W.r e s) = A.see (e.long b) (.vertex e.x) (W.ix e.x s)
  leaf (e s) : W.iy e (W.t e s) = A.see (e.long b) (.vertex e.y) (W.ix e.y s)
  restrict (e) : (W.X e.x).Step (W.Y e) (W.r e)
  move (e) : (W.X e.y).Step (W.Y e) (W.t e)
  cut (e) : (W.Y e).Step (W.C e) (W.π e)
  deep (e n y) : W.iy e y ∈ A.deep v (e.long b) n → y ∈ (W.Y e).deep n
  center (e n y) : W.π e y ∈ (W.C e).deep n →
    A.see (e.view b .mid) (e.long b) (W.iy e y) ∈ A.deep v (e.view b .mid) n


section
variable (j : J.card=4)

theorem one_exists (x : ↥J) :
    J.card=4 → ∃ y, ∃ n, (Edge.mk x y n).step = 1 := by
  intro k
  obtain ⟨e,rfl,s⟩ := Edge.exists_step k x 1 le_rfl (by decide)
  exact ⟨_,_,s⟩

def arc (x : ↥J) : Edge J :=
  ⟨x,(one_exists x j).choose,(one_exists x j).choose_spec.choose⟩

lemma arc_step (x) : (arc j x).step = 1 :=
  (one_exists x j).choose_spec.choose_spec

lemma arc_id (e : Edge J) (he : e.step=1) : arc j e.x = e :=
  Edge.unique j rfl ((arc_step j e.x).trans he.symm)

end

abbrev VX := Tail.pi W.X
abbrev VY := Tail.pi W.Y
abbrev VC (j : J.card=4) := Tail.pi fun x => W.C (arc j x)
abbrev IX : W.VX →ₗ[R] A.P := LinearMap.piMap W.ix
abbrev IY : W.VY →ₗ[R] A.Q := LinearMap.piMap W.iy
abbrev VN : Submodule R W.VX := Submodule.pi Set.univ W.N
abbrev VO : Submodule R W.VY := Submodule.pi Set.univ W.O

variable [Fintype V] (j : J.card=4)


@[instance_reducible]
def fork : Fork R p where
  X := W.VX
  Y := W.VY
  C := W.VC j
  r := LinearMap.pi fun e => W.r e ∘ₗ LinearMap.proj e.x
  t := LinearMap.pi fun e => W.t e ∘ₗ LinearMap.proj e.y
  π := LinearMap.pi fun x => W.π (arc j x) ∘ₗ LinearMap.proj _
  valid := (A.cable.valid v).comap W.IY

lemma diff (x : W.VX) (e) :
    (W.fork j).d x e = W.t e (x e.y) - W.r e (x e.x) := rfl

lemma leg_arc (x : W.VX) (i) :
    (W.fork j).leg x i = W.leg (arc j i) (x i) := rfl

namespace Wired

variable {W} (H : W.Wired)
include H

omit [Fintype V] in
lemma IY_injective : Injective W.IY :=
  fun _ _ h => funext fun i => H.inj i (congrFun h i)

lemma move_d (x : W.VX) :
    W.IY ((W.fork j).d x) = A.cable.d (W.IX x) := by
  funext e
  change W.iy e ((W.fork j).d x e) = _
  rw [diff,map_sub,H.leaf,H.root,Current.diff]
  rfl


omit [Fintype V] in
lemma map_port : A.cable.port v = W.VN.map W.IX := by
  apply le_antisymm
  · intro x hx
    have h i := hx i trivial
    simp only [H.read] at h
    choose a k f using h
    exact ⟨a,fun i _ => k i,funext f⟩
  · rintro _ ⟨x,h,rfl⟩ i _
    simp only [H.read]
    exact ⟨x i,h i trivial,rfl⟩

omit [Fintype V] in
lemma map_wire : A.cable.wire v = W.VO.map W.IY := by
  apply le_antisymm
  · intro x hx
    have h i := hx i trivial
    simp only [H.obs] at h
    choose a k f using h
    exact ⟨a,fun i _ => k i,funext f⟩
  · rintro _ ⟨x,h,rfl⟩ i _
    simp only [H.obs]
    exact ⟨x i,h i trivial,rfl⟩

lemma d_valid (x : W.VX) (hx : x ∈ W.VN) : (W.fork j).d x ∈ (W.fork j).valid := by
  change W.IY _ ∈ A.cable.valid v
  rw [H.move_d]
  apply Cable.valid_d
  rw [H.map_wire,←H.move_d j]
  refine Submodule.mem_map_of_mem (fun e _ => ?_)
  rw [diff]
  exact sub_mem (H.t_ok e _ (hx _ trivial)) (H.r_ok e _ (hx _ trivial))


lemma unobserved (y : W.VY) (hy : y ∈ (W.fork j).valid) : y ∈ W.VO := by
  have h := A.cable.valid_le v (show W.IY y ∈ A.cable.valid v from hy)
  rw [H.map_wire] at h
  obtain ⟨z,k,e⟩ := h
  exact H.IY_injective e ▸ k

lemma pull (y : A.Q) (hy : y ∈ A.cable.valid v) :
    ∃ z ∈ (W.fork j).valid, W.IY z = y := by
  have h := A.cable.valid_le v hy
  rw [H.map_wire] at h
  obtain ⟨z,k,rfl⟩ := h
  exact ⟨z,hy,rfl⟩

lemma map_d (y : W.VY) :
    W.IY y ∈ (A.cable.port v).map A.cable.d ↔ y ∈ W.VN.map (W.fork j).d := by
  rw [H.map_port]
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,e⟩
    exact ⟨x,h,H.IY_injective ((H.move_d j x).trans e)⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,⟨x,h,rfl⟩,(H.move_d j x).symm⟩


lemma live (i : Injective (W.fork j).d) : A.cable.Live v where
  send x h := by
    rw [H.map_port] at h
    obtain ⟨z,h,rfl⟩ := h
    rw [← H.move_d j]
    exact A.cable.valid_le v (H.d_valid j z h)
  rigid x h e := by
    rw [H.map_port] at h
    obtain ⟨z,h,rfl⟩ := h
    rw [← H.move_d j] at e
    rw [show z=0 from i (H.IY_injective (by rw [e,map_zero,map_zero])),map_zero]

lemma rules {h} (L : A.Field h) : (W.fork j).Rules where
  restriction := by
    constructor
    · intro x hx e _
      exact (H.restrict e).1.unit (hx _ trivial)
    · exact fun n x hx e _ => (H.restrict e).2 n _ (hx _ trivial)
  transmission := by
    constructor
    · intro x hx e _
      exact (H.move e).1.unit (hx _ trivial)
    · exact fun n x hx e _ => (H.move e).2 n _ (hx _ trivial)
  proj := by
    constructor
    · intro x hx e _
      exact (H.cut _).1.unit (hx _ trivial)
    · exact fun n x hx e _ => (H.cut _).2 n _ (hx _ trivial)
  detect n := by
    refine ⟨n+1,fun y hy dp e _ => H.deep _ _ _ ?_⟩
    apply L.detect (z := W.IY y) hy n _ e
    intro f hf
    rw [← arc_id j f hf]
    exact H.center _ _ _ (dp f.x trivial)

end Wired


structure Plain : Prop extends W.Wired where
  x (i) : (W.X i).Well
  y (e) : (W.Y e).Well
  c (e) : (W.C e).Well
  full (i) : W.N i = ⊤
  surj (e) : Surjective (W.leg e)
  iso (e) : (W.X e.x).g.IsoBall (W.C e).g (W.leg e)
  reflects (e n z) : W.leg e z ∈ (W.C e).deep n → z ∈ (W.X e.x).deep n
  progress (e : Edge J) (n) : ∀ z ∈ (W.X e.y).deep n, W.t e z ∈ (W.Y e).deep (n+1)

namespace Plain
variable {W} (H : W.Plain) {h : ℝ} (L : A.Field h)
include H

omit [Fintype V] in
lemma vn (x : W.VX) : x ∈ W.VN := by
  intro i _
  simp [H.full]

include L

lemma away : (W.fork j).Away where
  toRules := H.rules j L
  vertex := Tail.Well.pi _ H.x
  edge := Tail.Well.pi _ H.y
  crit := Tail.Well.pi _ (fun _ => H.c _)
  valid x := H.d_valid j x (H.vn x)
  surj z := by
    choose x hx using fun i => H.surj (arc j i) (z i)
    exact ⟨x,funext hx⟩
  iso x := ⟨fun hx i _ => (H.iso (arc j i) _).mp (hx i trivial),
    fun hx i _ => (H.iso (arc j i) _).mpr (hx i trivial)⟩
  reflect n x hx i _ := H.reflects (arc j i) _ _ (hx i trivial)
  progress n x hx e _ := H.progress _ _ _ (hx _ trivial)


lemma works : A.cable.Exact v where
  toLive := H.live L.card (H.away L.card L).injective
  solve y hy := by
    obtain ⟨z,hz,rfl⟩ := H.pull L.card y hy
    obtain ⟨x,rfl⟩ := (H.away L.card L).solve hz
    exact (H.map_d L.card _).mpr ⟨x,H.vn _,rfl⟩

end Plain
end Radio

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
