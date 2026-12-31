module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Chalk
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Press
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Spark

/-!
# Backlighting the local rays

The criterion for generation has two parts.
* On triple probes, plain restriction to a pulse-tinted test detects
  the sector.
* On one edge, two lanes reprobe the displayed values and nominal
  input respectively.

Both can be formulated without imposing Stone tails on tinted tests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct


namespace Return

variable {E : Point} {I : Type} {u : Ultrafilter I} {κ : I → Cardinal.{0}}
  (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
  {X : Type} [AddCommGroup X] [Module E.R X] {Y : Type} [AddCommGroup Y] [Module E.R Y]

def maps (x : Obj T X) : (X →ₗ[E.R] Y) →+ Obj T Y where
  toFun f := map T f x
  map_zero' := map_zero' ..
  map_add' f g := by rw [← sub_eq_iff_eq_add',← map_sub',add_sub_cancel_left]

theorem killed_obj {ℓ} (h : Killed ℓ X) : Killed ℓ (Obj T X) := by
  intro x
  let f : X →ₗ[E.R] X := .id
  have z : ℓ • f = 0 := LinearMap.ext h
  have e : maps T x f = x := map_id ..
  conv_lhs => rhs; rw [← e]
  rw [← map_nsmul,z,map_zero]

end Return

namespace Press

open Function Return

variable {E : Point} {W : Nominal E.R} {B : Album W} (P : Press B)
  {J : Finset ℕ} {ℓ : ℕ} {X Y Z : Test}

/-- Nominal input placed on a fan. -/
def logo (D : ShortFan P.h) : P.seed →ₗ[P.target.R] (P.germ .laurent).val D :=
  P.project _ (B.nomL ..)

/-- Plain test after emittance. -/
theorem plain_emit_scale {Z : Type} [AddCommGroup Z] [Module E.R Z]
    (p : X ≤ Y) (f g : Z →ₗ[E.R] P.Lc Y) (c : ℤ)
    (h : ∀ a ∈ X.labels, ∀ z, B.At a (f z) (c • g z)) (x) :
    P.plain p (P.emit Y f x) = P.plain p (c • P.emit Y g x) := by
  have e (z) : P.raw p (f z) = c • P.raw p (g z) := by
    rw [← map_zsmul]
    exact P.L.at_ext (fun a => by
      by_cases ha : a ∈ X.labels
      · exact P.L.at_plain p (h a ha z)
      · exact P.L.at_off ha)
  rw [map_zsmul,P.plain_emit,P.plain_emit]
  change P.front X _ = c • P.front X _
  rw [← map_zsmul]
  congr 1
  change maps P.T x _ = c • maps P.T x _
  rw [← map_zsmul]
  exact congrArg _ (LinearMap.ext e)

theorem killed_sky (h : Killed ℓ P.M) (X) : Killed ℓ (P.sky X) := by
  have g : Killed ℓ (Obj P.T (P.Lc X)) :=
    killed_obj P.T (h.nominal (P.L.ll_exact P.v X))
  intro x
  obtain ⟨x,rfl⟩ := P.front_surj _ x
  rw [← map_nsmul,g x,map_zero]

/-- On the monochrome tint, virtual move is a plain map times a unit. -/
theorem monochrome (H : Hue P.a ℓ) (p : X ≤ Y) (q : Y ≤ Z) (c : ZMod ℓ)
    (h : ∀ g ∈ X.labels, (H.χ (g Y.root * (g Z.root)⁻¹)).val = c)
    (x) : P.plain p (P.move q x) = P.plain p (ink c (P.plain q x)) := by
  obtain ⟨x,rfl⟩ := P.front_surj _ x
  rw [P.move_front,P.plain_front q x]
  have e (a) (ha : a ∈ X.labels) (z) :
      B.At a (P.dyed q z) ((c.val : ℤ) • P.raw q z) := by
    rw [natCast_zsmul]
    rw [← h a ha]
    have w := H.act_nominal (P.L.ll_exact P.v Y) (a Y.root * (a Z.root)⁻¹) (P.raw q z)
    unfold ink at w
    rw [← w]
    exact P.L.switch_at P.good.toAction q ..
  have b := P.plain_emit_scale p (P.dyed q) (P.raw q) ↑c.val e x
  rw [natCast_zsmul] at b
  exact b

abbrev Ray (J : Finset ℕ) := P.L.Ray P.horizon P.good.toAction P.v J

open Album.Library Finset

variable {P} [NeZero ℓ] {H : Hue P.a ℓ}
  (U : ProfileInk H) (R : P.Ray J)

def rayOne : P.base →ₗ[E.R] Block P.native J :=
  (R.eval 1).comp (U.path P.L.exact P.v)

def rayTwo : P.base →ₗ[E.R] Block P.native J :=
  (R.eval 2).comp (U.wedge P.L.exact P.v)

variable {s : Finset ℕ} {D : ShortFan P.h}

/-- Virtual Laurent reading in test Y. -/
abbrev testAt (P : Press B) {D : ShortFan P.h} (q : X ≤ D.val.test) :
    (P.germ .laurent).val D →ₗ[P.target.R] P.sky X :=
  (P.plain q).comp (P.sea _).subtype

theorem path_test {i j} (ij : i < j) (k : Face J {i,j})
    (d : D.val.face = {i,j}) (r : D.val.root = i)
    (q : X ≤ D.val.test) (c : ℤ)
    (h : ∀ a ∈ X.labels, U.κ (a i * (a j)⁻¹) = c) (w) :
    P.testAt q ((P.germ .laurent).read J D {i,j} (P.expose (rayOne U R) w)) =
      P.testAt q (c • P.logo D w) := by
  rw [P.read_expose]
  refine P.plain_emit_scale q
    ((P.native.read J (wide P.le D) {i,j}).comp (rayOne U R))
    (B.nomL P.M D.val.test P.v) c ?_ w
  intro a ha z
  rw [← map_zsmul,← (H.killed.nominal P.L.exact).of_cast (h a ha).symm z,
    ← U.wire_path P.L.exact P.v z a ij]
  have e := R.read 1 (U.path P.L.exact P.v z) (wide P.le D) {i,j} k.live d.ge
    (by simp [ij.ne]) a
  rw [show (wide P.le D).val.root = i from r] at e
  exact e

omit [NeZero ℓ] in
private theorem at_scale (P : Press B) {g : Labels} {x y : P.Lc X}
    (h : B.At g x y) (c : ℤ) : B.At g (c • x) (c • y) := by
  rw [Album.At,← smul_sub]
  exact Submodule.smul_of_tower_mem _ _ h

theorem cup_test (k : Face J s) (hs : #s = 3) (d : D.val.face = s)
    (q : X ≤ D.val.test) (c : ℤ)
    (h : ∀ a ∈ X.labels, U.pulse (a (rowHead (rowTail s)) * (a (rowHead s))⁻¹) = c) (w) :
    P.testAt q ((P.germ .laurent).read J D s (P.expose (rayTwo U R) w)) =
      P.testAt q (c • (P.germ .laurent).read J D (rowTail s) (P.expose (rayOne U R) w)) := by
  rw [P.read_expose,P.read_expose]
  refine P.plain_emit_scale q
    ((P.native.read J (wide P.le D) s).comp (rayTwo U R))
    ((P.native.read J (wide P.le D) (rowTail s)).comp (rayOne U R)) c ?_ w
  intro a ha z
  have hr : #(rowTail s) = 2 := by rw [card_rowTail k.ne,hs]
  have l : Face J (rowTail s) := ⟨card_pos.mp (by rw [hr]; decide),(rowTail_sub _).trans k.sub⟩
  have f := R.read 1 (U.path P.L.exact P.v z) (wide P.le D) (rowTail s)
    l.live ((rowTail_sub _).trans d.ge) hr a
  have g := R.read 2 (U.wedge P.L.exact P.v z) (wide P.le D) s k.live d.ge hs a
  rw [U.wire_wedge] at g
  unfold rowTail at h
  rw [(H.killed.nominal P.L.exact).of_cast (h a ha).symm,map_zsmul] at g
  exact g.trans (P.at_scale f.symm c)

variable {C : Type} {u : Tape C} (L : Lens J C (P.germ .laurent))

/-- Monochrome detection on contributing sectors. -/
structure Glint where
  pulse : C × ℤ → ℤ
  turn (a n) : pulse (a,n+1) = pulse (a,n) + 1
  detect {D : ShortFan P.h} (k : InPlay J D) {u : Tape C} (p : L.Probe u D)
    (live : L.e u D ≠ 0) :
    ∃ X, ∃ q : X ≤ D.val.test,
      (∀ a ∈ X.labels, ∀ i ∈ D.val.face, ∀ j ∈ D.val.face,
        U.pulse (a j * (a i)⁻¹) = ↑(pulse (u j) - pulse (u i))) ∧
      ∀ x y, P.testAt q x = P.testAt q y → L.e u D x = L.e u D y

variable {U L}

def Glint.spark (G : Glint U L) : L.Spark P.seed where
  path := P.expose (rayOne U R)
  beam := P.expose (rayTwo U R)
  p := P.p_expose _ _ (fun _ => R.p 1 _)
  d := P.d_expose _ (by
    intro x
    rw [rayOne,LinearMap.comp_apply,R.d,U.d_path,map_zero])
  q := P.p_expose _ _ (fun _ => R.p 2 _)
  turn := G.pulse
  turn_add := G.turn
  cup w s u D k p hs := by
    rw [← map_zsmul]
    by_cases n : L.e u D = 0
    · simp [n]
    obtain rfl := L.face p
    obtain ⟨X,q,h,e⟩ := G.detect k.sub p n
    have hr : (rowTail D.val.face).Nonempty :=
      card_pos.mp (by rw [card_rowTail k.ne,hs]; decide)
    exact e _ _ (cup_test U R k hs rfl q _
      (fun a ha => h a ha _ (head_mem k.ne) _ (rowTail_sub _ (head_mem hr))) w)

variable (U L)

/-- Reprobe on a finer color lane. Stability means plain restriction kernel
is stable under the sector projection. -/
structure Lane (i j : ℕ) (u : Tape C) (c : ℤ)
    {D : ShortFan P.h} {X : Test} (q : X ≤ D.val.test) : Prop where
  root : D.val.root = i
  color (a) : a ∈ X.labels → U.κ (a i * (a j)⁻¹) = c
  stable (x y) : P.testAt q x = P.testAt q y →
    P.testAt q (L.e u D x) = P.testAt q (L.e u D y)

variable {L} {A : Easel P.target.R J}

/-- Separation via lanes on an edge. -/
structure Lit (F : L.Display u A) (i j : ℕ) (k : Face J {i,j}) : Prop where
  separate (y) :
    (∀ D p X, ∀ q : X ≤ (D : ShortFan P.h).val.test,
      Lane U L i j u 0 q → P.testAt q (F.showAt {i,j} k D p y) = 0) → y = 0
  weight (w) :
    (∀ D, L.probe {i,j} u D → ∀ X, ∀ q : X ≤ D.val.test,
      Lane U L i j u 1 q → P.testAt q (L.e u D (P.logo D w)) = 0) → w = 0

variable {U}

theorem Glint.injective (G : Glint U L) {F : L.Display u A}
    (vertex : ∀ i l, Surjective (F.into {i} l))
    {i j} (ij : i < j) {k} (lit : Lit U F i j k) :
    Injective (G.spark R).classMap := by
  refine (G.spark R).injective F vertex k (by simp [ij.ne]) (fun w y e => ?_)
  have site (D : ShortFan P.h) (p : L.probe {i,j} u D)
      {X c} (q : X ≤ D.val.test) (l : Lane U L i j u c q) :
      P.testAt q (F.showAt {i,j} k D p y) =
        P.testAt q (L.e u D (c • P.logo D w)) := by
    rw [e]
    exact l.stable _ _ (path_test U R ij k (L.face p) l.root q c l.color w)
  have z : y = 0 := lit.separate y (fun D p _ q l => by
    rw [site D p q l,zero_smul,map_zero,map_zero])
  refine lit.weight w (fun D p _ q l => ?_)
  have h := site D p q l
  rw [z,map_zero,map_zero,one_smul] at h
  exact h.symm

theorem Glint.generate [SysAPI] (G : Glint U L)
    {δ : ℝ} (clear : L.Clear δ) (profile : Easel.Profile P.seed L.stage.whole #J)
    (many : 4 < #J) (inj : Injective (G.spark R).classMap)
    (x : (Block P.native J).H 3) :
    ∃ f : packet W P.a P.v 2, packet.d f = 0 ∧
      (Block P.native J).cls 3 (R.eval 2 f) = x := by
  let D : L.Decoder P.native := ⟨P.relay,P.native_local,δ,clear⟩
  obtain ⟨w,e⟩ := (G.spark R).generate D profile many inj x
  have y : D.down (L.encode.f ((G.spark R).beam w)) =
      rayTwo U R (P.home w) :=
    D.down_encode (fun _ _ => P.back_expose (rayTwo U R) w _ _)
  rw [y] at e
  exact ⟨_,U.d_wedge P.L.exact P.v (P.home w),e⟩

end Press
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
