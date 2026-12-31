module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Station

/-! # Marked wires with a battery -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac

variable [LMS.RevalueAPI.{0}]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval}
    {s : Loom U V C e}


/-- Unit-size wire. -/
structure Bean (U : UFrame I) (C : Ac.{0}) [Tensor C]
    [Abel C] [Measured C] [TensorMeasured C] where
  X : Spool U C
  size (i) : len C (Spool.eval U C i X) = 1

namespace Bean

instance : Mul (Bean U C) where
  mul a b := ⟨a.X ⊗ₒ b.X, fun i => by
    change len C (Spool.eval U C i a.X ⊗ₒ Spool.eval U C i b.X) = 1
    simp [a.size, b.size]⟩

omit [LMS.RevalueAPI.{0}] in
lemma ready (a : Bean U C) : Spool.Ready a.X :=
  fun i => (a.size i).symm ▸ one_pos

@[instance_reducible] def wire (s : Loom U V C e) (a : Bean U C) :
    Row (Hall.cat V e.system) := s.dressRow a.ready

lemma wire_dim (s : Loom U V C e) (a : Bean U C) : (a.wire s).dim = 1 := by
  refine tendsto_nhds_unique (Hall.tendsto_dim _) (tendsto_const_nhds.congr fun j => ?_)
  exact ((s.scales.len_eq _).trans (a.size _)).symm

end Bean

/-- The battery. Carries a loom around. -/
structure Pack (s : Loom U V C e) where
  bat : Row (Hall.cat V e.system)
  dim : bat.dim = 1

section

variable {A D : Ac.{0}} [Tensor A] [Tensor D]

def elbow (F : TFun A D) (H : D) (X Y : A) :
    IsoA ((H ⊗ₒ F X) ⊗ₒ F Y) (H ⊗ₒ F (X ⊗ₒ Y)) :=
  (tAssoc ..).trans ((IsoA.refl H).tensor (F.mul X Y))

end

/-- A wire arrow that's an iso almost everywhere on stage. -/
structure Switch (s : Loom U V C e) (a b : Bean U C) where
  f : Mor a.X b.X
  iso : ∀ᶠ j in V.f, ((s.demoAt j).map f).IsIso

namespace Switch

def braid (s : Loom U V C e) (a b : Bean U C) : Switch s (a * b) (b * a) where
  f := (tBraid a.X b.X).hom
  iso := .of_forall fun j => ((s.demoAt j).iso (tBraid a.X b.X)).hom_isIso

variable {a b : Bean U C}

lemma dress_iso (g : Switch s a b) : (s.dress.map g.f).IsIso :=
  (V.arrow_isIso ..).mpr g.iso

def twist (g : Switch s a b) : (a.wire s).Iso (b.wire s) :=
  ⟨g.dress_iso.iso, rfl⟩

end Switch

namespace Pack

variable (p : Pack s)

@[instance_reducible] def row (a : Bean U C) := p.bat * a.wire s

lemma row_dim (a : Bean U C) : (p.row a).dim = 1 := by simp [row, p.dim, Bean.wire_dim]

def bend (a b : Bean U C) : (p.row a * b.wire s).Iso (p.row (a * b)) :=
  ⟨elbow s.dress p.bat.obj a.X b.X, rfl⟩

def bendAt (a b : Bean U C) (j : J) :
    (Hall.atRow (p.row a * b.wire s) j).Iso (Hall.atRow (p.row (a * b)) j) :=
  ⟨elbow (s.demoAt j) (Hall.atRow p.bat j).obj a.X b.X, rfl⟩

variable {a b : Bean U C}

def spin (g : Switch s a b) : (p.row a).Iso (p.row b) :=
  (.mul (.refl p.bat) g.twist)

def spinAt (a b : Bean U C) (j : J)
    (f : IsoA (s.demoAt j a.X) (s.demoAt j b.X)) :
    (Hall.atRow (p.row a) j).Iso (Hall.atRow (p.row b) j) :=
  ⟨(IsoA.refl _).tensor f, rfl⟩

end Pack

local notation "P" => Seat.system e.system

abbrev Mark (p : Pack s) (a : Bean U C) := ∀ j, P (Hall.atRow (p.row a) j)

namespace Mark

variable {p : Pack s} {a b : Bean U C}

def Move (g : Switch s a b) (x : Mark p a) (y : Mark p b) : Prop :=
  ∀ᶠ j in V.f, ∃ f, IsoA.hom f = (s.demoAt j).map g.f ∧ (P).act (p.spinAt a b j f) (x j) = y j

def cyl (x : Mark p a) (b : Bean U C) : Mark p (a * b) :=
  fun j => (P).act (p.bendAt a b j) ((P).mul (x j) (0 : P (Hall.atRow (b.wire s) j)))

def flip (a b : Bean U C) (x : Mark p (a * b)) : Mark p (b * a) :=
  fun j => (P).act (p.spinAt _ _ j ((s.demoAt j).iso (tBraid a.X b.X))) (x j)

def lcyl (a : Bean U C) (x : Mark p b) : Mark p (a * b) := flip b a (x.cyl a)

lemma move_flip (a b : Bean U C) (x : Mark p (a * b)) :
    Move (Switch.braid s a b) x (flip a b x) :=
  .of_forall fun _ => ⟨_, rfl, rfl⟩

lemma radius_move {g : Switch s a b} {x : Mark p a} {y : Mark p b} (h : Move g x y) :
    ∀ᶠ j in V.f, dist (x j) 0 = dist (y j) 0 := by
  filter_upwards [h] with j hj
  obtain ⟨f, -, hf⟩ := hj
  rw [← hf, ← (P).act_zero (p.spinAt _ _ j f), (P).dist_act]

lemma radius_cyl (x : Mark p a) (b : Bean U C) (j : J) :
    dist (x.cyl b j) 0 = dist (x j) 0 := by
  unfold cyl
  erw [← (P).act_zero (p.bendAt a b j), (P).dist_act]
  change dist ((P).mul (x j) (0 : P (Hall.atRow (b.wire s) j))) 0 = _
  rw [← (P).mul_zero_zero (Hall.atRow (p.row a) j) (Hall.atRow (b.wire s) j),
    (P).dist_mul_left]

end Mark

namespace Pack

variable (p : Pack s) {a b : Bean U C}

lemma spin_mark (g : Switch s a b) :
    ∀ᶠ j in V.f, ∀ f, IsoA.hom f = (s.demoAt j).map g.f →
      (Hall.limit V e.system).Mark (p.spin g) j (p.spinAt a b j f) := by
  have h := Hall.mark_of_arrow (p.spin g)
    (fun j => aid (Hall.atRow p.bat j).obj ⊗ₐ (s.demoAt j).map g.f) (by rfl)
  filter_upwards [h] with j hj f hf
  exact hj _ (congrArg (aid _ ⊗ₐ ·) hf)

lemma bend_mark (a b : Bean U C) :
    ∀ᶠ j in V.f, (Hall.limit V e.system).Mark (p.bend a b) j (p.bendAt a b j) := by
  refine (Hall.mark_of_arrow (p.bend a b) (fun j => (p.bendAt a b j).hom) ?_).mono
    (fun _ h => h _ rfl)
  change _ = (tAssoc p.bat.obj (s.dress a.X) (s.dress b.X)).hom ≫ₐ
    aid p.bat.obj ⊗ₐ (s.dress.mul a.X b.X).hom
  rw [s.dress_mul]
  rfl

end Pack

namespace Pack

variable (p : Pack s) {a b : Bean U C} (w : Vista V e.system)

def cyl (x : w.M (p.row a)) (b : Bean U C) : w.M (p.row (a * b)) :=
  w.M.act (p.bend a b) (w.M.mul x 0)

def lcyl (a : Bean U C) (x : w.M (p.row b)) : w.M (p.row (a * b)) :=
  w.M.act (p.spin (Switch.braid s b a)) (p.cyl w x a)

lemma cyl_radius (x : w.M (p.row a)) (b : Bean U C) :
    dist (p.cyl w x b) 0 = dist x 0 := by
  unfold cyl
  rw [← w.M.act_zero (p.bend a b), w.M.dist_act, ← w.M.mul_zero_zero, w.M.dist_mul_left]

variable {w p}

lemma rep_move {g : Switch s a b} {x : Mark p a} {y : Mark p b}
    (h : Mark.Move g x y) {z} (hx : (w.row _).Rep x z) :
    (w.row _).Rep y (w.M.act (p.spin g) z) := by
  refine w.L.rep_act_ae (ha := Hall.rep _) (Hall.rep _) hx (p.spin g) ?_
  filter_upwards [h, p.spin_mark g] with j hj kj
  obtain ⟨f, hf, he⟩ := hj
  exact ⟨_, kj f hf, he⟩

lemma rep_cyl {x : Mark p a} {z} (hx : (w.row _).Rep x z) (b : Bean U C) :
    (w.row _).Rep (x.cyl b) (p.cyl w z b) :=
  w.L.rep_act (ha := Hall.rep _) (Hall.rep _)
    (w.L.rep_mul (ha := Hall.rep _) (hb := Hall.rep _) hx (w.row _).rep_zero)
    (p.bend a b) (p.bendAt a b) (p.bend_mark a b)

lemma strong_move {g : Switch s a b} {x : Mark p a} {y : Mark p b}
    (h : Mark.Move g x y) {z} (hx : (w.row _).Strong x z) :
    (w.row _).Strong y (w.M.act (p.spin g) z) := by
  rw [(rep_move h hx.rep).strong_iff, ← w.M.act_zero (p.spin g), w.M.dist_act]
  exact (hx.rep.strong_iff.mp hx).congr' (Mark.radius_move h)

lemma strong_cyl {x : Mark p a} {z} (hx : (w.row _).Strong x z) (b : Bean U C) :
    (w.row _).Strong (x.cyl b) (p.cyl w z b) := by
  rw [(rep_cyl hx.rep b).strong_iff, cyl_radius]
  exact (hx.rep.strong_iff.mp hx).congr fun j => (Mark.radius_cyl _ _ j).symm

lemma rep_lcyl (a : Bean U C) {x : Mark p b} {z} (hx : (w.row _).Rep x z) :
    (w.row _).Rep (x.lcyl a) (p.lcyl w a z) :=
  rep_move (Mark.move_flip ..) (rep_cyl hx _)

lemma strong_lcyl (a : Bean U C) {x : Mark p b} {z} (hx : (w.row _).Strong x z) :
    (w.row _).Strong (x.lcyl a) (p.lcyl w a z) :=
  strong_move (Mark.move_flip ..) (strong_cyl hx _)

end Pack
end OAI.ArithmeticGeometry.Langlands.LAND.Local
