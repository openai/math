module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Terminal
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Sounding
public import OAI.NumberTheory.Langlands.BlochKato.TP.TowerGauge

/-!
# Torch actions on rational sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF
open scoped LiftChain

variable {R : Type} [Ring R] {p : ℕ} [Fact p.Prime] {S T : LiftChain R}

abbrev hull (p) (S : LiftChain R) : Gauge R p (node p S) :=
  (S.cycles 0).gauge p

abbrev coil (p : ℕ) [Fact p.Prime] (S : LiftChain R) :=
  Light p →+* (S ⟶l S)

abbrev anod (R : Type) [Ring R] (V : Type) [AddCommGroup V] [Module R V] :
    Module.End R V →+* AddMonoid.End V where
  toFun := LinearMap.toAddMonoidHom
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev elec (p) (S : LiftChain R) := (anod R _).comp (pole p S)

omit [Fact p.Prime] in
lemma node_unit : IsUnit (p : Module.End R (node p S)) := by
  refine (Module.End.isUnit_iff _).mpr ?_
  rw [show ⇑(p : Module.End R (node p S)) = (p • ·) from funext (Module.End.natCast_apply p)]
  exact (hull p S).inv

variable (a : coil p S)

def currentL : Torch p →+* Module.End R (node p S) :=
  ((torch_clear p).exists_lift ((pole p S).comp a) node_unit).choose

def current : Act (Torch p) (node p S) :=
  ⟨(anod _ _).comp (currentL a)⟩

lemma current_lines : Lines R (current a) :=
  fun r s v => map_smul (currentL a r) s v

lemma currentL_ignite (f) : currentL a (ignite p f) = port p (a f) :=
  ((torch_clear p).exists_lift ((pole p S).comp a) node_unit).choose_spec f

lemma current_ignite (f v) :
    current a (ignite p f) v = port p (a f) v :=
  DFunLike.congr_fun (currentL_ignite a f) v

lemma current_elec : (current a).action.comp (ignite p) = (elec p S).comp a :=
  RingHom.ext fun f => AddMonoidHom.ext (current_ignite a f)

lemma current_stable : Stable (hull p S) (current a) := by
  intro f v h
  rw [current_ignite, ← Gauge.ball_zero]
  exact ((a f).cycles 0).gain_L p h

lemma current_range (f) :
    ran (current a (ignite p f)) = (LinearMap.range (port p (a f))).toAddSubgroup := by
  ext
  exact exists_congr fun v => congrArg (· = _) (current_ignite a f v) |>.to_iff

lemma current_sync (b : coil p T) (g : S ⟶l T)
    (h : ∀ f, g.comp (a f) = (b f).comp g) :
    Sync (current a) (current b) (port p g).toAddMonoidHom :=
  (torch_clear p).sync (torch_unit p) fun f v => by
    rw [current_ignite,current_ignite]
    exact port_square p (h f) _

def circuit (b : coil p S) (h : ∀ f g, Commute (a f) (b g)) :
    Mesh (Torch p) (node p S) where
  x := current a
  y := current b
  commute r := by
    have hs : Sync (current b) (current b) (current a r) :=
      (torch_clear p).sync (torch_unit p) fun f v => by
        rw [current_ignite,current_ignite]
        exact (current_sync a a (b f) (fun _ => (h _ _).symm.eq) r v).symm
    exact hs

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
