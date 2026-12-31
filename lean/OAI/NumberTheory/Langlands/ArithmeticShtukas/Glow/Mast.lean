module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Line
public import OAI.NumberTheory.Langlands.Jump
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Breeze

/-!
# Warp

Packet-level inclines and their translations. Increasing the parameter
means relaxing further (towards *negative* expense in the edict).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory LatticeModifications PIT

variable {ι : Type} {S : Test ι}

structure Warp (S : Test ι) where
  act : ℚ → S.Up S
  step ⦃a b : ℚ⦄ (_ : a ≤ b) : (act a).f ⟶ (act b).f
  refl a : step (a := a) le_rfl = 𝟙 _
  trans ⦃a b c⦄ (ab : a ≤ b) (bc : b ≤ c) : step ab ≫ step bc = step (ab.trans bc)
  zero : Nonempty ((act 0).f ≅ 𝟭 _)

namespace Warp

variable (G : Warp S) (m : S.Push) (d : ℚ)

def After :=
  ∃ (h : 0 ≤ d) (i : ∀ a, (G.act a).f ⋙ m.move.f ≅ (G.act (a+d)).f),
    (∀ a X, m.s.app ((G.act a).f.obj X) ≫ (i a).hom.app X =
      (G.step (a := a) (le_add_of_nonneg_right h)).app X) ∧
    ∀ a b (s : a ≤ b) X,
      m.move.f.map ((G.step s).app X) ≫ (i b).hom.app X =
        (i a).hom.app X ≫ (G.step (add_le_add_left s d)).app X

def Before :=
  ∃ (h : 0 ≤ d) (i : ∀ a, m.move.f ⋙ (G.act a).f ≅ (G.act (a+d)).f),
    (∀ a X, (G.act a).f.map (m.s.app X) ≫ (i a).hom.app X =
      (G.step (a := a) (le_add_of_nonneg_right h)).app X) ∧
    ∀ a b (s : a ≤ b) X,
      (G.step s).app (m.move.f.obj X) ≫ (i b).hom.app X =
        (i a).hom.app X ≫ (G.step (add_le_add_left s d)).app X

end Warp

variable {I D : Type} [AddCommGroup D] {M : Machine I}
    {e : Edict M D ι}

structure Spar (e : Edict M D ι) where
  bend : e.Bends
  fee : ℚ →+ D
  eff {t} : 0 ≤ t → e.head.eff (fee t)

namespace Spar

open Edict
variable (g : Spar e)

abbrev air : e.Leans := g.bend.toLeans
abbrev sail (a : ℚ) := g.air.wind (-g.fee a)
abbrev mark (a : ℚ) := e.relief (g.fee a)

lemma combine (a b) : g.sail a ⋙ g.sail b = g.sail (a+b) := by
  unfold sail
  rw [map_add,neg_add,Leans.wind_add]

def step {a b} (l : a ≤ b) : g.sail a ⟶ g.sail b :=
  Functor.whiskerLeft (g.sail a) (g.air.fly (g.eff (sub_nonneg.mpr l))) ≫
    eqToHom (show g.sail a ⋙ g.sail (b-a) = g.sail b by
      rw [combine,add_sub_cancel])

lemma track {a b} (l : a ≤ b) (X) : Track ((g.step l).app X) :=
  (Track.fly g.air (g.eff (sub_nonneg.mpr l)) ((g.sail a).obj X)).comp
    (Leans.track_app ((g.combine a _).trans (congrArg g.sail (add_sub_cancel ..))) X)

@[instance_reducible]
def warp : Warp e.program.test where
  act a := g.bend.up (-g.fee a)
  step _ _ := g.step
  refl a := NatTrans.ext (funext fun X => (g.track (le_refl a) X).uniq (Track.cast rfl))
  trans _ _ _ ab bc := NatTrans.ext (funext fun X =>
    ((g.track ab X).comp (g.track bc X)).uniq (g.track _ X))
  zero := ⟨eqToIso (show g.sail 0 = 𝟭 e.Packet by rw [sail,map_zero,neg_zero,Leans.wind_zero])⟩

theorem line {a b} (l : a ≤ b) (X) :
    Line ((g.warp.step l).app X) (MX.id _ _) := by
  obtain ⟨u,h,-,k⟩ := g.track l X
  exact eq_of_heq k ▸ h

variable {d : ℚ}

theorem after (h : 0 ≤ d) : g.warp.After (g.mark d) d := by
  rw [mark,g.bend.relief (g.eff h)]
  let i a := g.combine a d
  exact ⟨h,fun a => eqToIso (i a),
    fun a X => ((Track.fly g.air (g.eff h) ((g.sail a).obj X)).comp
      (Leans.track_app (i a) X)).uniq (g.track (le_add_of_nonneg_right h) X),
    fun a b s X =>
      (((g.track s X).wind g.air _).comp (Leans.track_app (i b) X)).uniq
        ((Leans.track_app (i a) X).comp (g.track (add_le_add_left s d) X))⟩

theorem before (h : 0 ≤ d) : g.warp.Before (g.mark d) d := by
  rw [mark,g.bend.relief (g.eff h)]
  let i a := (g.combine d a).trans (congrArg g.sail (add_comm d a))
  exact ⟨h,fun a => eqToIso (i a),
    fun a X => (((Track.fly g.air (g.eff h) X).wind g.air _).comp
      (Leans.track_app (i a) X)).uniq (g.track (le_add_of_nonneg_right h) X),
    fun a b s X =>
      ((g.track s ((g.sail d).obj X)).comp (Leans.track_app (i b) X)).uniq
        ((Leans.track_app (i a) X).comp (g.track (add_le_add_left s d) X))⟩

end Spar
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

/-!
# Mast

Packet-level testing cube, at an incline. And its flattened form.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open DG _root_.CategoryTheory LatticeModifications Cube

variable {ι κ : Type} {V : Test ι} {U : Test κ} {n : ℕ}

def pay (s : Vtx n) (d : ℚ) := level s * d

lemma pay_mono {s t : Vtx n} (f : s ⟶ t) {d} (h : 0 ≤ d) : pay s d ≤ pay t d :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Die.level_mono (Cube.le f)) h

structure Mast (n : ℕ) (V : Test ι) (U : Test κ) where
  rise : Vtx n ⥤ V.Packet ⥤ U.Packet
  [add : ∀ s, (rise.obj s).Additive]
  preserves s (X : V.Tw.Obj) : V.rel X → U.null ((cpx.map (rise.obj s)).obj X)
  free X : U.null (tot (rise.flip.obj X))

attribute [instance] Mast.add

namespace Mast

variable (m : Mast n V U)

def up (s : Vtx n) : V.Up U :=
  ⟨m.rise.obj s, m.preserves s⟩

variable (w : Warp V)

abbrev heel (d : ℚ) (s : Vtx n) :=
  (w.act (pay s d)).f ⋙ m.rise.obj s

def bend {d : ℚ} (h : 0 ≤ d) {s t} (f : s ⟶ t) :
    m.heel w d s ⟶ m.heel w d t :=
  Functor.whiskerRight (w.step (pay_mono f h)) _ ≫
    Functor.whiskerLeft _ (m.rise.map f)

end Mast
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
