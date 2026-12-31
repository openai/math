module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Helix.Frame.HelixFrame
public import OAI.NumberTheory.Langlands.LiftFrames
public import OAI.NumberTheory.Langlands.Swing
public import OAI.NumberTheory.Langlands.ESquare
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Lifting constant functor to germ of token witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Helix

open scoped Swing
open Stalks Token Filter Function Set

variable {I : Type} {l : Filter I} {T : I → Arith}
  {R S : Arith} {m : Map R S}

/-- A family of hulls eventually containing every token. -/
structure Coil (l : Filter I) (T : I → Arith) (S : Arith) where
  rise (i) : Map (T i) S
  strong (i) : (rise i).Strong
  inj (i) : Injective (rise i).token
  covers (x : S.Token) : ∀ᶠ i in l, x ∈ range (rise i).token

abbrev Ringlet (l : Filter I) (T : I → Arith) (s : Side) :=
  Cat l (fun i => s.cat (T i))

namespace Coil

variable (c : Coil l T S) (s : Side)

abbrev into : TFun (Ringlet l T s) (Fixed l (s.cat S)) :=
  Stalks.map fun i => s.functor (c.rise i)

theorem faithful_into : (c.into s).Faithful := by
  refine Stalks.faithful fun i => ?_
  cases s
  · exact (c.rise i).faithfulC
  · exact (c.rise i).faithfulG

local notation "k" => constant l (s.cat S)

def neat (X : s.cat S) (Y : Ringlet l T s) (a : IsoA (c.into s Y) (k X)) : Prop :=
  ∃ f, a.hom = Stalks.mk f ∧ ∀ᶠ i in l, Frame (c.rise i) s (Y i) X (f i)

def spiral : (k).toAF.LiftFrames (c.into s).toAF where
  has := c.neat s
  exists_has X := by
    obtain ⟨Y,hY⟩ := exists_ae (fun _ => 0) <|
      (c.covers (.obj s X)).mono fun _ => Frame.some
    obtain ⟨a,ha⟩ := exists_ae (fun _ => 0) hY
    have iso : (Stalks.mk a : Mor (c.into s Y) (k X)).IsIso :=
      isIso_mk.mpr (ha.mono fun _ => Frame.isIso)
    exact ⟨Y,iso.iso,a,rfl,ha⟩
  carries := by
    rintro X Y _ X' Y' _ ⟨a,e,h⟩ ⟨b,e',h'⟩ f
    obtain ⟨g,hg⟩ := exists_ae (fun _ => 0) <|
      (h.and (h'.and (c.covers (.arr s f)))).mono fun i p =>
      Frame.arrow (c.inj i) p.1 p.2.1 p.2.2
    refine ⟨Stalks.mk g, ?_⟩
    rw [AF.Carries, e, e']
    exact G.eq.mpr hg

theorem mono : (c.spiral s).IsMonoidal := by
  constructor
  · refine ⟨_,rfl,?_⟩
    exact ((c.covers (.unit s (.refl _))).and (c.covers _)).mono
      fun i p => Frame.unitAny (c.inj i) p.1 p.2
  · rintro X Y _ X' Y' _ ⟨a,e,h⟩ ⟨b,e',h'⟩
    refine ⟨?_,?_,?_⟩
    rotate_left
    · rw [IsoA.trans_hom, STFun.mulFrame_hom, e,e', Mor.seq_assoc]
      rfl
    · filter_upwards [h,h',c.covers (.mul s (.refl (X ⊗ₒ X'))), c.covers (.obj s (X ⊗ₒ X'))]
      exact fun i x y z => Frame.mulAny (c.inj i) x y z

structure Root where
  lift : TFun (s.cat S) (Ringlet l T s)
  via : TI (lift ⋙ₜ c.into s) k
  fits (X) : c.neat s X (lift X) (via.app X)

theorem rooted : Nonempty (c.Root s) := by
  obtain ⟨h,e,he⟩ := (c.spiral s).tensor (c.faithful_into s) (c.mono s)
  exact ⟨⟨h,e,he⟩⟩

namespace Root

variable {c s} (r : c.Root s)

theorem exact : r.lift.Exact := by
  have h : (k).Exact := exact_point fun _ => by intro _ _ _ _ _ h; exact h
  exact AF.Exact.of_seq (h.of_iso r.via.symm.toAI) (c.faithful_into s)

open TFun.TIso

theorem joint {A : Ac} [Tensor A] {f : TFun A (Ringlet l T s)} {g : TFun A (s.cat S)}
    (e : TI (f ⋙ₜ c.into s) (g ⋙ₜ k)) (h : ∀ X, c.neat s (g X) (f X) (e.app X)) :
    f ≋ₜ g ⋙ₜ r.lift := by
  let t : TI (f ⋙ₜ c.into s) ((g ⋙ₜ r.lift) ⋙ₜ c.into s) :=
    e.trans (((assoc ..).trans (r.via.pre g)).symm)
  obtain ⟨j,_⟩ := t.lift_faithful (c.faithful_into s) fun X => by
    obtain ⟨j,hj⟩ := (c.spiral s).compare (c.faithful_into s) (h X) (r.fits _)
    refine ⟨j, ?_⟩
    simpa [t] using! ((r.via.app _).seq_hom_eq_iff.mp hj)
  exact ⟨j⟩

end Root

end Coil
end Helix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
