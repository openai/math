module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutPush
import all OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness

/-! Dévissage of a coherent sheaf into pieces on closed subschemes. -/

public section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]

lemma closed_devissage {ι : Type*} [Nonempty ι] {Y : ι → Scheme.{0}}
    (f : ∀ i, Y i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (P : X.Mod → Prop)
    (push : ∀ i (N : (Y i).Mod), N.FP →
      ∀ {M : X.Mod}, M.Equiv (N.fwd (f i)) → P M)
    (ext : ∀ {A B C : X.Mod} {u : A.Hom B} {v : B.Hom C},
      ShortExact u v → A.FP → B.FP → C.FP → P A → P C → P B) :
    ∀ M : X.Mod, M.FP → P M := by
  intro T fp
  refine OAI.NumberTheory.Transcendence.PeriodRelations.Proper.devissage (fun A => A.FP → P A) ?_ ?_ T fp fp
  · intro M sub hm
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact push i _ (hm.pb _) (.ofBijective (M.unit _).transpose (fun x =>
      ⟨fun _ _ _ => (sub x).elim .., (M.isBC_unit _).surjective_transpose_closed x⟩))
  · intro M hm x
    obtain ⟨i,y,rfl⟩ := cover x
    let u := M.unit (f i)
    have bc : u.IsBC := M.isBC_unit _
    have s := u.transpose.shortExact_ker bc.surjective_transpose_closed
    have hp := hm.pb (f i)
    have hn := hp.fwd (f i)
    have hk := FP.ker u.transpose hm hn.qc
    refine ⟨_,_,hk,s.inj, ?_, fun h _ => ext s hk hm hn (h hk) (push i _ hp (.refl _))⟩
    intro a
    have : ∀ (X : Scheme.{0}) (x : X), IsLocalRing (X.𝒪 x) :=
      fun X x => inferInstanceAs (IsLocalRing (X.presheaf.stalk x))
    have : IsLocalHom ((f i).map𝒪 y) :=
      inferInstanceAs (IsLocalHom ((f i).mapOs y))
    exact OAI.NumberTheory.Transcendence.PeriodRelations.Proper.kernel_le (bc y)
      ((u.counitMod_transpose ..).symm.trans ((congrArg _ a.property).trans (map_zero _)))

lemma nil_devissage {Y : Scheme.{0}} (i : Y ⟶ X)
    [IsClosedImmersion i] [Surjective i]
    (P : X.Mod → Prop)
    (push : ∀ N : Y.Mod, N.FP → ∀ {M : X.Mod}, M.Equiv (N.fwd i) → P M)
    (ext : ∀ {A B C : X.Mod} {u : A.Hom B} {v : B.Hom C},
      ShortExact u v → A.FP → B.FP → C.FP → P A → P C → P B) :
    ∀ M : X.Mod, M.FP → P M :=
  closed_devissage (Y := fun _ : Unit => Y) (fun _ => i)
    (fun x => ⟨(),i.surjective x⟩) P (fun _ => push) ext

end OAI.NumberTheory.Transcendence.ModSh
