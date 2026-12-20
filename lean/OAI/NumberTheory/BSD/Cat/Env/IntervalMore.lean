module

public import OAI.NumberTheory.BSD.Cat.Env.Interval
public import OAI.NumberTheory.BSD.Cat.Env.Realization
public import OAI.NumberTheory.BSD.C03.Interval
public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C08.Pose.Strict
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# More on saturated intervals

Characterization by canonical bundle intervals. Closure properties.
Density via interval generation.
-/

public section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Function

variable {A A' : AC} {B D E K : A.Bundle} {B' D' : A'.Bundle}

namespace AC
namespace Bundle

theorem IsIntervalOf.interval (B : A.Bundle) (X Y : B.Cut) (hX : B.Good X) (hY : B.Good Y) :
    (B.interval X Y hX hY).IsIntervalOf B :=
  of_arrows (B.incl Y hY) (B.cls X Y hX hY) (B.isSatMono_incl _ _) (B.cls_surjective _ _ _ _)

theorem IsIntervalOf.exists_iso (h : B.IsIntervalOf D) :
    ∃ (X Y : D.Cut) (hX : D.Good X) (hY : D.Good Y),
      X ≤ Y ∧ Nonempty (B ≅ᵦ D.interval X Y hX hY) := by
  obtain ⟨P⟩ := h.pose
  let X := P.π.fiber.ker
  have hX : D.Good X := P.π.good_ker
  let e := P.π.quotIso hX P.surjective rfl
  let f := e.symm.hom ∘ᵦ P.ι
  have hf : f.IsSatMono := e.symm.isSatMono.comp P.isSatMono
  let Y := X.proj.comap f.fiber.range
  have hY : D.Good Y := f.good_range.comap (D.proj X hX)
  have hXY : X ≤ Y := by
    intro x hx
    exact Obj.Hom.mem_comap.mpr (by rw [(X.proj_eq_zero _).mpr hx]; exact zero_mem _)
  refine ⟨X, Y, hX, hY, hXY, ?_⟩
  rw [D.interval_eq hX hY hXY]
  exact ⟨f.subIso _ hf.injective hf.isStrict
    (Obj.Hom.map_comap_of_surjective X.proj_surjective _).symm⟩

theorem isIntervalOf_iff :
    B.IsIntervalOf D ↔ ∃ (X Y : D.Cut) (hX : D.Good X) (hY : D.Good Y),
      X ≤ Y ∧ Nonempty (B ≅ᵦ D.interval X Y hX hY) :=
  ⟨IsIntervalOf.exists_iso, fun ⟨_, _, _, _, _, ⟨e⟩⟩ =>
    (IsIntervalOf.interval ..).iso_left e.symm⟩

theorem Hom.IsSatMono.prodMap {f : B ⟶ᵦ D} {g : E ⟶ᵦ K}
    (hf : f.IsSatMono) (hg : g.IsSatMono) : (f.prodMap g).IsSatMono :=
  ⟨hf.injective.prodMap hg.injective, hf.isStrict.prodMap hg.isStrict⟩

theorem IsIntervalOf.prod (h : B.IsIntervalOf D) (k : E.IsIntervalOf K) :
    (B ×ᵦ E).IsIntervalOf (D ×ᵦ K) := by
  obtain ⟨_, i, p, hi, hp⟩ := h.exists_arrows
  obtain ⟨_, j, q, hj, hq⟩ := k.exists_arrows
  exact of_arrows (i.prodMap j) (p.prodMap q) (hi.prodMap hj) (hp.prodMap hq)

variable {ι : Type} [Finite ι] {X Y : ι → A.Bundle}

theorem Hom.IsSatMono.piMap {f : ∀ i, X i ⟶ᵦ Y i}
    (hf : ∀ i, (f i).IsSatMono) : (Hom.piMap f).IsSatMono where
  injective _ _ h := funext fun i => (hf i).injective (congrFun h i)
  isStrict := IsStrict.piMap fun i => (hf i).isStrict

theorem IsIntervalOf.pi (h : ∀ i, (X i).IsIntervalOf (Y i)) :
    (Bundle.pi X).IsIntervalOf (Bundle.pi Y) := by
  choose K f p hf hp using fun i => (h i).exists_arrows
  refine of_arrows (Hom.piMap f) (Hom.piMap p) (.piMap hf) ?_
  intro x
  choose y hy using fun i => hp i (x i)
  exact ⟨y, funext hy⟩

section Tensor
variable [A.Tensor]

theorem Hom.IsSatMono.tens {f : B ⟶ᵦ D} {g : E ⟶ᵦ K}
    (hf : f.IsSatMono) (hg : g.IsSatMono) : (f ⊗ₕᵦ g).IsSatMono := by
  obtain ⟨_, p, hp⟩ := hf.exists_short
  obtain ⟨_, q, hq⟩ := hg.exists_short
  rw [tens_fg]
  exact (of_lexact (D.id ⊗ₕᵦ q) (hq.lexact.id_tens D.flat)).comp
    (of_lexact (p ⊗ₕᵦ E.id) (hp.lexact.tens_id E.flat))

theorem IsIntervalOf.tens (h : B.IsIntervalOf D) (k : E.IsIntervalOf K) :
    (B ⊗ᵦ E).IsIntervalOf (D ⊗ᵦ K) := by
  obtain ⟨_, i, p, hi, hp⟩ := h.exists_arrows
  obtain ⟨_, j, q, hj, hq⟩ := k.exists_arrows
  exact of_arrows (i ⊗ₕᵦ j) (p ⊗ₕᵦ q) (hi.tens hj) (Obj.Hom.tens_surjective hp hq)

end Tensor

theorem Hom.IsSatMono.link {f : B ⟶ᵦ D} (hf : f.IsSatMono)
    {F : A.Map A'} (l : F.Link B B') (m : F.Link D D') :
    (l.map m f).IsSatMono := by
  obtain ⟨_, p, hp⟩ := hf.exists_short
  exact of_lexact (m.map (F.root _) p) (l.obj.map_lexact m.obj (F.root _).obj hp.lexact)

theorem IsIntervalOf.link (h : B.IsIntervalOf D)
    {F : A.Map A'} (l : F.Link B B') (m : F.Link D D') :
    B'.IsIntervalOf D' := by
  obtain ⟨_, i, p, hi, hp⟩ := h.exists_arrows
  exact of_arrows ((F.root _).map m i) ((F.root _).map l p)
    (hi.link _ _) ((F.root _).obj.map_surjective l.obj hp)

theorem IsIntervalOf.map (h : B.IsIntervalOf D) (F : A.Map A') :
    (F.bundle B).IsIntervalOf (F.bundle D) :=
  h.link (F.root _) (F.root _)

theorem Hom.dense_of_injective (f : B ⟶ᵦ D) (hf : Injective f.fiber)
    (h : _root_.Dense {U | D.Good U}) : _root_.Dense {U | B.Good U} := by
  have hm : Set.MapsTo f.fiber.comap {U | D.Good U} {U | B.Good U} := fun _ hU => Good.comap hU f
  intro U
  rw [← Obj.Hom.comap_map_of_injective hf U]
  exact hm.closure f.fiber.continuous_comap (h _)

theorem Hom.dense_of_surjective (f : B ⟶ᵦ D) (hf : Surjective f.fiber)
    (h : _root_.Dense {U | B.Good U}) : _root_.Dense {U | D.Good U} := by
  have hm : Set.MapsTo f.fiber.map {U | B.Good U} {U | D.Good U} := fun _ hU => Good.map hU f
  intro U
  rw [← Obj.Hom.map_comap_of_surjective hf U]
  exact hm.closure f.fiber.continuous_map (h _)

theorem IsIntervalOf.dense (h : B.IsIntervalOf D) (hd : _root_.Dense {U | D.Good U}) :
    _root_.Dense {U | B.Good U} := by
  obtain ⟨_, i, p, hi, hp⟩ := h.exists_arrows
  exact p.dense_of_surjective (p.surjective_fiber hp)
    (i.dense_of_injective hi.injective_fiber hd)

end Bundle

namespace Generates

variable {I : Sort*} {J : Sort*} {X : I → A.Bundle} {Y : J → A.Bundle}

theorem trans (h : Generates X) (k : ∀ i, ∃ j, (X i).IsIntervalOf (Y j)) :
    Generates Y := by
  intro B
  obtain ⟨i, hi⟩ := h B
  obtain ⟨j, hj⟩ := k i
  exact ⟨j, hi.trans hj⟩

theorem dense (h : Generates X) (hd : ∀ i, _root_.Dense {U | (X i).Good U}) :
    A.Dense := by
  constructor
  intro B
  obtain ⟨i, hi⟩ := h B
  exact hi.dense (hd i)

end Generates
end AC

namespace Envelope.Realization

variable {P : Palette A.G} {Ψ : Chart P} {R : Realization A Ψ}

theorem Generates.dense (h : R.Generates) (hd : ∀ x, Dense {U | (Ψ.d x).reg U}) :
    A.Dense :=
  AC.Generates.dense h fun x => (hd x).mono fun U => (R.good_iff x U).mpr

end Envelope.Realization
end OAI.NumberTheory.BSD
