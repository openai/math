module

public import OAI.NumberTheory.BSD.C03.Strong.Form
public import OAI.NumberTheory.BSD.C03.LimitComplete.Defs
public import OAI.NumberTheory.BSD.C03.Form.Join
import OAI.NumberTheory.BSD.C03.Strong.Equivalence

/-!
# Form lifting and chain completeness

If a map is an equivalence on coherent stages but merely faithful on the
generics, we do not assume that all forms lift on a given fiber. But a form
comparable to one already lifted does lift, via lifting an integral map.
Thus liftability is constant on commensurability classes. If degree-preserving,
the map reflects upward chain completeness (e.g. trimming preserves it).
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Map

variable {A B : AC} {F : Map A B} [F.G.Faithful]
variable {X Y : A.G.Obj} {x y : B.G.Obj} {g : F.G.Link X x} {k : F.G.Link Y y}
variable {L : A.Form X} {l m : B.Form x}

variable [F.C.Full]

namespace relForm

private lemma lift_iso {Z : A.G.Obj} {s : F.G.Link Z x} {M : A.Form Z}
    (h : F.relForm g L l) (k : F.relForm s M m) (hle : l ≤ m) :
    ∃ e, g.relIso s e (.refl x) := by
  have hi : l.bundle.Integral m.bundle x.id := hle
  obtain ⟨t, ht⟩ := h.link.exists_relHom k.link hi.lift
  have hg : g.relHom s t.fiber x.id := ht.fiber
  exact ⟨⟨_, hg.reflect_injective Function.injective_id,
    hg.reflect_surjective Function.surjective_id⟩, hg⟩

section
variable [F.C.Faithful] [F.C.EssSurj]

private lemma lift_comparable (h : F.relForm g L l) (hc : l ≤ m ∨ m ≤ l) :
    ∃ M, F.relForm g M m := by
  obtain ⟨U, ⟨j⟩⟩ := F.exists_bundle m.bundle
  have k : F.relForm j.fiber U.form m := by
    simpa only [Form.bundle_form] using j.form
  have iso : ∃ e, j.fiber.relIso g e (.refl x) := by
    rcases hc with hc|hc
    · obtain ⟨e, he⟩ := lift_iso h k hc
      exact ⟨e.symm, by simpa only [Iso.symm_refl] using he.symm⟩
    · exact lift_iso k h hc
  obtain ⟨e, he⟩ := iso
  have t : F.relForm g (U.form.transport e) (m.transport (.refl x)) := k.transport he
  rw [Form.transport_refl] at t
  exact ⟨_, t⟩

/-- Commensurate forms on the given target fiber lift back. -/
lemma lift_close (h : F.relForm g L l) (hc : l.Close m) :
    ∃ M, F.relForm g M m := by
  obtain ⟨z, h₁, h₂⟩ := hc
  obtain ⟨Z, hZ⟩ := lift_comparable h (.inl h₁)
  exact lift_comparable hZ (.inr h₂)

end

lemma integral_iff_of_full {N : A.Form Y} {n : B.Form y} {f f'}
    (h : F.relForm g L l) (w : F.relForm k N n) (hf : g.relHom k f f') :
    l.Integral n f' ↔ L.Integral N f :=
  h.link.integral_iff_of_full w.link hf

lemma le_iff_of_full {M : A.Form X}
    (h : F.relForm g L l) (w : F.relForm g M m) :
    l ≤ m ↔ L ≤ M :=
  integral_iff_of_full h w g.rel_id

lemma eq_iff_of_full {M : A.Form X}
    (h : F.relForm g L l) (w : F.relForm g M m) :
    l = m ↔ L = M := by
  rw [le_antisymm_iff, le_antisymm_iff (a := L), le_iff_of_full h w, le_iff_of_full w h]

end relForm

variable (F) [F.C.Faithful] [F.C.EssSurj]
include F

lemma reflectChainComplete [F.PresDegree]
    [B.ChainComplete] : A.ChainComplete := by
  constructor
  intro X L mono bounded
  let g := F.G.root X
  let l i := F.mapForm g (L i)
  have h (i) : F.relForm g (L i) (l i) := rfl
  have mass : (fun i => (l i).mass) = (fun i => (L i).mass) :=
    funext fun i => (h i).mass_eq
  obtain ⟨m, hm, t⟩ := ChainComplete.rising l
    (fun i j hij => (h i).le (h j) (mono hij))
    (mass.symm ▸ bounded)
  obtain ⟨M, hM⟩ := relForm.lift_close (h 0) (Form.Close.of_le (hm 0))
  refine ⟨M, fun i => (relForm.le_iff_of_full (h i) hM).mp (hm i), ?_⟩
  rw [mass, hM.mass_eq] at t
  exact t

end OAI.NumberTheory.BSD.AC.Map
