module
public import OAI.NumberTheory.BSD.C03.Transport.Nary
public import OAI.NumberTheory.BSD.Cat.Ultra.BindNary
public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Defs
public import OAI.NumberTheory.BSD.C03.Transport.Recover
public import OAI.NumberTheory.BSD.C03.Transport.Form
import OAI.NumberTheory.BSD.Prob.Law.Limits

/-!
# Flattening API

Composing genuine links for iterated limits.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.AC.Transport.Flatten

variable {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
variable {A : Sigma κ → AC} {B : ι → AC} {C : AC}
variable [∀ k, (A k).Tensor] [∀ i, (B i).Tensor] [C.Tensor]
variable {P : Transport u B C}
variable {Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i)}
variable {R : Transport (uSum u v) A C}
variable {X X' : ∀ k, (A k).Bundle} {Y Y' : ∀ i, (B i).Bundle} {x x' : C.Bundle}
variable (f : P.Flatten Q R)
variable (l : ∀ i, (Q i).Link (fun j => X ⟨i, j⟩) (Y i)) (b : P.Link Y x)
variable (m : ∀ i, (Q i).Link (fun j => X' ⟨i, j⟩) (Y' i)) (c : P.Link Y' x')

include l b in
theorem ui_flat : UI (uSum u v) X :=
  (tendsto_uSum (f := fun k => (X k).law) (.of_forall fun i => (l i).tendsto_law)
    b.tendsto_law).law_ui

include l in
theorem ui_outer (r : R.Link X x) : UI u Y := by
  have : RegularSpace Law := Law.isEmbedding.regularSpace
  exact ((tendsto_uSum_iff (g := fun i => (Y i).law)
    (.of_forall fun i => (l i).tendsto_law)).mp r.tendsto_law).law_ui

section
variable {l b m c}

theorem relHom_iff {a : ∀ k, X k ⟶ᵦ X' k} {g : ∀ i, Y i ⟶ᵦ Y' i} {h : x ⟶ᵦ x'}
    (hl : ∀ i, (l i).relHom (m i) (fun j => a ⟨i,j⟩) (g i)) :
    (f.link l b).relHom (f.link m c) a h ↔ b.relHom c g h := by
  rw [Link.relHom_iff_fiber, Link.relHom_iff_fiber]
  exact f.G.relHom_iff (fun i => (hl i).fiber)

theorem relHom {a : ∀ k, X k ⟶ᵦ X' k} {g : ∀ i, Y i ⟶ᵦ Y' i} {h : x ⟶ᵦ x'}
    (hl : ∀ i, (l i).relHom (m i) (fun j => a ⟨i,j⟩) (g i)) (hb : b.relHom c g h) :
    (f.link l b).relHom (f.link m c) a h :=
  (f.relHom_iff hl).mpr hb

theorem relIso_iff {a : ∀ k, X k ≅ᵦ X' k} {g : ∀ i, Y i ≅ᵦ Y' i} {h : x ≅ᵦ x'}
    (hl : ∀ i, (l i).relIso (m i) (fun j => a ⟨i,j⟩) (g i)) :
    (f.link l b).relIso (f.link m c) a h ↔ b.relIso c g h :=
  f.relHom_iff (a := fun k => (a k).hom) (h := h.hom) (fun i => (hl i).hom)

theorem relIso {a : ∀ k, X k ≅ᵦ X' k} {g : ∀ i, Y i ≅ᵦ Y' i} {h : x ≅ᵦ x'}
    (hl : ∀ i, (l i).relIso (m i) (fun j => a ⟨i,j⟩) (g i)) (hb : b.relIso c g h) :
    (f.link l b).relIso (f.link m c) a h :=
  (f.relIso_iff hl).mpr hb

end

theorem link_map (a : ∀ k, X k ⟶ᵦ X' k) :
    (f.link l b).map (f.link m c) a =
      b.map c (fun i => (l i).map (m i) (fun j => a ⟨i,j⟩)) :=
  (f.relHom (a := a) (fun i => (l i).rel_map _ _) (b.rel_map c _)).eq

theorem link_prod :
    f.link (X := fun k => X k ×ᵦ X' k) (fun i => (l i).prod (m i)) (b.prod c) =
      (f.link (X := X) l b).prod (f.link (X := X') m c) :=
  Link.ext_fiber (without_expected_type f.G.link_prod
    (X := fun k => (X k).fiber) (X' := fun k => (X' k).fiber)
    (fun i => (l i).fiber) b.fiber (fun i => (m i).fiber) c.fiber)

theorem link_pi {α : Type} [Finite α]
    {X : α → ∀ k, (A k).Bundle} {Y : α → ∀ i, (B i).Bundle} {x : α → C.Bundle}
    (l : ∀ j i, (Q i).Link (fun t => X j ⟨i,t⟩) (Y j i))
    (b : ∀ j, P.Link (Y j) (x j)) :
    f.link (X := fun k => .pi (fun j => X j k))
      (fun i => .pi fun j => l j i) (.pi b) =
      .pi (fun j => f.link (l j) (b j)) :=
  Link.ext_fiber (without_expected_type f.G.link_pi
    (X := fun j k => (X j k).fiber) (fun j i => (l j i).fiber) (fun j => (b j).fiber))

theorem link_tensor {α : Type*} [Finite α]
    {X : α → ∀ k, (A k).Bundle} {Y : α → ∀ i, (B i).Bundle} {x : α → C.Bundle}
    (l : ∀ j i, (Q i).Link (fun t => X j ⟨i,t⟩) (Y j i))
    (b : ∀ j, P.Link (Y j) (x j)) :
    f.link (X := fun k => .tensor (fun j => X j k))
      (fun i => .tensor fun j => l j i) (.tensor b) =
      .tensor (fun j => f.link (l j) (b j)) :=
  Link.ext_fiber (without_expected_type f.monoidal.link_tensor
    (X := fun j k => (X j k).fiber) (fun j i => (l j i).fiber) (fun j => (b j).fiber))

theorem link_unit :
    f.link (fun i => (Q i).unit) P.unit = R.unit :=
  Link.ext_fiber f.monoidal.link_unit

theorem link_tens :
    f.link (X := fun k => X k ⊗ᵦ X' k) (fun i => (l i).tens (m i)) (b.tens c) =
      (f.link (X := X) l b).tens (f.link (X := X') m c) :=
  Link.ext_fiber (without_expected_type f.monoidal.link_tens
    (X := fun k => (X k).fiber) (X' := fun k => (X' k).fiber)
    (fun i => (l i).fiber) b.fiber (fun i => (m i).fiber) c.fiber)

section

variable {l b} {U : ∀ k, (X k).Cut} {V : ∀ i, (Y i).Cut} {s : x.Cut}
variable (hl : ∀ i, (l i).Recover (fun j => U ⟨i, j⟩) (V i)) (hb : b.Recover V s)

theorem link_sub :
    f.link (fun i => (l i).sub (hl i)) (b.sub hb) = (f.link l b).sub (f.recover hl hb) :=
  Link.ext_fiber (f.G.link_sub (fun i => (hl i).rel) hb.rel)

theorem link_quot :
    f.link (fun i => (l i).quot (hl i)) (b.quot hb) = (f.link l b).quot (f.recover hl hb) :=
  Link.ext_fiber (f.G.link_quot (fun i => (hl i).rel) hb.rel)

theorem link_inj {c : P.Link Y x} :
    f.link (X := X) l b = f.link (X := X) l c ↔ b = c :=
  ⟨fun h => Link.ext_fiber (f.G.link_inj.mp (congrArg Link.fiber h)), by rintro rfl; rfl⟩

end

theorem link_relink (e : x ≅ᵦ x') :
    f.link (X := X) l (b.relink e) = (f.link (X := X) l b).relink e :=
  Link.ext_fiber (f.G.link_relink ..)

theorem exists_factor (r : R.Link X x) :
    ∃ b : P.Link Y x, f.link l b = r := by
  obtain ⟨z, ⟨b⟩⟩ := P.has (ui_outer l r)
  let c := f.link (X := X) l b
  let e := c.change r
  refine ⟨b.relink e, ?_⟩
  rw [f.link_relink]
  exact Link.ext (Stage.Transport.Link.eq_of_epi
    (c.rel_relink e).hom.obj (c.rel_change r).hom.obj e.obj.surjective)

def factor (r : R.Link X x) : P.Link Y x := (f.exists_factor l r).choose

@[simp] theorem link_factor (r : R.Link X x) : f.link l (f.factor l r) = r :=
  (f.exists_factor l r).choose_spec

@[simp] theorem factor_link : f.factor l (f.link (X := X) l b) = b :=
  f.link_inj.mp (f.link_factor l _)

/-- Criterion for a genuine link to extend given generic data. -/
theorem has_link (g : P.G.Link (fun i => (Y i).fiber) x.fiber) :
    (∃ r : R.Link X x, r.fiber = f.G.link (fun i => (l i).fiber) g) ↔
    ∃ b : P.Link Y x, b.fiber = g := by
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨b, rfl⟩ := f.exists_factor l r
    exact ⟨b, f.G.link_inj.mp e⟩
  · rintro ⟨b, rfl⟩
    exact ⟨f.link l b, rfl⟩

theorem relForm_iff
    {W : ∀ k, (A k).G.Obj} {V : ∀ i, (B i).G.Obj} {w : C.G.Obj}
    {g : ∀ i, (Q i).G.Link (fun j => W ⟨i,j⟩) (V i)} {t : P.G.Link V w}
    {L : ∀ k, (A k).Form (W k)} {M : ∀ i, (B i).Form (V i)} {N : C.Form w}
    (hl : ∀ i, (Q i).relForm (g i) (fun j => L ⟨i,j⟩) (M i)) :
    R.relForm (f.G.link g t) L N ↔ P.relForm t M N :=
  f.has_link (X := fun k => (L k).bundle) (x := N.bundle) (fun i => (hl i).link) t

end OAI.NumberTheory.BSD.AC.Transport.Flatten
