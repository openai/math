module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Stroke
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BColim
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-! Verifying the finiteness and proper descent hypotheses over a field. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory NumberTheory.Langlands.AG Space TopologicalSpace

variable {K : Type} [Field K] [CharZero K] {X : Spc}

private lemma char (a : X ⟶ spec K) (p : etale.Pt X) : CharZero p.F :=
  let g : K →+* p.F := ((p.x ≫ a).app (𝟙 _)).hom.toRingHom
  charZero_of_injective_ringHom g.injective

variable [Concrete]

private lemma sur (a : X ⟶ spec K) : Function.Surjective (Site.Pt.loc (S:=properSite) (X:=X)) := by
  intro x
  obtain ⟨p,rfl⟩ := etale.loc_surjective X x
  obtain ⟨t⟩ := (Site.probe_point p.probe).1
  exact ⟨⟨⟨p.probe, char a p⟩,p.x⟩, by rw [p.loc_eq t]; exact Site.Pt.loc_eq ..⟩

lemma radar {a : X ⟶ spec K} (h : Proper a) : Radar X where
  char := char a
  scheme hu :=
    have := h.finiteType.noetherian
    (Concrete.proper hu).finiteType.locallyFiniteType.representable.scheme
  sample {U u} hu := by
    classical
    have := h.finiteType.noetherian
    have := (Concrete.proper hu).finiteType.noetherian
    have := pt_quasiSober U
    have : Fintype (irreducibleComponents U.Pt) :=
      NoetherianSpace.finite_irreducibleComponents.fintype
    have hi (i : irreducibleComponents U.Pt) :
        ∃ p : properSite.Pt U, IsGenericPoint p.loc i := by
      obtain ⟨x,hx⟩ := QuasiSober.sober i.2.1 (isClosed_of_mem_irreducibleComponents i.val i.2)
      obtain ⟨p,rfl⟩ := sur (u ≫ a) x
      exact ⟨p,hx⟩
    choose p hp using hi
    refine ⟨Finset.univ.image p, fun q => ?_⟩
    obtain ⟨s,hs,hq⟩ := Set.mem_sUnion.mp (show q.loc ∈ ⋃₀ irreducibleComponents U.Pt by
      rw [sUnion_irreducibleComponents]; trivial)
    let i := (⟨s,hs⟩ : irreducibleComponents U.Pt)
    refine ⟨p i,Finset.mem_image_of_mem p (Finset.mem_univ i),?_⟩
    rintro V f hc ⟨y,ey⟩
    have hf := Concrete.proper hc
    have hq' : q.loc ∈ Set.range (ptMap f) := by
      change q.loc ∈ i.val at hq
      have hcl : closure _ = i.val := hp i
      rw [← hcl] at hq
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
        hf.universallyClosed.isClosed_range hq
      obtain ⟨t⟩ := (Site.probe_point (p i).probe).1
      rw [(p i).loc_eq t, ← ey, ptMap_comp]
      exact ⟨_,rfl⟩
    obtain ⟨r,rfl⟩ := properSite.lift_lft hf.finiteType.locallyFiniteType q hq'
    exact ⟨_,rfl⟩

-- As in Sh.ConstColim.
open Sh in
private lemma lean [QcqsScheme X] : LeanEcho etale X := by
  classical
  intro n M x
  let V (i : Finset M) := AddSubgroup.closure (i : Set M)
  let A i := const etale X (Ab.of (V i))
  let t {i j} (a : i ≤ j) : (A i).Hom (A j) :=
    constHom etale X (AddSubgroup.inclusion (AddSubgroup.closure_mono a))
  let k i : (A i).Hom (const etale X M) := constHom etale X (V i).subtype
  have hc := fixed_colim t k ?loc n
  case loc =>
    intro p
    exact {
      id := fun _ _ => rfl
      comp := fun _ _ _ => rfl
      w := fun _ _ => rfl
      rep := fun x => ⟨{x},⟨x, AddSubgroup.subset_closure (Finset.mem_singleton_self _)⟩,rfl⟩
      kill := fun _ hz => ⟨_, 𝟙 _, Subtype.ext hz⟩ }
  obtain ⟨i,z,e⟩ := hc.rep x
  change echo etale X n (M:=.of (V i)) (V i).subtype z = x at e
  refine ⟨i,fun N f g eq => ?_⟩
  have h : f.comp (V i).subtype = g.comp (V i).subtype := by
    ext ⟨a,ha⟩
    change f a = g a
    induction ha using AddSubgroup.closure_induction with
    | mem => exact eq _ ‹_›
    | zero => simp
    | add _ _ _ _ e d => rw [map_add,map_add,e,d]
    | neg _ _ e => rw [map_neg,map_neg,e]
  rw [← e,echo_echo,echo_echo,h]

lemma calm [ProperBC] [ProperAdic] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    {a : X ⟶ spec K} (h : Proper a) : Calm p X where
  fg i := by
    have inv : InvertibleOn (spec K) p := InvertibleOn.onSpec (by
      apply isUnit_iff_ne_zero.mpr
      change (p : K) ≠ 0
      exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact (Adic.good_unit ..).fg_H h inv i
  lean :=
    have := h.finiteType.noetherian
    lean
  land k := stop (radar h) k

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
