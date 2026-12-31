module

public import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic
public import OAI.NumberTheory.Langlands.ED.DomainBasic
public import OAI.NumberTheory.Langlands.ED.Target.TargetBasic
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Basic operations on pencil modules -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac
open Division (Arrow)

variable [Division] {d : Type} [Fintype d] {C C' : Ac} {T : Target C} {T' : Target C'}
variable {D E : Set (Width d)} {A B G : Diagram d C} {W V : Width d}

namespace Diagram

theorem post_obj (A : Diagram d C) (F : AF C C') (W : Width d) :
    (A.post F) W = F (A W) := rfl

-- simp for morphisms is best used together with implicit reduction of the objects
theorem post_map (A : Diagram d C) (F : AF C C') (f : Arrow W V) :
    (A.post F).map f = F.map (A.map f) := rfl

namespace Natural

variable {u : ∀ W, Mor (A W) (B W)} {v : ∀ W, Mor (B W) (G W)}

theorem aid : A.Natural A D (fun _ => aid _) := by
  intro W V hW hV f
  simp

theorem seq (h : A.Natural B D u) (k : B.Natural G D v) :
    A.Natural G D (fun W => u W ≫ₐ v W) := by
  intro W V hW hV f
  rw [← Mor.seq_assoc, h hW hV, Mor.seq_assoc, k hW hV, Mor.seq_assoc]

theorem mono (h : A.Natural B D u) (s : E ⊆ D) : A.Natural B E u :=
  fun _ _ hw hv => h (s hw) (s hv)

theorem post (h : A.Natural B D u) (F : AF C C') :
    (A.post F).Natural (B.post F) D (fun W => F.map (u W)) := by
  intro W V hW hV f
  simpa only [AF.map_seq] using! congrArg F.map (h hW hV f)

theorem exists_inv (h : A.Natural B D u) (hi : ∀ W ∈ D, (u W).IsIso) :
    ∃ v, B.Natural A D v ∧ ∀ W ∈ D, u W ≫ₐ v W = Langlands.aid _ ∧ v W ≫ₐ u W = Langlands.aid _ := by
  classical
  let v W := if hw : W ∈ D then (hi W hw).iso.inv else 0
  have eq (W) (hw : W ∈ D) : u W ≫ₐ v W = Langlands.aid _ ∧ v W ≫ₐ u W = Langlands.aid _ := by
    rw [show v W = _ from dite_eq_left hw]
    exact ⟨(hi W hw).iso.hom_inv,(hi W hw).iso.inv_hom⟩
  refine ⟨v,?_,eq⟩
  intro W V hw hv f
  apply (hi V hv).cancel_right.mp
  rw [Mor.seq_assoc, (eq V hv).2, Mor.seq_aid, Mor.seq_assoc, h hw hv,
    ← Mor.seq_assoc, (eq W hw).2, Mor.aid_seq]

theorem isoOn (h : A.Natural B D u) (hi : ∀ W ∈ D, (u W).IsIso) : A.IsoOn B D :=
  let ⟨_,hv,e⟩ := h.exists_inv hi
  ⟨_,_,h,hv,e⟩

end Natural

namespace IsoOn

theorem refl : A.IsoOn A D :=
  ⟨_,_,.aid,.aid,by simp⟩

theorem symm (h : A.IsoOn B D) : B.IsoOn A D :=
  let ⟨_,_,hu,hv,i⟩ := h
  ⟨_,_,hv,hu,fun w hw => (i w hw).symm⟩

theorem mono (h : A.IsoOn B D) (s : E ⊆ D) : A.IsoOn B E :=
  let ⟨_,_,hu,hv,i⟩ := h
  ⟨_,_,hu.mono s,hv.mono s,fun w hw => i w (s hw)⟩

theorem trans (h : A.IsoOn B D) (k : B.IsoOn G D) : A.IsoOn G D := by
  obtain ⟨u,v,hu,_,i⟩ := h
  obtain ⟨u',v',hu',_,i'⟩ := k
  apply (hu.seq hu').isoOn
  intro W hw
  exact Mor.IsIso.seq ⟨_,i W hw⟩ ⟨_,i' W hw⟩

theorem post (h : A.IsoOn B D) (F : AF C C') : (A.post F).IsoOn (B.post F) D := by
  obtain ⟨u,v,hu,hv,i⟩ := h
  refine ⟨_,_,hu.post F,hv.post F,fun W hw => ?_⟩
  rw [← F.map_seq, ← F.map_seq, (i W hw).1, (i W hw).2, F.map_aid, F.map_aid]
  exact ⟨rfl,rfl⟩

/-- Constructor from pointwise isomorphisms. -/
theorem mk (i : ∀ W ∈ D, IsoA (A W) (B W))
    (h : ∀ ⦃W V⦄ (hw : W ∈ D) (hv : V ∈ D) (f : Arrow W V),
      A.map f ≫ₐ (i V hv).hom = (i W hw).hom ≫ₐ B.map f) :
    A.IsoOn B D := by
  classical
  apply Natural.isoOn (u := fun W => if hw : W ∈ D then (i W hw).hom else 0)
  · intro W V hw hv f
    dsimp only
    rw [dite_eq_left hw, dite_eq_left hv, h hw hv]
  · intro W hw
    rw [dite_eq_left hw]
    exact (i W hw).hom_isIso

/-- Extract isomorphisms. -/
theorem exists_iso (h : A.IsoOn B D) :
    ∃ i : ∀ W ∈ D, IsoA (A W) (B W),
      ∀ ⦃W V⦄ (hw : W ∈ D) (hv : V ∈ D) (f : Arrow W V),
        A.map f ≫ₐ (i V hv).hom = (i W hw).hom ≫ₐ B.map f :=
  let ⟨_,_,hu,_,e⟩ := h
  ⟨fun W hw => ⟨_,_,(e W hw).1,(e W hw).2⟩,hu⟩

theorem app (h : A.IsoOn B D) (hw : W ∈ D) : Nonempty (IsoA (A W) (B W)) :=
  let ⟨i,_⟩ := h.exists_iso
  ⟨i W hw⟩

end IsoOn

/-- Transport across equalities via symbols. -/
theorem map_symbols [Division.Laws] (A : Diagram d C) {W' V' : Width d}
    (h : W = W') (k : V = V')
    {f : Arrow W V} {g : Arrow W' V'} (e : Division.symbol f = Division.symbol g) :
    A.map f ≫ₐ (IsoA.ofEq (congrArg A k)).hom =
      (IsoA.ofEq (congrArg A h)).hom ≫ₐ A.map g := by
  subst_vars
  simp [Division.Laws.symbol_injective e]

end Diagram

namespace IsPencil

theorem zero (h : IsPencil T D A) (hw : W ∈ D) (hv : V ∈ D) :
    A.map (0 : Arrow W V) = 0 :=
  add_left_cancel ((h.add hw hv 0 0).symm.trans (by simp))

theorem neg (h : IsPencil T D A) (hw : W ∈ D) (hv : V ∈ D) (f : Arrow W V) :
    A.map (-f) = -A.map f := by
  rw [eq_neg_iff_add_eq_zero, ← h.add hw hv, neg_add_cancel, h.zero hw hv]

theorem smul [Division.Laws] (h : IsPencil T D A)
    (hw : W ∈ D) (hv : V ∈ D) (a : K0) (f : Arrow W V) :
    A.map (a • f) = T.scalar a (A W) ≫ₐ A.map f := by
  rw [← h.scalar W hw, ← h.comp hw hw hv, Division.Laws.smul_comp, Division.id_comp]

theorem mono (h : IsPencil T D A) (he : IsDomain E) (s : E ⊆ D) :
    IsPencil T E A where
  domain := he
  id w hw := h.id w (s hw)
  comp _ _ _ hw hv hu := h.comp (s hw) (s hv) (s hu)
  add _ _ hw hv := h.add (s hw) (s hv)
  scalar w hw := h.scalar w (s hw)
  pencil w hw := h.pencil w (s hw)

/-- Covariance in target. -/
theorem post (h : IsPencil T D A) {F : AF C C'} (he : T'.Effective)
    (hf : T.Preserves T' F) : IsPencil T' D (A.post F) where
  domain := h.domain
  id w hw := by simpa using! congrArg F.map (h.id w hw)
  comp _ _ _ hw hv hu f g := by simpa using! congrArg F.map (h.comp hw hv hu f g)
  add _ _ hw hv f g := by simpa using! congrArg F.map (h.add hw hv f g)
  scalar w hw a := (congrArg F.map (h.scalar w hw a)).trans (hf.linear a _)
  pencil w hw i := by simpa using! hf.bip he (h.pencil w hw i)

/-- Invariance under natural isomorphisms. -/
theorem iso (h : IsPencil T D A) (he : T.Effective) (e : A.IsoOn B D) :
    IsPencil T D B := by
  obtain ⟨i,n⟩ := e.exists_iso
  refine ⟨h.domain, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hw
    apply (i W hw).hom_isIso.cancel_left.mp
    rw [← n hw hw, h.id W hw, Mor.aid_seq, Mor.seq_aid]
  · intro W V U hw hv hu f g
    apply (i W hw).hom_isIso.cancel_left.mp
    rw [← n hw hu, h.comp hw hv hu, Mor.seq_assoc, n hv hu,
      ← Mor.seq_assoc, n hw hv, Mor.seq_assoc]
  · intro W V hw hv f g
    apply (i W hw).hom_isIso.cancel_left.mp
    rw [← n hw hv, h.add hw hv, Mor.add_seq, n hw hv, n hw hv, Mor.seq_add]
  · intro W hw a
    apply (i W hw).hom_isIso.cancel_left.mp
    rw [← n hw hw, h.scalar W hw, he.natural]
  · intro W hw j
    have hv := h.domain.axis hw j
    have hu := h.domain.axis hv j
    apply he.iso_bip (h.pencil W hw j) (i W hw) (i _ hv) (i _ hu)
      (n hw hv _) (n hw hv _) _ (n hv hu _)
    rw [Mor.neg_seq, Mor.seq_neg, n hv hu]

end IsPencil
end OAI.NumberTheory.Langlands.ED
