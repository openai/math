module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Encoding
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Encode
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Serial
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! Exact alignment of slot palettes. The countably many
repetitions of each slot allow arbitrary allocations for an injection,
both ways, and we conclude by Schröder–Bernstein. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

private def same : Setoid Slot where
  r := Slot.Same
  iseqv := {
    refl _ := ⟨rfl,rfl,Pencil.equivalence.refl _⟩
    symm h := ⟨h.1.symm, h.2.1.symm, Pencil.equivalence.symm h.2.2⟩
    trans h k := ⟨h.1.trans k.1, h.2.1.trans k.2.1, Pencil.equivalence.trans h.2.2 k.2.2⟩
  }

private abbrev Outer := Quotient same

private theorem out_countable : Countable Outer := by
  obtain ⟨f,h⟩ := serial
  refine Function.Injective.countable (f := fun x : Outer => f x.out) ?_
  intro x y e
  exact x.out_eq.symm.trans ((Quotient.sound (s := same) (h _ _ e)).trans y.out_eq)

attribute [local instance] out_countable

private abbrev Inner := {v : P2.PencilSlot // v.P.IsGeom}

private def Reads (s : Slot) (v : Inner) : Prop :=
  v.val.a = s.a ∧ v.val.P ∈ s.P.palette

private abbrev Match (x : Outer) := Reads x.out

private abbrev put := Quotient.mk same

private lemma represents (s : Slot) : Slot.Same (put s).out s :=
  Quotient.exact (put s).out_eq

private lemma match_iff (s : Slot) (v : Inner) : Match (put s) v ↔ Reads s v := by
  unfold Match Reads
  rw [(represents s).2.1, (represents s).2.2.palette]

private lemma palettes :
    Set.Countable {T : P2.Pencil | T.IsGeom} := by
  refine (Set.countable_iUnion (fun x : Outer =>
    show x.out.P.palette.Countable from P2.PencilCore.palette_countable _)).mono ?_
  intro T h
  obtain ⟨P,hP⟩ := Pencil.cover_geom h
  let s := Slot.mk P 1 one_pos 0
  exact Set.mem_iUnion.mpr ⟨put s, by rw [(represents s).2.2.palette]; exact hP⟩

private lemma inner_countable : Countable Inner := by
  let A := {T : P2.Pencil // T.IsGeom}
  have : Countable A := palettes
  refine Function.Injective.countable
    (f := fun x : Inner => ((⟨x.val.P,x.prop⟩ : A), x.val.a, x.val.tag)) ?_
  rintro ⟨⟨_,_,_,_,_⟩,_⟩ ⟨⟨_,_,_,_,_⟩,_⟩ h
  injections
  subst_vars; rfl

private lemma forward :
    ∃ f : Outer → Inner, Function.Injective f ∧ ∀ x, Match x (f x) := by
  choose G _ using fun x : Outer => x.out.P.encoding_exists
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat Outer
  let f (x : Outer) : Inner := ⟨(G x).ticket (s := x.out) (k x), (G x).geom⟩
  exact ⟨f, fun _ _ h => hk (congrArg (fun v : Inner => v.val.tag) h),
    fun x => ⟨rfl, G x, rfl⟩⟩

private lemma backward :
    ∃ g : Inner → Outer, Function.Injective g ∧ ∀ v, Match (g v) v := by
  have := inner_countable
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat Inner
  choose P h using fun v : Inner => Pencil.cover_geom v.prop
  let s (v : Inner) := Slot.mk (P v) v.val.a v.val.pos (k v)
  exact ⟨fun v => put (s v), fun _ _ e => hk (Quotient.exact e).1,
    fun v => (match_iff _ _).mpr ⟨rfl,h v⟩⟩

private lemma issue {s v} (h : Reads s v) :
    ∃ G : s.P.Encoding, ∃ k, G.ticket (s := s) k = v.val := by
  rcases v with ⟨⟨T,_,a,_,k⟩,_⟩
  obtain ⟨ha,G,hT⟩ := h
  change a = _ at ha
  change _ = T at hT
  subst a T
  exact ⟨G,k,rfl⟩

public theorem tickets_exist : Nonempty Tickets := by
  obtain ⟨f,hf,hF⟩ := forward
  obtain ⟨g,hg,hG⟩ := backward
  obtain ⟨e,he,hE⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg Match hF hG
  choose G k h using fun s => issue ((match_iff s _).mp (hE (put s)))
  exact ⟨{
    page := G
    tag := k
    exact s t := by
      rw [h, h, Subtype.val_inj, he.injective.eq_iff]
      exact ⟨Quotient.exact, Quotient.sound (s := same)⟩
    hits v hv := by
      obtain ⟨x,hx⟩ := he.surjective ⟨v,hv⟩
      exact ⟨x.out,(h _).trans (congrArg Subtype.val ((congrArg e x.out_eq).trans hx))⟩
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
