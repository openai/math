module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Envelope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Finish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Letter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.tensorPi.Mapping
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.TensorMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject (push fmap inflate)

variable {P : Blueprint.{0}} {t : ℝ}

section

variable {I J : Type} [Finite I] [Finite J]
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  (F : C ⥤ D) [F.Braided]

lemma μ_take (f : I ↪ J) (X : J → C) :
    tensorPi.μ F X ≫ F.map (tensorPi.take f X).hom =
      (tensorPi.take f (fun j => F.obj (X j))).hom ≫
      (tensorPi.μ F (fun i => X (f i)) ⊗ₘ
       tensorPi.μ F (fun j : tensorPi.Rest f => X j.1)) ≫
      Functor.LaxMonoidal.μ F _ _ := by
  unfold tensorPi.take tensorPi.byTwo
  erw [Iso.trans_hom, Iso.symm_hom, F.map_comp, tensorPi.μ_reindex_inv_assoc,
    tensorPi.μ_sum, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

variable [Abelian C] [Abelian D]

def send (X : I → C) := push (tensorPi.δ F X) ∘ fmap F

omit [Abelian C] in
lemma push_send (X : I → C) (A) :
    push (tensorPi.μ F X) (send F X A) = fmap F A := by
  rw [send, Function.comp_apply, ← Subobject.push_comp, tensorPi.δ_μ, Subobject.push_id]

lemma send_inflate [TensorExact D] [F.PreservesEpimorphisms]
    (f : I ↪ J) (X : J → C) (A) :
    inflate f (fun j => F.obj (X j)) (send F _ A) =
      send F X (inflate f X A) := by
  apply Subobject.push_injective (tensorPi.μ F X)
  rw [push_send]
  apply Subobject.push_injective (F.map (tensorPi.take f X).hom)
  rw [← Subobject.fmap_push, ← Subobject.push_comp, μ_take, Subobject.push_comp,
    Subobject.push_comp, Subobject.push_inflate_take, Subobject.push_tensor, push_send,
    Subobject.push_inflate_take, Subobject.fmap_tensor, Subobject.fmap_top,
    Subobject.push_top, Subobject.image_eq_top_iff.mpr (by infer_instance)]


variable [Length C] [Length D] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma table_send (m : Pack.{1} P ℕ) (p : I ↪ ℕ) (X : I → C)
    (hl : ∀ x, len (F.obj x) = len x)
    (v : P.Label I → Subobject (tensorPi X))
    (h : Table t (m.M.rename p) v) :
    Table t (m.M.rename p) (send F X ∘ v) :=
  (h.post _ (Subobject.fmap_inf F) (Subobject.fmap_sup F)
    (Subobject.fmap_top _) (fun a => by rw [Subobject.fmap_eq_mk, size_mk, hl]; rfl)).post
    (push (tensorPi.δ F X)) (Subobject.push_inf _) (Subobject.push_sup _)
    ((Subobject.push_iso (asIso (tensorPi.δ F X)) _).trans (Subobject.pull_top _)) (size_push_of_mono _)

variable [Length.Complete D] [TensorExact D]

def finish (m : Pack.{1} P ℕ) (h : m.M.Legal)
    (hl : ∀ x, len (F.obj x) = len x)
    (X : C) (lenX : len X = t)
    (v : (I : Type) → [Finite I] → P.Label I → Subobject (tensorPi (fun _ : I => X)))
    (hv : ∀ {I : Type} [Finite I] (p : I ↪ ℕ),
      Table (len (tensorPi (fun _ : I => X))) (m.M.rename p) (v I))
    (place : ∀ {I J : Type} [Finite I] [Finite J] (f : I ↪ J) l,
      inflate f (fun _ => X) (v I l) = v J (l.rename f)) :
    Envelope P t (F.obj X) where
  length := (hl X).trans lenX
  axes I _ := ⟨send F (fun _ => X) ∘ v I⟩
  fills I _ := by
    let p : I ↪ ℕ := ⟨_, (Countable.exists_injective_nat I).choose_spec⟩
    exact (h.rename p.injective).fills.transfer (table_send F m p _ hl _ (hv p)) (len_nonneg _)
  place f l := (send_inflate F f (fun _ => X) _).trans (congrArg _ (place f l))

end

open scoped Species in
theorem PureModel.hasEnvelope (h : PureModel P) (ht : 0 < t) : HasEnvelope P t := by
  obtain ⟨m, bal, norm, pure⟩ := h
  let : Species.System m.X :=
    ⟨P.U, P.B, P.K, m.M, t, ht, True, norm, bal.exchange, pure⟩
  have : Species.Equivariant m.X := ⟨trivial⟩
  let C := Species.Obj (FM.El m.X)
  have : CountablyIncomplete (Ultra.const C tail).u := (inferInstance : CountablyIncomplete tail)
  refine ⟨(Ultra.const C tail).UL, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ⟨finish (Ultra.diagonal C tail) m bal.toLegal (Ultra.diagonal_lenPres C tail) _
      (Species.len_seed m.X) (fun _ _ => Species.letter (X := m.X)) ?_
      (fun f l => Species.inflate_letter (X := m.X) f l)⟩, ?_⟩
  · exact fun p => ⟨by rw [size_top, size_top, norm, mul_one], Species.size_eval (X := m.X) p⟩
  · intro r
    have := (bal.free r).torsionFree
    exact ⟨inferInstance⟩


public theorem tensor_realization (s : Pack.{1} P ℕ)
    (h : s.M.Balanced) (unit : len s.X = 1) (ht : 0 < t) :
    HasEnvelope P t :=
  (pureModel s h unit).hasEnvelope ht

/-- Same conclusion starting from models on arbitrarily many axes
(as packaged in `FiniteModels`). -/
public theorem FiniteModels.realization (h : FiniteModels P) (ht : 0 < t) :
    HasEnvelope P t := by
  obtain ⟨s, b, e⟩ := seed h
  exact tensor_realization s b e ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
