module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cosimp
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ColimExact

/-!
# Filtered colimits of complexes
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open CategoryTheory

variable {I : Type 1} [SmallCategory I] [IsFiltered I]

lemma complex_colim {A : I → Cx} (a : Cx.Transitions A)
    (h : ∀ n, System (fun f ↦ (a f).f n)) :
    ∃ (X : Cx) (u : ∀ i, (A i).Hom X), CColim a u := by
  let d (n) : (h n).obj →+ (h (n+1)).obj :=
    (h n).colim.lift (fun i ↦ ((h (n+1)).ι i).comp ((A i).d n))
      (fun _ _ f x ↦ (congrArg _ ((a f).comm n x)).trans ((h _).colim.w f _))
  have l n i x : d n ((h n).ι i x) = (h (n+1)).ι i ((A i).d n x) :=
    Colim.lift_apply ..
  let X : Cx := {
    X n := (h n).obj
    d := d
    d_d n z := by
      obtain ⟨i,x,rfl⟩ := (h n).colim.rep z
      rw [l,l,Cx.d_d,map_zero] }
  exact ⟨X,fun i ↦ ⟨fun n ↦ (h n).ι i,fun n ↦ l n i⟩,fun n ↦ (h n).colim⟩

structure Stream (I : Type 1) [SmallCategory I] where
  F : I → CoCx
  r {i j} : (i ⟶ j) → (F i).Hom (F j)
  ok (n j) : System (fun f ↦ ((r f).hom n).f j)

namespace Stream

variable (S : Stream I)

lemma limit_exists :
    ∃ (M : CoCx) (u : ∀ i, (S.F i).Hom M),
      ∀ n, CColim (fun f ↦ (S.r f).hom n) (fun i ↦ (u i).hom n) := by
  choose C v h using fun n ↦ complex_colim _ (S.ok n)
  let g {m n} (α : Δ m n) : (C m).Hom (C n) :=
    (h m).lift (fun i ↦ (v n i).comp ((S.F i).map α)) (fun _ _ f j x ↦
      (congrArg _ ((S.r f).comm α j x)).trans ((h n).w f j _))
  have l {m n} (α : Δ m n) (i j x) :
      (g α).f j ((v m i).f j x) = (v n i).f j (((S.F i).map α).f j x) :=
    CColim.lift_apply ..
  let M : CoCx := {
    c := C
    map := g
    map_id n j z := by
      obtain ⟨i,x,rfl⟩ := (h n j).rep z
      rw [l,CoCx.map_id]
    map_comp β α j z := by
      obtain ⟨i,x,rfl⟩ := (h _ j).rep z
      rw [l,l,l,CoCx.map_comp] }
  exact ⟨M,fun i ↦ ⟨fun n ↦ v n i,fun α ↦ l α i⟩,h⟩

@[instance_reducible]
def limit := S.limit_exists.choose

def ι (i) : (S.F i).Hom S.limit := S.limit_exists.choose_spec.choose i

lemma colim (n) : CColim (fun f ↦ (S.r f).hom n) (fun i ↦ (S.ι i).hom n) :=
  S.limit_exists.choose_spec.choose_spec n

lemma colim_tot : CColim (fun f ↦ (S.r f).total) (fun i ↦ (S.ι i).total) :=
  CColim.total _ _ (fun n ↦ S.colim (n+1))

variable {S} {T : Stream I} (f : ∀ i, (S.F i).Hom (T.F i))
  (h : ∀ ⦃i k⦄ (e : i ⟶ k) n j x,
    ((f k).hom n).f j (((S.r e).hom n).f j x) =
      ((T.r e).hom n).f j (((f i).hom n).f j x))
include h

def map : S.limit.Hom T.limit where
  hom n := (S.colim n).lift
    (fun i ↦ ((T.ι i).hom n).comp ((f i).hom n))
    (fun _ _ e j x ↦ (congrArg _ (h e n j x)).trans ((T.colim n).w e j _))
  comm α j z := by
    obtain ⟨i,x,rfl⟩ := (S.colim _ j).rep z
    erw [CColim.lift_apply,(S.ι i).comm,CColim.lift_apply]
    exact ((T.ι i).comm ..).trans (congrArg _ ((f i).comm ..))

lemma map_ι (i n j x) :
    ((map f h).hom n).f j (((S.ι i).hom n).f j x) =
      ((T.ι i).hom n).f j (((f i).hom n).f j x) :=
  CColim.lift_apply ..

end Stream
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
