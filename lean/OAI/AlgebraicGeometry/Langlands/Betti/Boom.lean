module

public import OAI.AlgebraicGeometry.Langlands.Betti.LinPort.Linear
public import OAI.AlgebraicGeometry.Langlands.Betti.Chord

/-! Forms on preimages as linear port. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.Boom
open EtaleTheory TopologicalSpace Form

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X] [TopologicalSpace Y]

def inc {U V : Opens Y} (h : U ≤ V) : U → V := fun y => ⟨y,h y.property⟩

lemma holo {U V : Opens X} (h : U ≤ V) : Holo (inc h) :=
  holo_subtype_iff.mpr holo_val

lemma localInc {U V : Opens X} (h : U ≤ V) : LocalIso (inc h) :=
  fun _ => IsoAt.of_comp (localIso_val V.isOpen).isoAt (holo h).continuous.continuousAt
    (localIso_val U.isOpen).isoAt

lemma inj {U V : Opens Y} (h : U ≤ V) : Function.Injective (inc h) :=
  fun _ _ e => Subtype.ext (congrArg (Subtype.val : V → Y) e)

lemma duet (U V : Opens X) : Duet (inc (le_sup_left (a:=U) (b:=V))) (inc le_sup_right)
    (inc inf_le_left) (inc inf_le_right) := by
  refine ⟨localInc _,localInc _,localInc _,localInc _,inj _,inj _,inj _,inj _,?_,rfl,?_⟩
  · refine Set.eq_univ_of_forall fun y => ?_
    rcases y.property with u|v
    · exact .inl ⟨⟨_,u⟩,rfl⟩
    · exact .inr ⟨⟨_,v⟩,rfl⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩ e
    obtain rfl : x = y := congrArg Subtype.val e
    exact ⟨⟨x,u,v⟩,rfl,rfl⟩

variable {f : X → Y}

def pre (hf : Continuous f) (U : Opens Y) : Opens X :=
  ⟨_,U.isOpen.preimage hf⟩

omit [PlotSpace X] in
lemma le (hf : Continuous f) {U V : Opens Y} (h : U ≤ V) : pre hf U ≤ pre hf V :=
  fun _ x => h x

def lin (hf : Continuous f) : LinPort Y ℂ where
  obj U := cx (pre hf U)
  res h := pullCx (holo (le hf h))
  id _ _ _ := val_injective (pull_id _)
  comp h k _ _ := val_injective (pull_comp (holo (le hf h)) (holo (le hf k)) _).symm

lemma good [Nice X] (hf : Continuous f) : (lin hf).port.Good where
  empty i :=
    have : IsEmpty (pre hf ⊥) := ⟨fun x => x.property⟩
    void (X:=pre hf ⊥) 0 i
  mv U V :=
    have : Nice ↥(pre hf U ⊔ pre hf V : Opens X) := Nice.of_opens (pre hf (U ⊔ V)).isOpen
    (duet (pre hf U) (pre hf V)).mv 0

abbrev root (X : Type) [TopologicalSpace X] [PlotSpace X] :=
  lin (continuous_id (X:=X))

def via (hf : Continuous f) (U) : pre hf U → U := fun x => ⟨f x,x.property⟩

variable [PlotSpace Y]

lemma holoVia (hf : Holo f) (U) : Holo (via hf.continuous U) :=
  holo_subtype_iff.mpr (hf.comp holo_val)

def wire (hf : Holo f) : (root Y).port.Hom (lin hf.continuous).port where
  app U := (pullCx (holoVia hf U)).f
  nat h _ _ := val_injective ((pull_comp (holo h) (holoVia hf _) _).symm.trans
    (pull_comp (holoVia hf _) (holo (le hf.continuous h)) _))

end OAI.AlgebraicGeometry.Langlands.Betti.Boom
