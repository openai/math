module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CountFT.CountFT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge

/-! Slot numbering. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD Common CategoryTheory AlgebraicGeometry CountFT

private abbrev target := PS ℚ (Fin 2)

namespace Pencil
variable (P : Pencil)

private abbrev base := Spec (.of P.K)
private abbrev src := P.X.left
private abbrev q := algebraMap ℚ P.K

private def graph : P.src ⟶ target.scheme.left :=
  (Sch.modelHom (X := P.curve.toSch) P.model (target.bc P.q).model P.proj).left ≫
    target.bcProj P.q

variable {S : Type} [CommRing S]

private def readPoint (f : ℚ →+* S) (x : PS.Point (Fin 2) S) :
    Spec (.of S) ⟶ target.scheme.left :=
  (target.model.equiv f x).left

private lemma graph_app_aux {K : Type} [CommRing K] (q : ℚ →+* K)
    (X : Sch K) (Y : Sch ℚ) (m : X.Model) (u : X ⟶ Y.bc q)
    (f : K →+* S) (x : X.pt f) :
    (m.equiv f x).left ≫ (Sch.modelHom m (Y.bc q).model u).left ≫ Y.bcProj q =
      (Y.model.equiv (f.comp q) (u.app _ x)).left := by
  rw [← Category.assoc,← Over.comp_left,Sch.modelHom_app,Y.bcProj_app]

private lemma graph_app {f : P.K →+* S} (x : P.Pt f) :
    x.left ≫ P.graph = readPoint (f.comp P.q) (P.pi x).pt := by
  exact graph_app_aux P.q P.curve.toSch target P.model P.proj f x

private lemma readPoint_inj {f g : ℚ →+* S} {x y : PS.Point (Fin 2) S}
    (h : readPoint f x = readPoint g y) : x = y := by
  apply (target.model.equiv f).injective
  apply Over.OverMorphism.ext
  change readPoint f x = readPoint f y
  exact h.trans (congrArg (fun q => readPoint q y) (Subsingleton.elim ..))


private lemma fin_base : IsFinite (spMap P.q) :=
  (IsFinite.SpecMap_iff _).mpr
    ((RingHom.finite_algebraMap).mpr (by infer_instance))

private lemma base_ft : FiniteTypeQ P.base := by
  have := P.fin_base
  exact ⟨spMap P.q,inferInstance,inferInstance⟩

private lemma src_ft : FiniteTypeQ P.src := by
  have := P.fin_base
  have := P.proper
  exact ⟨P.X.hom ≫ spMap P.q,inferInstance,inferInstance⟩

private lemma target_ft : FiniteTypeQ target.scheme.left :=
  ⟨target.scheme.hom,inferInstance,inferInstance⟩

private lemma emb_countable : Countable (Spec (.of Qbar) ⟶ P.base) := by
  let f (u : Spec (.of Qbar) ⟶ P.base) : P.K →ₐ[ℚ] Qbar := ⟨spPreimage u, by simp⟩
  refine Function.Injective.countable (f := f) (fun x y e => ?_)
  have : spPreimage x = spPreimage y := congrArg AlgHom.toRingHom e
  rw [← spMap_spPreimage x,← spMap_spPreimage y,this]


end Pencil

namespace Serial
variable {C : Type*} [Category* C] {I : Type*} (b x : I → C) (s t : C)

private def Packed (b : I → C) : Prop :=
  ∃ A : Set I, A.Countable ∧ ∀ i, ∃ j ∈ A, Nonempty (b i ≅ b j)

private lemma serial (hb : Packed b) (hx : Packed x)
    (h : ∀ i, x i ⟶ b i) (g : ∀ i, s ⟶ b i) (p : ∀ i, x i ⟶ t)
    (c₁ : ∀ i j, Countable (x i ⟶ b j)) (c₂ : ∀ i, Countable (s ⟶ b i))
    (c₃ : ∀ i, Countable (x i ⟶ t)) :
    ∃ stamp : I → ℕ, ∀ i j, stamp i = stamp j →
      ∃ (a : b i ≅ b j) (e : x i ≅ x j),
        h i ≫ a.hom = e.hom ≫ h j ∧ g i ≫ a.hom = g j ∧ p i = e.hom ≫ p j := by
  obtain ⟨B,cB,hB⟩ := hb
  obtain ⟨X,cX,hX⟩ := hx
  let D := Σ (i : X) (j : B), (x i ⟶ b j) × (s ⟶ b j) × (x i ⟶ t)
  let := cB.toEncodable
  let := cX.toEncodable
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat D
  let Over (i : I) (d : D) :=
    ∃ (a : b i ≅ b d.2.1) (e : x i ≅ x d.1),
      h i ≫ a.hom = e.hom ≫ d.2.2.1 ∧ g i ≫ a.hom = d.2.2.2.1 ∧
      p i = e.hom ≫ d.2.2.2.2
  have (i : I) : ∃ d, Over i d := by
    obtain ⟨j,hj,⟨a⟩⟩ := hB i
    obtain ⟨k,hk,⟨e⟩⟩ := hX i
    exact ⟨⟨⟨k,hk⟩,⟨j,hj⟩,e.inv ≫ h i ≫ a.hom,g i ≫ a.hom,e.inv ≫ p i⟩,
      a,e,(e.hom_inv_id_assoc _).symm,rfl,(e.hom_inv_id_assoc _).symm⟩
  choose d hd using this
  refine ⟨f ∘ d, fun i j he => ?_⟩
  obtain ⟨a,e,h₁,g₁,p₁⟩ := hd i
  obtain ⟨a',e',h₂,g₂,p₂⟩ := (show Over j (d i) by rw [hf he]; exact hd j)
  refine ⟨a ≪≫ a'.symm,e ≪≫ e'.symm,?_,?_,?_⟩
  · rw [← cancel_mono a'.hom]; simp [h₁,h₂]
  · rw [← cancel_mono a'.hom]; simp [g₁,g₂]
  · rw [p₁,p₂]; simp

end Serial


namespace Pencil

private lemma stamp : ∃ s : Pencil → ℕ, ∀ P Q, s P = s Q → P.Isomorphic Q := by
  obtain ⟨s,h⟩ := Serial.serial base src _ _
    (countable_schemes base base_ft) (countable_schemes src src_ft)
    (fun P => P.X.hom) (fun P => spMap P.j) graph
    (fun i j => countable_hom i.src_ft j.base_ft)
    emb_countable
    (fun i => countable_hom i.src_ft target_ft)
  refine ⟨s,fun P Q he => ?_⟩
  obtain ⟨a,e,ha,hq,hp⟩ := h P Q he
  refine ⟨a,e,ha,hq,?_⟩
  intro S _ f g x y h
  have : readPoint (f.comp P.q) (P.pi x).pt = readPoint (g.comp Q.q) (Q.pi y).pt := by
    rw [← graph_app, ← graph_app,hp,← Category.assoc,h]
  exact congrArg PS.Point.ker (readPoint_inj this)

end Pencil

public theorem serial : ∃ stamp : Slot → ℕ, ∀ s t, stamp s = stamp t → s.Same t := by
  obtain ⟨f,h⟩ := Pencil.stamp
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (ℕ × ℚ × ℕ)
  refine ⟨fun s => g (s.index,s.a,f s.P),fun s t he => ?_⟩
  obtain ⟨i,j⟩ := Prod.mk.inj (hg he)
  obtain ⟨a,k⟩ := Prod.mk.inj j
  exact ⟨i,a,h _ _ k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
