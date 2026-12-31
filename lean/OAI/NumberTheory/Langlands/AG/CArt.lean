module

public import OAI.NumberTheory.Langlands.AG.KoszE
public import OAI.NumberTheory.Langlands.AG.GD.CanNet

/-!
# Direct image along a Cartier cut in WK

API. A direct image model comes with a map (counit) from its restriction
to the original weak perfect diagram. It is required to be a resolution
via this map, checked on affine points where the divisor stays Cartier.

This specifies `cPush` when `G.CanNet` and the stamp is `Sharp` (Cartier).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X}

abbrev EStamp.trace (s : EStamp G) (u : Set X.Pt) : Set s.cut.Pt := ptMap s.inc ⁻¹' u

def WPerf.CModel (s : EStamp G) (P : WPerf s.cut s.cutGD.steps) (Q : WPerf X G.steps) : Prop :=
  ∃ ε : Hom (Q.pullF s.incGD.steps) P,
    ∀ ⦃A B⦄ (φ : A ⟶ B) (x : X A) (y : s.cut B) (h : X.map φ x = s.inc.app y),
      Function.Surjective φ → RingHom.ker φ.hom = s.ideal.val x →
      s.SharpAt x → ((ε.app y).comp (Q.map (G.step h))).QI

namespace WK

def CSpec (s : EStamp G) (u : Set X.Pt)
    (f : WK (s.trace u) s.cutGD.steps →ₗ[ℚ] WK u G.steps) : Prop :=
  ∀ ⦃P Q⦄ (hp : WPerf.Supp P (s.trace u)) (hq : WPerf.Supp Q u),
    WPerf.CModel s P Q → f (of P hp) = of Q hq


open Classical in
def cPush (s : EStamp G) (u : Set X.Pt) :
    WK (s.trace u) s.cutGD.steps →ₗ[ℚ] WK u G.steps :=
  if h : ∃ f, CSpec s u f then h.choose else 0

def slice {s t : EStamp G} (h : t.ideal ≤ s.ideal) (u : Set X.Pt) :
    WK (t.trace u) t.cutGD.steps →ₗ[ℚ] WK (s.trace u) s.cutGD.steps :=
  pullG (EStamp.cutSliceGD h) (fun x hx => by
    change ptMap t.inc (ptMap (EStamp.cutSlice h) x) ∈ u at hx
    rwa [←ptMap_comp] at hx)

variable (k) in
class CAPI : Prop where
  model {X : Space k} {G : GD X} {s : EStamp G} {u : Set X.Pt}
    (g : G.CanNet) (sharp : s.Sharp) {P} (hp : WPerf.Supp P (s.trace u)) :
    ∃ Q, WPerf.Supp Q u ∧ WPerf.CModel s P Q
  spec {X : Space k} {G : GD X} {s : EStamp G} {u : Set X.Pt}
    (g : G.CanNet) (sharp : s.Sharp) : CSpec s u (cPush s u)
  self {X : Space k} {G : GD X} {s : EStamp G} {u : Set X.Pt}
    (g : G.CanNet) (sharp : s.Sharp) (x : WK (s.trace u) s.cutGD.steps)
    (lift : x ∈ LinearMap.range (slice (s.mul_le_left s) u)) :
    pullG s.incGD (Set.Subset.refl (s.trace u)) (cPush s u x) =
      x - mul Set.inter_subset_right (LE (s.L.pull s.incGD)) x


  split {X : Space k} {G : GD X} {s t : EStamp G} {u : Set X.Pt}
    (g : G.CanNet) (sharp : (s.mul t).Sharp)
    (x : WK ((s.mul t).trace u) (s.mul t).cutGD.steps) :
    cPush (s.mul t) u x = cPush s u (slice (s.mul_le_left t) u x) +
      mul Set.inter_subset_right (LE s.L) (cPush t u (slice (s.mul_le_right t) u x))
  projection {X : Space k} {G : GD X} {s : EStamp G} {u v : Set X.Pt}
    (g : G.CanNet) (sharp : s.Sharp)
    (tr : s.trace v ⊆ s.trace u) (h : s.supp ∩ v ⊆ u)
    (x : WK v G.steps) :
    cPush s u (pullG s.incGD tr x) = mul h (koszE s .rfl) x

end WK


variable {H : GD Y} {f : Y ⟶ X} (m : GD.Map H G f) {s : EStamp G}

lemma GD.Step.push_step {A B} {φ : A ⟶ B} {x : Y A} {y : Y B}
    (h : Y.map φ x = y) :
    (H.step h).push m = G.step ((f.naturality φ x).symm.trans (congrArg _ h)) :=
  GD.Step.ext (m.map_id _)

lemma WPerf.CModel.base {P Q} (c : WPerf.CModel s P Q) :
    WPerf.CModel (s.pull m) (P.pullF (s.cutBaseGD m).steps) (Q.pullF m.steps) := by
  obtain ⟨e,r⟩ := c
  refine ⟨e.pullF (s.cutBaseGD m).steps,?_⟩
  intro A B φ x y h sur ker sharp
  change ((e.app ((s.cutBase m).app y)).comp (Q.map ((H.step h).push m))).QI
  rw [GD.Step.push_step]
  exact r φ _ _ _ sur ker sharp

lemma WK.pull_cPush [CAPI k] (g : G.CanNet) (i : H.CanNet)
    (sharp : s.Sharp) (sharp' : (s.pull m).Sharp)
    {u v} (h : ptMap f ⁻¹' u ⊆ v)
    (k' : ptMap (s.cutBase m) ⁻¹' (s.trace u) ⊆ (s.pull m).trace v)
    (x : WK (s.trace u) s.cutGD.steps) :
    pullG m h (cPush s u x) = cPush (s.pull m) v (pullG (s.cutBaseGD m) k' x) := by
  induction x using inductionOn with
  | of P hp =>
    obtain ⟨Q,hq,c⟩ := CAPI.model g sharp hp
    rw [CAPI.spec g sharp hp hq c,pullG_of,pullG_of]
    exact (CAPI.spec i sharp' _ _ (c.base m)).symm
  | _ => simp [*]


variable {t : EStamp G}

lemma EStamp.Same.sharpAt {A} {x : X A} (e : s.Same t)
    (h : t.SharpAt x) : s.SharpAt x := by
  obtain ⟨i,e⟩ := e
  unfold EStamp.SharpAt
  rw [← e]
  have h' : Function.Injective (t.e.hom.app x) := h
  exact h'.comp (((EQC.forget G).mapIso i).hom.app_bijective x).injective

lemma EStamp.Same.sharp (e : s.Same t) (h : t.Sharp) : s.Sharp :=
  fun _ x hx => e.sharpAt (h x hx)

lemma WPerf.CModel.same {P Q} (c : WPerf.CModel s P Q) (e : s.Same t) :
    WPerf.CModel t (P.pullF (EStamp.cutSliceGD e.ideal_le).steps) Q := by
  obtain ⟨a,r⟩ := c
  refine ⟨a.pullF (EStamp.cutSliceGD e.ideal_le).steps,?_⟩
  intro A B φ x y h sur ker sharp
  exact r φ x ((EStamp.cutSlice e.ideal_le).app y) h sur (by rw [e.ideal]; exact ker)
    (e.sharpAt sharp)

lemma WK.cPush_same [CAPI k] (g : G.CanNet) (sharp : s.Sharp) {u}
    (e : s.Same t) (x : WK (s.trace u) s.cutGD.steps) :
    cPush s u x = cPush t u (slice e.ideal_le u x) := by
  induction x using inductionOn with
  | of P hp =>
    obtain ⟨Q,hq,c⟩ := CAPI.model g sharp hp
    erw [CAPI.spec g sharp hp hq c,slice,pullG_of]
    exact (CAPI.spec g (e.symm.sharp sharp) _ _ (c.same e)).symm
  | _ => simp [*]

end OAI.NumberTheory.Langlands.AG
