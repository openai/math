module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Garden
public import OAI.NumberTheory.Langlands.LatticeModifications.Fenestration

/-! Cellwise crossing data in a sample. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe _root_.Filter

open scoped Ac

variable {σ : Type} {d : σ → ℕ} {G : Graph}

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {J : Heart} {H : I → Heart}
  {E : AF J.C (Heart.step U H).C}
  {S : I → Graph} {h : ∀ i, G.Dap (S i)}
  {R : Roll G (Line ℚ d) J.C}
  {r : ∀ i, Roll (S i) (Line ℚ d) (H i).C}
  {W : ∀ i, Roll G (Line ℚ d) (H i).C}

variable (w : Fenestration U E h R r W)
  (v : G.Obj) (ok : Line ℚ d → Prop) (k : ∀ t, Sb (R.obj v t))

def Germinates (ks : ∀ i t, Sb ((W i).obj v t)) :=
  ∀ t (l : R.live v t), ok t →
    ∃ b : Heart.Clasp E (k t).quot (fun i => (ks i t).quot),
      (w.coils.clasp ⟨v,t,l⟩).Rel b (k t).proj (fun i => (ks i t).proj)

def Budding (a : ∀ i, (h i).ok v)
    (good : I → Line ℚ d → Prop) (kr : ∀ i t, Sb ((r i).obj ((h i).obj v (a i)) t)) :=
  ∃ ks, Germinates w v ok k ks ∧
    ∀ t, R.live v t → ok t → ∀ᶠ i in U.f,
      good i t ∧ Mor.push ((w.window i).iso v (a i) t).hom (kr i t) = ks i t

section

variable {M : Type} {f : M → G.Obj} {x : G.Rep J.C} {z : ∀ i, G.Rep (H i).C}
  {Y : M → J.C} {Z : ∀ i, M → (H i).C}

theorem leaf_clusters (u : ∀ a, x.obj (f a) ⟶ Y a)
    (u' : ∀ i a, (z i).obj (f a) ⟶ Z i a) (c : Heart.Clusters U E x z)
    (e : ∀ a, ∃ b : Heart.Clasp E (Y a) (fun i => Z i a),
      (c.clasp (f a)).Rel b (u a) (fun i => u' i a)) :
    Nonempty (Heart.Clusters U E (plant f x u) (fun i => plant f (z i) (u' i))) := by
  refine ⟨⟨fun | .inl v => c.clasp v | .inr a => (e a).choose, ?_⟩⟩
  rintro _ _ (g|a)
  · exact c.rel g
  · exact (e a).choose_spec

end

theorem cutGarden_clusters {ks : ∀ i t, Sb ((W i).obj v t)}
    (g : Germinates w v ok k ks) :
    Nonempty (Heart.Clusters U E (cutGarden (H := J) R R.live v ok k)
      (fun i => cutGarden (H := H i) (W i) R.live v ok (ks i))) := by
  unfold cutGarden sow
  apply leaf_clusters _ _ w.coils
  exact fun t => g _ t.2.1 t.2.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
