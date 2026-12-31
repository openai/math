module

public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProperConstructible.Arch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Edge
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ArcChart
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Proper constructibility via projective lines
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Sh
set_option autoImplicit false

variable [ProperBC] [LynFacts] [LynBeam] [ChowLemma] [Concrete]

private lemma affine_bound {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} {ℓ : ℕ} [Fact ℓ.Prime]
    (hf : Proper f) (inv : InvertibleOn Y ℓ) {R : CommAlgCat.{0} ℤ} (u : Spec R ⟶ Y) :
    ∃ d : ℕ, ∀ {n : ℕ} {A : Sh etale X}, A.Killed (ℓ^n) → A.Constructible →
      ∀ i, ((A.image f i).pull u).Clear (d < i) := by
  have sq := pb.isPullback f u
  obtain ⟨d,h⟩ := Arched.affine (hf.base sq) (inv.pull u)
  refine ⟨d,fun {_ A} k c i => ?_⟩
  exact ((h (k.pull _) (c.pull _)).beam i).sub _
    (fun p => (ProperBC.base hf k sq (inv.pull u) i p).injective)

theorem arch_of_lyn : ProperConstructible := by
  constructor
  · intro X Y _ f ℓ n _ A hf inv k c i
    rw [constructible_iff]
    intro R _ _ u
    obtain ⟨d,h⟩ := affine_bound hf inv u
    exact constructible_iff.mp (h k c i).constructible (𝟙 (Spec R))
  · intro X Y _ f ℓ _ hf inv
    obtain ⟨d,s,w,g⟩ := chart_bound (fun u : Chart Y => fun d =>
      ∀ {n : ℕ} {A : Sh etale X}, A.Killed (ℓ^n) → A.Constructible →
        ∀ i, ((A.image f i).pull u.ι).Clear (d < i)) (fun u => by
        obtain ⟨d,h⟩ := affine_bound hf inv u.ι
        exact ⟨d,fun _ e _ _ k c i => (h k c i).mono (fun a => e.trans_lt a)⟩)
    refine ⟨d,fun {A n} k c i l p => ?_⟩
    obtain ⟨u,hu,q,rfl⟩ := g p
    exact (w u hu k c i).vanish l q
  · intro X K _ _ f ℓ n _ A hf inv k c i
    obtain ⟨_,h⟩ := Arched.affine hf inv
    let q : etale.Pt (spec K) := ⟨GeoFld.of K,𝟙 _⟩
    have := ((h k c).beam i).constructible.finite q
    exact Finite.of_injective _ (A.split_edge_at f q (fun N => ⟨N.t,rfl,N.w⟩) i).injective
  · intro X K _ _ f ℓ n _ A hf inv k c i s
    obtain ⟨_,h⟩ := Arched.affine hf inv
    let q : etale.Pt (spec K) := ⟨GeoFld.of K,𝟙 _⟩
    rw [← not_nontrivial_iff_subsingleton]
    intro hn
    obtain ⟨p,np,e⟩ := (h k c).rises (Field.toIsField K) i q
      (A.split_edge_at f q (fun N => ⟨N.t,rfl,N.w⟩) i).injective.nontrivial
    exact (s p np).not_ge (le_add_self.trans e)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
