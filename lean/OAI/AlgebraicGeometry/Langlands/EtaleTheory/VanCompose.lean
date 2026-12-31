module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.VanCompare
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Vanish
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Edge
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Composing V and descending along families -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function NumberTheory.Langlands.AG Space Site IsLocalRing

variable {X Y Z : Spc} {f : X ⟶ Y} {ℓ : ℕ}

private lemma zero (A : Sh etale X) (h : ∀ p, Subsingleton (A.pt p)) (n) :
    Subsingleton (A.H n) := by
  have he : A.id = 0 := by ext p x; exact (h p).allEq _ _
  have e := A.id_H n
  rw [he, Sh.Hom.zero_H] at e
  exact ⟨fun x y => (DFunLike.congr_fun e.symm x).trans (DFunLike.congr_fun e y)⟩

variable {R : Type} [CommRing R]

private lemma fiber_zero (A : Sh etale X) (g : Y ⟶ spec R)
    (a : A.Away (f ≫ g)) (q : etale.Pt Y) (c : (q.map g).Closed) (n) :
    Subsingleton ((A.pull (pb.fst f q.x)).H n) := by
  refine zero _ (fun p => a (p.map _) ?_) _
  have : IsLocalHom (ringOfSpec (S := q.F) (q.x ≫ g)) := c
  change IsLocalHom (ringOfSpec (S := p.F) (p.x ≫ pb.fst f q.x ≫ f ≫ g))
  rw [← Category.assoc (pb.fst ..), pb.condition, Category.assoc (pb.snd ..),
    ← Category.assoc,ringOfSpec_comp]
  infer_instance

section
variable [Concrete] [IntegralBC]

public lemma Van.integral (h : IntegralMap f) : Van ℓ f := by
  intro R _ _ _ u Y v g sq _ A _ off n
  let K := AlgebraicClosure (ResidueField R)
  let z := (algebraMap (ResidueField R) K).comp (residue R)
  let q : etale.Pt (spec R) := ⟨.of K, sp z⟩
  have he := A.split_edge_at g q (StrictLocal.split_point z) n
  have := fiber_zero (f := g) A (𝟙 _) off q
    (by change IsLocalHom (ringOfSpec (sp z)); rw [ringOfSpec_sp]; infer_instance) n
  exact ((IntegralBC.integral (h.base sq) A q n).comp he).1.subsingleton

public lemma Van.away [AffineSpreadLaw] [IsScheme Y]
    (v : Van ℓ f) (hf : QcqsMap f) (unit : IsUnit (ℓ : R))
    (A : Sh etale X) (k : A.Killed ℓ)
    {g : Y ⟶ spec R} (a : A.Away (f ≫ g)) (n) :
    (A.image f n).Away g := by
  intro q c
  have := fiber_zero A g a q c n
  exact (v.fiber hf A (n := 1) (by simpa) q (InvertibleOn.over g unit q) n).1.subsingleton

end

/-- The first-row vanishing criterion needed from Leray. -/
public class FirstRow : Prop where
  iff {X Y : Spc} {R : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
      (f : X ⟶ Y) (g : Y ⟶ spec R) (A : Sh etale X) (n : ℕ)
      (h : ∀ i, ∀ j < n, Subsingleton ((A.image f i).H j)) :
      Subsingleton (A.H n) ↔ Subsingleton ((A.image f 0).H n)

variable [Concrete] [IntegralBC] [AffineSpreadLaw] [FirstRow]
  [IsLocalRing R] [StrictLocal R]

public lemma Van.comp_here [IsScheme Y] (hf : QcqsMap f) (v : Van ℓ f)
    {g : Y ⟶ spec R} (unit : IsUnit (ℓ : R)) (h : Here ℓ g) :
    Here ℓ (f ≫ g) := by
  intro A k a n
  have e i := h _ (k.image f _) (v.away hf unit A k a i)
  exact (FirstRow.iff f g A n (fun i j _ => e i j)).mpr (e 0 n)

public lemma Van.comp {g : Y ⟶ Z}
    (vf : Van ℓ f) (vg : Van ℓ g)
    (hf : QcqsMap f) (hg : QcqsMap g) :
    Van ℓ (f ≫ g) := by
  intro R _ _ _ u Y v b sq unit
  let a := pb.lift (v ≫ f) b sq.w
  have square : IsPullback v a f (pb.fst g u) :=
    .of_bot sq rfl (pb.isPullback g u)
  have := (hg.pb_snd u).rep.scheme
  exact Van.comp_here (hf.base square) (vf.base square) unit (vg (pb.isPullback ..) unit)

/--
Through each probe, exhibit an acyclic sheaf on a test space over Y
receiving the pullback of A, injectively at the lifted probe.
-/
public theorem Here.through [QcqsScheme Y] (g : Y ⟶ spec R)
    (unit : IsUnit (ℓ : R))
    (test : ∀ (A : Sh etale Y), A.Killed ℓ → A.Away g → ∀ q,
      ∃ (X : Spc) (f : X ⟶ Y), QcqsMap f ∧ Van ℓ f ∧
        ∃ (p : etale.Pt X), p.map f = q ∧
        ∃ B : Sh etale X, B.Killed ℓ ∧ B.Away (f ≫ g) ∧
          (∀ i, Subsingleton (B.H i)) ∧
          ∃ a : (A.pull f).Hom B, Injective (a.pt p)) :
    Here ℓ g := by
  let P (A : Sh etale Y) := A.Killed ℓ ∧ A.Away g
  suffices ∀ n A, P A → Subsingleton (A.H n) from fun A k a n => this n A ⟨k,a⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A h
    apply Sh.single_test P
      (fun _ s h => ⟨h.1.of_surjective s,h.2.epi s⟩) n ih A h
    intro q
    obtain ⟨X,f,hf,v,p,rfl,B,k,b,c,a,i⟩ := test A h.1 h.2 q
    have e j : P (B.image f j) :=
      ⟨k.image f _, v.away hf unit B k b j⟩
    refine ⟨_, e 0, (FirstRow.iff f g B n (fun j m l => ih m l _ (e j))).mp (c n),
      A.adjoint f a, ?_⟩
    rw [← A.review_adjoint f a] at i
    exact Injective.of_comp (f := (B.review f).pt p) i

public theorem Here.cover [QcqsScheme Y] (g : Y ⟶ spec R)
    (unit : IsUnit (ℓ : R))
    (test : ∀ q, ∃ (X : Spc) (f : X ⟶ Y), QcqsMap f ∧ Van ℓ f ∧
       Here ℓ (f ≫ g) ∧ ∃ p : etale.Pt X, p.map f = q) :
    Here ℓ g := by
  apply Here.through g unit
  intro A k a q
  obtain ⟨X,f,hf,v,h,p,rfl⟩ := test q
  have b : (A.pull f).Away (f ≫ g) := fun r => a (r.map f)
  exact ⟨_,f,hf,v,p,rfl,_,k.pull _,b,h _ (k.pull _) b,Sh.id _,injective_id⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
