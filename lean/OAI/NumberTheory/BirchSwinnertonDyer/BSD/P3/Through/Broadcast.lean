module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Observer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through.ThroughTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transfer

/-!
# Broadcasting a unary shift

Combines extension across spectators with point coherences through the wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through
open _root_.CategoryTheory CategoryTheory SharedCat P2 Twist
attribute [local instance 2000] Preorder.smallCategory

variable {M C D E : Type*} [Category* M] [Preadditive M] [Category* C] [Category* D]
variable [Category* E] [Abelian C] [Abelian D] [Abelian E]
variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {W : Pole ⥤ M}
variable {X : Sh I (Twist I Pole S) C} {Y : Sh J (Twist J Pole S) D} {Z : Sh K (Twist K Pole S) E}
variable {F : M ⥤ C} {G : M ⥤ E}
variable {d : Pole}

section Iso
omit [LinearOrder I]

variable {τ : TMap Pole (Twist I Pole S)} (H : Through F τ W X)

/-- Comparison on the unary twist line. -/
def wireIso : W ⋙ F ≅ τ.functor ⋙ Γ X :=
  NatIso.ofComponents H.app (fun f => H.naturality f.le)

include H
lemma binary_line [F.Additive] :
    Rect.Binary (0:ℝ) (τ.functor ⋙ Γ X) :=
  (H.binary.post F).of_iso H.wireIso.symm

private def reflect (f : Sat W W d) : Sat (τ.functor ⋙ Γ X) (τ.functor ⋙ Γ X) d :=
  ((f.map F).append H.wireIso.hom).prepend H.wireIso.inv

set_option backward.isDefEq.respectTransparency false in
private lemma refl_app (f : Sat W W d) (p q) (h : p + d ≤ q) :
    (H.app p).hom ≫ (H.reflect f).app p q h =
      F.map (f.app p q h) ≫ (H.app q).hom := by
  change _ ≫ (H.app p).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  rfl

end Iso

variable [HasVectors M] [HasVectors C] [HasVectors D] [HasVectors E]
variable [VectorSpan M] [VectorSpan C] [VectorSpan D] [VectorSpan E]
variable [Vec.Push F] [Vec.Push G]

section Txn

variable {τ : TMap Pole (Twist I Pole S)} {σ : TMap Pole (Twist K Pole S)}
variable {H : Through F τ W X} {L : Through G σ W Z}
variable {P : C ⥤ E} [Vec.Push P] [Vec.SpanPush P] [Vec.SpanPush F]
variable {e : Twist I Pole S} {k : Twist K Pole S}
variable {f : Sat W W d} {g : Sat X X e} {t : Sat Z Z k}

omit [HasVectors C] [HasVectors E] [VectorSpan C] [VectorSpan E]
  [Vec.Push P] [Vec.SpanPush P] in
private lemma singleRel {x x' : Twist I Pole S} (eq : x + e = x')
    (test : SingleTest (Γ X ⋙ P) (Γ X ⋙ P))
    (tx : x.Tests e)
    {ρ : TMap _ _} (R : Txn P ρ X Z) (fee : Txn.Fee ρ ρ e k)
    (comm : P.map (g.Γ.app x x' eq.le) ≫ (R.app x').hom =
      (R.app x).hom ≫ t.Γ.app _ _ (fee eq.le)) :
    R.Rel R g t := by
  subst x'
  exact test.rel tx fee comm

set_option backward.isDefEq.respectTransparency false in
lemma Rel.txn (hg : H.Rel f g) (ht : L.Rel f t)
    (hw : ∀ p, Vec.Spanned (W.obj p))
    {ρ : TMap _ _} (R : Txn P ρ X Z)
    (coh : ∀ p v, R.pt (H.pt p v) = L.pt p v)
    (fee : Txn.Fee ρ ρ e k)
    {p : Pole} (eq : τ p + e = τ (p + d))
    (tx : (τ p).Tests e)
    (test : SingleTest (Γ X ⋙ P) (Γ X ⋙ P)) :
    R.Rel R g t := by
  apply singleRel eq test tx R fee
  apply ((H.span_pt (hw p)).push P).ext (((H.span_pt (hw (p+d))).push P).iso (R.app _)).spanned
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  obtain ⟨_,a⟩ := g.pt_le_iff.mp (hg.pt (p := p) le_rfl v)
  have b := ht.pt (p := p) le_rfl v
  rw [← coh, ← coh] at b
  obtain ⟨_,b⟩ := t.pt_le_iff.mp b
  rw [Vec.ap_comp, Vec.ap_comp, Vec.push_ap]
  exact (congrArg (fun w => (Vec.push P w).ap (R.app (τ (p+d))).hom) a).trans b.symm

end Txn

variable {μ : BiAdd C D E} [Vec.Prod μ]

section Stack

variable {τ : TMap Pole (Twist I Pole S)} {σ : TMap Pole (Twist K Pole S)}
variable {H : Through F τ W X} {L : Through G σ W Z}
variable [Vec.SpanPush F] [Vec.SpanProd μ]
variable {e : Twist I Pole S} {k : Twist K Pole S}
variable {f : Sat W W d} {g : Sat X X e} {t : Sat Z Z k}

set_option backward.isDefEq.respectTransparency false in
lemma Rel.stack (hg : H.Rel f g) (ht : L.Rel f t)
    (hw : ∀ p, Vec.Spanned (W.obj p))
    {ρ : TMap₂ _ _ _} (A : Stack μ ρ X Y Z)
    {y y' : Twist J Pole S} (u : Vec ((Γ Y).obj y))
    (us : Vec.Span {u})
    (coh : ∀ p v, A.pt (H.pt p v) ⟨y,u⟩ = L.pt p v)
    (fee : ∀ y, Txn.Fee (ρ.right y) (ρ.right y) e k)
    {p : Pole} (eq : τ p + e = τ (p+d))
    (tx : (τ p).Tests e)
    (ty : y.Tests 0)
    (x₁ : Concentrated X (τ p)) (x₂ : Concentrated X (τ (p+d)))
    (test : SingleTest (Γ X ⋙ μ.right ((Γ Y).obj y')) (Γ X ⋙ μ.right ((Γ Y).obj y')))
    (test' : SingleTest (Γ Y ⋙ μ.left ((Γ X).obj (τ p)))
      (Γ Y ⋙ μ.left ((Γ X).obj (τ (p+d)))))
    (c : Concentrated Y y') :
    (A.right c).Rel (A.right c) g t := by
  refine A.right_rel_of_tests tx eq ty x₁ x₂ test test' fee ?_ c
  apply ((H.span_pt (hw p)).prod us μ).ext
    (((H.span_pt (hw (p+d))).prod us μ).iso (A.app _ _)).spanned
  rintro _ ⟨_,⟨v,rfl⟩,u,rfl,rfl⟩
  obtain ⟨_,a⟩ := g.pt_le_iff.mp (hg.pt (p := p) le_rfl v)
  have b := ht.pt (p := p) le_rfl v
  rw [← coh, ← coh] at b
  obtain ⟨_,b⟩ := t.pt_le_iff.mp b
  rw [Vec.ap_comp, Vec.ap_comp, Vec.prod_ap, Vec.ap_id]
  exact (congrArg (fun w => (Vec.prod μ w u).ap (A.app (τ (p+d)) y).hom) a).trans b.symm

end Stack

section Extend

omit [VectorSpan C] [VectorSpan D]
open AxBlock

variable {i : K} {r : Pole}
variable {X₀ : Sh Unit (Twist Unit Pole S) C}
  {Y₀ : Sh (Elsewhere i) (Twist (Elsewhere i) Pole S) D}

set_option backward.isDefEq.respectTransparency false in
lemma exists_extend [Vec.SpanPush G]
    (A : Stack μ (joinMap r (spot i) (rest i)) X₀ Y₀ Z)
    (H : Through F (TMap.ofHom (unaryHom ())) W X₀)
    (L : Through G (spotMap r i) W Z)
    (f : Sat W W d)
    (hw : ∀ p, Vec.Spanned (W.obj p))
    (u : Vec ((Γ Y₀).obj (base r)))
    (coh : ∀ p v, A.pt (H.pt p v) ⟨_,u⟩ = L.pt p v)
    (ext : Function.Surjective
      (Sat.rect (F := Γ Z) (G := Γ Z) (d := (unary (S := S) i d).pole)))
    (lift : Function.Surjective (fun g : Sat Z Z (unary i d) => g.Γ)) :
    ∃ g : Sat Z Z (unary i d), L.Rel f g := by
  obtain ⟨k,hk⟩ := A.exists_extend (H.reflect f) ext
  obtain ⟨g,rfl⟩ := lift k
  refine ⟨g,L.rel_of_pt hw (fun p v => ?_)⟩
  rw [← coh, ← coh, g.pt_le_iff]
  have fee : joinMap (S := S) r (spot i) (rest i) (unary () p) (base r) + unary i d ≤
      joinMap r (spot i) (rest i) (unary () (p + d)) (base r) := by
    simpa [spotMap_apply] using
      (spotMap_fee (S := S) r i (d := d) (p := p) le_rfl)
  refine ⟨fee, ?_⟩
  change ((Vec.prod μ ((Vec.push F v).ap (H.app p).hom) u).ap
    (A.app (unary () p) (base r)).hom).ap (g.Γ.app _ _ fee) = _
  rw [← Vec.ap_comp, ← hk p _ le_rfl, Vec.ap_comp, Vec.prod_ap, Vec.ap_id,
    ← Vec.ap_comp (H.app p).hom, H.refl_app, Vec.ap_comp, Vec.push_ap]
  rfl

end Extend

section Uniqueness

omit [LinearOrder I] [HasVectors C] [HasVectors M] [VectorSpan C] [VectorSpan M] [Vec.Push F]
variable {τ : TMap Pole (Twist I Pole S)} {H : Through F τ W X}
variable {d' : Pole} {e e' : Twist I Pole S}
variable {f : Sat W W d} {g : Sat X X e}

lemma Rel.unique {g' : Sat X X e}
    (h : H.Rel f g) (h' : H.Rel f g')
    (he : τ.lin d = e)
    {p : Pole} (tx : (τ p).Tests e)
    (test : SingleTest (Γ X) (Γ X))
    (inj : Function.Injective (fun k : Sat X X e => k.Γ)) :
    g = g' := by
  apply inj
  apply test tx
  change g.Γ.AgreeAt g'.Γ (τ p)
  subst e
  apply (Sat.agreeAt_iff (τ.add p d).ge (τ.add p d).le).mpr
  rw [← cancel_epi (H.app p).hom, ← h.comm _ _ le_rfl, ← h'.comm _ _ le_rfl]

variable [F.Additive]

lemma transfer_laws (r : Pole → Twist I Pole S)
    (lin : ∀ d, τ.lin d = r d)
    (op : ∀ {d}, Sat W W d → Sat X X (r d))
    (rel : ∀ {d} (f : Sat W W d), H.Rel f (op f))
    (uniq : ∀ {d} (f : Sat W W d) (g : Sat X X (r d)), H.Rel f g → op f = g) :
    Sat.Transfer.Laws (τ := r) op := by
  have ehr : (τ.lin : Pole → _) = r := funext lin
  subst r
  exact
    { mono := τ.lin.monotone'
      zero_le := (map_zero _).ge
      add_le := fun _ _ => (map_add ..).ge
      relax := fun a f => uniq _ _ ((rel f).relax a _ (Txn.Fee.eq ..))
      add := fun f g => uniq _ _ ((rel f).add (rel g))
      id := uniq _ _ ((rel_id H).relax le_rfl _ (Txn.Fee.eq ..))
      comp := fun f g => uniq _ _ (((rel f).comp (rel g)).relax le_rfl _ (Txn.Fee.eq ..)) }

end Uniqueness

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through
