module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.SpareLift
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.EtaleLift
public import OAI.NumberTheory.Langlands.AG.Coordinates
public import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.Separated

/-! Excision local on the base; transfer from a printed model via smooth maps. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene

open CategoryTheory NumberTheory.Langlands.AG Space

variable {K : Type} [Field K] {X Y Z : Over (spec K)} {S : Scene X} {T : Scene Y} {U : Scene Z}

private lemma through {A B C : Over (spec K)} {i : A ⟶ X} {j : B ⟶ Y} {k : C ⟶ Z}
    {f : Y ⟶ X} {g : Z ⟶ Y} {p : B ⟶ A} {q : C ⟶ A}
    (h : PB j p f i) (l : PB k q (g ≫ f) i) :
    ∃ r, PB k r g j := by
  obtain ⟨r,u,v⟩ := Cart.get h (k ≫ g) q (by rw [Category.assoc]; exact l.comm)
  subst q
  exact ⟨r,IsPullback.of_bot l (congrArg (fun x => x.left) u.symm) h⟩

lemma Cart.passThrough {f : Y ⟶ X} {g : Z ⟶ Y} {p : Z ⟶ X}
    (h : Cart S T f) (l : Cart S U p) (e : g ≫ f = p) :
    Nonempty (Cart T U g) := by
  subst p
  obtain ⟨x,a⟩ := through h.center l.center
  obtain ⟨y,b⟩ := through h.total l.total
  exact ⟨⟨x,y,a,b⟩⟩


def Durable (S : Scene X) : Prop :=
  ∀ ⦃Y⦄ (f : Y ⟶ X) {T : Scene Y}, Cart S T f → OpenImm f.left →
    QcSepScheme Y.left → ∀ I, T.Pass I

lemma Durable.pass [QcSepScheme X.left] (h : S.Durable) (I) : S.Pass I :=
  h (𝟙 _) (Cart.id S) (by rw [Over.id_left]; exact .of_isIso _) inferInstance I

lemma Durable.iso (h : IsIso S.π.left) : S.Durable :=
  fun _ _ _ c _ _ I => pass_iso I (c.total.flip.isIso_snd_of_isIso h)

variable [Entree]

lemma durable_local (h : ∀ x, ∃ (Y : _) (f : Y ⟶ X) (T : Scene Y),
    OpenImm f.left ∧ x ∈ Set.range (ptMap f.left) ∧
      Nonempty (Cart S T f) ∧ T.Durable) :
    S.Durable := by
  intro Z g U c op qc I
  apply locality_pass
  intro z
  obtain ⟨Y,f,T,v,a,⟨d⟩,e⟩ := h (ptMap g.left z)
  refine ⟨ptMap g.left ⁻¹' Set.range (ptMap f.left),
    v.pt.isOpenMap.isOpen_range.preimage (continuous_ptMap _),a,?_⟩
  intro W p j r k B m
  obtain ⟨b,w⟩ := v.exists_lift (p ≫ g).left (by
    rintro _ ⟨x,rfl⟩
    rw [Over.comp_left,ptMap_comp]
    exact k ⟨x,rfl⟩)
  let l : W ⟶ Y := Over.homMk b (by rw [← Over.w f,← Category.assoc,w,Over.w])
  obtain ⟨t⟩ := d.passThrough (c.comp m) (g:=l) (Over.OverMorphism.ext w)
  have : Mono f.left := v.mono
  have vb : OpenImm b := .of_comp (g:=f.left) (by rw [w]; exact j.comp op)
  exact e l t vb r.qcSepScheme I

lemma Printed.durableEtale (h : S.Printed) {f : Y ⟶ X} (c : Cart S T f)
    (a : Etale f.left) : T.Durable := by
  intro Z g U d op qc I
  apply locality_pass
  exact fun _ => ⟨_,isOpen_univ,trivial,
    fun _ _ j r _ _ p => (h.etale (c.comp (d.comp p)) (((j.comp op).etale).comp a) r).pass I⟩

private abbrev ax (X : Over (spec K)) (n : ℕ) : Over (spec K) :=
  Over.mk (AffSpace.π X.left (Fin n) ≫ X.hom)

private abbrev axπ (X : Over (spec K)) (n : ℕ) : ax X n ⟶ X :=
  Over.homMk (AffSpace.π X.left (Fin n)) rfl

lemma Printed.smooth (h : S.Printed) {f : Y ⟶ X} (c : Cart S T f)
    (a : Smooth f.left) : T.Durable := by
  have := h.aff.qcSepScheme
  apply durable_local
  intro y
  obtain ⟨n,B,s,p,o,hit,e,w⟩ := a.coordinates y
  let V := Over.mk (ofPoint s ≫ Y.hom)
  let g : V ⟶ Y := Over.homMk (ofPoint s) rfl
  let l : V ⟶ ax X n := Over.homMk p (by
    change p ≫ _ ≫ X.hom = _ ≫ _
    rw [← Category.assoc, ← w, Category.assoc,Over.w])
  obtain ⟨D,⟨d⟩⟩ := Cart.exists_cart T g
  refine ⟨V,g,D,o,(range_ptMap_ofPoint s).symm ▸ hit,⟨d⟩,?_⟩
  obtain ⟨F,⟨u⟩⟩ := Cart.exists_cart S (axπ X n)
  obtain ⟨t⟩ := u.passThrough (c.comp d) (g:=l) (Over.OverMorphism.ext w.symm)
  have sq := AffSpace.isPullback X.hom (Fin n)
  let j : ax X n ⟶ Over.mk (AffSpace.π (spec K) (Fin n)) := Over.homMk _ sq.w
  have fp : Printed F := h.spare (p:=j) (f:=axπ X n) sq
    ((AffSpace.affine_π ..).isAffine (IsAffine.spec _))
    u ((AffSpace.affine_π ..).isAffine h.aff)
  exact fp.durableEtale t e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
