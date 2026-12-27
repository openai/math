module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tint


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open CochainComplex HomComplex

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type*} {T : I → C} {k : ℤ}
  {X X' X'' Y Y' Y'' U U' : CochainComplex C ℤ}

/-- A transition between two (typically projection) arrows admits a partial
chain-map diagonal, factoring the left transition up to homotopy and
factoring the right transition strictly. The lift data respect colors.
(Only source and center colors are needed.) -/
def Peels (k : ℤ) (x : Palette T X) (y : Palette T Y) (x' : Palette T X')
    (p : X ⟶ Y) (p' : X' ⟶ Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  ∃ l : PMor k Y X', l.Good y x' ∧
    PMor.Same x x' ((PMor.ofHom k p).comp l) (PMor.ofHom k f) ∧
    l.comp (PMor.ofHom k p') = PMor.ofHom k g

namespace Peels

variable {x : Palette T X} {y : Palette T Y}
  {x' : Palette T X'} {y' : Palette T Y'}
  {p : X ⟶ Y} {p' : X' ⟶ Y'}
  {f : X ⟶ X'} {g : Y ⟶ Y'}

lemma of_lift (l : Y ⟶ X') (hl : (PMor.ofHom k l).Good y x')
    (e₁ : p ≫ l = f) (e₂ : l ≫ p' = g) : Peels k x y x' p p' f g :=
  ⟨PMor.ofHom k l, hl, by rw [← PMor.ofHom_comp, e₁], by rw [← PMor.ofHom_comp, e₂]⟩

lemma of_inv [IsIso p] (hf : (PMor.ofHom k f).Good x x')
    (hp : (PMor.ofHom k (inv p)).Good y x) (sq : f ≫ p' = p ≫ g) :
    Peels k x y x' p p' f g := by
  refine of_lift (inv p ≫ f) ?_ (by simp) (by simp [sq])
  rw [PMor.ofHom_comp]
  exact hp.comp hf

/-- Composition of two peelings in succession:
Y to Z in the first step of a tower, X to Y in the second. -/
lemma comp {Z Z' Z'' : CochainComplex C ℤ}
    {x'' : Palette T X''} {z : Palette T Z}
    {p'' : X'' ⟶ Y''} {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {q'' : Y'' ⟶ Z''}
    {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} {h : Z ⟶ Z'} {h' : Z' ⟶ Z''}
    (e : Peels k y z y' q q' g h)
    (e' : Peels k x' y' x'' p' p'' f' g')
    (hp : (PMor.ofHom k p).Good x y)
    (hf : (PMor.ofHom k f).Good x x')

    (sq : f ≫ p' = p ≫ g)
    (sq' : g' ≫ q'' = q' ≫ h') :
    Peels k x z x'' (p ≫ q) (p'' ≫ q'') (f ≫ f') (h ≫ h') := by
  obtain ⟨l,hl,el,dl⟩ := e
  obtain ⟨l',hl',el',dl'⟩ := e'
  refine ⟨l.comp l', hl.comp hl', ?_, ?_⟩
  · rw [PMor.ofHom_comp, PMor.ofHom_comp, PMor.comp_assoc,
      ← PMor.comp_assoc (PMor.ofHom k q)]
    refine ((el.post hl').pre hp).trans ?_
    rw [← PMor.comp_assoc, ← PMor.ofHom_comp, ← sq, PMor.ofHom_comp, PMor.comp_assoc]
    exact el'.pre hf
  · rw [PMor.ofHom_comp, PMor.comp_assoc, ← PMor.comp_assoc l', dl',
      ← PMor.ofHom_comp, sq', PMor.ofHom_comp, ← PMor.comp_assoc, dl, PMor.ofHom_comp]

variable {u : Palette T U} {u' : Palette T U'}
  {i : U ⟶ X} {i' : U' ⟶ X'}
  (r : ∀ n, X.X n ⟶ U.X n)
  (s : ∀ n, Y.X n ⟶ X.X n)
  (ir : ∀ n, i.f n ≫ r n = 𝟙 _)
  (sp : ∀ n, s n ≫ p.f n = 𝟙 _)
  (total : ∀ n, r n ≫ i.f n + p.f n ≫ s n = 𝟙 _)
  (hr : ∀ n, Color.Good (x.app n) (u.app n) (r n))
  (hs : ∀ n, Color.Good (y.app n) (x.app n) (s n))

include sp total hs in
lemma of_adjust (w : PMor k X X') (hw : w.Good x x')
    (e : PMor.Same x x' (PMor.ofHom k f) w)
    (kill : EqLE (k+1) ((Cochain.ofHom i).comp w.coe (zero_add 0)) 0)
    (sq : w.comp (PMor.ofHom k p') = PMor.ofHom k (p ≫ g)) :
    Peels k x y x' p p' f g := by
  have iw (n) (hn : n ≤ k + 1) : i.f n ≫ w.f n = 0 := by
    have h := kill n n (add_zero n) hn
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at h
    exact h
  let z (n) := s n ≫ w.f n
  have pz (n) (hn : n ≤ k + 1) : p.f n ≫ z n = w.f n := by
    have h := congrArg (· ≫ w.f n) (total n)
    simpa [Preadditive.add_comp, iw n hn] using h

  let l : PMor k Y X' := PMor.ofHoms z (by
    intro n m h hn
    have c : p.f n ≫ z n ≫ X'.d n m = p.f n ≫ Y.d n m ≫ z m := by
      rw [← Category.assoc, pz n (by omega), w.comm n m hn,
        ← Category.assoc (p.f n), p.comm, Category.assoc, pz m (by omega)]
    have b := congrArg (s n ≫ ·) c
    rwa [← Category.assoc, ← Category.assoc (s n), sp, Category.id_comp,
      Category.id_comp] at b)
  have lf (n) : l.f n = z n := PMor.ofHoms_f ..
  refine ⟨l, fun n => ?_, PMor.Same.trans (.ofEqLE ?_) e.symm, PMor.f_ext (fun n => ?_)⟩
  · rw [lf]; exact (hs n).comp (hw n)
  · intro n m h hn
    obtain rfl : n = m := by omega
    change PMor.f _ n = w.f n
    rw [PMor.comp_f, PMor.ofHom_f, lf, pz n (by omega)]
  · have h := congrArg (·.f n) sq
    rw [PMor.comp_f, PMor.ofHom_f, PMor.ofHom_f, HomologicalComplex.comp_f] at h
    rw [PMor.comp_f, PMor.ofHom_f, PMor.ofHom_f, lf]
    dsimp only [z]
    rw [Category.assoc, h, ← Category.assoc, sp, Category.id_comp]

include ir sp total hr hs in
/-- Factor a transition between rows when it is null on the kernels
through degree k+1. Only the source row needs the splitting identities. -/
lemma of_contracts
    (hx : x.Valid) (hx' : x'.Valid)
    (hf : (PMor.ofHom k f).Good x x')
    (hi' : (PMor.ofHom k i').Good u' x')
    {a : U ⟶ U'} (ha : Contracts (k+1) u u' a)
    (sq₁ : i ≫ f = a ≫ i')
    (sq₂ : f ≫ p' = p ≫ g)
    (zero : i' ≫ p' = 0) :
    Peels k x y x' p p' f g := by
  obtain ⟨H,hH,hg⟩ := Contracts.iff.mp ha
  let R := Cochain.ofHoms r
  have hR : x.Good u R := by
    intro n m h
    obtain rfl : n = m := by omega
    rw [show R.v n n _ = r n from Cochain.ofHoms_v _ _]
    exact hr n
  have iR : (Cochain.ofHom i).comp R (zero_add 0) = Cochain.ofHom (𝟙 _) := by
    apply Cochain.ext₀
    intro n
    dsimp only [R]
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHoms_v, ir,
      Cochain.ofHom_v, HomologicalComplex.id_f]
  let H' := H.comp (Cochain.ofHom i') (add_zero (-1))
  let K := R.comp H' (zero_add (-1))
  have hK : x.Good x' K := hR.comp (hg.comp hi'.coe _) _
  have iK : (Cochain.ofHom i).comp K (zero_add (-1)) = H' := by
    dsimp only [K]
    rw [← Cochain.comp_assoc _ R H' (zero_add 0) (zero_add _) (show _ = -1 from rfl), iR]
    simp

  have Kp : K.comp (Cochain.ofHom p') (add_zero (-1)) = 0 := by
    dsimp only [K,H']
    rw [Cochain.comp_assoc R _ _ (zero_add (-1)) (add_zero _) (show _ = -1 from rfl),
      Cochain.comp_assoc H _ _ (add_zero _) (zero_add 0) (show _ = -1 from rfl), ← Cochain.ofHom_comp, zero]
    simp
  let w : PMor k X X' := PMor.mk (Cochain.ofHom f - δ (-1) 0 K)
    (EqLE.of_eq (by simp [δ_δ]))
  refine of_adjust r s sp total hs w ?_ ?_ ?_ ?_
  · exact PMor.Good.coe_iff.mp (hf.coe.sub (hK.diff hx hx' _))
  · exact PMor.Same.mk (EqLE.of_eq (by simp [w])) hK
  · change EqLE _ ((Cochain.ofHom i).comp (_ - _) _) 0
    rw [Cochain.comp_sub, EqLE.sub_zero_iff, ← Cochain.ofHom_comp, sq₁, Cochain.ofHom_comp,
      ← δ_ofHom_comp, iK]
    dsimp only [H']
    rw [δ_comp_ofHom]
    exact hH.symm.post _ _
  · apply PMor.ext
    simp only [w, PMor.coe_comp, PMor.coe_ofHom, PMor.coe_mk]
    rw [Cochain.sub_comp, ← Cochain.ofHom_comp, sq₂,
      ← δ_comp_ofHom, Kp, δ_zero, sub_zero]

end Peels

namespace Palette

/-- Palette on the translated complex. -/
def shift (x : Palette T X) (a : ℤ) : Palette T (X⟦a⟧) where
  app n := x.app (n+a)

end Palette

namespace Contracts

variable {x : Palette T X} {x' : Palette T X'} {y : Palette T Y} {y' : Palette T Y'}

lemma of_factor {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : Contracts k x y f)
    (i : X' ⟶ X) (p : Y ⟶ Y')
    (hi : ∀ n, Color.Good (x'.app n) (x.app n) (i.f n))
    (hp : ∀ n, Color.Good (y.app n) (y'.app n) (p.f n))
    (e : i ≫ f ≫ p = f') : Contracts k x' y' f' := by
  have H := (PMor.Same.post h (.ofHom hp)).pre (.ofHom hi)
  simpa [Contracts, ← e] using H

open Preadditive in
lemma shift {f : X ⟶ Y} (h : Contracts k x y f) (a : ℤ) {l} (le : l + a ≤ k) :
    Contracts l (x.shift a) (y.shift a) (f⟦a⟧') := by
  obtain ⟨H,hH⟩ := h
  let ε : ℤ := a.negOnePow
  have ε2 : ε * ε = 1 := by simp [ε, ← Units.val_mul, Int.units_mul_self]
  let K : Cochain (X⟦a⟧) (Y⟦a⟧) (-1) :=
    .mk fun i j p => ε • H.h.v (i+a) (j+a) (by omega)
  have hK : (x.shift a).Good (y.shift a) K :=
    fun _ _ _ => (hH _ _ _).zsmul _
  refine PMor.Same.mk (homotopy_eqn_iff.mpr ?_) hK
  intro i j r p q d
  have p' : i+a+-1 = j+a := by omega
  have q' : r+a+-1 = i+a := by omega
  rw [PMor.ofHom_f, PMor.zero_f, sub_zero]
  change (ε • H.h.v _ _ p') ≫ (ε • Y.d _ _) + (ε • X.d _ _) ≫ (ε • H.h.v _ _ q') =
    f.f (i+a)
  simpa only [zsmul_comp, comp_zsmul, smul_smul, ε2, one_smul, PMor.ofHom_f, PMor.zero_f, sub_zero]
    using! H.comm _ _ _ p' q' (by omega)

end Contracts

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
