module

public import OAI.NumberTheory.Langlands.DG.SeqPresentation
public import OAI.NumberTheory.Langlands.DG.SeqPointwise

/-!
# Fubini square for sequential colimits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

open Function

section

variable {A B : Type*} [Category* A] [Category* B] {X Y W Z : A}

def Test (f : X ⟶ Y) (W : A) : Prop :=
  Bijective (fun a : Y ⟶ W => f ≫ a)

private lemma bij_sq {X Y W Z : Type*} {f : X → Y} {g : W → Z}
    {i : X → W} {j : Y → Z} (a : Bijective i) (b : Bijective j)
    (e : ∀ x, j (f x) = g (i x)) : Bijective f ↔ Bijective g :=
  (b.of_comp_iff' f).symm.trans
    ((iff_of_eq (congrArg Bijective (show j ∘ f = g ∘ i from funext e))).trans
      (a.of_comp_iff g))

lemma test_map_iff (F : A ⥤ B) (f : X ⟶ Y)
    (a : Bijective (fun u : X ⟶ W => F.map u))
    (b : Bijective (fun u : Y ⟶ W => F.map u)) :
    Test (F.map f) (F.obj W) ↔ Test f W :=
  (bij_sq b a (fun _ => F.map_comp ..)).symm

lemma test_iso (f : X ⟶ Y) (e : W ≅ Z) : Test f W ↔ Test f Z := by
  have a (T : A) : Bijective (fun u : T ⟶ W => u ≫ e.hom) :=
    ⟨fun _ _ h => (cancel_mono _).mp h, fun u => ⟨u ≫ e.inv, by simp⟩⟩
  exact bij_sq (a _) (a _) (fun _ => Category.assoc ..)

lemma Test.comp_iff {f : X ⟶ Y} (h : Test f W) (g : Y ⟶ Z) :
    Test (f ≫ g) W ↔ Test g W := by
  unfold Test at *
  simp only [Category.assoc]
  exact h.of_comp_iff' (fun x : Z ⟶ W => g ≫ x)

private lemma bij_of_inv (F : A ⥤ B) (G : B ⥤ A) (e : F ⋙ G = 𝟭 A)
    (e' : G ⋙ F = 𝟭 B) (X Y : A) :
    Bijective (fun f : X ⟶ Y => F.map f) := by
  let E : A ≌ B := CategoryTheory.Equivalence.mk F G (eqToIso e.symm) (eqToIso e')
  exact ⟨E.functor.map_injective,E.functor.map_surjective⟩

end

variable {D : DGCat} {K : Shape}

lemma swap_bijective (L : Shape) (X Y : Diag K (L ⤇ D)) :
    Bijective (fun f : X ⟶ Y => (swapDiag K L D).h.map f) :=
  bij_of_inv _ (swapDiag L K D).h
    (by rw [← Strict.comp_h, swapDiag_swapDiag, Strict.id_h])
    (by rw [← Strict.comp_h, swapDiag_swapDiag, Strict.id_h]) X Y

def Flat (X : Diag K (seq ⤇ D)) : Prop := ∀ i, IsConst (X.ob i)

lemma Flat.swap {X : Diag K (seq ⤇ D)} (hx : Flat X) :
    IsConst ((swapDiag K seq D).h.obj X) :=
  isConst_pointwise (fun i => by
    change IsConst (((vert D i).post seq).obj ((swapDiag K seq D).obj X))
    rw [post_vert_swap_obj]
    exact hx i)

variable [Stable D]

abbrev here (K : Shape) (D : DGCat) : Strict (K ⤇ seq ⤇ D) (K ⤇ D) :=
  (vertZero D).post K

lemma IsConst.bij {X : Diag seq D} (hx : IsConst X) (Y : Diag seq D) :
    Bijective (fun f : X ⟶ Y => (vertZero D).h.map f) :=
  hx.bijective_zero Y

private lemma comp_bij {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ B) (G : B ⥤ C) (X Y : A)
    (h : Bijective (fun f : X ⟶ Y => F.map f))
    (k : Bijective (fun f : F.obj X ⟶ F.obj Y => G.map f)) :
    Bijective (fun f : X ⟶ Y => (F ⋙ G).map f) := k.comp h

lemma Flat.bij {X : Diag K (seq ⤇ D)} (hx : Flat X) (Y : Diag K (seq ⤇ D)) :
    Bijective (fun f : X ⟶ Y => (here K D).h.map f) := by
  rw [show here K D = (vertZero (K ⤇ D)).comp (swapDiag K seq D)
      from (vert_swap K seq D (0:ℕ)).symm, Strict.comp_h]
  exact comp_bij (swapDiag K seq D).h (vertZero (K ⤇ D)).h X Y
    (swap_bijective seq X Y) (hx.swap.bij _)

lemma test_pointwise {X Y T : Diag K (seq ⤇ D)} {u : X ⟶ Y}
    (h : ∀ i, IsColim (atV u i)) (ht : Flat T) : Test u T := by
  apply (test_map_iff (swapDiag K seq D).h u
    (swap_bijective _ X T) (swap_bijective _ Y T)).mp
  have c : IsColim ((swapDiag K seq D).h.map u) :=
    isColim_pointwise (fun i => (post_vert_swap_prop IsColim u i).mpr (h i))
  exact c.universal _ ht.swap

section

omit [Stable D] in
lemma isColim_test {K : D.Obj → Diag seq D}
    (hk : ∀ A, Nonempty (K A ≅ const A))
    {X Y : Diag seq D} {u : X ⟶ Y} (hy : IsConst Y) :
    IsColim u ↔ ∀ A, Test u (K A) := by
  constructor
  · intro h A
    exact h.universal _ ((isConst_const A).iso (hk A).some.symm)
  · intro h
    refine ⟨hy,fun Z hz => ?_⟩
    exact (test_iso u ((hk (Z.ob 0)).some ≪≫ hz.iso_const.some.symm)).mp (h _)

local notation "B" A:max => const (const A)

variable {X Y Z W : Diag seq (seq ⤇ D)} {h : Y ⟶ Z} {v : W ⟶ Z}

lemma zero_colim_iff (hw : IsConst W) (hz : IsConst Z) (cz : Flat Z) :
    IsColim ((vertZero (seq ⤇ D)).h.map v) ↔ ∀ A, Test v (B A) :=
  (isColim_test (K := fun A => (vertZero (seq ⤇ D)).h.obj (B A))
    (fun A => ⟨Iso.refl (const A)⟩) (cz (0:ℕ))).trans <|
  forall_congr' (fun A => test_map_iff _ v (hw.bij (B A)) (hz.bij (B A)))

lemma here_colim_iff (cy : Flat Y) (hz : IsConst Z) (cz : Flat Z) :
    IsColim ((here seq D).h.map h) ↔ ∀ A, Test h (B A) := by
  have k (A) : Nonempty ((here seq D).h.obj (B A) ≅ const A) :=
    ((isConst_const (const A)).post (vertZero D)).iso_const
  exact (isColim_test (K := fun A => (here seq D).h.obj (B A)) k
    (hz.post (vertZero D))).trans <|
    forall_congr' (fun A => test_map_iff _ h (cy.bij (B A)) (cz.bij (B A)))

theorem fubini {u : X ⟶ Y} {g : X ⟶ W}
    (e : u ≫ h = g ≫ v)
    (hu : ∀ i, IsColim (atV u i)) (hg : IsColim g)
    (hz : IsConst Z) (cz : Flat Z) :
    IsColim ((here seq D).h.map h) ↔ IsColim ((vertZero (seq ⤇ D)).h.map v) := by
  rw [here_colim_iff (fun i => (hu i).isConst) hz cz, zero_colim_iff hg.isConst hz cz]
  refine forall_congr' (fun A => ?_)
  have tu : Test u (B A) := test_pointwise hu (fun _ => isConst_const A)
  have tg : Test g (B A) := hg.universal _ (isConst_const _)
  rw [← tu.comp_iff, ← tg.comp_iff, e]

end

end OAI.NumberTheory.Langlands.DG.seq
