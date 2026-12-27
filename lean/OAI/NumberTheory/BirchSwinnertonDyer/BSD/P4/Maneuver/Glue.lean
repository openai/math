module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.All
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD

/-!
# Gluing

How separate chain representatives of the two pair spans determine
a chain homotopy on the triple after compression. Only here does
the span relation enter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Category Limits

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

section

variable {U V U' V' T : CochainComplex A ℤ}

/-- A representative of the coevaluation span
`f : U→V` with a comparison `u` of the vacuum, `v` of the pair. -/
def UpSound (d : U' ⟶ T) (β : V' ⟶ T) (u : U ⟶ U') (v : V ⟶ V')
    (f : U ⟶ V) : Prop :=
  Nonempty (Homotopy (u ≫ d) (f ≫ v ≫ β))

/-- A representative of the evaluation span
`f : U→V` with a comparison `u` of the pair, `v` of the vacuum. -/
def DownSound (α : T ⟶ U') (e : T ⟶ V') (u : U ⟶ U') (v : V ⟶ V')
    (f : U ⟶ V) : Prop :=
  ∃ z : U ⟶ T, Nonempty (Homotopy u (z ≫ α)) ∧ Nonempty (Homotopy (f ≫ v) (z ≫ e))


variable {d : U' ⟶ T} {β : V' ⟶ T} {α : T ⟶ U'} {e : T ⟶ V'}
  {u : U ⟶ U'} {v : V ⟶ V'} {f : U ⟶ V}

section

variable [CochainUpper U] [∀ i, Projective (U.X i)]

lemma UpSound.of_loc [QuasiIso β]
    (h : locD.map f ≫ locD.map v =
      locD.map u ≫ locD.map d ≫ inv (locD.map β)) :
    UpSound d β u v f := by
  apply StdD.homotopy
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← assoc, h]
  simp

lemma DownSound.of_loc [QuasiIso α]
    (h : locD.map f ≫ locD.map v =
      locD.map u ≫ inv (locD.map α) ≫ locD.map e) :
    DownSound α e u v f := by
  obtain ⟨z,hz⟩ := StdD.rep (locD.map u ≫ inv (locD.map α))
  refine ⟨z, StdD.homotopy ?_, StdD.homotopy ?_⟩
  · simp [hz]
  · simp [hz,h]

end

variable [HasCoproducts.{0} C]
  {X X' : CochainComplex B ℤ} {L R S : CochainComplex C ℤ}

open BiAdd

lemma UpSound.box (h : UpSound d β u v f) (F : BiAdd A B C) (x : X ⟶ X')
    {d' : L ⟶ S} {β' : R ⟶ S}
    {i : F.boxAll.obj U' X' ⟶ L} {j : F.boxAll.obj V' X' ⟶ R}
    {t : F.boxAll.obj T X' ⟶ S}
    (hd : i ≫ d' = F.boxAll.map d (𝟙 X') ≫ t)
    (hβ : j ≫ β' = F.boxAll.map β (𝟙 X') ≫ t) :
    UpSound d' β' (F.boxAll.map u x ≫ i) (F.boxAll.map v x ≫ j)
      (F.boxAll.map f (𝟙 X)) := by
  obtain ⟨k⟩ := h
  unfold UpSound
  simp only [assoc, hd, hβ, comp_map_assoc, id_comp, comp_id]
  exact ⟨(F.boxAllHomotopy k (.refl x)).compRight t⟩

lemma DownSound.box (h : DownSound α e u v f) (F : BiAdd B A C) (x : X ⟶ X')
    {α' : S ⟶ L} {e' : S ⟶ R}
    {i : F.boxAll.obj X' U' ⟶ L} {j : F.boxAll.obj X' V' ⟶ R}
    {t : F.boxAll.obj X' T ⟶ S}
    (hα : t ≫ α' = F.boxAll.map (𝟙 X') α ≫ i)
    (he : t ≫ e' = F.boxAll.map (𝟙 X') e ≫ j) :
    DownSound α' e' (F.boxAll.map x u ≫ i) (F.boxAll.map x v ≫ j)
      (F.boxAll.map (𝟙 X) f) := by
  obtain ⟨z, ⟨ha⟩, ⟨hb⟩⟩ := h
  refine ⟨F.boxAll.map x z ≫ t, ?_, ?_⟩
  · rw [assoc, hα, comp_map_assoc, comp_id]
    exact ⟨(F.boxAllHomotopy (.refl x) ha).compRight i⟩
  · rw [comp_map_assoc, id_comp, assoc, he, comp_map_assoc, comp_id]
    exact ⟨(F.boxAllHomotopy (.refl x) hb).compRight j⟩

end

section

variable {Y U V W W' Z L R M T S : CochainComplex A ℤ}

/-- Joint span identity. -/
def Related (l : Z ⟶ L) (r : Z ⟶ R) (d : L ⟶ S) (β : M ⟶ S)
    (α : T ⟶ M) (e : T ⟶ R) : Prop :=
  ∀ {P : StdD A} (y : P ⟶ locD.obj Z) (z : P ⟶ locD.obj T),
    y ≫ locD.map l ≫ locD.map d = z ≫ locD.map α ≫ locD.map β →
      y ≫ locD.map r = z ≫ locD.map e

/-- Soundness of the endpoint restrictions. -/
structure Endpoint (y : Y ⟶ Z) (l : Z ⟶ L) (u : U ⟶ L) (a : Y ⟶ U) : Prop where
  qi : QuasiIso u
  square : locD.map y ≫ locD.map l = locD.map a ≫ locD.map u

variable [CochainUpper Y] [∀ i, Projective (Y.X i)]

lemma Related.glue {l : Z ⟶ L} {r : Z ⟶ R} {d : L ⟶ S} {β : M ⟶ S}
    {α : T ⟶ M} {e : T ⟶ R}
    (h : Related l r d β α e)
    {y : Y ⟶ Z} {u : U ⟶ L} {v : V ⟶ R} {w : W ⟶ M} {w' : W' ⟶ M}
    {a : Y ⟶ U} {b : Y ⟶ V} {f : U ⟶ W} {k : W ⟶ W'} {g : W' ⟶ V}
    (hf : UpSound d β u w f) (hg : DownSound α e w' v g)
    (hk : w = k ≫ w')
    (ha : Endpoint y l u a) (hb : Endpoint y r v b) :
    Nonempty (Homotopy (a ≫ f ≫ k ≫ g) b) := by
  subst w
  obtain ⟨pf⟩ := hf
  obtain ⟨z, ⟨pw⟩, ⟨pg⟩⟩ := hg
  have F := StdD.map_eq pf
  have E := StdD.map_eq pg
  have K := StdD.map_eq pw
  simp only [Functor.map_comp, assoc] at F E K
  have := hb.qi
  apply StdD.homotopy
  rw [← cancel_mono (locD.map v), ← hb.square]
  simp only [Functor.map_comp, assoc, E]
  symm
  convert h (locD.map y) (locD.map a ≫ locD.map f ≫ locD.map k ≫ locD.map z) _ using 1
  · simp
  · rw [← assoc, ha.square, assoc, F, K]
    simp

end

end

open BiAdd

variable {B A C D E J : Type*} [Category* B] [Category* A] [Category* C]
  [Category* D] [Category* E] [Category* J] [Abelian B] [Abelian A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian J]
  [HasCoproducts.{0} D] [HasCoproducts.{0} E] [HasCoproducts.{0} J]
  {F : BiAdd B A D} {G : BiAdd A C E} {H : BiAdd D C J}
  {K : BiAdd B E J} (σ : F.Assoc G H K)
  {X : CochainComplex B ℤ} {N : CochainComplex A ℤ} {V : CochainComplex C ℤ}
  {U : CochainComplex D ℤ} {W : CochainComplex E ℤ}
  [CochainLower X] [CochainLower N] [CochainLower V]

variable (X N V) in
def rot : H.boxAll.obj (F.boxAll.obj X N) V ⟶ K.boxAll.obj X (G.boxAll.obj N V) :=
  (σ.box X N V).hom

/-- The snake composite. -/
def snake (f : U ⟶ F.boxAll.obj X N) (g : G.boxAll.obj N V ⟶ W) :
    H.boxAll.obj U V ⟶ K.boxAll.obj X W :=
  H.boxAll.map f (𝟙 V) ≫ rot σ X N V ≫ K.boxAll.map (𝟙 X) g

variable {X' : CochainComplex B ℤ} {N' : CochainComplex A ℤ}
  {V' : CochainComplex C ℤ} [CochainLower X'] [CochainLower N'] [CochainLower V']

@[reassoc]
lemma rot_nat (x : X ⟶ X') (n : N ⟶ N') (v : V ⟶ V') :
    H.boxAll.map (F.boxAll.map x n) v ≫ rot σ X' N' V' =
      rot σ X N V ≫ K.boxAll.map x (G.boxAll.map n v) :=
  σ.box_nat x n v

variable {U' D₁ D₂ : CochainComplex D ℤ} {W' E₁ E₂ : CochainComplex E ℤ}
  {Y Z L R M S T : CochainComplex J ℤ}
  [CochainUpper Y] [∀ i, Projective (Y.X i)]

theorem Related.glue_snake
    -- joint span
    {l : Z ⟶ L} {r : Z ⟶ R} {d : L ⟶ S} {β : M ⟶ S}
    {α : T ⟶ M} {e : T ⟶ R}
    (h : Related l r d β α e)
    -- pair spans
    {d₁ : U' ⟶ D₂} {β₁ : D₁ ⟶ D₂} {α₂ : E₂ ⟶ E₁} {e₂ : E₂ ⟶ W'}
    -- pair exteriority
    {i : F.boxAll.obj X' N' ⟶ D₁} {j : G.boxAll.obj N' V' ⟶ E₁}
    -- left span exteriority
    {iL : H.boxAll.obj U' V' ⟶ L}
    {iM : H.boxAll.obj D₁ V' ⟶ M}
    {iS : H.boxAll.obj D₂ V' ⟶ S}
    (hd : iL ≫ d = H.boxAll.map d₁ (𝟙 V') ≫ iS)
    (hβ : iM ≫ β = H.boxAll.map β₁ (𝟙 V') ≫ iS)
    -- right span exteriority
    {jM : K.boxAll.obj X' E₁ ⟶ M}
    {jT : K.boxAll.obj X' E₂ ⟶ T}
    {jR : K.boxAll.obj X' W' ⟶ R}
    (hα : jT ≫ α = K.boxAll.map (𝟙 X') α₂ ≫ jM)
    (he : jT ≫ e = K.boxAll.map (𝟙 X') e₂ ≫ jR)
    (coherence : H.boxAll.map i (𝟙 V') ≫ iM =
      rot σ X' N' V' ≫ K.boxAll.map (𝟙 X') j ≫ jM)
    -- comparisons and representatives
    {x : X ⟶ X'} {n : N ⟶ N'} {v : V ⟶ V'}
    {u : U ⟶ U'} {w : W ⟶ W'} {y : Y ⟶ Z}
    {f : U ⟶ F.boxAll.obj X N} {g : G.boxAll.obj N V ⟶ W}
    (hf : UpSound d₁ β₁ u (F.boxAll.map x n ≫ i) f)
    (hg : DownSound α₂ e₂ (G.boxAll.map n v ≫ j) w g)
    {a : Y ⟶ H.boxAll.obj U V} {b : Y ⟶ K.boxAll.obj X W}
    (ha : Endpoint y l (H.boxAll.map u v ≫ iL) a)
    (hb : Endpoint y r (K.boxAll.map x w ≫ jR) b) :
    Nonempty (Homotopy (a ≫ snake σ f g) b) := by
  refine h.glue (hf.box H v hd hβ) (hg.box K x hα he) ?_ ha hb
  calc
    _ = H.boxAll.map (F.boxAll.map x n) v ≫ H.boxAll.map i (𝟙 V') ≫ iM := by
      rw [comp_map_assoc, comp_id]
    _ = _ := by rw [coherence, rot_nat_assoc, comp_map_assoc, comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver
