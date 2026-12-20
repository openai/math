module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Matrix
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Based

/-!
# Restriction of scalars: change-of-basis matrices
-/

@[expose] public section
noncomputable section
open Function

namespace Matrix

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {i j k D : Type*} [Fintype j]

/-- Columns of F are an R-basis. -/
def IsRes (F : Matrix i j S) (f : R →+* S) : Prop :=
  Bijective (fun v ↦ F *ᵥ (f ∘ v))

lemma isRes_id (F : Matrix i j S) :
    F.IsRes (RingHom.id S) ↔ F.IsEquiv := Iff.rfl

namespace IsRes

variable {F : Matrix i j S} {f : R →+* S}

lemma bijective (h : F.IsRes f) : Bijective (fun v ↦ F *ᵥ (f ∘ v)) := h

lemma surjective (h : F.IsRes f) : Surjective F.mulVec :=
  fun v ↦ let ⟨_,e⟩ := h.2 v; ⟨_,e⟩

lemma factor (h : F.IsRes f) (G : Matrix i k S) :
    ∃ H : Matrix j k R, F * H.map f = G := by
  choose v hv using fun a ↦ h.2 (G.col a)
  exact ⟨of fun r c ↦ v c r,Matrix.ext fun r c ↦ congrFun (hv c) r⟩

lemma cancel (h : F.IsRes f) {G H : Matrix j k R} (e : F * G.map f = F * H.map f) : G = H :=
  Matrix.ext fun r c ↦ congrFun
    (h.1 (a₁ := G.col c) (a₂ := H.col c) (congrArg (fun M ↦ M.col c) e)) r

lemma comp_iff [Fintype k] (h : F.IsRes f) (g : T →+* R) (G : Matrix j k R) :
    (F * G.map f).IsRes (f.comp g) ↔ G.IsRes g := by
  unfold IsRes
  rw [← h.bijective.of_comp_iff' (fun v ↦ G *ᵥ (g ∘ v))]
  refine iff_of_eq (congrArg Bijective (funext fun _ ↦ by
    dsimp only [Function.comp_apply]; rw [rmap_mulVec,mulVec_mulVec]; rfl))

lemma comp [Fintype k] (h : F.IsRes f) {g : T →+* R} {G : Matrix j k R}
    (hG : G.IsRes g) : (F * G.map f).IsRes (f.comp g) :=
  (h.comp_iff g G).mpr hG

lemma pre_iff [Fintype k] (h : F.IsRes f) (G : Matrix j k R) :
    (F * G.map f).IsRes f ↔ G.IsEquiv :=
  h.comp_iff (RingHom.id R) G

lemma pre [Fintype k] (h : F.IsRes f) {G : Matrix j k R} (hG : G.IsEquiv) :
    (F * G.map f).IsRes f :=
  (h.pre_iff G).mpr hG

lemma post_iff [Fintype i] (h : F.IsRes f) (G : Matrix k i S) :
    (G * F).IsRes f ↔ G.IsEquiv := by
  unfold IsRes
  simp_rw [← mulVec_mulVec]
  exact h.bijective.of_comp_iff G.mulVec

lemma post [Fintype i] (h : F.IsRes f) {G : Matrix k i S} (hG : G.IsEquiv) :
    (G * F).IsRes f :=
  (h.post_iff G).mpr hG

end IsRes

/-- Pushforward matrix using a basis of the algebra. -/
def pushMat (i : Type*) [DecidableEq i] (b : D → S) : Matrix i (D × i) S :=
  of fun a z ↦ if a = z.2 then b z.1 else 0

lemma rmap_pushMat [DecidableEq i] (b : D → S) (p : S →+* T) :
    (pushMat i b).map p = pushMat i (p ∘ b) :=
  Matrix.ext fun _ _ ↦ by simp [pushMat,apply_ite p]

lemma pushMat_mulVec [DecidableEq i] [Fintype i] [Fintype D] (b : D → S) (v) :
    pushMat i b *ᵥ v = fun a ↦ ∑ d, b d * v (d,a) := by
  funext a
  simp [pushMat,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul]

variable {f : R →+* S}

lemma isRes_pushMat (i : Type*) [Fintype i] [DecidableEq i] [Fintype D]
    {b : D → S} (hb : f.Based b) :
    (pushMat i b).IsRes f := by
  unfold IsRes
  simp_rw [pushMat_mulVec, mul_comm (b _)]
  exact (Bijective.piMap (fun _ ↦ hb)).comp ((Equiv.curry D i R).trans (Equiv.piComm _)).bijective

namespace IsRes
variable {F : Matrix i j S}

lemma card_eq [Fintype i] [Fintype D] [Nontrivial R]
    (h : F.IsRes f) {b : D → S} (hb : f.Based b) :
    Fintype.card j = Fintype.card D * Fintype.card i := by
  classical
  have k := isRes_pushMat i hb
  obtain ⟨H,rfl⟩ := k.factor F
  rw [((k.pre_iff H).mp h).card_eq, Fintype.card_prod]

variable {R' S' : Type*} [CommRing R'] [CommRing S'] {g : R' →+* S'}

lemma map_based [Fintype i] [Fintype D] (h : F.IsRes f)
    (p : R →+* R') (q : S →+* S') (sq : ∀ x, g (p x) = q (f x))
    {b : D → S} (hb : f.Based b) (hb' : g.Based (q ∘ b)) :
    (F.map q).IsRes g := by
  classical
  have k := isRes_pushMat i hb
  obtain ⟨H,rfl⟩ := k.factor F
  rw [Matrix.map_mul,rmap_pushMat, ← rmap_sq sq]
  exact (isRes_pushMat i hb').pre (((k.pre_iff H).mp h).map p)

lemma map_empty [IsEmpty i] (h : F.IsRes f)
    (p : R →+* R') (q : S →+* S') : (F.map q).IsRes g := by
  let : Fintype i := Fintype.ofIsEmpty
  have e :=
    (show (0 : Matrix i j R).IsEquiv from
      ⟨fun _ _ _ ↦ h.1 (Subsingleton.elim ..), fun _ ↦ ⟨0,Subsingleton.elim ..⟩⟩).map p
  exact ⟨fun _ _ _ ↦ e.1 (Subsingleton.elim ..), fun _ ↦ ⟨0,Subsingleton.elim ..⟩⟩

lemma pointwise {Y : Type*} {A B : Y → Type*}
    [∀ y, CommRing (A y)] [∀ y, CommRing (B y)]
    (h : F.IsRes f) (p : ∀ y, R →+* A y) (q : ∀ y, S →+* B y)
    (g : ∀ y, A y →+* B y) (sq : ∀ y x, q y (f x) = g y (p y x))
    (hp : Bijective (fun x y ↦ p y x)) (hq : Bijective (fun x y ↦ q y x)) (y : Y) :
    (F.map (q y)).IsRes (g y) := by
  classical
  let m y v := (F.map (q y)) *ᵥ (g y ∘ v)
  have hx : Bijective (fun v : j → R ↦ fun y ↦ p y ∘ v) :=
    (Equiv.piComm _).bijective.comp (Bijective.piMap (fun _ ↦ hp))
  have hz : Bijective (fun v : i → S ↦ fun y ↦ q y ∘ v) :=
    (Equiv.piComm _).bijective.comp (Bijective.piMap (fun _ ↦ hq))
  have hm : Bijective (Pi.map m) := by
    apply (hx.of_comp_iff _).mp
    convert hz.comp h.bijective using 1
    funext v y
    change m y (p y ∘ v) = q y ∘ (F *ᵥ (f ∘ v))
    rw [rmap_mulVec,vmap_sq (sq y)]
  refine ⟨Pi.map_injective.mp hm.1 y, fun w ↦ ?_⟩
  obtain ⟨v,hv⟩ := hm.2 (update 0 y w)
  exact ⟨v y,(congrFun hv y).trans (update_self ..)⟩

end IsRes
end Matrix
