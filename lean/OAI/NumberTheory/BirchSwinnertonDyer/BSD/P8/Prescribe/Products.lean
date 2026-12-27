module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe.Levels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.DualProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Zarhin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.CasselsPairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationExists


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe

open BSD.Common _root_.CategoryTheory CategoryTheory Function

variable {N n d : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]

open AV AV.Biprod

abbrev Form (G : Type) [AddCommGroup G] := G →+ G →+ QModZ
abbrev Line (A : AV ℚ) := Biext A.toGS A.toGS

inductive Kind
  | plain
  | skew
  | ample

structure Sound (s : Kind) {A : AV ℚ} (P : Line A) : Prop where
  duality : P.IsDuality
  skew : s = .skew → tHom P.linear = -P.linear
  ample : s = .ample → IsPolarization P.linear

/-- A realization, with a separate second homomorphism for the plain
(not necessarily symmetric or alternating) version. -/
def Realize (T : Tower N) (s : Kind) (b : Form G) : Prop :=
  ∃ (A : AV ℚ) (P : Line A), Sound s P ∧
    ∃ i j : G →+ A.Sha, Quick T i ∧ Quick T j ∧ (s ≠ .plain → i = j) ∧
      ∀ x y, P.ct (i x) (j y) = b x y

variable {T : Tower N} {s : Kind} {A B : AV ℚ} {P : Line A} {Q : Line B}


lemma Sound.iso (h : Sound s P) : IsIso P.linear := (P.isDuality_iff).mp h.duality

lemma sound_ample (h : IsPolarization P.linear) (i : IsIso P.linear) : Sound .ample P :=
  ⟨P.isDuality_iff.mpr i, by simp, fun _ => h⟩

lemma skew_adj (h : Sound .skew P) : P.IsAdjoint P.flip (𝟙 _) (-𝟙 _) := by
  rw [Biext.isAdjoint_iff_linear,P.linear_flip,h.skew rfl]; simp

lemma skew_ct (h : Sound .skew P) (x y : A.Sha) : P.ct x y = P.ct y x := by
  have m : (-𝟙 A.toGS).onSha = -(GS.NatHom.onSha (𝟙 A.toGS)) := by
    rw [eq_neg_iff_add_eq_zero,← GS.onSha_add, neg_add_cancel, GS.onSha_zero]
  have e := (skew_adj h).ct_eq x y
  rw [m] at e
  simpa [P.ct_flip] using e

lemma ample_ct (h : Sound .ample P) (x y : A.Sha) : P.ct x y = -P.ct y x := by
  have e : P.IsAdjoint P.flip (𝟙 _) (𝟙 _) := by
    rw [P.isAdjoint_id_iff, P.linear_flip, (h.ample rfl).tHom_eq]
  simpa [P.ct_flip] using e.ct_eq x y

abbrev zeroAV := AV.trivial ℚ

lemma zero_id : 𝟙 zeroAV.toGS = 0 := by
  ext; rfl

theorem realize_zero (T : Tower N) (s : Kind) : Realize T s (0 : Form G) := by
  obtain ⟨f,h⟩ := zeroAV.exists_isPolarization
  obtain ⟨P,rfl⟩ := Biext.linear_surjective _ _ f
  have i : IsIso P.linear := by
    have d := congrArg dualHom zero_id
    rw [dualHom_id,dualHom_zero] at d
    exact ⟨0, by rw [zero_id]; simp, by rw [d]; simp⟩
  have k : P.linear = 0 := by rw [← Category.id_comp P.linear,zero_id]; simp
  refine ⟨_,P, ⟨P.isDuality_iff.mpr i,fun _ => by simp [k], fun _ => h⟩,
    0,0, Quick.zero, Quick.zero, fun _ => rfl, by simp⟩

def join (i : G →+ A.Sha) (j : G →+ B.Sha) : G →+ (A.prod B).Sha :=
  (i₁ A B).onSha.comp i + (i₂ A B).onSha.comp j

lemma Quick.join {i : G →+ A.Sha} {j : G →+ B.Sha}
    (hi : Quick T i) (hj : Quick T j) : Quick T (join i j) :=
  (hi.map _).add (hj.map _)

def Product (P : Line A) (Q : Line B) (R : Line (A.prod B)) : Prop :=
  R.linear = polProd P.linear Q.linear

lemma product (h : Sound s P) (k : Sound s Q) :
    ∃ R, Sound s R ∧ Product P Q R := by
  obtain ⟨R,e⟩ := Biext.linear_surjective _ _ (polProd P.linear Q.linear)
  refine ⟨R, ⟨?_,?_,?_⟩,e⟩
  · have := h.iso
    have := k.iso
    rw [R.isDuality_iff,e]
    infer_instance
  · intro a
    rw [e, tHom_polProd,h.skew a,k.skew a,polProd_neg]
  · intro a
    rw [e]
    exact (h.ample a).prod (k.ample a)

lemma compose {D : AV ℚ} (v : B.Hom D) (u : A.Hom B) (x) :
    v.onSha (u.onSha x) = (u ≫ v).onSha x :=
  (DFunLike.congr_fun (GS.onSha_comp u v) x).symm

lemma Product.ct {R} (h : Product P Q R)
    (i : G →+ A.Sha) (j : G →+ B.Sha) (i' : H →+ A.Sha) (j' : H →+ B.Sha)
    (x : G) (y : H) :
    R.ct (join i j x) (join i' j' y) = P.ct (i x) (i' y) + Q.ct (j x) (j' y) := by
  unfold Product at h
  have l : P.IsAdjoint R (i₁ A B) (p₁ A B) := by rw [P.isAdjoint_iff_linear,h,polProd_i₁]
  have r : Q.IsAdjoint R (i₂ A B) (p₂ A B) := by rw [Q.isAdjoint_iff_linear,h,polProd_i₂]
  simp only [join,AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
  rw [map_add R.ct,AddMonoidHom.add_apply,← l.ct_eq,← r.ct_eq]
  simp [compose]

lemma Realize.add {b c : Form G} (h : Realize T s b) (k : Realize T s c) :
    Realize T s (b + c) := by
  obtain ⟨A,P,h,i,j,a,d,t,e⟩ := h
  obtain ⟨B,Q,k,u,v,f,g,r,p⟩ := k
  obtain ⟨R,l,m⟩ := product h k
  exact ⟨_,R,l,_,_,a.join f,d.join g,fun ne => by rw [t ne,r ne],
    fun x y => by rw [m.ct,e,p]; rfl⟩

/-- Restriction / pullback. -/
def cut (b : Form H) (u : G →+ H) : Form G :=
  (QModZ.dual u).comp (b.comp u)

lemma cut_apply (b : Form H) (u : G →+ H) (x y : G) : cut b u x y = b (u x) (u y) := rfl

lemma Realize.cut {b : Form H} (h : Realize T s b) (u : G →+ H) :
    Realize T s (cut b u) := by
  obtain ⟨B,Q,k,i,j,a,d,t,e⟩ := h
  exact ⟨_,Q,k,_,_,a.comp u,d.comp u,fun ne => by rw [t ne],fun _ _ => e _ _⟩

/-! ## Zarhin and planes -/

lemma embed (A : AV ℚ) :
    ∃ (B : AV ℚ) (Q : Line B) (i : A.Hom B) (p : B.Hom A),
      Sound .ample Q ∧ i ≫ p = 𝟙 _ := by
  obtain ⟨f,h,g⟩ := A.zarhin
  obtain ⟨P,rfl⟩ := Biext.linear_surjective _ _ f
  exact ⟨_,P,i₁ _ _ ≫ i₁ _ _ ≫ i₁ _ _,p₁ _ _ ≫ p₁ _ _ ≫ p₁ _ _,sound_ample h g, rfl⟩

/-- A cyclic pair of prescribed cross-value, without any prescription
of other values on the plane. -/
def Cross (T : Tower N) (s : Kind) (n : ℕ) (z : QModZ) : Prop :=
  ∃ (A : AV ℚ) (P : Line A), Sound s P ∧ ∃ i j : ZMod n →+ A.Sha,
    Quick T i ∧ Quick T j ∧ P.ct (i 1) (j 1) = z

lemma Cross.ample {z : QModZ} (h : Cross T s n z) : Cross T .ample n z := by
  obtain ⟨A,P,-,f,g,a,d,e⟩ := h
  obtain ⟨B,Q,i,p,k,r⟩ := embed A
  have := k.iso
  let j : A.Hom B := P.linear ≫ dualHom p ≫ inv Q.linear
  have t : Q.IsAdjoint P p j := by simp [Q.isAdjoint_iff_linear, j]
  refine ⟨_,Q,k,_,_,a.map i,d.map j,?_⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,t.ct_eq,compose,r,GS.onSha_id,
      AddMonoidHom.id_apply,e]

/-- Tripling kills both self-pairings despite possible 2-torsion. -/
lemma triple {z : QModZ} (h : Cross T s n z) :
    ∃ (A : AV ℚ) (P : Line A), Sound .ample P ∧ ∃ i j : ZMod n →+ A.Sha,
      Quick T i ∧ Quick T j ∧
      P.ct (i 1) (j 1) = z ∧ P.ct (i 1) (i 1) = 0 ∧ P.ct (j 1) (j 1) = 0 := by
  obtain ⟨A,P,k,i,j,a,d,e⟩ := h.ample
  obtain ⟨Q,l,u⟩ := product k k
  obtain ⟨R,r,v⟩ := product k l
  have tw x : P.ct x x + P.ct x x = 0 := eq_neg_iff_add_eq_zero.mp (ample_ct k x x)
  refine ⟨_,R,r,_,_, a.join (a.join Quick.zero),d.join (Quick.zero.join d),?_,?_,?_⟩ <;>
    simp [v.ct,u.ct,e,tw]

def Alternating (b : Form G) : Prop := ∀ x, b x x = 0

lemma Alternating.skew {b : Form G} (h : Alternating b) (x y : G) : b x y = -b y x :=
  eq_neg_iff_add_eq_zero.mpr (by simpa [show ∀ x, b x x = 0 from h] using h (x+y))

lemma one_ext {u v : ZMod n →+ G} (h : u 1 = v 1) : u = v := by
  ext x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [← zsmul_one,map_zsmul,map_zsmul,h]

abbrev Plane (n : ℕ) := ZMod n × ZMod n

lemma plane_ext {u v : Plane n →+ G} (h : u (1,0) = v (1,0)) (k : u (0,1) = v (0,1)) :
    u = v := by
  ext ⟨x,y⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  have e : ((a,b) : Plane n) = a • (1,0) + b • (0,1) := by ext <;> simp
  rw [e,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,h,k]

lemma plane {b : Form (Plane n)} (k : Alternating b)
    (h : Cross T s n (b (1,0) (0,1))) : Realize T .ample b := by
  obtain ⟨A,P,a,i,j,t,u,e,l,r⟩ := triple h
  let f : Plane n →+ A.Sha := i.coprod j
  have g : Quick T f := by
    intro x d k e
    exact (t x.1 k (congrArg Prod.fst e)).add (u x.2 k (congrArg Prod.snd e))
  have m : P.ct (j 1) (i 1) = b (0,1) (1,0) := by rw [ample_ct a,e,← k.skew]
  have p : cut P.ct f = b := by
    apply plane_ext <;> apply plane_ext <;>
      simp [cut_apply,f,l,r,e,m,k _]
  rw [← p]
  exact ⟨_,P,a,f,f,g,g,fun _ => rfl,fun _ _ => rfl⟩

/-! ## Retraction from nonsingularity on a finite subgroup -/

def Perfect (b : Form G) : Prop := Injective b

namespace Perfect

variable {b : Form G}

lemma test (h : Perfect b) {x} (e : ∀ y, b x y = 0) : x = 0 := by
  apply h; ext y; simp [e]

lemma of_test (h : ∀ x, (∀ y, b x y = 0) → x = 0) : Perfect b :=
  (injective_iff_map_eq_zero b).mpr fun x e => h x (fun y => by rw [e]; rfl)

variable [Finite G]

lemma bijective (h : Perfect b) : Bijective b :=
  (Nat.bijective_iff_injective_and_card b).mpr ⟨h,(QModZ.card_dual G).symm⟩

lemma test_right (h : Perfect b) {y} (e : ∀ x, b x y = 0) : y = 0 := by
  apply QModZ.eq_zero
  intro χ
  obtain ⟨x,rfl⟩ := h.bijective.2 χ
  exact e x

lemma retract (h : Perfect b) (c : Form H) (i j : G →+ H)
    (e : ∀ x y, c (i x) (j y) = b x y) :
    ∃ r : H →+ G, LeftInverse r i ∧ ∀ z y, c z (j y) = b (r z) y := by
  let g := AddEquiv.ofBijective b h.bijective
  let r := g.symm.toAddMonoidHom.comp ((QModZ.dual j).comp c)
  have t (z) : b (r z) = QModZ.dual j (c z) := g.apply_symm_apply _
  refine ⟨r,fun x => h ?_, fun z y => by rw [t]; rfl⟩
  ext y; rw [t]; exact e ..

lemma injective_right (h : Perfect b) (c : Form H) (i j : G →+ H)
    (e : ∀ x y, c (i x) (j y) = b x y) : Injective j :=
  (injective_iff_map_eq_zero j).mpr fun _ hj => h.test_right fun x =>
    by rw [← e,hj,map_zero]

end Perfect

def Symmetric (b : Form G) : Prop := ∀ x y, b x y = b y x

lemma Realize.ortho {b : Form G} [Finite G] (h : Realize T s b) (k : Perfect b)
    (a : (s = .skew ∧ Symmetric b) ∨ (s = .ample ∧ Alternating b)) :
    ∃ (A : AV ℚ) (P : Line A), Sound s P ∧ ∃ (i : G →+ A.Sha) (r : A.Sha →+ G),
      Quick T i ∧ LeftInverse r i ∧ (∀ x y, P.ct (i x) (i y) = b x y) ∧
      (∀ z y, P.ct z (i y) = b (r z) y) ∧
      (∀ x z, P.ct (i x) z = b x (r z)) := by
  obtain ⟨A,P,t,i,j,u,-,g,e⟩ := h
  obtain rfl := g (by rcases a with (⟨rfl,_⟩ | ⟨rfl,_⟩) <;> simp)
  obtain ⟨r,l,m⟩ := k.retract P.ct i i e
  refine ⟨_,P,t,i,r,u,l,e,m,fun x z => ?_⟩
  rcases a with (⟨rfl,a⟩ | ⟨rfl,a⟩)
  · rw [skew_ct t,m,a]
  · rw [ample_ct t,m,← a.skew]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe
