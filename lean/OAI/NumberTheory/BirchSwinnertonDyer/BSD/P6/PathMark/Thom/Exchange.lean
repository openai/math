module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Skyway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Rise

/-!
# Changing cones
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open CategoryTheory Dia Cord Mesh Function
variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)

private lemma trunk_zero (T : Dia (Bfun R 0)) :
    (ground k a ha (T.map (VI.gl R 0)) |>.restrict a ha).m =
      trunk k a ha T := by
  have e : T.mStep (secT k a ha 0) = (roof k a ha T).β (Fin.last 0) := by
    apply (roof k a ha T).pb.coext
    intro i
    rw [(seat k a ha T).pick, show i = Fin.last 0 by ext; simp, Fin.val_last, pow_zero]
    exact ((roof k a ha T).pb.diag _).symm
  rw [ground,trunk,← e]
  change (( _ ≫ᵈ _ ).map (QP.restrictFunctor a ha)).m = _
  rw [Dia.Hom.map_post,Dia.Hom.m_post]
  rfl

lemma ground_total :
    Bijective ((ground k a ha (foot R)).restrict a ha).BQ := by
  let t := of (SingleObj.star (VI.GL R 0))
  have s := (attach_horiz k a ha t).1.bijective
  rw [← trunk_zero, funext (pull_m _)] at s
  exact s

private lemma exchange_slice {G H : Dia (QP R)} (s : G ⟶ᵈ H)
    (b : Bijective (s.restrict a ha).BQ) (n : ℤ)
    {V : Type} [AddCommGroup V] [Module ℚ V] (μ : ℚ)
    (v : V →ₗ[ℚ] (G.restrict a ha).BQ.slice n) :
    ∃ w : V →ₗ[ℚ] (H.restrict a ha).BQ.slice n, ∀ z,
      (s.restrict a ha).BQ (w z).val = μ • (v z).val := by
  let e := LinearEquiv.ofBijective ((s.restrict a ha).BQ.sliceQ n)
    ⟨DG.Hom.injective_sliceMap _ b.1 n n (add_zero _), DG.Hom.surjective_sliceMap _ b.2 n n (add_zero _)⟩
  exact ⟨e.symm.toLinearMap ∘ₗ (μ • v), fun z =>
    congrArg Subtype.val (e.apply_symm_apply (μ • v z))⟩

private lemma exchange_hom {G H : Dia (QP R)} (s : G ⟶ᵈ H)
    (b : Bijective (s.restrict a ha).BQ) (n r : ℤ)
    {V : Cord meshQ} (μ : ℚ)
    {v : V.space →ₗ[ℚ] (G.restrict a ha).BQ.slice n}
    {w : V.space →ₗ[ℚ] (H.restrict a ha).BQ.slice n}
    (eqn : ∀ z, (s.restrict a ha).BQ (w z).val = μ • (v z).val)
    (h : V.HomQ (((G.restrict a ha).cordNQ n).twist r) v) :
    V.HomQ (((H.restrict a ha).cordNQ n).twist r) w := by
  let e := LinearEquiv.ofBijective ((s.restrict a ha).BQ.sliceQ n)
    ⟨DG.Hom.injective_sliceMap _ b.1 n n (add_zero _), DG.Hom.surjective_sliceMap _ b.2 n n (add_zero _)⟩
  have t : (((H.restrict a ha).cordNQ n).twist r).Over
      (((G.restrict a ha).cordNQ n).twist r) (fun _ => e) :=
    ((s.restrict a ha).cord_B_slice placeQ n).twist r
  exact (t.symm.comp (h.smul μ)).congr_apply fun _ z =>
    e.symm_apply_eq.mpr (Subtype.ext (eqn z).symm)

private lemma exchange_gen {G H : Dia (QP R)} (s : G ⟶ᵈ H)
    (x : R →+* Qbar)
    (b : Bijective (side x s)) (n : ℤ)
    {μ : ℚ} (hm : μ ≠ 0)
    {v : ℚ →ₗ[ℚ] (G.restrict a ha).BQ.slice n}
    {w : ℚ →ₗ[ℚ] (H.restrict a ha).BQ.slice n}
    (eqn : ∀ z, (s.restrict a ha).BQ (w z).val = μ • (v z).val)
    (h : Bijective ((lower a ha x G).sliceQ n ∘ₗ v)) :
    Bijective ((lower a ha x H).sliceQ n ∘ₗ w) := by
  have t : Bijective ((side x s).sliceQ n) :=
    ⟨DG.Hom.injective_sliceMap _ b.1 n n (add_zero _), DG.Hom.surjective_sliceMap _ b.2 n n (add_zero _)⟩
  apply (t.of_comp_iff' _).mp
  refine Eq.mpr (congrArg Bijective ?_) ((LinearEquiv.smulOfNeZero _ _ _ hm).bijective.comp h)
  exact funext fun z => Subtype.ext ((side_lower a ha x s (w z).val).trans (by
    rw [eqn,map_rat_smul]; rfl))

variable {r : ℕ} {T : Dia (Bfun R r)} (p : Tip T) {d : ℤ} (y : T.Intro (-d))
variable (c : footD R d ⟶ᵈ T.map (VI.gl R r)) (pc : Corner (y.tag (VI.gl R r)) c)
variable {V : Cord meshQ}

local notation "N" => (2*(r:ℤ))
local notation "j" => (2*(r:ℤ)-1)
local notation "C" => cabin k a ha T
local notation "F" => space k a ha c.cone
local notation "F'" => climb k a ha y
local notation "S" => sky k a ha (y.tag (VI.gl R r)) c pc

open Character

include pc in
lemma exchange (eqn : d + 2*k + 1 = j)
    (μ : ℚ) (hm : μ ≠ 0)
    (π : V.space →ₗ[ℚ] ℚ)
    {v : V.space →ₗ[ℚ] (air k a ha y).BQ.slice N}
    (vh : V.HomQ (((air k a ha y).cordNQ N).twist r) v)
    (proj : ∀ z, π z = 1 → ((gate k a ha y).restrict a ha).BQ (v z).val =
      (torch k a ha p).eval) :
    ∃ (d₀ : ℚ →ₗ[ℚ] ((F).restrict a ha).BQ.slice j)
      (u : V.space →ₗ[ℚ] ((F).restrict a ha).BQ.slice N),
      V.HomQ ((((F).restrict a ha).cordNQ N).twist r) u ∧
      (∀ z w, v z = slot k a ha y w → (u z).val =
        (F).bqBaseCup a ha (-w.val) (d₀ 1).val) ∧
      (∀ x, Bijective ((lower a ha x F).sliceQ j ∘ₗ d₀)) ∧
      (∀ x ink, side x (ground k a ha (foot R)) ink =
          seam a x (of (B0 k)) (Space.slice (k+1) k).eval →
        lower a ha x F (d₀ 1).val = μ • side x (through k a ha (tipoff c)) ink) ∧
      ∀ x z, π z = 1 →
        ∀ w, (fiber x F).Deg N w →
        side x (through k a ha c.ι) w =
          (-μ) • lower a ha x C (torch k a ha p).eval →
        lower a ha x F (u z).val + w = 0 := by
  have g : Bijective ((S).restrict a ha).BQ :=
    sky_bij _ _ _ _ _ pc (((Sing ℚ).pre (QP.ptFunctor archQ)).pre
      (QP.restrictFunctor a ha)) (ground_total k a ha)
  have q (x) : Bijective (side x S) :=
    sky_bij _ _ _ _ _ pc ((Sing ℚ).pre (QP.ptFunctor (arch x))) (Hang.nook_bij k a ha x)
  obtain ⟨d₀,h⟩ := exchange_slice a ha S g j μ (pinLine k a ha y)
  obtain ⟨u,e⟩ := exchange_slice a ha S g N μ v
  refine ⟨d₀,u,exchange_hom a ha S g N r μ e vh,?_,fun x =>
    exchange_gen a ha S x (q x) j hm h (gen_fiber k a ha y p x eqn),?_,?_⟩
  · intro z w hw
    apply g.1
    rw [e,hw, Dia.Hom.bqBaseCup, DG.par_zero,h]
    rw [map_rat_smul,map_neg]
    change _ = μ • -(F').bqBaseCup a ha _ _
    rw [← baseCup k a ha y eqn, neg_neg]
  · intro x ink l
    apply (q x).1
    rw [side_lower,h,map_rat_smul,map_rat_smul,← side_pre,sky_tipoff,side_post]
    apply congrArg (μ • ·)
    exact (pinLine_seam k a ha y x eqn).trans
      (congrArg (side x (pin k a ha (y.tag (VI.gl R r)))) l.symm)
  · intro x z hz w dw t
    apply (q x).1
    rw [map_zero]
    have m := (side x S).deg₀ (((lower a ha x F).deg₀ (u z).2).add dw)
    refine congrArg Subtype.val (gate_fiber_inj k a ha y x eqn (a₁ := ⟨_,m⟩) (a₂ := 0) (Subtype.ext ?_))
    rw [map_zero]
    change side x (gate k a ha y) (side x S (_ + w)) = 0
    rw [map_add,side_lower,e,map_add,map_rat_smul,map_rat_smul,side_lower,proj z hz,
      ← side_post]
    have skyGate : gate k a ha y ≫ᵈ S = through k a ha c.ι := sky_ι ..
    rw [skyGate,t, neg_smul, add_neg_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
