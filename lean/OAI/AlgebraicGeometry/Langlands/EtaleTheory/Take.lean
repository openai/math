module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Quiet
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sylow
import Mathlib.GroupTheory.Sylow

/-!
# Single-packet test

One permutation packet suffices for a controlled lisse family.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open Sh Site Function Filter Topology Devise

variable {S : Site} {X : Spc} {p : S.Pt X}

lemma Beat.refinement (b : Beat S X) (p : S.Pt X) :
    ∃ (G : Type 1) (_ : Finite G) (_g : Group G) (w : Porthole p G),
      ∀ a, w.proj a = 1 → a ∈ (b p).val := by
  obtain ⟨F,l,x,hx⟩ := Loop.marker (b p).property
  let ρ := (l.monodromy p).toHomUnits
  have := l.finite p
  have : Finite (AddMonoid.End (F.pt p)) := Finite.of_injective _ DFunLike.coe_injective
  refine ⟨ρ.range,inferInstance,inferInstance,
    ⟨ρ.rangeRestrict,?_,ρ.rangeRestrict_surjective⟩,?_⟩
  · filter_upwards [(1 : Loop p).locally_map l] with a e
    apply Subtype.ext
    apply Units.ext
    ext x
    exact DFunLike.congr_fun e x
  · intro a e
    exact hx a (DFunLike.congr_fun (congrArg Units.val (congrArg Subtype.val e)) x)

namespace Carousel

variable {I J : Type 1} (C : Carousel p I) (D : Carousel p J) [Finite I] [Finite J]

/-- Pull back packet sections along an equivariant map. -/
def pre (h : S.PathBase X) (M : Type 1) [AddCommGroup M] [Finite M]
    (f : I → J) (hf : ∀ a i, f (C.act a i) = D.act a (f i)) :
    (D.packet h M).Hom (C.packet h M) :=
  Monodromy.map (D.functions M) (C.functions M) h
    { toFun := fun x i => x (f i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      intro a x
      funext i
      change x (f ((C.act a).symm i)) = x ((D.act a).symm (f i))
      exact congrArg x ((D.act a).eq_symm_apply.mpr (by rw [← hf,Equiv.apply_symm_apply])))

variable {ℓ n : ℕ} {h : S.PathBase X}

lemma allowed [NeZero ℓ] :
    Allowed ℓ n (C.packet h (Peel.Mod ℓ)) :=
  ⟨C.lisse _ _,fun _ _ => funext fun _ => annihilate _ _ _⟩

lemma transfer [Fact ℓ.Prime] {P : Sh S X → Prop} (d : FavoriteAt ℓ n P)
    (e : I ≃ J) (he : ∀ a i, e (C.act a i) = D.act a (e i))
    (t : P (D.packet h (Peel.Mod ℓ))) :
    P (C.packet h (Peel.Mod ℓ)) := by
  have f (a j) : e.symm (D.act a j) = C.act a (e.symm j) :=
    e.injective (by rw [he]; simp)
  refine d.retract C.allowed D.allowed (D.pre C _ _ _ f) (C.pre D _ _ _ he) ?_ t
  ext q x
  funext i
  exact congrArg (fun i : I => x i) (e.symm_apply_apply _)

end Carousel

private lemma refine_cosets {G G' : Type 1} [Group G] [Group G']
    (w : Porthole p G) (w' : Porthole p G')
    (f : G' →* G) (hf : ∀ a, f (w'.proj a) = w.proj a) (L : Subgroup G) :
    ∃ e : (G' ⧸ L.comap f) ≃ (G ⧸ L),
      ∀ a i, e ((w'.cosets _).act a i) = (w.cosets _).act a (e i) := by
  have eq (x y : G') : ((f x : G) : G ⧸ L) = ↑(f y) ↔
      (x : G' ⧸ L.comap f) = ↑y := by rw [QuotientGroup.eq,QuotientGroup.eq,
        Subgroup.mem_comap,map_mul,map_inv]
  let g : G' ⧸ L.comap f → G ⧸ L :=
    Quotient.lift _ fun x y h => (eq x y).mpr (Quotient.sound h)
  have bg : Bijective g := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      exact (eq x y).mp h
    · rintro ⟨y⟩
      obtain ⟨a,rfl⟩ := w.surj y
      exact ⟨↑(w'.proj a),congrArg (fun x : G => (x : G ⧸ L)) (hf a)⟩
  refine ⟨Equiv.ofBijective _ bg, ?_⟩
  rintro a ⟨x⟩
  change (↑(f (w'.proj a * x)) : G ⧸ L) = ↑(w.proj a * f x)
  rw [map_mul,hf]

variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma focused {G : Type 1} [Group G] [Finite G] (w : Porthole p G)
    (s : Sylow ℓ G) (b : Beat S X) (hb : ∀ a, w.proj a = 1 → a ∈ (b p).val)
    {h : S.PathBase X} {P : Sh S X → Prop} {n : ℕ} (d : FavoriteAt ℓ n P)
    (test : P ((w.cosets s).packet h (Peel.Mod ℓ)))
    {F : Sh S X} (f : Allowed ℓ n F) (q : F.Quiet ℓ b) : P F := by
  let ρ := (f.lisse.monodromy p).toHomUnits
  have := f.lisse.finite p
  have : Finite (AddMonoid.End (F.pt p)) := Finite.of_injective _ DFunLike.coe_injective
  let r := w.proj.prod ρ
  let w' : Porthole p r.range := ⟨r.rangeRestrict,by
    filter_upwards [w.trivial,(1 : Loop p).locally_map f.lisse] with a e eq
    apply Subtype.ext
    apply Prod.ext e
    apply Units.ext
    ext x
    exact DFunLike.congr_fun eq x, r.rangeRestrict_surjective⟩
  let fst := (MonoidHom.fst G _).comp r.range.subtype
  let snd := (Units.coeHom _).comp ((MonoidHom.snd G _).comp r.range.subtype)
  let H := (s : Subgroup G).comap fst
  obtain ⟨e,he⟩ := refine_cosets w w' fst (fun _ => rfl) s

  refine of_action d f w' snd (fun _ _ => rfl) H ?_ ?_
    ((w'.cosets _).transfer _ d e he test)
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := w'.surj x
    obtain ⟨k,hk⟩ := s.isPGroup' ⟨w.proj a,hx⟩
    have wk : w.proj (a ^ (ℓ^k)) = 1 := by rw [map_pow]; exact congrArg Subtype.val hk
    obtain ⟨m,hm⟩ := q.small p _ (hb _ wk)
    refine ⟨k+m,Subtype.ext ?_⟩
    change w'.proj a ^ _ = 1
    rw [← map_pow, pow_add, pow_mul]
    refine Subtype.ext (Prod.ext ?_ (Units.ext (DFunLike.ext _ _ hm)))
    change w.proj _ = 1
    rw [map_pow,wk,one_pow]
  · rw [Nat.card_congr e]
    exact s.not_dvd_index

/-- Extension- and retract-stability among finite lisse ℓ-power torsion
coefficients, plus the zero case. -/
def Favorite (ℓ : ℕ) (P : Sh S X → Prop) := ∀ n, FavoriteAt ℓ n P

/-- Single test for a controlled family. -/
lemma single_test (ℓ : ℕ) [Fact ℓ.Prime] (p : S.Pt X)
    (h : S.PathBase X) (b : Beat S X) :
    ∃ E : Sh S X, E.FinLisse ∧ (∀ p (x : E.pt p), ℓ • x = 0) ∧
      ∀ P, Favorite ℓ P → P E → ∀ ⦃F : Sh S X⦄, F.Quiet ℓ b → P F := by
  obtain ⟨G,_,_,w,hw⟩ := b.refinement p
  let s : Sylow ℓ G := default
  have a := Carousel.allowed (h := h) (ℓ := ℓ) (n := 0) (w.cosets s)
  refine ⟨_,a.lisse,fun p x => by simpa using a.killed p x,?_⟩
  intro P d t F q
  obtain ⟨n,hn⟩ := q.tors
  exact focused w s b hw (d n) t ⟨q.lisse,fun _ _ => by rw [pow_succ',mul_smul,hn,smul_zero]⟩ q

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
