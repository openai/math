module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ.GermPair

/-! # Nested cochains with constant coefficients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory Filter Topology
open Function hiding const
open Germ (const)

abbrev T (X : Type) [TopologicalSpace X] (A : Ab) := (const X A).cx Set.univ

namespace T

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A B D A' B' D' : Ab} {m n : ℕ} {f : Y → X} {g : Z → Y}

abbrev Fn (X : Type) (A : Ab) (n) := (Fin (n+1) → X) → A

def q (n) : Fn X A n →+ (T X A).X n := (const X A).π _ _

lemma surj : Surjective (q (X := X) (A := A) n) := (const X A).surj _

lemma zero (u : Fn X A n) :
    q n u = 0 ↔ Often (fun t _ => u t = 0) :=
  (const X A).zero_global u

@[instance_reducible]
def arrow (cf : Continuous f) (a : A →+ B) : (const X A).Arrow (const Y B) f where
  cont := cf
  a := a
  mem _ _ := fun h => (congrArg a h).trans (map_zero _)

def map (cf : Continuous f) (a : A →+ B) : (T X A).Hom (T Y B) :=
  (arrow cf a).chain (Set.mapsTo_univ ..)

lemma map_q (cf : Continuous f) (a : A →+ B) (u) :
    (map cf a).f n (q n u) = q n (fun t => a (u (f ∘ t))) := rfl

lemma id_map :
    map (continuous_id (X := X)) (AddMonoidHom.id A) = (T X A).id := by
  ext n u
  obtain ⟨_,rfl⟩ := surj u; rfl

lemma map_comp (cf : Continuous f) (cg : Continuous g) (a : A →+ B) (b : B →+ D) :
    map (cf.comp cg) (b.comp a) = (map cg b).comp (map cf a) := by
  ext n u; obtain ⟨_,rfl⟩ := surj u; rfl

def pull (A) (cf : Continuous f) : (T X A).Hom (T Y A) :=
  map cf (AddMonoidHom.id _)

def coeff (X : Type) [TopologicalSpace X] (a : A →+ B) : (T X A).Hom (T X B) :=
  map continuous_id a

lemma pull_q (cf : Continuous f) (u) :
    (pull A cf).f n (q n u) = q n (fun t => u (f ∘ t)) := rfl

lemma coeff_q (a : A →+ B) (u) :
    (coeff X a).f n (q n u) = q n (fun t => a (u t)) := rfl

lemma pull_id : pull A continuous_id = (T X A).id := id_map

lemma coeff_id : coeff X (AddMonoidHom.id _) = (T X A).id := id_map

lemma pull_comp (cf : Continuous f) (cg : Continuous g) :
    pull A (cf.comp cg) = (pull A cg).comp (pull A cf) :=
  map_comp cf cg (.id A) (.id A)

lemma coeff_comp (a : A →+ B) (b : B →+ D) :
    coeff X (b.comp a) = (coeff X b).comp (coeff X a) :=
  map_comp continuous_id continuous_id a b

lemma pull_coeff (cf : Continuous f) (a : A →+ B) :
    (pull B cf).comp (coeff X a) = (coeff Y a).comp (pull A cf) :=
  (map_comp continuous_id cf a (.id B)).symm.trans (map_comp cf continuous_id (.id A) a)

lemma pull_pull (cf : Continuous f) (cg : Continuous g) (u) :
    (pull A cg).H n ((pull A cf).H n u) = (pull A (cf.comp cg)).H n u := by
  rw [pull_comp cf cg,Cx.Hom.comp_H]; rfl

lemma pull_congr {f' : Y → X} {cf : Continuous f} {cf' : Continuous f'}
    (e : ∀ y, f y = f' y) : pull A cf = pull A cf' := by
  obtain rfl := funext e; rfl

lemma coeff_coeff (a : A →+ B) (b : B →+ D) (u) :
    (coeff X b).H n ((coeff X a).H n u) = (coeff X (b.comp a)).H n u := by
  rw [coeff_comp,Cx.Hom.comp_H]; rfl

lemma pull_coeff_H (cf : Continuous f) (a : A →+ B) (u) :
    (pull B cf).H n ((coeff X a).H n u) = (coeff Y a).H n ((pull A cf).H n u) := by
  simpa only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] using congrArg (fun w => w.H n u) (pull_coeff cf a)

lemma ses {a : A →+ B} {b : B →+ D} (s : ShortExact a b) :
    Cx.SES (coeff X a) (coeff X b) := by
  intro n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u
    obtain ⟨u,rfl⟩ := surj u
    rw [coeff_q,zero,zero]
    exact fun h => h.mono (fun _ _ z => s.inj (z.trans (map_zero _).symm))
  · intro u
    constructor
    · obtain ⟨u,rfl⟩ := surj u
      rw [coeff_q,zero]
      intro h
      obtain ⟨v,hv⟩ := Often.choose (fun z t (_ : X) => a z = u t)
        (h.mono fun _ _ h => (s.exact _).mp h)
      refine ⟨q _ v,?_⟩
      rw [coeff_q,← sub_eq_zero,← map_sub,zero]
      exact hv.mono fun _ _ => sub_eq_zero.mpr
    · rintro ⟨v,rfl⟩
      obtain ⟨v,rfl⟩ := surj v
      rw [coeff_q,coeff_q,zero]
      exact Often.of_all fun _ _ => (s.exact _).mpr ⟨_,rfl⟩
  · intro u
    obtain ⟨u,rfl⟩ := surj u
    choose v e using fun t => s.surj (u t)
    exact ⟨q _ v, by rw [coeff_q,funext e]⟩

section
variable (X)

def unit (A) : A.carrier →+ (T X A).H 0 := (const X A).unit _

lemma unit_inj [Nonempty X] : Injective (unit X A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  exact ((const X A).unit_zero _ a).mp h (Classical.ofNonempty : X) trivial

lemma coeff_unit (a : A →+ B) (x) :
    (coeff X a).H 0 (unit X A x) = unit X B (a x) := rfl

@[instance_reducible]
def rawPair (p : A →+ B →+ D) : Germ.Pair (const X A) (const X B) (const X D) where
  mul := p
  left _ a b (h : a = 0) := show p a b = 0 by rw [h,map_zero]; rfl
  right _ a b (h : b = 0) := show p a b = 0 by rw [h,map_zero]

def pair (p : A →+ B →+ D) : Cx.Pair (T X A) (T X B) (T X D) :=
  (rawPair X p).cx Set.univ

variable (p : A →+ B →+ D)

lemma cup_q {k} (e : m+n=k) (u v) :
    (pair X p).cup e (q m u) (q n v) =
    q k (fun t => p (u (t ∘ Δ.front (by omega))) (v (t ∘ Δ.back (by omega)))) := rfl

lemma coeff_pair (p' : A' →+ B' →+ D') (a : A →+ A') (b : B →+ B') (d : D →+ D')
    (h : ∀ x y, d (p x y) = p' (a x) (b y)) :
    (pair X p).Comm (pair X p') (coeff X a) (coeff X b) (coeff X d) :=
  (rawPair X p).comm _ _ _ _ _ _ h

lemma unit_pair (a) (u : (T X B).H n) :
    (pair X p).H (Nat.zero_add n) (unit X A a) u = (coeff X (p a)).H n u := by
  induction u using Cx.induction with
  | cls u hu =>
    obtain ⟨u,rfl⟩ := surj u
    rw [unit,Germ.unit_apply,Cx.Pair.H_cls,Cx.Hom.H_cls]
    apply Cx.cls_congr
    change (pair X p).cup _ (q 0 (fun _ => a)) _ = _
    rw [cup_q,coeff_q,Δ.back_self]; rfl

end

lemma pull_unit (cf : Continuous f) (x) :
    (pull A cf).H 0 (unit X A x) = unit Y A x := rfl

lemma pull_pair (cf : Continuous f) (p : A →+ B →+ D) :
    (pair X p).Comm (pair Y p) (pull A cf) (pull B cf) (pull D cf) :=
  (rawPair X p).comm _ _ _ _ _ _ (fun _ _ => rfl)

end T
end OAI.AlgebraicGeometry.Langlands.Betti.Nest
