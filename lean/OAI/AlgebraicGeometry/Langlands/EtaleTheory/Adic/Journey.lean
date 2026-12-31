module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.SoundMap
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey

/-! # Transport for adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic

open Function CategoryTheory

variable {ℓ : ℕ} {S : Site} {X Y : Spc} {A B C : Adic ℓ S X} {p q r : S.Pt X}

def Lisse (A : Adic ℓ S X) := ∀ n, (A.obj n).FinLisse

lemma lisse_const {T : Tower ℓ} (h : T.FiniteLevels) :
    (const S X T).Lisse := by
  intro n
  have m : (Sh.const S X (T.obj n)).Framed (𝟙 X) :=
    ⟨T.obj n,h n,fun i _ => i,Sh.const_mem S _,fun _ => Function.bijective_id⟩
  exact m.lisse

namespace Lisse

variable (ha : A.Lisse) (hb : B.Lisse) (hc : C.Lisse)

include ha

lemma pull (f : Y ⟶ X) : (A.pull f).Lisse :=
  fun n => (ha n).pull f

lemma finite (p) : (A.pt p).FiniteLevels :=
  fun n => (ha n).finite p

def via (a : Journey p q) : (A.pt p).Hom (A.pt q) where
  app n := (a.map (ha n)).toAddMonoidHom
  comm n x := (a.natural (ha _) (ha _) (A.step n) x).symm

lemma via_app (a : Journey p q) (n x) :
    (ha.via a).app n x = a.map (ha n) x := rfl

lemma via_bijective (a : Journey p q) : (ha.via a).Bijective :=
  fun n => (a.map (ha n)).bijective

lemma via_push {p q : S.Pt Y} (a : Journey p q) (f : Y ⟶ X) :
    ha.via (a.push f) = (ha.pull f).via a := rfl

lemma via_trans (a : Journey p q) (b : Journey q r) :
    ha.via (a.trans b) = (ha.via b).comp (ha.via a) := rfl

lemma via_refl (p) : ha.via (Journey.refl p) = Tower.id _ := rfl

lemma via_one (p) : ha.via (1 : Loop p) = Tower.id _ := rfl

lemma via_mul (a b : Loop p) :
    ha.via (a * b) = (ha.via a).comp (ha.via b) := rfl

lemma via_gamma (a : Journey p q) :
    (ha.via a).comp (A.gammaPt p) = A.gammaPt q := by
  ext n x
  exact a.section_eq (ha n) x.2

omit ha in
lemma via_const {T : Tower ℓ} (h : (const S X T).Lisse) (a : Journey p q) :
    h.via a = T.id := by
  ext n x
  exact a.section_eq (h n) (Sh.const_mem S (𝟙 X) x)

lemma natural (a : Journey p q) (f : A.Hom B) :
    (hb.via a).comp (f.pt p) = (f.pt q).comp (ha.via a) := by
  ext n x
  exact a.natural (ha n) (hb n) (f.app n) x

lemma pair (a : Journey p q) (m : A.Pair B C) :
    (m.pt p).Comm (m.pt q) (ha.via a) (hb.via a) (hc.via a) :=
  fun n => a.pair (ha n) (hb n) (hc n) (m.app n)

include hb in
lemma faithful (h : S.PathBase X) (p : S.Pt X) :
    Injective (fun f : A.Hom B => f.pt p) :=
  fun _ _ e => Hom.ext (funext fun n => h.faithful (ha n) (hb n) p
    (congrArg (fun j => j.app n) e))

lemma full (h : S.PathBase X) (f : (A.pt p).Hom (B.pt p))
    (e : ∀ a : Loop p, (hb.via a).comp f = f.comp (ha.via a)) :
    ∃ g : A.Hom B, g.pt p = f := by
  choose g hg using fun n => h.full (ha n) (hb n) (f.app n) (fun a x =>
    congrArg (fun j => j.app n x) (e a))
  refine ⟨⟨g,fun n => h.faithful (ha _) (hb n) p ?_⟩, Tower.Hom.ext (funext hg)⟩
  beta_reduce
  rw [Sh.Hom.comp_pt,Sh.Hom.comp_pt,hg,hg]
  exact AddMonoidHom.ext (f.comm n)

/-! ## Rational transport -/

open Topology Filter

lemma locally_via (a : Journey p q) (n) :
    ∀ᶠ b in 𝓝 a, (ha.via b).app n = (ha.via a).app n :=
  (a.locally_map (ha n)).mono (fun _ e => congrArg AddEquiv.toAddMonoidHom e)

variable [Fact ℓ.Prime]

lemma continuous (fg : (A.pt q).FG) (x : (A.pt p).Q) (y : (A.pt q).Q →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun a : Journey p q => y ((ha.via a).Q x)) :=
  fg.continuous_Q ha.via (fun n _ i =>
    (ha.locally_via i n).mono fun _ e => DFunLike.congr_fun e _) x y

lemma natural_Q (a : Journey p q) (f : A.Hom B) (x) :
    (hb.via a).Q ((f.pt p).Q x) = (f.pt q).Q ((ha.via a).Q x) := by
  have e := congrArg Tower.Hom.Q (ha.natural hb a f)
  rw [Tower.Hom.comp_Q,Tower.Hom.comp_Q] at e
  exact DFunLike.congr_fun e x

lemma fg_via (a : Journey p q) (t : (A.pt p).FG) : (A.pt q).FG := by
  have := t.module
  exact Module.Finite.of_surjective _ (ha.via_bijective a).lim.2

lemma sound_via (a : Journey p q) (t : (A.pt p).Sound) : (A.pt q).Sound :=
  t.transfer (ha.via_bijective a)

/-- Monodromy representation. -/
def rep (p) : Loop p →* Module.End ℚ_[ℓ] (A.pt p).Q where
  toFun a := (ha.via a).Q
  map_one' := Tower.id_Q
  map_mul' a b := Tower.Hom.comp_Q (ha.via a) (ha.via b)

lemma rep_apply (a : Loop p) : ha.rep p a = (ha.via a).Q := rfl

lemma continuous_rep (fg : (A.pt p).FG) (x : (A.pt p).Q)
    (y : (A.pt p).Q →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun a => y (ha.rep p a x)) :=
  ha.continuous fg x y

include hb in
lemma faithful_Q (h : S.PathBase X) (sa : (A.pt p).Sound) (sb : (B.pt p).Sound) :
    Injective (fun f : A.Hom B => (f.pt p).Q) :=
  fun _ _ e => ha.faithful hb h p (sa.ext_Q sb e)

/-- Given an intertwiner out of a lattice system, a nonzero scalar multiple
is realized by a level-preserving morphism of adic systems. -/
lemma full_Q (h : S.PathBase X) (sa : (A.pt p).Sound) (fg : (B.pt p).FG)
    (f : (A.pt p).Q →ₗ[ℚ_[ℓ]] (B.pt p).Q)
    (e : ∀ a x, hb.rep p a (f x) = f (ha.rep p a x)) :
    ∃ k : ℕ, ∃ g : A.Hom B, (g.pt p).Q = (ℓ ^ k : ℕ) • f := by
  obtain ⟨k,F,hF,c⟩ := sa.lift_Q fg f
  obtain ⟨g,hg⟩ := ha.full hb h F (fun a => c _ _ (e a))
  exact ⟨k,g,by rw [hg,hF]⟩

include hb in
lemma bijective_Q (a : Journey p q) (f : A.Hom B)
    (b : Bijective (f.pt p).Q) : Bijective (f.pt q).Q := by
  refine ((ha.via_bijective a).Q.of_comp_iff _).mp ?_
  rw [show _ ∘ _ = _ ∘ _ from funext (fun x => (ha.natural_Q hb a f x).symm)]
  exact (hb.via_bijective a).Q.comp b

end Lisse

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic
