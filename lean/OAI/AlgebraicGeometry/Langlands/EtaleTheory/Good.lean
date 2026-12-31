module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FinitePush
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ladder
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Journey
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Controlled
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar

/-! # Good adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
Our systems are levelwise killed, not necessarily successive reductions.
We impose finite generation of stalk limits and **uniform** control of strata
and (up to ℓ-power order) of monodromy on strata, in the sense of Quiet.
This avoids both pro-categories and derived inverse limits.
-/

open Function CategoryTheory

namespace Adic

namespace FiveClosed

variable {ℓ : ℕ} {S : Site} {X : Spc} {A B C : Adic ℓ S X}
variable {P : Adic ℓ S X → Prop} (h : FiveClosed P)
include h

lemma ker_of {f : A.Hom B} {g : B.Hom C} (i : f.Injective) (e : Exact f g)
    (b : P B) (c : P C) : P A :=
  h B.bijective_id.surjective.exact_zero i.exact_zero e b b b c

lemma coker_of {f : A.Hom B} {g : B.Hom C} (e : Exact f g) (j : g.Surjective)
    (a : P A) (b : P B) : P C :=
  h e j.exact_zero B.bijective_id.injective.exact_zero a b b b

lemma ses {f : A.Hom B} {g : B.Hom C} (s : SES f g) (a : P A) (c : P C) : P B :=
  h s.inj.exact_zero s.exact s.surj.exact_zero a a c c

lemma ker (f : A.Hom B) (a : P A) (b : P B) : P f.ker.obj :=
  h.ker_of f.ker.injective f.exact_ker a b

lemma coker (f : A.Hom B) (a : P A) (b : P B) : P f.range.quot :=
  h.coker_of f.exact_quot f.range.surjective a b

lemma range (f : A.Hom B) (a : P A) (b : P B) : P f.range.obj :=
  h.coker_of f.ses_factor.exact f.factor_surjective (h.ker f a b) a

end FiveClosed
end Adic

variable {ℓ : ℕ} {S : Site} {X Y : Spc}


namespace Adic

structure Good [Fact ℓ.Prime] (A : Adic ℓ S X) : Prop where
  control : Sh.Controlled ℓ A.obj
  finite (p) : (A.pt p).FiniteLevels
  fg (p) : (A.pt p).FG

variable [Fact ℓ.Prime] {A B C : Adic ℓ S X}

lemma Good.pull (h : A.Good) (u : Y ⟶ X) : (A.pull u).Good :=
  ⟨h.control.pull u, fun p => h.finite (p.map u), fun p => h.fg (p.map u)⟩

lemma Good.Q (h : A.Good) (p) : Module.Finite ℚ_[ℓ] (A.pt p).Q :=
  (h.fg p).Q

lemma Good.constructible (h : A.Good) (n) : (A.obj n).Constructible :=
  h.control.constructible _

lemma Good.stratified (h : A.Good) :
    Stratified (fun _ u => (A.pull u).Lisse) :=
  h.control.stratified.mono (by rintro _ _ ⟨_,w⟩ n; exact (w n).lisse)

end Adic

lemma finite_of_exact_add {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Finite M] [Finite P] {f : M →+ N} {g : N →+ P} (h : Function.Exact f g) :
    Finite N := by
  choose s hs using fun x : g.range => x.prop
  refine Finite.of_surjective (fun p : g.range × M => s p.1 + f p.2) (fun x => ?_)
  obtain ⟨y,e⟩ := (h (x - s (g.rangeRestrict x))).mp (by rw [map_sub,hs]; exact sub_self _)
  exact ⟨(g.rangeRestrict x,y), by simp [e]⟩

lemma Tower.Exact.finiteLevels {A B C : Tower ℓ} {f : A.Hom B} {g : B.Hom C}
    (h : Tower.Exact f g) (a : A.FiniteLevels) (c : C.FiniteLevels) : B.FiniteLevels := by
  intro n
  have := a n
  have := c n
  exact finite_of_exact_add (h n)

namespace Adic

variable [Fact ℓ.Prime] {A B C : Adic ℓ S X}

lemma five_good : FiveClosed (Good (ℓ := ℓ) (S := S) (X := X)) := by
  intro A B C D E f g h k s t u a b d e
  exact {
    control := Sh.five_controlled (f := f.app) (g := g.app) (h := h.app) (k := k.app)
      s t u a.control b.control d.control e.control
    finite := fun p => (t.at_pt p).finiteLevels (b.finite p) (d.finite p)
    fg := fun p => (t.at_pt p).fg (b.finite p) (b.fg p) (d.fg p)
  }

lemma SES.good {f : A.Hom B} {g : B.Hom C} (s : SES f g) (a : A.Good) (c : C.Good) : B.Good :=
  five_good.ses s a c

lemma SES.good_left {f : A.Hom B} {g : B.Hom C} (s : SES f g) (b : B.Good) (c : C.Good) : A.Good :=
  five_good.ker_of s.inj s.exact b c

lemma SES.good_right {f : A.Hom B} {g : B.Hom C} (s : SES f g) (a : A.Good) (b : B.Good) : C.Good :=
  five_good.coker_of s.exact s.surj a b

namespace Good

lemma iso (a : A.Good) (e : A.Iso B) : B.Good := five_good.iso e a

lemma ker (a : A.Good) (b : B.Good) (f : A.Hom B) : f.ker.obj.Good :=
  five_good.ker f a b

lemma range (a : A.Good) (b : B.Good) (f : A.Hom B) : f.range.obj.Good :=
  five_good.range f a b

lemma coker (a : A.Good) (b : B.Good) (f : A.Hom B) : f.range.quot.Good :=
  five_good.coker f a b

end Good

lemma good_const {T : Tower ℓ} (h : T.FiniteLevels) (t : T.FG) :
    (const S X T).Good := by
  have l : (const S X T).Lisse := lisse_const h
  refine ⟨Sh.Formation.controlled ⟨Beat.all S X,fun n => ?_⟩, fun _ => h, fun _ => t⟩
  refine ⟨l n,⟨n+1,(const S X T).killed n⟩,fun p a _ => ⟨0,fun x => ?_⟩⟩
  exact congrArg (fun f => f.app n x) (l.via_const (a ^ (ℓ ^ 0)))

lemma good_unit (ℓ : ℕ) [Fact ℓ.Prime] (S : Site) (X : Spc) : (unit ℓ S X).Good :=
  good_const (Tower.scalar_sound ℓ).finiteLevels (Tower.scalar_sound ℓ).fg

namespace Lisse

variable (l : A.Lisse)
include l

lemma power_trivial {p} (s : (A.pt p).Sound) (a : Loop p)
    (h : ∀ x, (l.via a).app 0 x = x) (n) :
    ∀ x, (l.via (a ^ (ℓ ^ n))).app n x = x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    let g := a ^ (ℓ ^ n)
    have d x : ∃ y, (ℓ ^ (n+1) : ℕ) • y = (l.via g).app (n+1) x - x := by
      obtain ⟨x,rfl⟩ := s.surj (n+1) x
      obtain ⟨y,e⟩ := s.ker n ((l.via g).lim x - x) (by
        rw [Tower.lim.sub_val,Tower.Hom.lim_val,ih,sub_self])
      exact ⟨y.val _, by rw [← Tower.lim.nsmul_val,e,Tower.lim.sub_val]; rfl⟩
    let f := (l.via g).app (n+1)
    have z x : ℓ • (f x - x) = 0 := by
      obtain ⟨w,e⟩ := d x
      rw [← e, ← mul_smul, ← pow_succ',Tower.killed]
    intro x
    have v : f (f x - x) = f x - x := by
      obtain ⟨y,e⟩ := d x
      rw [← e,map_nsmul,← sub_eq_zero,← smul_sub,pow_succ,mul_smul,z,smul_zero]
    have w (k : ℕ) : (l.via (g ^ k)).app (n+1) x = k • (f x - x) + x := by
      induction k with
      | zero => rw [pow_zero,zero_smul,zero_add]; rfl
      | succ k hk =>
        rw [pow_succ',l.via_mul,Tower.Hom.comp_app,AddMonoidHom.comp_apply,hk,map_add,map_nsmul]
        rw [v,succ_nsmul,add_assoc,sub_add_cancel]
    rw [pow_succ,pow_mul,w,z,zero_add]

lemma of_formation (t : Sh.Formation ℓ A.obj) (h : ∀ p, (A.pt p).FG) : A.Good :=
  ⟨t.controlled,l.finite,h⟩

lemma formation (s : ∀ p, (A.pt p).Sound) : Sh.Formation ℓ A.obj := by
  let b : Beat S X := fun p => ⟨_,l.locally_via (1 : Loop p) 0⟩
  refine ⟨b,fun n => ⟨l n,⟨_,A.killed n⟩,fun p a ha => ⟨n,?_⟩⟩⟩
  exact l.power_trivial (s p) a (fun x => DFunLike.congr_fun ha x) n

lemma good (s : ∀ p, (A.pt p).Sound) : A.Good :=
  l.of_formation (l.formation s) (fun p => (s p).fg)

end Lisse
end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
