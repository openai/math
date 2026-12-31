module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ShHom

/-! # Generating a sheaf -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

namespace Sh

variable {S : Site} {X U : Spc}

namespace Rule

variable {A : S.Pt X → Type*} {P : Rule A}

lemma reach_id {s} (h : P (𝟙 X) s) (p : S.Pt X) : P.Reach p (s p) :=
  Reach.mk (S.id X) h p

/-- Saturate a rule by local membership. -/
def saturate (P : Rule A) : Rule A :=
  fun _ u s => ∀ p : S.Pt _, Pt.Near p (fun f => P (f ≫ u) (fun q => s (q.map f)))

lemma of (P : Rule A) {u : U ⟶ X} {s} (h : P u s) : P.saturate u s :=
  fun _ => Pt.Near.id h

lemma Stable.saturate (hp : P.Stable) : P.saturate.Stable :=
  fun u _ h f q => (h (q.map f)).pull (fun g e k => hp (g ≫ u) e k)

/-- Induction along saturation. -/
lemma elim (P : Rule A) (Q : Rule A)
    (hq : ∀ {U} (u : U ⟶ X) (s), Q.saturate u s → Q u s)
    (hp : ∀ {U} (u : U ⟶ X) (s), P u s → Q u s)
    {u : U ⟶ X} {s} (h : P.saturate u s) : Q u s :=
  hq _ _ fun p => (h p).mono fun _ => hp _ _

lemma multiply {u : U ⟶ X} {s} (h : P.saturate.saturate u s) : P.saturate u s :=
  fun p => (h p).bind fun _ k q _ => k q

end Rule

/-- Data for generating a sheaf from sections representing the stalks. -/
structure Pre (S : Site) (X : Spc) where
  pt : S.Pt X → Ab
  rule : Rule (fun p => pt p)
  stable : rule.Stable
  zero {U : Spc} (u : U ⟶ X) : rule u 0
  sub {U : Spc} {u : U ⟶ X} {s t} : rule u s → rule u t → rule u (s - t)
  detect {U : Spc} {u : U ⟶ X} {s} : rule u s → ∀ p : S.Pt U, s p = 0 →
    p.Near (fun f => ∀ q, s (Pt.map q f) = 0)
  gen : ∀ p x, rule.Reach p x

namespace Pre

variable (A : Pre S X)

@[instance_reducible]
def sheaf : Sh S X where
  pt := A.pt
  Mem u := A.rule.saturate u
  laws.zero_mem u := A.rule.of (A.zero u)
  laws.sub_mem {_ u} _ _ hs ht p := by
    refine ((hs p).and (ht p) ?_ ?_).mono fun f h => A.sub h.1 h.2
    all_goals exact fun f h g => A.stable (f ≫ u) h g
  laws.mem_pull := Rule.Stable.saturate A.stable _
  laws.mem_local _ := Rule.multiply
  laws.zero_local h p e := by
    refine (h p).bind ?_
    rintro _ _ hf q rfl
    exact A.detect hf q e
  laws.repr_pull u P h p x := by
    have r := A.rule.pull_reach u A.stable p x (A.gen _ _)
    exact Rule.Reach.rec (motive := fun p x _ => P p x)
      (fun hf _ hr q => h _ hf _ (A.rule.of hr) q) r

lemma mem {u : U ⟶ X} {s} (h : A.rule u s) : A.sheaf.Mem u s := A.rule.of h

/-- Map out of the generated sheaf, testing on generators on charts. -/
def hom {G : Sh S X} (f : ∀ p, A.pt p →+ G.pt p)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u → ∀ s, A.rule u s →
      G.Mem u (fun p => f _ (s p))) : A.sheaf.Hom G :=
  mkHom f (by
    intro U u hu s hs
    apply G.mem_local
    intro p
    obtain ⟨_, g, hg, ht, q⟩ := hs p
    exact ⟨_, g, hg, h (g ≫ u) (S.comp hg hu) _ ht, q⟩)

end Pre

/-! ## Constants -/

variable (S X)

@[instance_reducible]
def constPre (M : Ab) : Pre S X where
  pt _ := M
  rule := fun _ _ s => ∃ m : M, s = fun _ => m
  stable := by rintro _ _ _ _ ⟨m,rfl⟩ _; exact ⟨m,rfl⟩
  zero _ := ⟨0,rfl⟩
  sub := by rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩; exact ⟨m - n,rfl⟩
  detect := by rintro _ _ _ ⟨m,rfl⟩ _ e; exact Pt.Near.id fun _ => e
  gen p x := by
    refine Rule.reach_id (A := fun _ => M) (s := fun _ => x) ?_ p
    exact ⟨x,rfl⟩

/-- Constant sheaf. -/
@[instance_reducible]
def const (M : Ab) : Sh S X := (constPre S X M).sheaf

variable {S X} {M N : Ab}

lemma const_mem (S : Site) (u : U ⟶ X) (m : M) :
    (const S X M).Mem u (fun _ => m) :=
  (constPre S X M).mem ⟨m,rfl⟩

lemma const_mem_iff (u : U ⟶ X) (s : S.Pt U → M) :
    (const S X M).Mem u s ↔ ∀ p, Pt.Near p (fun f => ∀ q, s (Pt.map q f) = s p) := by
  constructor
  · intro h p
    obtain ⟨_, f,hf, ⟨m,e⟩, q,rfl⟩ := h p
    exact ⟨_, f,hf, fun r => (congrFun e r).trans (congrFun e q).symm, q,rfl⟩
  · intro h p
    exact (h p).mono fun _ e => ⟨_, funext e⟩

def fromConst {G : Sh S X} (f : ∀ p, M →+ G.pt p)
    (h : ∀ m, G.Global (fun p => f p m)) :
    (const S X M).Hom G :=
  (constPre S X M).hom f (by
    rintro U u _ _ ⟨m,rfl⟩
    exact G.mem_pull (h m) u)

def constMap (S : Site) (X : Spc) (f : M →+ N) :
    (const S X M).Hom (const S X N) :=
  fromConst (fun _ => f) (fun m => const_mem S _ (f m))

lemma pull_const (S : Site) (u : U ⟶ X) (M : Ab) :
    (const S X M).pull u = const S U M := rfl

lemma fromConst_pt {G : Sh S X} (f : ∀ p, M →+ G.pt p)
    (h : ∀ m, G.Global (fun p => f p m)) (p) :
    (fromConst f h).pt p = f p := rfl

lemma constMap_pt (S : Site) (X : Spc) (f : M →+ N) (p) :
    (constMap S X f).pt p = f := rfl

end Sh

/-- Small groups lifted to Type 1. -/
abbrev Ab.ul (M : Type) [AddCommGroup M] : Ab := Ab.of (ULift M)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
