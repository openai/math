module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre

/-! # Subsheaves and quotients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

namespace Sh

variable {S : Site} {X U : Spc}

/-- A subsheaf, given by open membership on sections. -/
@[ext]
structure Subsheaf (F : Sh S X) where
  pt (p) : AddSubgroup (F.pt p)
  loc {U : Spc} {u : U ⟶ X} {s} : F.Mem u s →
    ∀ p, s p ∈ pt (Pt.map p u) →
      p.Near (fun f => ∀ q, s (Pt.map q f) ∈ pt ((q.map f).map u))

variable {F G : Sh S X} {u : U ⟶ X}

namespace Subsheaf

variable (M : Subsheaf F)

@[instance_reducible]
def pull (u : U ⟶ X) : Subsheaf (F.pull u) where
  pt p := M.pt (p.map u)
  loc := M.loc

@[instance_reducible]
def obj : Sh S X where
  pt p := Ab.of (M.pt p)
  Mem v s := F.Mem v (fun p => (s p).1)
  laws.zero_mem v := F.zero_mem v
  laws.sub_mem := F.sub_mem
  laws.mem_pull := F.mem_pull
  laws.mem_local {U v} s := F.mem_local (u := v) (fun p => (s p).1)
  laws.zero_local h p e :=
    (F.zero_local h p (congrArg Subtype.val e)).mono fun _ h q => Subtype.ext (h q)
  laws.repr_pull v P h := by
    suffices ∀ p x hx, P p ⟨x,hx⟩ from fun p x => this p x.1 x.2
    refine F.repr_pull v _ ?_
    intro V g hg s hs q hq
    obtain ⟨_, f,hf,k,r,rfl⟩ := M.loc hs q hq
    exact h (f ≫ g) (S.comp hf hg) (fun _ => ⟨_, k _⟩) (F.mem_pull hs f) r

def ι : M.obj.Hom F where
  pt p := (M.pt p).subtype
  mem h := h

lemma injective : M.ι.Injective := fun _ => Subtype.val_injective

@[instance_reducible]
def quotPre : Pre S X where
  pt p := Ab.of (F.pt p ⧸ M.pt p)
  rule := fun _ v s => ∃ t, F.Mem v t ∧ ∀ p, (t p : _ ⧸ M.pt _) = s p
  stable := by
    rintro _ _ _ _ ⟨t,ht,e⟩ f
    exact ⟨_, F.mem_pull ht f, fun p => e (p.map f)⟩
  zero v := ⟨_, F.zero_mem _, fun _ => rfl⟩
  sub := by
    rintro _ _ _ _ ⟨_,h,e⟩ ⟨_,h',e'⟩
    exact ⟨_, F.sub_mem h h', fun p => congrArg₂ (· - ·) (e p) (e' p)⟩
  detect := by
    rintro _ _ _ ⟨_,h,k⟩ p e
    refine (M.loc h p ((QuotientAddGroup.eq_zero_iff _).mp ((k p).trans e))).mono fun f hf q => ?_
    exact (k _).symm.trans ((QuotientAddGroup.eq_zero_iff _).mpr (hf q))
  gen := by
    intro p x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (M.pt p) x
    induction p,y using F.induction_pt with
    | _ v hv s hs q =>
      refine Rule.Reach.mk (A := fun p => _ ⧸ M.pt p) (s := fun q => ↑(s q)) hv ?_ q
      exact ⟨s,hs,fun _ => rfl⟩

@[instance_reducible]
def quot : Sh S X := M.quotPre.sheaf

def π : F.Hom M.quot where
  pt _ := QuotientAddGroup.mk' _
  mem h := M.quotPre.mem ⟨_, h, fun _ => rfl⟩

lemma surjective : M.π.Surjective := fun _ => QuotientAddGroup.mk'_surjective _

lemma ses : SES M.ι M.π := by
  intro p
  refine ⟨M.injective p, ?_, M.surjective p⟩
  intro x
  constructor
  · intro h; exact ⟨⟨x, (QuotientAddGroup.eq_zero_iff _).mp h⟩, rfl⟩
  · rintro ⟨y,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr y.property

def lift (f : G.Hom F) (h : ∀ p x, f.pt p x ∈ M.pt p) : G.Hom M.obj where
  pt p := (f.pt p).codRestrict (M.pt p) (h p)
  mem h := f.mem h

instance : LE F.Subsheaf := ⟨fun M N => ∀ p, M.pt p ≤ N.pt p⟩

instance : PartialOrder F.Subsheaf where
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k p := (h p).trans (k p)
  le_antisymm _ _ h k := Subsheaf.ext (funext fun p => le_antisymm (h p) (k p))

def comap (f : G.Hom F) : G.Subsheaf where
  pt p := (M.pt p).comap (f.pt p)
  loc h := M.loc (f.mem h)

instance : Bot F.Subsheaf := ⟨⟨fun _ => ⊥, F.zero_local⟩⟩

instance : Top F.Subsheaf := ⟨⟨fun _ => ⊤, fun _ _ _ => Pt.Near.id fun _ => trivial⟩⟩

instance : Min F.Subsheaf := ⟨fun M N => {
  pt p := M.pt p ⊓ N.pt p
  loc {_ u s} h p e := by
    refine ((M.loc h p e.1).and (N.loc h p e.2) ?_ ?_).mono fun f k q => ⟨k.1 q, k.2 q⟩
    all_goals exact fun _ h g q => h (q.map g)
}⟩

end Subsheaf

namespace Hom
variable (f : F.Hom G)

def ker : F.Subsheaf := (⊥ : G.Subsheaf).comap f

def range : G.Subsheaf where
  pt p := (f.pt p).range
  loc h p hp := by
    refine (f.lift_near h p hp).mono ?_
    rintro _ g ⟨t, _, e⟩ q
    exact ⟨_, e q⟩

def factor : F.Hom f.range.obj := f.range.lift f (fun _ x => ⟨x,rfl⟩)

lemma factor_surjective : f.factor.Surjective := by
  rintro p ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

lemma ses_factor : SES f.ker.ι f.factor := by
  intro p
  refine ⟨f.ker.injective p, ?_, f.factor_surjective p⟩
  intro x
  constructor
  · intro h
    exact ⟨⟨_, congrArg Subtype.val h⟩, rfl⟩
  · rintro ⟨⟨x,h⟩, rfl⟩
    exact Subtype.ext h

end Hom

/-- If every pointwise member can be realized by a section consisting entirely
of members, the subgroups define a subsheaf. -/
def subOf (M : ∀ p, AddSubgroup (F.pt p))
    (gen : ∀ P : ∀ p, F.pt p → Prop,
      (∀ {V} (v : V ⟶ X), S.Chart v → ∀ s, F.Mem v s →
        (∀ q, s q ∈ M (q.map v)) → ∀ q, P (q.map v) (s q)) →
      ∀ p x, x ∈ M p → P p x) :
    F.Subsheaf where
  pt := M
  loc {U u s} h p hp := by
    let P : Rule (fun p => F.pt p) := fun _ u s => F.Mem u s ∧ ∀ q, s q ∈ M (q.map u)
    have st : P.Stable := fun _ _ h f => ⟨F.mem_pull h.1 f, fun q => h.2 (q.map f)⟩
    have r : P.Reach (p.map u) (s p) :=
      gen P.Reach (fun _ hv _ hs k q => .mk hv ⟨hs,k⟩ q) _ _ hp
    exact (F.near_of_reach P st (fun _ _ h => h.1) h p r).mono fun _ h => h.2

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
