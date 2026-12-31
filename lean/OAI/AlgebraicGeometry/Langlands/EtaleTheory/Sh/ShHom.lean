module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Near

/-! # Morphisms on sheaves -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

namespace Sh

variable {S : Site} {X Y : Spc} {u : Y ⟶ X}
variable {F G H : Sh S X}

/-- To define a morphism it's enough to check it acts on sections on the
small site. -/
def mkHom (f : ∀ p, F.pt p →+ G.pt p)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u → ∀ s, F.Mem u s →
      G.Mem u (fun p => f _ (s p))) : F.Hom G where
  pt := f
  mem {Y u s} hs := by
    let P : Rule (fun p => F.pt p) := fun _ v s => G.Mem v (fun p => f _ (s p))
    have hp : P.Stable := fun _ _ hm g => G.mem_pull hm g
    apply G.mem_local
    exact F.near_of_chart P hp h hs

namespace Hom

/-- A section is locally in the image iff stalkwise so. -/
lemma lift_near (f : F.Hom G) {s} (h : G.Mem u s) (p : S.Pt Y)
    (hp : s p ∈ Set.range (f.pt (p.map u))) :
    p.Near (fun g => ∃ t, F.Mem (g ≫ u) t ∧ ∀ q, f.pt _ (t q) = s (q.map g)) := by
  let P : Rule (fun p => G.pt p) := fun _ v s => ∃ t, F.Mem v t ∧ ∀ q, f.pt _ (t q) = s q
  have stable : P.Stable := by
    rintro _ _ _ _ ⟨t,ht,e⟩ g
    exact ⟨_, F.mem_pull ht g, fun q => e (q.map g)⟩
  have r : ∀ p x, P.Reach p (f.pt p x) :=
    F.induction_pt _ fun v hv t ht q =>
      .mk (P := P) hv (s := fun p => f.pt (p.map v) (t p)) ⟨_, ht, fun _ => rfl⟩ q
  obtain ⟨x,e⟩ := hp
  refine G.near_of_reach P stable ?_ h p (e ▸ r _ x)
  rintro _ _ _ ⟨_,ht,e⟩
  exact funext e ▸ f.mem ht

variable {f : F.Hom G}

lemma Injective.mem (hf : f.Injective) {s} (h : G.Mem u (fun p => f.pt _ (s p))) :
    F.Mem u s := by
  apply F.mem_local
  intro p
  refine (f.lift_near h p ⟨_,rfl⟩).mono ?_
  rintro _ _ ⟨t,ht,e⟩
  exact funext (fun q => hf _ (e q)) ▸ ht

/-- Factor through an injection if possible pointwise. -/
lemma Injective.lift (hf : f.Injective) (g : H.Hom G)
    (h : ∀ p x, g.pt p x ∈ Set.range (f.pt p)) :
    ∃ i : H.Hom F, f.comp i = g := by
  choose i e using h
  refine ⟨⟨fun p => ⟨⟨i p, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply hf p; rw [e, map_zero, map_zero]
  · change ∀ _ _, i p _ = _
    intro x y
    apply hf p; rw [e, map_add, map_add, e, e]
  · intro U u s hs
    apply hf.mem
    change G.Mem u (fun p => f.pt _ (i _ (s p)))
    simpa only [e] using g.mem hs
  · ext; exact e _ _

lemma Surjective.check (hf : f.Surjective) (g : ∀ p, G.pt p → H.pt p)
    (h : ∀ {U} (u : U ⟶ X) (s), F.Mem u s →
      H.Mem u (fun p => g _ (f.pt _ (s p))))
    {t} (ht : G.Mem u t) :
    H.Mem u (fun p => g _ (t p)) := by
  apply H.mem_local
  intro p
  refine (f.lift_near ht p (hf _ _)).mono ?_
  rintro _ v ⟨s,hs,e⟩
  exact (congrArg (H.Mem (v ≫ u)) (funext fun q => congrArg (g _) (e q))).mp (h _ _ hs)

lemma Surjective.desc (hf : f.Surjective) (g : F.Hom H)
    (h : ∀ p x, f.pt p x = 0 → g.pt p x = 0) :
    ∃ i : G.Hom H, i.comp f = g := by
  let i p := AddMonoidHom.liftOfRightInverse (f.pt p) _ (Function.rightInverse_surjInv (hf p))
    ⟨g.pt p, h p⟩
  have e p x : i p (f.pt p x) = g.pt p x := by simp [i]
  refine ⟨⟨i, ?_⟩, ?_⟩
  · intro U u t ht
    exact hf.check (H := H) (fun p => i p) (fun _ _ hs => by simpa only [e] using g.mem hs) ht
  · ext; exact e _ _

lemma Bijective.injective (hf : f.Bijective) : f.Injective := fun p => (hf p).1
lemma Bijective.surjective (hf : f.Bijective) : f.Surjective := fun p => (hf p).2

namespace Bijective
variable (hf : f.Bijective)

def symm (hf : f.Bijective) : G.Hom F where
  pt p := (AddEquiv.ofBijective (f.pt p) (hf p)).symm.toAddMonoidHom
  mem {U u s} h := by
    apply hf.injective.mem
    have e p := (AddEquiv.ofBijective (f.pt _) (hf _)).apply_symm_apply (s p)
    exact (congrArg (G.Mem u) (funext e)).mpr h

@[simp] lemma apply_symm_apply (p) (x) : f.pt p (hf.symm.pt p x) = x :=
  (AddEquiv.ofBijective (f.pt p) (hf p)).apply_symm_apply x

@[simp] lemma symm_apply_apply (p) (x) : hf.symm.pt p (f.pt p x) = x :=
  (AddEquiv.ofBijective (f.pt p) (hf p)).symm_apply_apply x

lemma bijective_symm : hf.symm.Bijective :=
  fun p => (AddEquiv.ofBijective (f.pt p) (hf p)).symm.bijective

include hf

lemma pull (u : Y ⟶ X) : (f.pull u).Bijective := fun p => hf (p.map u)

lemma comp {g : H.Hom F} (hg : g.Bijective) : (f.comp g).Bijective :=
  fun p => (hf p).comp (hg p)

lemma app (u : Y ⟶ X) : Function.Bijective (f.psh.app u) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨hf.symm.psh.app u, fun _ => Subtype.ext (funext fun _ => hf.symm_apply_apply _ _),
      fun _ => Subtype.ext (funext fun _ => hf.apply_symm_apply _ _)⟩

end Bijective
end Hom

def Iso (F G : Sh S X) : Prop := ∃ f : F.Hom G, f.Bijective

namespace Iso
@[refl]
lemma refl (F : Sh S X) : F.Iso F := ⟨F.id, fun _ => Function.bijective_id⟩
@[symm]
lemma symm (h : F.Iso G) : G.Iso F := by
  obtain ⟨_, hf⟩ := h
  exact ⟨_, hf.bijective_symm⟩

lemma trans (h : F.Iso G) (k : G.Iso H) : F.Iso H := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨_, hg⟩ := k
  exact ⟨_, hg.comp hf⟩

lemma pull (h : F.Iso G) (u : Y ⟶ X) : (F.pull u).Iso (G.pull u) := by
  obtain ⟨_, hf⟩ := h
  exact ⟨_, hf.pull u⟩

end Iso

/-- Transport along equality as a morphism. -/
def cast (e : F = G) : F.Hom G := by cases e; exact F.id

lemma bijective_cast (e : F = G) : (cast e).Bijective := by
  cases e; exact fun _ => Function.bijective_id

/-- Rebase along equality of maps. -/
def move (F : Sh S X) {v} (e : u = v) : (F.pull u).Hom (F.pull v) :=
  cast (congrArg F.pull e)

lemma bijective_move (F : Sh S X) {v} (e : u = v) : (F.move e).Bijective :=
  bijective_cast _

/-- Rebase along equality of points. -/
def transport (F : Sh S X) {p q} (e : p = q) : F.pt p →+ F.pt q :=
  Ab.cast (congrArg F.pt e)

lemma transport_transport (F : Sh S X) {p q r} (e : p = q) (e' : q = r) (x) :
    F.transport e' (F.transport e x) = F.transport (e.trans e') x := by
  cases e; cases e'; rfl

lemma transport_move (F : Sh S X) {v} (e : u = v) (q : S.Pt Y) (x) :
    F.transport (congrArg q.map e) x = (F.move e).pt q x := by
  cases e; rfl

lemma Hom.transport (f : F.Hom G) {p q} (e : p = q) (x) :
    G.transport e (f.pt p x) = f.pt q (F.transport e x) := by cases e; rfl

lemma Hom.move (f : F.Hom G) {v} (e : u = v) :
    (G.move e).comp (f.pull u) = (f.pull v).comp (F.move e) := by cases e; rfl

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
