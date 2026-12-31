module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-! # Maximal part of a sheaf supported on a set -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory Site

variable {S : Site} {X : Spc}

private lemma reach_sub {A : S.Pt X → Ab}
    (P : Rule (fun p => A p)) (h : P.Stable)
    (sub : ∀ {U} (u : U ⟶ X) s t, P u s → P u t → P u (fun p => s p - t p)) :
    ∀ p x, P.Reach p x → ∀ y, P.Reach p y → P.Reach p (x-y) := by
  rintro _ _ ⟨hu,hx,r⟩ y hy
  rename_i U u s
  suffices ∀ r y, (P.pull u).Reach r y → P.Reach (r.map u) (s r - y) from
    this _ _ (P.pull_reach u h r y hy)
  rintro _ _ ⟨hv,hy,r⟩
  rename_i V v t
  exact .mk (P := P) (S.comp hv hu) (sub (v ≫ u) _ t (h _ hx v) hy) r

variable (F : Sh S X) (C : Set (S.Pt X))

private def partialRule : Rule (fun p => F.pt p) :=
  fun _ u s => F.Mem u s ∧ ∀ p, p.map u ∉ C → s p = 0

private lemma stable : (partialRule F C).Stable :=
  fun _ _ h f => ⟨F.mem_pull h.1 f, fun p => h.2 (p.map f)⟩

private def reached (p) : AddSubgroup (F.pt p) :=
  let P := partialRule F C
  have z : P.Reach p 0 := Rule.Reach.mk (P := P) (s := fun _ => 0) (S.id _) ⟨F.zero_mem _, fun _ _ => rfl⟩ p
  have s := reach_sub P (stable F C) (fun _ s t hs ht =>
    ⟨F.sub_mem hs.1 ht.1, fun p h => by dsimp; rw [hs.2 p h, ht.2 p h,sub_self]⟩) p
  have n (x) (h : P.Reach p x) : P.Reach p (-x) := zero_sub x ▸ s _ z x h
  { carrier := P.Reach p
    zero_mem' := z
    neg_mem' := n _
    add_mem' := fun {x y} hx hy => sub_neg_eq_add x y ▸ s _ hx _ (n y hy) }

public noncomputable def part : F.Subsheaf :=
  subOf (reached F C) (by
    rintro Q h _ _ ⟨hu,hs,r⟩
    exact h _ hu _ hs.1 (fun p => Rule.Reach.mk (P := partialRule F C) hu hs p) r)

public lemma part_mem {U} {u : U ⟶ X} (hu : S.Chart u) {s}
    (hs : F.Mem u s) (supp : ∀ p, p.map u ∉ C → s p = 0) (p) :
    s p ∈ (F.part C).pt (p.map u) :=
  Rule.Reach.mk (P := partialRule F C) hu ⟨hs,supp⟩ p

public lemma part_zero : ∀ p x, x ∈ (F.part C).pt p → p ∉ C → x = 0 := by
  rintro _ _ ⟨_,hs,p⟩
  exact hs.2 p

public lemma part_subsingleton (p) (hp : p ∉ C) :
    Subsingleton ((F.part C).obj.pt p) :=
  ⟨fun x y => Subtype.ext ((F.part_zero _ _ _ x.prop hp).trans
    (F.part_zero _ _ _ y.prop hp).symm)⟩

public lemma part_maximal {G : Sh S X} (f : G.Hom F)
    (h : ∀ p, p ∉ C → Subsingleton (G.pt p)) :
    ∀ p x, f.pt p x ∈ (F.part C).pt p :=
  G.induction_pt _ fun _ hu _ hs p =>
    F.part_mem C hu (f.mem hs) (fun _ hq =>
      (congrArg (f.pt _) ((h _ hq).allEq _ 0)).trans (map_zero _)) p

public lemma part_mono {D} (le : C ⊆ D) : F.part C ≤ F.part D :=
  fun p x h => F.part_maximal D (F.part C).ι
    (fun _ hp => F.part_subsingleton C _ (fun hc => hp (le hc))) p ⟨x,h⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
