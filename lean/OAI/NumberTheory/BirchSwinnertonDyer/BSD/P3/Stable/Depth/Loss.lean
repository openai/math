module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thread.Guides
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Snip

/-!
# Uniform cost through an old-root arm
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {A B : Sample p}
variable {b : Base ι G} {T : Depth p C} {R : Budget G}

open Filter

namespace Depth

/-- If both children projections have depth e, the parent value
already has depth d. -/
def Detects (T : Depth p C) (c : BinaryCut ι G) (h : c.Within p) (e d : ℝ) : Prop :=
  (T.J ⟨_, h.left⟩ e).pull (T.L.map (homOfLE c.toLeft)) ⊓
    (T.J ⟨_, h.right⟩ e).pull (T.L.map (homOfLE c.toRight)) ≤ T.J ⟨_, h.parent⟩ d

/-- Assumptions on the cost of root change and of reassembly across splits. -/
structure Loss (T : Depth p C) (R : Budget G) (b : Base ι G) : Prop where
  hab : Habitat b p
  cover ⦃A B : Subtype p⦄ (f : A ⟶ B) {e d : ℝ} : R.Covers A.val B.val e d →
    MapsTo (T.L.map f) (T.J A e) (T.J B d)
  detects (v : Snip) (A : Subtype p) (i) (leaf : A.val.Leaf i) (d : ℝ) :
    ∃ e : ℝ, ∀ B : Subtype p, ∀ l : B.val.Leaf i, B.val.wind i = A.val.wind i →
      ∀ h, T.Detects (v.cut B.val l) h e d

/-- Anchor and incoming root i. Can take any receiver with
same root as anchor, keeping the i window.
The guide only subdivides this arm. -/
def Paid (T : Depth p C) (η : ℝ) (a : Subtype p) (i : ι) (e d : ℝ) : Prop :=
  ∀ (B : Subtype p), B.val.root = a.val.root → B.val.wind i = a.val.wind i →
  ∀ (t : Thread p) (_g : Thread.Guides η t (.const 0 B)), t.root = i →
  ∀ (s : t.Sends B.val) (r : Reading T.L t),
    MapsTo (r.proj B s) (T.net r e) (T.J B d)

lemma paid_same {η : ℝ} (pos : 0 < η) (a : Subtype p) (d : ℝ) :
    ∀ e : ℝ, d ≤ e → T.Paid η a a.val.root e d := by
  intro e le B rt _ t g root s r
  have eq := root.trans rt.symm
  obtain ⟨k,f⟩ := g.direct eq pos 0
  rw [← r.π_map k (B:=B) (homOfLE f)]
  exact (T.maps_π r e k).comp <|
    (T.same _ _ ((t.piece_root k).trans eq)).mono_right
      (T.anti _ (WithTop.coe_le_coe.mpr le))

private lemma narrow {η : ℝ} {t : Thread p} {B : Subtype p}
    (g : Thread.Guides η t (.const 0 B)) (leaf : B.val.Leaf t.root)
    (short : ShortWind η (B.val.wind t.root)) : ∃ k, t.piece k ≤ B := by
  obtain ⟨u,v,l,h⟩ := short
  obtain ⟨k,hk⟩ := g.covers 0 B.val.mask le_rfl (fun x hx y hy => by
    obtain ⟨x₁,x₂⟩ := h _ _ (Aster.wind_pos_of_mem hx leaf)
    obtain ⟨y₁,y₂⟩ := h _ _ (Aster.wind_pos_of_mem hy leaf)
    change |x.t t.root - x.t B.val.root - (y.t t.root - y.t B.val.root)| < η
    exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact ⟨k, (t.piece_face k).le.trans g.face,hk⟩

/-- The guide on one receiver persists to any same-root restriction. -/
private lemma descend {η : ℝ} {t : Thread p} {A B : Subtype p}
    (g : Thread.Guides η t (.const 0 A)) (le : A ≤ B) (root : A.val.root = B.val.root) :
    Thread.Guides η t (.const 0 B) where
  face := g.face.trans le.1
  covers _ S h f :=
    g.covers 0 S (h.trans le.2) (by
      rw [show (Thread.const 0 A).root = (Thread.const 0 B).root from root]
      exact f)

namespace Loss
variable (h : T.Loss R b)
include h

private lemma cross (a : Subtype p) (i : ι) (d : ℝ) :
    ∀ᶠ e in atTop, R.cross e d (a.val.wind i) := by
  obtain ⟨U,u,hu⟩ := ((eventually_ge_atTop 0).and
    (b.palette.eventually_bounded ((h.hab.valid _ a.property).2 i))).exists
  have fits (g) : Fits 0 U U (a.val.wind i g) :=
    ⟨fun t ht => by simpa using (hu g t ht).1,
      fun t => (le_or_gt _ 0).elim (fun n => n.trans u) (fun p => (hu g t p).2)⟩
  obtain ⟨e,high⟩ := R.high U U d
  exact (eventually_ge_atTop e).mono fun _ le => R.mono (high _ fits) le le_rfl

private lemma base {η : ℝ} (a : Subtype p) (i : ι) (leaf : a.val.Leaf i)
    (short : ShortWind η (a.val.wind i)) (d : ℝ) :
    ∀ᶠ e in atTop, T.Paid η a i e d := by
  filter_upwards [eventually_ge_atTop d, h.cross a i d] with e le c B rt eq t g root s r
  subst i
  rw [← eq] at short c
  have m : B.val.Leaf t.root := ⟨s.face t.root_mem, fun n => leaf.2 (n.trans rt)⟩
  obtain ⟨k,f⟩ := narrow g m short
  rw [← r.π_map k (homOfLE f)]
  exact (T.maps_π r e k).comp <| h.cover _ ⟨fun _ => le, fun _ => by rwa [t.piece_root]⟩

open Subobject

/-- Uniform cost, via subdivision on the old-root arm only. -/
private lemma leaf {η : ℝ} (pos : 0 < η) (i : ι) :
    ∀ a : Subtype p, a.val.Leaf i →
      ∀ d : ℝ, ∀ᶠ e in atTop, T.Paid η a i e d := by
  refine h.hab.one_leaf pos i _ ?_ (fun a s m => h.base a i m (s m))
  intro a leaf v wa l r _ _ d
  obtain ⟨q,detect⟩ := h.detects v a i leaf d
  filter_upwards [l leaf q,r leaf q] with e left right B rt eq t g root s read
  have m : B.val.Leaf i :=
    ⟨s.face (root ▸ t.root_mem), fun n => leaf.2 (n.trans rt)⟩
  have w := v.within h.hab B.property m
  refine MapsTo.mono_right ?_ (detect B m eq w)
  have wind (z : Veil) : (z.star B.val i).wind i = (z.star a.val i).wind i := by
    simp [Veil.star,eq]
  erw [MapsTo.inf_right_iff, ← MapsTo.comp_pull, ← MapsTo.comp_pull,
    Reading.proj_map, Reading.proj_map]
  exact ⟨left ⟨_,w.left⟩ rt (wind v.l) t (descend g (v.cut B.val m).toLeft rfl) root _ read,
    right ⟨_,w.right⟩ rt (wind v.r) t (descend g (v.cut B.val m).toRight rfl) root _ read⟩

lemma anchor {η : ℝ} (pos : 0 < η) (a : Subtype p) (d : ℝ) :
    ∀ᶠ e in atTop, ∀ i ∈ a.val.face, T.Paid η a i e d := by
  rw [eventually_all_finset]
  intro i mi
  obtain rfl|ne := eq_or_ne i a.val.root
  · exact (eventually_ge_atTop d).mono (paid_same pos a d)
  · exact h.leaf pos i a ⟨mi,ne⟩ d

end Loss

lemma Paid.map {η} {a b : Subtype p} {e d} (h : T.Paid η b a.val.root e d) (f : a ⟶ b) :
    MapsTo (T.L.map f) (T.J a e) (T.J b d) := by
  have le : a ≤ b := f.le
  let t := Thread.const 0 a
  let r := Reading.const T.L 0 a
  have g : Thread.Guides η t (.const 0 b) := .of_direct (fun _ => ⟨0,le⟩)
  refine (h b rfl rfl t g rfl ((Thread.const_sends ..).mpr le) r).mono_left ?_
  refine Subobject.MapsTo.id_iff.mp ((T.mapsTo_net r e).mpr (fun i => ?_))
  erw [Reading.const_π, Category.id_comp]
  exact .id _

lemma Paid.res {η} {t u : Thread p} (g : Thread.Guides η t u) (le : t ≤ u)
    {a} {e d} (h : T.Paid η a t.root e d)
    (rt : u.root = a.val.root)
    (wind : ∀ i, (u.piece i).val.wind t.root = a.val.wind t.root)
    (r : Reading T.L t) (s : Reading T.L u) :
    MapsTo (r.res s le) (T.net r e) (T.net s d) := by
  refine (T.mapsTo_net s d).mpr (fun i => ?_)
  rw [Reading.res_π]
  refine h _ ((u.piece_root i).trans rt) (wind i) t
    ⟨g.face.trans (u.piece_face i).ge, fun _ S l f => g.covers i S l ?_⟩ rfl _ r
  rw [← u.piece_root i]
  exact f

end Depth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
