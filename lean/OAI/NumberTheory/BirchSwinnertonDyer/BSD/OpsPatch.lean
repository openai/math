module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenPull

/-!
# Patching represented lifts

Represented rigs in the sensed lifting problem satisfy descent for
finite partitions. We give the formulation needed here: build a rig
by gluing, glue a lifting, glue sections/retractions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory P2 Log

variable {α : Type} {κ : Type*}

/-- Inclusion of a fiber. -/
abbrev fiberIn (t : α → κ) (k : κ) := Subtype.val (p := fun i => t i = k)

namespace Log.VP

variable {A : Type*} [Ring A] {L : Plot A} {b : Budget α} {S : α → Subring A}
variable [Finite κ] (t : α → κ)

/-- Arrow gluing. -/
lemma patch_maps {X Y : VP L b S}
    (g : ∀ k, (reindex (fiberIn t k)).obj X ⟶ (reindex (fiberIn t k)).obj Y) :
    ∃ f : X ⟶ Y, ∀ k, (reindex (fiberIn t k)).map f = g k := by
  let f i : X.raw i ⟶ Y.raw i := (g _).raw ⟨i,rfl⟩
  have e (k) : (fun i : {i // t i = k} => f i) = (g k).raw := by
    ext1 i
    rcases i with ⟨i,rfl⟩
    rfl
  have good : X.Good Y f := by
    apply Good.cover (fun k => {i | t i = k}) (fun _ => ⟨_,rfl⟩)
    intro k
    erw [e k]
    exact (g k).good
  exact ⟨⟨f,fun i => (g _).over ⟨i,rfl⟩,good⟩, fun k => Hom.ext (congrFun (e k))⟩

namespace Patch

private abbrev Panel (A : Type*) [Ring A] := Σ X : Raw A, Presentation X

private def pm (p : α → Panel A) :=
  present (fun i => (p i).2) (fun i => (p i).2) (fun _ => 𝟙 _)

private structure OK (L : Plot A) (b : Budget α) (S : α → Subring A)
    (p : α → Panel A) : Prop where
  over (i) : (p i).2.over (S i)
  good : L.Good b (pm p)

private def make {p : α → Panel A} (h : OK L b S p) : VP L b S :=
  ofPresentation _ _ h.over h.good

private lemma exists_iso (X : VP L b S) :
    ∃ p, ∃ h : OK L b S p, Nonempty (make h ≅ X) := by
  obtain ⟨p,hp⟩ := X.has
  have h : OK L b S (fun i => ⟨_,p i⟩) :=
    ⟨X.supported hp, X.compare hp hp⟩
  have hp' : (make h).Licensed p := rfl
  refine ⟨_,h,⟨?_⟩⟩
  exact
   { hom := ⟨fun _ => 𝟙 _, fun i => (X.over i).id, Good.test hp' hp h.good⟩
     inv := ⟨fun _ => 𝟙 _, fun i => (X.over i).id, Good.test hp hp' h.good⟩
     hom_inv_id := Hom.ext fun i => Category.id_comp (𝟙 (X.raw i))
     inv_hom_id := Hom.ext fun i => Category.id_comp (𝟙 (X.raw i)) }


private lemma make_reindex {p : α → Panel A} (h : OK L b S p)
    {β : Type} (r : β → α) {q} (hq : OK L (b.comp r) (S ∘ r) q)
    (e : p ∘ r = q) :
    (reindex r).obj (make h) = make hq := by
  subst q
  rfl

end Patch
open Patch

lemma patch_objs (Y : ∀ k, VP L (b.comp (fiberIn t k)) (S ∘ fiberIn t k)) :
    ∃ X : VP L b S, ∀ k, Nonempty ((reindex (fiberIn t k)).obj X ≅ Y k) := by
  choose p hp e using fun k => Patch.exists_iso (Y k)
  let q i := p (t i) ⟨i,rfl⟩
  have eq (k) : q ∘ fiberIn t k = p k := by
    ext1 i
    rcases i with ⟨i,rfl⟩
    rfl
  have h : Patch.OK L b S q := by
    refine ⟨fun i => (hp (t i)).over ⟨i,rfl⟩, ?_⟩
    apply Plot.Good.cover (fun k => {i | t i = k}) (fun _ => ⟨_,rfl⟩)
    intro k
    have := (hp k).good
    rw [← eq] at this
    exact this
  refine ⟨make h, fun k => ?_⟩
  rw [make_reindex h _ (hp k) (eq k)]
  exact e k

end Log.VP

namespace Log.VP

variable {A : Type*} [Ring A] {L : Plot A} {b : Budget α} {S : α → Subring A}
variable [Finite κ] (t : α → κ)

lemma patch_maps_reps {X Y : Obj (VP L b S)}
    (hx : (reps _).essImage X) (hy : (reps _).essImage Y)
    (g : ∀ k, (Obj.change (reindex (fiberIn t k))).obj X ⟶
      (Obj.change (reindex (fiberIn t k))).obj Y) :
    ∃ f : X ⟶ Y, ∀ k, (Obj.change (reindex (fiberIn t k))).map f = g k := by
  obtain ⟨x,⟨e⟩⟩ := hx
  obtain ⟨y,⟨a⟩⟩ := hy
  let R (k) := reindex (L := L) (b := b) (S := S) (fiberIn t k)
  let F (k) := Obj.change (R k)
  have h (k) : ∃ f : (R k).obj x ⟶ (R k).obj y, (reps _).map f =
      (F k).map e.hom ≫ g k ≫ (F k).map a.inv :=
    (reps _).map_surjective _
  choose f hf using h
  obtain ⟨f',hf'⟩ := patch_maps t f
  refine ⟨e.inv ≫ (reps _).map f' ≫ a.hom, fun k => ?_⟩
  have hm : (F k).map ((reps _).map f') = (F k).map e.hom ≫ g k ≫ (F k).map a.inv :=
    (congrArg (reps _).map (hf' k)).trans (hf k)
  change (F k).map _ = _
  rw [Functor.map_comp, Functor.map_comp, hm]
  simp [F, R]

end Log.VP


namespace P4
variable {I : Type} {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}

namespace Seen
variable {X Y : Seen R b B}

abbrev reindex {β : Type} (r : β → α) :
    Seen R b B ⥤ Seen R (b.comp r) (fun i => B (r i)) :=
  pull (b.comp r) r

abbrev slice (t : α → κ) (k) :
    Seen R b B ⥤ Seen R (b.comp (fiberIn t k)) (B ∘ fiberIn t k) :=
  reindex (fiberIn t k)

variable (t : α → κ)

lemma patch_ext {f g : X ⟶ Y} (h : ∀ k, (slice t k).map f = (slice t k).map g) : f = g :=
  funext fun s => congrFun (h (t s.i)) (s.atIndex ⟨s.i,rfl⟩)

lemma patch_maps (g : ∀ k, (slice t k).obj X ⟶ (slice t k).obj Y) :
    ∃ f : X ⟶ Y, ∀ k, (slice t k).map f = g k := by
  refine ⟨fun s => g (t s.i) (s.atIndex ⟨s.i,rfl⟩), fun k => ?_⟩
  funext s
  rcases s with ⟨⟨i,rfl⟩,p,n⟩
  rfl


lemma patch_isos (e : ∀ k, (slice t k).obj X ≅ (slice t k).obj Y) :
    ∃ f : X ≅ Y, ∀ k, (slice t k).mapIso f = e k := by
  obtain ⟨f,hf⟩ := patch_maps t (fun k => (e k).hom)
  obtain ⟨g,hg⟩ := patch_maps t (fun k => (e k).inv)
  refine ⟨⟨f, g, patch_ext t (fun k => ?_), patch_ext t (fun k => ?_)⟩,
    fun k => Iso.ext (hf k)⟩ <;> simp [hf, hg]

end Seen

namespace Rig

variable {X Y : Seen R b B} {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}

abbrev reindex (u : Rig (saw R b B) X) {β : Type} (r : β → α) :
    Rig (saw R (b.comp r) (fun i => B (r i))) ((Seen.reindex r).obj X) :=
  u.pull r .rfl

abbrev slice (u : Rig (saw R b B) X) (t : α → κ) (k) :=
  u.reindex (fiberIn t k)

variable [Finite κ]

section
variable (t : α → κ)


/-- Gluing represented models from a finite partition. -/
lemma patch (W : ∀ k, Rig (saw R (b.comp (fiberIn t k)) (B ∘ fiberIn t k))
      ((Seen.slice t k).obj X))
    (hw : ∀ k, (W k).Represented) :
    ∃ u : Rig (saw R b B) X, u.Represented ∧ ∀ k, (u.slice t k).LIso (W k) (.refl _) := by
  choose x hx using hw
  obtain ⟨y,hy⟩ := VP.patch_objs (S := fun i => R.live (B i).s) t x
  let F (k) := saw R (b.comp (fiberIn t k)) (B ∘ fiberIn t k)
  let G (k) := Obj.change (House.pull (R := R) (b := b) B (fiberIn t k) .rfl)
  let e (k) : (G k).obj ((reps _).obj y) ≅ (W k).rep :=
    (reps _).mapIso (hy k).some ≪≫ (hx k).some
  obtain ⟨a,ha⟩ := Seen.patch_isos t (X := (saw R b B).obj ((reps _).obj y)) (Y := X)
    (fun k => (F k).mapIso (e k) ≪≫ (W k).iso)
  refine ⟨⟨_,a⟩, ⟨_, ⟨Iso.refl _⟩⟩, fun k => LIso.of_iso (e k) ?_⟩
  rw [ap_eq_iff, Iso.refl_hom, Category.comp_id]
  exact congrArg Iso.hom (ha k).symm


variable (hu : u.Represented) (hv : v.Represented) {f : X ⟶ Y}
include hu hv

lemma lift_patch (hf : ∀ k, (u.slice t k).Lift (v.slice t k) ((Seen.slice t k).map f)) :
    u.Lift v f := by
  choose g hg using hf
  obtain ⟨a,ha⟩ := VP.patch_maps_reps t hu hv g
  refine ⟨a,Seen.patch_ext t (fun k => ?_)⟩
  refine (Rig.ap_pull (u := u) (v := v) (fiberIn t k) .rfl a).symm.trans ?_
  exact (congrArg ((u.slice t k).ap (v.slice t k)) (ha k)).trans (hg k)

lemma lsm_patch (hf : ∀ k, (u.slice t k).LSM (v.slice t k) ((Seen.slice t k).map f)) :
    u.LSM v f := by
  choose g hg he using fun k => (hf k).exists_ret
  obtain ⟨a,ha⟩ := Seen.patch_maps t g
  refine ⟨lift_patch t hu hv (fun k => (hf k).lift), a,
    lift_patch t hv hu (fun k => (hg k).congr (ha k).symm), Seen.patch_ext t (fun k => ?_)⟩
  rw [Functor.map_comp, ha, (Seen.slice t k).map_id]
  exact he k

lemma lse_patch (hf : ∀ k, (u.slice t k).LSE (v.slice t k) ((Seen.slice t k).map f)) :
    u.LSE v f := by
  choose g hg he using fun k => (hf k).exists_sec
  obtain ⟨a,ha⟩ := Seen.patch_maps t g
  refine ⟨lift_patch t hu hv (fun k => (hf k).lift), a,
    lift_patch t hv hu (fun k => (hg k).congr (ha k).symm), Seen.patch_ext t (fun k => ?_)⟩
  rw [Functor.map_comp, ha, (Seen.slice t k).map_id]
  exact he k

end


section

variable (hu : u.Represented) (hv : v.Represented) {f : X ⟶ Y}
variable (A : κ → Set α) (hc : ∀ i, ∃ k, i ∈ A k)

variable {β γ : Type} {r : β → α}

lemma lift_reindex_comp
    (hf : (u.reindex r).Lift (v.reindex r) ((Seen.reindex r).map f))
    (s : γ → β) {rs : γ → α} (e : r ∘ s = rs) :
    (u.reindex rs).Lift (v.reindex rs) ((Seen.reindex rs).map f) := by
  subst rs
  unfold reindex
  rw [pull_comp (d := b.comp (r ∘ s)) u r .rfl s .rfl,
    pull_comp (d := b.comp (r ∘ s)) v r .rfl s .rfl]
  exact hf.pull s .rfl

lemma lsm_reindex_comp
    (hf : (u.reindex r).LSM (v.reindex r) ((Seen.reindex r).map f))
    (s : γ → β) {rs : γ → α} (e : r ∘ s = rs) :
    (u.reindex rs).LSM (v.reindex rs) ((Seen.reindex rs).map f) := by
  subst rs
  unfold reindex
  rw [pull_comp (d := b.comp (r ∘ s)) u r .rfl s .rfl,
    pull_comp (d := b.comp (r ∘ s)) v r .rfl s .rfl]
  exact hf.pull s .rfl

lemma lse_reindex_comp
    (hf : (u.reindex r).LSE (v.reindex r) ((Seen.reindex r).map f))
    (s : γ → β) {rs : γ → α} (e : r ∘ s = rs) :
    (u.reindex rs).LSE (v.reindex rs) ((Seen.reindex rs).map f) := by
  subst rs
  unfold reindex
  rw [pull_comp (d := b.comp (r ∘ s)) u r .rfl s .rfl,
    pull_comp (d := b.comp (r ∘ s)) v r .rfl s .rfl]
  exact hf.pull s .rfl

include hu hv hc

lemma lift_cover
    (hf : ∀ k, (u.reindex (Subtype.val : A k → α)).Lift (v.reindex Subtype.val)
      ((Seen.reindex Subtype.val).map f)) : u.Lift v f := by
  choose t ht using hc
  refine lift_patch t hu hv fun k => ?_
  exact lift_reindex_comp (hf k)
    (fun i : {i // t i = k} => ⟨i.val, by simpa [i.property] using ht i.val⟩) rfl

lemma lsm_cover
    (hf : ∀ k, (u.reindex (Subtype.val : A k → α)).LSM (v.reindex Subtype.val)
      ((Seen.reindex Subtype.val).map f)) : u.LSM v f := by
  choose t ht using hc
  refine lsm_patch t hu hv fun k => ?_
  exact lsm_reindex_comp (hf k)
    (fun i : {i // t i = k} => ⟨i.val, by simpa [i.property] using ht i.val⟩) rfl

lemma lse_cover
    (hf : ∀ k, (u.reindex (Subtype.val : A k → α)).LSE (v.reindex Subtype.val)
      ((Seen.reindex Subtype.val).map f)) : u.LSE v f := by
  choose t ht using hc
  refine lse_patch t hu hv fun k => ?_
  exact lse_reindex_comp (hf k)
    (fun i : {i // t i = k} => ⟨i.val, by simpa [i.property] using ht i.val⟩) rfl

lemma lIso_cover {e : X ≅ Y}
    (he : ∀ k, (u.reindex (Subtype.val : A k → α)).LIso (v.reindex Subtype.val)
      ((Seen.reindex Subtype.val).mapIso e)) : u.LIso v e :=
  ⟨lift_cover hu hv A hc (fun k => (he k).hom), lift_cover hv hu A hc (fun k => (he k).inv)⟩

end
end Rig

end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
