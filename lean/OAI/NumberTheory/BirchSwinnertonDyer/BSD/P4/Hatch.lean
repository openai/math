module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Baskets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trace

/-!
# Marker detector test

Given a cover i : z→x↑ by narrow pieces, to test lifting of f : x→y,
suppose a marker read r : y→n detects a lifted inclusion j : w→y↑ of
narrow pieces, i.e. j≫r↑ is LSM. If i≫f↑ factors through j,
then (under batch conditions; rigs on x,y represented) it suffices to lift f≫r.

`Rig.Hatch` bundles the conditions common to source and target,
for comparing by a two-way test on isomorphisms.

`Loom` is an additive pointwise functor with an action on rigs. Such
functors (e.g. tensor a fixed spectator, or support growth) preserve
covers and marker data (given representation).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory

variable {α γ I J K : Type} {R : Realization} [R.World]
    {a : Budget α} {A : α → AxBlock ℝ I}

namespace Rig

variable (β : α → Type) [∀ s, Fintype (β s)]
    {x m y n : Seen R a A}
    {z w : Seen R (a.comp (Sigma.fst (β := β))) (fun j => A (Sigma.fst j))}

structure Hatch (X : Rig (saw R a A) x) (M : Rig (saw R a A) m)
    (p : x ⟶ m) (i : z ⟶ (Seen.reindex Sigma.fst).obj x) : Prop where
  rep : X.Represented
  marked : M.Represented
  lift : X.Lift M p
  witnesses : ∃ Z : Rig (saw ..) z,
    Cover (Seen.adj β) Z (X.reindex Sigma.fst) i ∧
    Z.LSM (M.reindex Sigma.fst) (i ≫ (Seen.reindex Sigma.fst).map p)

variable {β} [∀ s, DecidableEq (β s)]
    {X : Rig (saw R a A) x} {Y : Rig (saw R a A) y}
    {M : Rig (saw R a A) m} {N : Rig (saw R a A) n}
    {p : x ⟶ m} {q : y ⟶ n}
    {i : z ⟶ (Seen.reindex Sigma.fst).obj x}
    {j : w ⟶ (Seen.reindex Sigma.fst).obj y}
    (hb : a.Batch β)
include hb

lemma Cover.detect {Z : Rig (saw ..) z} {W : Rig (saw ..) w}
    (hx : X.Represented) (hy : Y.Represented)
    (hi : Cover (Seen.adj β) Z (X.reindex Sigma.fst) i)
    (hj : W.Lift (Y.reindex Sigma.fst) j)
    (det : W.LSM (N.reindex Sigma.fst) (j ≫ (Seen.reindex Sigma.fst).map q))
    {f : x ⟶ y} (hf : X.Lift N (f ≫ q))
    (h : ∃ g, i ≫ (Seen.reindex Sigma.fst).map f = g ≫ j) :
    X.Lift Y f := by
  obtain ⟨g,e⟩ := h
  apply hi.test (resums_batch hb hx hy)
  rw [e]
  refine (det.lift_of_comp ?_).comp hj
  rw [← Category.assoc, ← e, Category.assoc, ← Functor.map_comp]
  exact hi.lift.comp (hf.pull Sigma.fst .rfl)

lemma Hatch.test (hx : Hatch β X M p i) (hy : Hatch β Y N q j)
    {f : x ⟶ y} {k : m ⟶ n}
    (hk : M.Lift N k) (e : f ≫ q = p ≫ k)
    (h : ∃ g, i ≫ (Seen.reindex Sigma.fst).map f = g ≫ j) :
    X.Lift Y f :=
  let ⟨_,hi,_⟩ := hx.witnesses
  let ⟨_,hj,d⟩ := hy.witnesses
  hi.detect hb hx.rep hy.rep hj.lift d ((hx.lift.comp hk).congr e.symm) h

lemma Hatch.lIso (hx : Hatch β X M p i) (hy : Hatch β Y N q j)
    {f : x ≅ y} {k : m ≅ n}
    (hk : M.LIso N k) (e : f.hom ≫ q = p ≫ k.hom)
    (h : ∃ g : z ≅ w, i ≫ (Seen.reindex Sigma.fst).map f.hom = g.hom ≫ j) :
    X.LIso Y f := by
  obtain ⟨g,eg⟩ := h
  refine ⟨hx.test hb hy hk.hom e ⟨_,eg⟩, hy.test hb hx hk.inv ?_ ⟨g.inv,?_⟩⟩
  · rw [← cancel_mono k.hom, Category.assoc, ← e]; simp
  · rw [← cancel_epi g.hom, ← Category.assoc, ← eg]; simp [← Functor.map_comp]

end Rig

variable {b : Budget α} {B : α → AxBlock ℝ J}

namespace Lantern

abbrev Beam (R : Realization) [R.World] (a : Budget α) (A : α → AxBlock ℝ I)
    (b : Budget α) (B : α → AxBlock ℝ J) :=
  ∀ s, chamber R a A s ⥤ chamber R b B s

@[instance_reducible]
def Beam.top (l : Beam R a A b B) (r : γ → α) :
    Seen R (a.comp r) (fun j => A (r j)) ⥤ Seen R (b.comp r) (fun j => B (r j)) :=
  without_expected_type BundlePi.map
    (C := chamber R (a.comp r) (fun j => A (r j)))
    (C' := chamber R (b.comp r) (fun j => B (r j)))
    (fun s => l (r s.1,s.2))

abbrev Beam.bot (l : Beam R a A b B) : Seen R a A ⥤ Seen R b B := l.top id

set_option genSizeOf false in
set_option genInjectivity false in
structure Loom (R : Realization) [R.World] (a : Budget α) (A : α → AxBlock ℝ I)
    (b : Budget α) (B : α → AxBlock ℝ J) where
  beam : Beam R a A b B
  add : ∀ s, (beam s).Additive
  rig {γ : Type} (r : γ → α) {x} (X : Rig (saw R (a.comp r) (fun j => A (r j))) x) :
    Rig (saw R (b.comp r) (fun j => B (r j))) ((beam.top r).obj x)
  lift {γ : Type} (r : γ → α) {x y X Y} {f : x ⟶ y} :
    Rig.Lift X Y f → (rig r X).Lift (rig r Y) ((beam.top r).map f)
  act {x} (X : Rig (saw R a A) x) :
    Rig (saw R b B) (beam.bot.obj x)
  floor {x y X Y} {f : x ⟶ y} :
    Rig.Lift X Y f → (act X).Lift (act Y) (beam.bot.map f)
  rep {x} {X : Rig (saw R a A) x} : X.Represented → (act X).Represented
  compat {γ : Type} (r : γ → α) {x} {X : Rig (saw R a A) x} : X.Represented →
    ((act X).reindex r).LIso (rig r (X.reindex r)) (.refl _)


namespace Loom

variable (L : Loom R a A b B)

attribute [local instance] add

lemma lsm (r : γ → α) {x y} {X : Rig (saw R (a.comp r) (fun j => A (r j))) x}
    {Y : Rig (saw R (a.comp r) (fun j => A (r j))) y}
    {f} (h : X.LSM Y f) :
    (L.rig r X).LSM (L.rig r Y) ((L.beam.top r).map f) := by
  obtain ⟨_,g,hg,e⟩ := h
  exact ⟨L.lift r (by assumption), _, L.lift r hg, by rw [← Functor.map_comp,e]; simp⟩


variable {x : Seen R a A} {X : Rig (saw R a A) x}

abbrev tooth (r : γ → α)
    {z} (i : z ⟶ (Seen.reindex r).obj x) :
    (L.beam.top r).obj z ⟶ (Seen.reindex r).obj (L.beam.bot.obj x) :=
  without_expected_type (L.beam.top r).map i

lemma cover_aux (r : γ → α)
    {t u} {G : BatchAdj (Seen.reindex (R := R) (b := a) (B := A) r) t}
    {H : BatchAdj (Seen.reindex (R := R) (b := b) (B := B) r) u}
    (sum : ∀ k : (Seen.reindex r).obj x ⟶ (Seen.reindex r).obj x,
      L.beam.bot.map (G.sum k) =
        H.sum (Y := L.beam.bot.obj x) (Y' := L.beam.bot.obj x)
          (without_expected_type (L.beam.top r).map k))
    {z} {Z : Rig (saw R (a.comp r) (fun j => A (r j))) z}
    (hx : X.Represented) {i} (h : Rig.Cover G Z (X.reindex r) i) :
    Rig.Cover H (L.rig r Z) ((L.act X).reindex r) (L.tooth r i) := by
  obtain ⟨k,hk,e⟩ := h.section_
  refine ⟨(L.lift r h.lift).replace (Rig.lIso_refl _) (L.compat r hx).symm, _,
    (L.lift r hk).replace (L.compat r hx).symm (Rig.lIso_refl _), ?_⟩
  have p := sum (k ≫ i)
  erw [e, L.beam.bot.map_id, Functor.map_comp] at p
  exact p.symm

variable {β : α → Type} [∀ s, Fintype (β s)]
    {z : Seen R (a.comp (Sigma.fst (β := β))) (fun j => A j.1)}
    {i : z ⟶ (Seen.reindex Sigma.fst).obj x}

lemma cover {Z : Rig (saw ..) z} (hx : X.Represented)
    (h : Rig.Cover (Seen.adj β) Z (X.reindex Sigma.fst) i) :
    Rig.Cover (Seen.adj β) (L.rig _ Z) ((L.act X).reindex Sigma.fst) (L.tooth _ i) := by
  refine L.cover_aux _ ?_ hx h
  intro k
  funext s
  rw [Seen.adj_sum]
  let t : Sonde R a A := s
  change (L.beam s).map ((Seen.adj β).sum k t) = _
  erw [Seen.adj_sum, Functor.map_sum]
  rfl

lemma hatch {m} {M : Rig (saw R a A) m} {p} (h : Rig.Hatch β X M p i) :
    Rig.Hatch β (L.act X) (L.act M) (L.beam.bot.map p) (L.tooth _ i) := by
  obtain ⟨_,c,d⟩ := h.witnesses
  refine ⟨L.rep h.rep, L.rep h.marked, L.floor h.lift, _, L.cover h.rep c, ?_⟩
  have e := L.lsm _ d
  rw [Functor.map_comp] at e
  exact e.replace (Rig.lIso_refl _) (L.compat (Sigma.fst (β := β)) h.marked).symm

lemma cover_pan {α ι : Type} {a b : Budget (α × ι)}
    {A : α × ι → AxBlock ℝ I} {B : α × ι → AxBlock ℝ J}
    (L : Loom R a A b B)
    {β : α → Type} [∀ s, Fintype (β s)]
    {x z} {X : Rig (saw R a A) x}
    {Z : Rig (saw R (a.comp (pan β ι)) (fun j => A (pan β ι j))) z}
    (hx : X.Represented) {i}
    (h : Rig.Cover (Seen.panAdj β) Z (X.reindex (pan β ι)) i) :
    Rig.Cover (Seen.panAdj β) (L.rig _ Z) ((L.act X).reindex (pan β ι)) (L.tooth _ i) := by
  refine L.cover_aux _ ?_ hx h
  intro k
  funext s
  rw [Seen.pan_sum]
  let t : Sonde R a A := s
  change (L.beam s).map ((Seen.panAdj β).sum k t) = _
  erw [Seen.pan_sum, Functor.map_sum]
  rfl

end Loom

section Tensor

variable {C : α → AxBlock ℝ K}
    (h : ∀ i, Forked (A i).s (B i).s (C i).s)

abbrev fork (r : γ → α) (j : γ) : Forked (A (r j)).s (B (r j)).s (C (r j)).s :=
  h (r j)

abbrev topTensor (r : γ → α) :=
  tensorSquare (R := R) (b := a.comp r) (B := fun j => A (r j))
    (C := fun j => B (r j)) (D := fun j => C (r j)) (fork h r)

def left {s} (S : Rig (saw R a A) s) (hs : S.Represented) :
    Loom R a B a C where
  beam t :=
    let u : Sonde R a C := t
    (u.tensor h).day.left (s (u.withBlock A))
  add t :=
    let u : Sonde R a C := t
    inferInstanceAs ((u.tensor h).day.left (s (u.withBlock A))).Additive
  rig r _ X := without_expected_type (S.reindex r).tensor (topTensor h r) X
  lift r := fun k => without_expected_type
    (S.reindex r).lift_id.tensor (topTensor h r) k
  act X := without_expected_type S.tensor (tensorSquare h) X
  floor := fun k => without_expected_type S.lift_id.tensor (tensorSquare h) k
  rep := fun k => without_expected_type hs.tensor (tensorSquare h) k
  compat r := fun k => without_expected_type Rig.lIso_tensor_pull h r .rfl hs k

abbrev beamTopTensor (r : γ → α) :=
  Seen.tensor (R := R) (b := a.comp r) (B := fun j => A (r j))
    (C := fun j => B (r j)) (D := fun j => C (r j)) (fork h r)

section
variable {s : Seen R a A} {S : Rig (saw R a A) s}
variable {x m : Seen R a B} {X : Rig (saw R a B) x} {M : Rig (saw R a B) m}

variable (s) in
def tileL (r : γ → α) {z} (i : z ⟶ (Seen.reindex r).obj x) :
    (beamTopTensor h r).obj ((Seen.reindex r).obj s) z ⟶
      (Seen.reindex r).obj ((Seen.tensor h).obj s x) :=
  without_expected_type (beamTopTensor h r).map (𝟙 ((Seen.reindex r).obj s)) i

lemma hatch_left {β : α → Type} [∀ j, Fintype (β j)]
    {z} {i : z ⟶ (Seen.reindex (Sigma.fst (β := β))).obj x} {p}
    (hs : S.Represented) (k : Rig.Hatch β X M p i) :
    Rig.Hatch β (S.tensor (tensorSquare h) X) (S.tensor (tensorSquare h) M)
      ((Seen.tensor h).map (𝟙 _) p) (tileL h s Sigma.fst i) :=
  without_expected_type (left h S hs).hatch k

end

def right {s} (S : Rig (saw R a B) s) (hs : S.Represented) :
    Loom R a A a C where
  beam t :=
    let u : Sonde R a C := t
    (u.tensor h).day.right (s (u.withBlock B))
  add t :=
    let u : Sonde R a C := t
    inferInstanceAs ((u.tensor h).day.right (s (u.withBlock B))).Additive
  rig r _ X := without_expected_type X.tensor (topTensor h r) (S.reindex r)
  lift r := fun k => without_expected_type
    k.tensor (topTensor h r) (S.reindex r).lift_id
  act X := without_expected_type X.tensor (tensorSquare h) S
  floor := fun k => without_expected_type k.tensor (tensorSquare h) S.lift_id
  rep := fun k => without_expected_type k.tensor (tensorSquare h) hs
  compat r := fun k => without_expected_type Rig.lIso_tensor_pull h r .rfl k hs

variable {s : Seen R a B} {S : Rig (saw R a B) s}
variable {x m : Seen R a A} {X : Rig (saw R a A) x} {M : Rig (saw R a A) m}

variable (s) in
def tileR (r : γ → α) {z} (i : z ⟶ (Seen.reindex r).obj x) :
    (beamTopTensor h r).obj z ((Seen.reindex r).obj s) ⟶
      (Seen.reindex r).obj ((Seen.tensor h).obj x s) :=
  without_expected_type (beamTopTensor h r).map i (𝟙 ((Seen.reindex r).obj s))

lemma hatch_right {β : α → Type} [∀ j, Fintype (β j)]
    {z} {i : z ⟶ (Seen.reindex (Sigma.fst (β := β))).obj x} {p}
    (hs : S.Represented) (k : Rig.Hatch β X M p i) :
    Rig.Hatch β (X.tensor (tensorSquare h) S) (M.tensor (tensorSquare h) S)
      ((Seen.tensor h).map p (𝟙 _)) (tileR h s Sigma.fst i) :=
  without_expected_type (right h S hs).hatch k

end Tensor

lemma cover_left_pan {α ι : Type} {a : Budget (α × ι)}
    {A : α × ι → AxBlock ℝ I} {B : α × ι → AxBlock ℝ J} {C : α × ι → AxBlock ℝ K}
    (h : ∀ i, Forked (A i).s (B i).s (C i).s)
    {β : α → Type} [∀ j, Fintype (β j)]
    {s x z} {S : Rig (saw R a A) s} {X : Rig (saw R a B) x}
    {Z : Rig (saw R (a.comp (pan β ι)) (fun j => B (pan β ι j))) z}
    (hs : S.Represented) (hx : X.Represented) {i}
    (k : Rig.Cover (Seen.panAdj β) Z (X.reindex (pan β ι)) i) :
    Rig.Cover (Seen.panAdj β) ((S.reindex (pan β ι)).tensor (topTensor h _) Z)
      ((S.tensor (tensorSquare h) X).reindex (pan β ι)) (tileL h s (pan β ι) i) :=
  without_expected_type (left h S hs).cover_pan hx k

section Grow
open SharedCat

variable (le : a.Le b) (h : ∀ i, (A i).s ⊆ (B i).s)

abbrev highGrow (r : γ → α) (j : γ) : (A (r j)).s ⊆ (B (r j)).s :=
  h (r j)

abbrev topGrow (r : γ → α) :=
  growSquare (R := R) (B := fun j => A (r j)) (C := fun j => B (r j)) (b := a.comp r) id (le.comp r)
    (highGrow h r)

def grow : Loom R a A b B where
  beam t :=
    let u : Sonde R b B := t
    without_expected_type Obj.change (u.grow (B := A) a id h)
  add t :=
    let u : Sonde R b B := t
    inferInstanceAs (Obj.change (u.grow (B := A) a id h)).Additive
  rig r _ X := without_expected_type X.push (topGrow le h r)
  lift r := fun k => without_expected_type k.push (topGrow le h r)
  act X := without_expected_type X.push (growSquare (b := a) (B := A) id le h)
  floor := fun k => without_expected_type k.push (growSquare (b := a) (B := A) id le h)
  rep := fun k => without_expected_type k.push (growSquare (b := a) (B := A) id le h)
  compat r := fun k => without_expected_type
    Rig.lIso_grow_pull (b := a) (B := A) id le h r .rfl .rfl (le.comp r) k

abbrev beamTopGrow (b : Budget α) (r : γ → α) :=
  Seen.grow (R := R) (b := a.comp r) (c := b.comp r) (B := fun j => A (r j))
    (C := fun j => B (r j)) id (highGrow h r)

variable {x m : Seen R a A} {X : Rig (saw R a A) x} {M : Rig (saw R a A) m}

def tileG (b : Budget α) (r : γ → α) {z} (i : z ⟶ (Seen.reindex r).obj x) :
    (beamTopGrow h b r).obj z ⟶
      (Seen.reindex r).obj ((Seen.grow (c := b) id h).obj x) :=
  without_expected_type (beamTopGrow h b r).map i

lemma hatch_grow {β : α → Type} [∀ j, Fintype (β j)]
    {z} {i : z ⟶ (Seen.reindex (Sigma.fst (β := β))).obj x} {p}
    (k : Rig.Hatch β X M p i) :
    Rig.Hatch β (X.push (growSquare (b := a) (B := A) id le h))
      (M.push (growSquare (b := a) (B := A) id le h))
      ((Seen.grow id h).map p) (tileG h b Sigma.fst i) :=
  without_expected_type (grow le h).hatch k

end Grow

end Lantern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
