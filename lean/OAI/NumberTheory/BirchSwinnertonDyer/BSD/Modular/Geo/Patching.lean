module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.SpotChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Silent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Clean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.VertexLift.VertexLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Rooted.GraphAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.KummerLift

/-!
# Patching theorems

Here `q` is a prime; we identify ℂ with the completed algebraic closure
of the q-adic field via a chosen place. `Projects s` says that `L` is a
finite étale algebra over ℂ(s) (rational line). Vertex means field
seminorm satisfying the Gauss criterion on `s`. `Models` is a pointwise
criterion for modeling the cover around all residue spots by disks and
annuli. See `SpotChart`; we apply such criteria without users having
to exhibit global models.

A "graph class" will mean an unramified (i.e., `Clean`) power class
vanishing at all vertices (i.e., in their completed fields).

For exponents prime to q, [holonomy](Projects/Holonomy.lean) detects a graph class
by comparing choices of roots across branches. In particular,
`Models.Disks.detect` says that if disks alone suffice at every spot,
the graph class is zero. Starting from a representative trivial in
Kummer at every branch, the [lifting argument](Projects/KummerLift.lean)
constructs a clean class with matching vertex specializations. This
function-field patching is in the spirit of Harbater’s.

## Mathlib sources

The field isomorphism arguments in [Aut](Aut.lean) and [Ambient](Ambient.lean)
follow `Mathlib.FieldTheory.IsAlgClosed.Classification`, with an additional
prescribed restriction. For the simple-root lift in [Hensel](Hensel.lean),
see also `Mathlib.RingTheory.Henselian`. The following notices apply to
those two Mathlib files, respectively.

    Copyright (c) 2022 Chris Hughes. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: Chris Hughes

    Copyright (c) 2021 Johan Commelin. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: Johan Commelin
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common

variable {q : Nat.Primes}

/-! ### Interior charts -/

lemma exists_probeCore (σ : Gq q) : ∃ h, ProbeCore σ h := by
  exact ProbeField.core_exists σ

namespace SpotChart

variable (D : SpotChart q)

/-- Conjugates are still chart evaluations. In particular fixing
the point coordinate means fixing every readout. -/
lemma conjugate {h : ProbeField q ≃+* ProbeField q} (hh : ProbeCore 1 h) :
    ∃ P : D.shape.Point, ∀ z, h (D.point.readout z) = P.readout z := by
  exact D.conjugate_impl hh

lemma fixes {h : ProbeField q ≃+* ProbeField q} (hh : ProbeCore 1 h)
    (hx : h D.point.x = D.point.x) (z : D.shape.R) :
    h (D.point.readout z) = D.point.readout z := by
  obtain ⟨P,hP⟩ := D.conjugate hh
  have e : P = D.point := P.ext _ ((hP _).symm.trans hx)
  exact e ▸ hP z

/-- Compute the number of possible images of the chart coordinate. -/
lemma orbit_size :
    D.orbit.ncard = D.shape.total D.f := by
  exact D.orbit_size_impl

end SpotChart

variable {L : Type} [CommRing L] [Algebra ℂ L] {s : L}
  {v : Widget q L}

/-! ### Vertices -/

namespace Widget.Gauss

lemma level (hs : Projects s) (hv : v.Gauss s) : v.Level := by
  exact VertexLift.level hs hv

lemma anchor (hs : Projects s) (hv : v.Gauss s)
    (x : ProbeField q) (hx : Fresh q x) :
    ∃ j : v.K →ₐ[Cp q] ProbeField q, (∀ a, ‖j a‖ = ‖a‖) ∧ j (v.pt s) = x := by
  exact VertexLift.anchor hs hv x hx

/-- Lift a residue embedding, semilinearly over inertia. -/
lemma reanchor (hs : Projects s) (hv : v.Gauss s)
    {σ : Gq q} (hi : σ ∈ Iq q)
    (r : Res v.K →ₐ[kq q] Res (ProbeField q))
    (x : ProbeField q) (hx : Red x (r (red (v.pt s)))) :
    ∃ j : v.K →+* ProbeField q, Above σ j ∧ (∀ a, ‖j a‖ = ‖a‖) ∧
      j (v.pt s) = x ∧ ∀ a, red (j a) = r (red a) := by
  exact VertexLift.reanchor hs hv hi r x hx

end Widget.Gauss

variable {m : ℕ} {x : Kum m L}

open Projects ProbeField

/-! ### Disk models -/

namespace Models.Disks

/-- Vertices unique on components if modeled by disks only. -/
lemma unique (hs : Projects s) (h : Models.Disks q s)
    {v w : Widget q L} (hv : v.Gauss s) (hw : w.Gauss s)
    (he : v.ker = w.ker) : v = w := by
  exact Projects.unique_vert (p := hs) (fun _ _ _ l => (h.branch l).vert) hv hw he

/-- No nonzero graph classes if modeled by disks only. -/
lemma detect (hs : Projects s) (h : Models.Disks q s)
    (hm : ¬ q.val ∣ m) (hx : x.Clean ℂ)
    (hush : ∀ v : Widget q L, v.Gauss s → v.Silent x) :
    x = 0 := by
    obtain ⟨R,rfl⟩ := Rooted.of_silent hs hm x hush
    have t : R.Tuned := fun _ P =>
      h.guarded.sound hm hx (fun v hv _ => hush v hv) P R.rep
    exact R.detect (prime_pos hm) fun _ _ hg _ _ c =>
      t.branch (prime_pos hm) hg c (h.branch ⟨_,hg,c⟩)

end Models.Disks

variable {outer : Widget q L → Prop}

/-! ### Graph classes and actions -/

/-- Matrix test for graph classes, using outer vertices designated by guard. -/
lemma Models.Guarded.row (hs : Projects s) (h : Models.Guarded s outer)
    (hm : ¬ q.val ∣ m)
    {ι : Type} [Fintype ι] (g : ι → (L ≃+* L))
    (hg : ∀ i, ∃ σ ∈ Iq q, Above σ (g i))
    (fix : ∀ i, g i s = s)
    (x : ι → Kum m L) (hx : ∀ i, (x i).Clean ℂ)
    (hush : ∀ i, ∀ v : Widget q L, v.Gauss s → v.Silent (x i))
    (row : ∀ v : Widget q L, v.Gauss s → outer v → v.Row g x) :
    ∑ i, Kum.map (g i) (x i) = 0 := by
    choose σ hi hσ using hg
    choose k hk using fun i => sweeps_exists (σ i)
    let M (i) : hs.Motion q := ⟨_,_,_,hσ i,fix i,hk i⟩
    choose R eq using fun i => Rooted.of_silent hs hm _ (hush i)
    obtain rfl : (fun i => (R i).cls) = x := funext eq
    have t (i) : (R i).Tuned := fun _ P =>
      h.sound hm (hx i) (fun v hv _ => hush i v hv) P (R i).rep
    exact Rooted.row hm (h.guard hs) (Models.two hs h) (hs.flex q) M hi R t row

variable {σ : Gq q} {g : L ≃+* L}

/-- A special case of row. -/
lemma Models.Bare.inertia (hs : Projects s) (h : Models.Bare q s)
    (hm : ¬ q.val ∣ m) (hi : σ ∈ Iq q) (hg : Above σ g) (fix : g s = s)
    (prox : ∀ v : Widget q L, v.Gauss s → v.Prox g id)
    (hx : x.Clean ℂ)
    (hush : ∀ v : Widget q L, v.Gauss s → v.Silent x) :
    Kum.map g x = x := by
  let G : Bool → (L ≃+* L)
    | true => g
    | false => .refl L
  let X : Bool → Kum m L
    | true => x
    | false => -x
  have he : ∑ i, Kum.map (G i) (X i) = 0 := by
    refine Models.Guarded.row hs h.guarded hm G ?_ ?_ X ?_ ?_ ?_
    · rintro (_|_)
      · exact ⟨1,one_mem _,(above_one q).mpr (fun _ => rfl)⟩
      · exact ⟨σ,hi,hg⟩
    · rintro (_|_)
      · rfl
      · exact fix
    · rintro (_|_)
      · exact hx.neg
      · exact hx
    · rintro (_|_) v hv
      · exact (hush v hv).neg
      · exact hush v hv
    · intro v hv _ w hw
      rw [Fintype.sum_bool,hw true false (prox v hv)]
      simp [X]
  rw [Fintype.sum_bool,Kum.map_id (G false) (fun _ => rfl)] at he
  rw [← sub_eq_zero,sub_eq_add_neg]; exact he

/-- Locked annuli imply scalar action on graph classes. -/
lemma Models.Locked.action (hs : Projects s) (h : Models.Locked s σ g)
    (hm : ¬ q.val ∣ m) (hg : Above σ g) (fix : g s = s)
    (d : ℕ) (hd : ∀ z : Cp q, z^m = 1 → σ • z = z^d)
    (hx : x.Clean ℂ)
    (hush : ∀ v : Widget q L, v.Gauss s → v.Silent x) :
    Kum.map g x = d • x := by
    obtain ⟨R,rfl⟩ := Rooted.of_silent hs hm x hush
    have t : R.Tuned := fun _ P =>
      h.guarded.sound hm hx (fun v hv _ => hush v hv) P R.rep
    obtain ⟨_,hk⟩ := sweeps_exists σ
    let M : hs.Motion q := ⟨_,_,_,hg,fix,hk⟩
    exact Rooted.locked M t (Models.Locked.locks M h) (prime_pos hm) d hd

/-! ### Mazur annulus test and lift -/

/-- Level lift with an inertia hypothesis and a disk/thin-annulus model.
For an invariant clean class, after applying (a-1), get a clean class on M
matching at the designated vertices. -/
lemma Models.Thin.lift (hs : Projects s) (h : Models.Thin q s)
    (hm : ¬ q.val ∣ m) (hi : IsTameGen σ)
    (hg : Above σ g) (fix : g s = s)
    (prox : ∀ v : Widget q L, v.Gauss s → v.Prox g id)
    (a : L ≃ₐ[ℂ] L) (comm : ∀ b, g (a b) = a (g b))
    (pins : ∀ v : Widget q L, v.Gauss s → ∀ b, v (a b) = v b)
    (hx : x.Clean ℂ) (he : Kum.map g x = x)
    {M : Type} [CommRing M] [Algebra ℂ M] [IsArtinianRing M] {t : M}
    (ht : Projects t) (i : M →ₐ[ℂ] L) (hit : i t = s)
    (P : Widget q L → Prop) (vert : ∀ v, P v → v.Gauss s)
    (unique : ∀ w, w.Gauss t → ∃! v, P v ∧ v.comap i = w)
    (dense : ∀ v, P v → v.Densifies i) :
    ∃ y : Kum m M, y.Clean ℂ ∧ ∀ v, P v → v.Silent (Kum.map a x - x - Kum.map i y) := by
    obtain ⟨_,rep,n,e⟩ := h.sound hs hm hi hg fix prox a comm pins hx he
    exact Projects.transfer i ht hit P vert unique dense hm rep n (fun _ Q => (e _ Q).mono EB)

/-! ### Inner residue norm test -/

/-- Residue norm argument on an inner vertex. The orbit test lets us
use rational functions in `p`, up to pure inseparability. -/
lemma Models.Guarded.tail (hs : Projects s) (h : Models.Guarded s outer)
    (hm : ¬ q.val ∣ m) (hi : σ ∈ Iq q) (hg : Above σ g) (fix : g s = s)
    (hx : x.Clean ℂ)
    (hush : ∀ v : Widget q L, v.Gauss s → outer v → v.Silent x)
    (hv : v.Gauss s) (n : ℕ) (hper : v.Prox (g^n) id)
    (p : Res v.K) (j : Res v.K →ₐ[kq q] Res (ProbeField q))
    (orbit : ∀ r : Res v.K →ₐ[kq q] Res (ProbeField q), r p = j p →
      ∃ i : ℕ, (∀ a, v ((g^i) a) = v a) ∧
        ∀ a, r (red (v.pt a)) = j (red (v.pt ((g^i) a)))) :
    v.Silent (∑ i ∈ Finset.range n, Kum.map (g^i) x) := by
    let T : hs.Tail q := ⟨n,σ,g,hi,hg,fix,v,hv,hper,p,j,
      fun r e => (orbit r e).imp (fun _ => And.right)⟩
    obtain ⟨_,rep,a⟩ := hs.exists_normal q (prime_pos hm) x
    exact T.silent hm a rep (fun _ Q => (h.sound hm hx hush Q rep).mono EB)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
