module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Open

/-!
# Kernel cubes of stacks

In `feed_iso`, the layer of 0-cycles mediates:
it is isomorphic both to stack kernels (by raft readings)
and to the H⁰ layer (nonnegative fabric).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


open scoped Cell

variable {E : Point} {F : Coef → Fabric E.R (Paint K)} {W : Nominal E.R}
  {B : Album W} {A : Affix F B} {L : B.Library}
  {M : Coef} {a : Dye M} {b : ℕ → ℝ} {ν : ℝ}
  {S : Finset VPlace} {h : ℝ}

section

variable {R : Type} [Ring R]

lemma total_iso {C D : Cell R ℕ} (f : C ⟶c D) (e : ∀ s, C.live s ↔ D.live s)
    (h : ∀ s p q, Bijective (f.app s p q).f) (n) :
    Nonempty (C.total.H n ≃ₗ[R] D.total.H n) :=
  ⟨.ofBijective _ (f.total.quasi_of_bijective
      ⟨total_inj f e (fun s p q => (h s p q).injective),
        total_surj f e (fun s p q => (h s p q).surjective)⟩ n)⟩

variable (C : Cell R ℕ)

abbrev floor : Cell R ℕ where
  live := C.live
  convex := C.convex
  X s h := single 0 (.of R ((C.X s h).cycles 0))
  res a p q := singleMap 0 _ _ ((C.res a p q).cycles 0)
  res_self s h x := Subtype.ext (C.res_self s h x.val)
  res_res a b p q r x := Subtype.ext (C.res_res a b p q r x.val)

lemma floor_iso (g : ∀ s p, (C.X s p).Nonneg) (n) :
    Nonempty ((floor C).total.H n ≃ₗ[R] (layer C 0).total.H n) := by
  apply total_iso (.mkCompat (floor C) (layer C 0) (fun _ p q => ⟨p,q⟩)
    (fun s p _ => singleMap 0 _ _ ((C.X s p).mkH 0)) (by intros; rfl)) (fun _ => .rfl)
  intro s p q
  erw [Cell.Hom.mkCompat_app]
  exact (g s p).bij

end

namespace Canopy

variable {I : Finset ℕ} (C : Canopy h I)

abbrev web (N : Net E.R h (↥S)) (d : Holes) : Strip N.Key ℕ where
  live s := s ⊆ I
  area s p := ⟨C.fan s p, fun v => d v⟩
  mid _ q _ e := e.trans q
  anti p q e := ⟨C.anti p q e, fun v => (C.tail (N.vault v) (d v)).anti p q e⟩

variable (good : A.Credible) (L : B.Library) (c : Scene S h) (g : a.Good S)
  {d : Holes}

include good

lemma stack_surj (D : Fan) (hd : D.Short h) (here : Here S d)
    (van : ((hub K D d).slot (F M)).Van 1) :
    Surjective ((L.net c g).collect.app ⟨⟨D,hd⟩,fun v => d v⟩) := by
  rw [L.collect_stack]
  intro x
  exact ((good.top_exact (A.uncoloredAt D) M here x).mp (van.elim ..))

lemma feed_exact (hd : Here S d) (s) (p : s ⊆ I) :
    Exact ((C.here A s p).feed good S M d)
      ((L.net c g).collect.app ((C.web (L.net c g) d).area s p)) := by
  simp only [web, L.collect_stack]
  exact good.feed_exact (C.here A s p) M hd

lemma feed_iso (pos : (F M).Pos) (hd : Here S d)
    (r : Sheet (F M) (C.posts K d .off)) (n) :
    let N := L.net c g
    Nonempty ((N.collect.ker.cell (C.web N d)).total.H n ≃ₗ[E.R]
      (layer r.cell 0).total.H n) := by
  intro N
  let f : floor r.cell ⟶c N.collect.ker.cell (C.web N d) :=
    .mkCompat _ _ (fun _ p q => ⟨p,q⟩)
      (fun s p _ => singleMap 0 _ _
        (((C.here A s p).feed good S M d).codRestrict _
          (fun x => (C.feed_exact good L c g hd s p _).mpr ⟨_,rfl⟩)))
      (fun i p _ q _ x => Subtype.ext (funext fun v => Subtype.ext
        (good.feed_send (C.here A _ q) (C.here A _ p)
          L.toBasic g.toAction (C.anti p q i) d x v)))
  have hy (s p q) : Bijective (f.app s p q).f := by
    unfold f
    rw [Cell.Hom.mkCompat_app]
    exact ⟨fun _ _ e => good.feed_inj (C.here A s p) M c.hasPlace d (congrArg Subtype.val e),
      fun x => by
        obtain ⟨y,hy⟩ := (C.feed_exact good L c g hd s p x.val).mp x.prop
        exact ⟨y,Subtype.ext hy⟩⟩
  obtain ⟨e⟩ := total_iso f (fun _ => .rfl) hy n
  obtain ⟨u⟩ := floor_iso r.cell (fun _ _ => pos.slot _ _) n
  exact ⟨e.symm.trans u⟩

end Canopy
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
