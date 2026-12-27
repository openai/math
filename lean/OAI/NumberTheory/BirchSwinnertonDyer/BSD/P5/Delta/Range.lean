module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Refill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Answer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Raw

/-!
# Full local comparison format

A `Source` supplies the kernel system and its finite-stage description.
The local comparison problem `Source.Responds` is to answer, for an
additive realization, with a compatible kernel cohomology description.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits P3.Paired P4.Rope Depth

variable {ι : Type} [DecidableEq ι] {k : Schedule ι} {P : Config}
variable {C O : Type*} [Category C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]
variable {D : Type*} [Category D] [Abelian D]

abbrev Assemble {A B : Pair D ℤ} (a : A ⟶ B) : A.complex ⟶ B.complex :=
  (Pair.complexFunctor D ℤ).map a

abbrev Curve (A : Pair D ℤ) := Coh A.complex

abbrev onCurve {A : Pair D ℤ} (a : A ⟶ A) : Acts (Curve A) :=
  onH (Assemble a)

variable {S : MatSystem C O} [S.Law]

/-- Finite-stage description of a renewable kernel system. -/
structure Source (K : Sys P S.Cat) (L : Ledger k S.Cat) (t : Track k) where
  renewable : Renewable K
  lens : Exposure L t renewable.laws.toLaws.system
  prefix_eq (a n) : (lens.mark a n).mat =
    Mat.diag (fun i => if ((K.obj a).seq.d i).natAbs ≤ n then 𝟙 _ else 0)

namespace Source

variable {K : Sys P S.Cat} {L : Ledger k S.Cat} {t : Track k} (s : Source K L t)

structure Compatible (α : L.Operator) (f : K ⟶ K) : Prop where
  respectful : Respectful f
  read (a n) :
    f.app a ≫ s.lens.read a n = s.lens.read a n ≫ α.star (t.place a n)

variable (p : Page L) (F : S.Cat ⥤ D)

abbrev residue : F.obj (L.seat (Desk.reference k)) ⟶ F.obj (L.seat (Desk.reference k)) :=
  𝟙 _ - F.map (p.rot (Desk.reference k) 1)

def Responds : Prop :=
  Mono (residue p F) →
    ∀ (x : (program P).Raw (K.map F)),
      ∃ j : Answer (residue p F) (Curve x.pair),
        ∀ α f, p.Compatible α → s.Compatible α f →
          j.Compatible (F.map (α.seat (Desk.reference k)))
            (onCurve (x.arrow x (f.map F)))

end Source

/-! ### Relaxing the class of analytic arrows

In the application one can pass from moment propagators to entire
propagators, retaining all requirements since these depend only on
the underlying matrices.
-/

variable {O' : Type*} {T : MatSystem C O'} [T.Law]
    {K : Sys P S.Cat} {L : Ledger k S.Cat} {t : Track k}

structure Retains (G : S.Cat ⥤ T.Cat) : Prop where
  nonneg (X) : X.seq.Nonneg → (G.obj X).seq.Nonneg
  push {X Y : S.Cat} (f : X ⟶ Y) (d) {c} : Push d c f.mat → Push d c (G.map f).mat
  nondec {X Y : S.Cat} (f : X ⟶ Y) : f.mat.Nondec → (G.map f).mat.Nondec
  mask {X : S.Cat} (f : X ⟶ X) (n : ℕ) :
    f.mat = Mat.diag (fun i => if (X.seq.d i).natAbs ≤ n then 𝟙 _ else 0) →
    (G.map f).mat = Mat.diag (fun i => if ((G.obj X).seq.d i).natAbs ≤ n then 𝟙 _ else 0)

variable {G : S.Cat ⥤ T.Cat} [G.Additive] (r : Retains G)
include r

lemma Renewable.map (h : Renewable K) : Renewable (K.map G) where
  laws := h.laws.map G
  pushes := ⟨fun a => r.nonneg _ (h.pushes.nonneg a),fun W hw =>
    let ⟨c,hc,g⟩ := h.pushes.chute W hw
    ⟨c,hc,fun e w => by
      have := r.push _ _ (g e w); cases e <;> exact this⟩⟩
  cut a s := r.nondec _ (h.cut a s)
  split e := by
    obtain ⟨f,d,w⟩ := h.split e
    exact ⟨G.map f,r.nondec _ d,by simpa using! congrArg G.map w⟩

namespace Source

@[instance_reducible]
def map (s : Source K L t) : Source (K.map G) (L.map G) t where
  renewable := s.renewable.map r
  lens := s.lens.map G
  prefix_eq a n := by
    have h := r.mask _ _ (s.prefix_eq a n)
    rw [← s.lens.mark_map] at h
    exact h

variable {s : Source K L t}

omit [DecidableEq ι] in
lemma Compatible.map {α f} (h : s.Compatible α f) :
    (s.map r).Compatible (α.map G) (f.map G) where
  respectful a := r.nondec _ (h.respectful a)
  read a n := by simpa only [G.map_comp] using! congrArg G.map (h.read a n)

lemma via {F : T.Cat ⥤ D} {p : Page L}
    (h : (s.map r).Responds (p.map G) F) : s.Responds p (G ⋙ F) := by
  intro mono x
  obtain ⟨j,hj⟩ := h mono x
  exact ⟨j,fun α f hp hs =>
    hj (α.map G) (f.map G) (hp.map G) (hs.map r)⟩

end Source

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
