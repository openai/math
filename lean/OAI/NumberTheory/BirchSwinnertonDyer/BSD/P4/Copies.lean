module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum

/-!
# Many copies at a plot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 SharedCat Log



variable {α β I J K : Type}
variable {R : Realization} [R.World] {b : Budget α} {c : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K}
variable (h : ∀ i, Forked (A i).s (B i).s (C i).s)
variable {x : Seen R b A}

lemma Seen.left_exact (hx : ∀ s, (reps _).essImage (x s)) :
    PreservesFiniteLimits ((tensor h).left x) ∧
    PreservesFiniteColimits ((tensor h).left x) := by
  let F (s : Sonde R b C) :=
    (s.tensor h).day.left (x (s.withBlock A))
  have hf s : PreservesFiniteLimits (F s) ∧ PreservesFiniteColimits (F s) := by
    obtain ⟨a, ⟨e⟩⟩ := hx (s.withBlock A)
    let g := ((s.tensor h).dayLeftReps a).symm ≪≫ (s.tensor h).day.toFunctor.mapIso e
    exact ⟨preservesFiniteLimits_of_natIso g,preservesFiniteColimits_of_natIso g⟩
  have hf1 (s) := (hf s).1
  have hf2 (s) := (hf s).2
  let g := Functor.pi' (fun (s : Sonde R b C) => Pi.eval (fun i : Sonde R b B => Obj i.sense.P) (s.withBlock B) ⋙ F s)
  change PreservesFiniteLimits g ∧ PreservesFiniteColimits g
  exact ⟨inferInstance,inferInstance⟩

structure Copies (n : α → ℕ) (x : Seen R b A) : Prop where
  power (s : Sonde R b A) :
    Nonempty (x s ≅ ⨁ (fun _ : Fin (n s.i) => vunit _))

variable {n : α → ℕ}

lemma Copies.pull (hx : Copies n x) (r : β → α) (c : Budget β) :
    Copies (n ∘ r) ((Seen.pull c r).obj x) :=
  ⟨fun s => hx.power (s.over b A r)⟩


private lemma many_len {P Q Z : Type*} [Category* P] [Category* Q] [Category* Z]
    [Abelian P] [Abelian Q] [Abelian Z] [HasVectors P]
    (m : BiAdd P Q Z) (L : Len Z ENNReal)
    {x : P} (y : Q) (n : ℕ) (e : x ≅ ⨁ (fun _ : Fin n => vunit _)) :
    L (m.obj x y) = n * L (m.obj (vunit _) y) := by
  refine (L.len_iso ((m.right y).mapIso e ≪≫ (m.right y).mapBiproduct _)).trans ?_
  rewrite [L.len_biproduct]
  simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl


universe u
private lemma applyObj (P : Probe.{u}) {D E : Type*} [Category.{u} D] [Category.{u} E]
    [Preadditive D] [Preadditive E] (F : D ⥤ E) (G : E ⥤ P.RAb) (H : D ⥤ P.RAb)
    [F.Additive] [G.Additive] [H.Additive] (h : F ⋙ G = H) (L : Len P.RAb ENNReal) (X) :
    L.precomp (P.apply G) ((Obj.change F).obj X) = L.precomp (P.apply H) X := by
  subst H
  rfl

omit [R.World] in
private lemma readEnlarge (k : ℕ) {S T : Subring (End (R.Wmod k))} (h : S ≤ T) :
    RawOver.enlarge h ⋙ R.read k T = R.read k S := rfl

private lemma Sonde.grow_read (s : Sonde R b C)
    (h : ∀ i, (B i).s ⊆ (C i).s) :
    s.grow b id h ⋙ s.sense.read = (s.withBlock B).sense.read :=
  readEnlarge _ _

lemma Sonde.len_grow (s : Sonde R b C)
    (h : ∀ i, (B i).s ⊆ (C i).s) (Y : Obj (s.withBlock B).sense.P) :
    s.sense.len ((Obj.change (s.grow b id h)).obj Y) = (s.withBlock B).sense.len Y :=
  applyObj R.sat (s.grow b id h) s.sense.read (s.withBlock B).sense.read
    (s.grow_read h) (R.eyeLen s.p s.n) Y

lemma Copies.len (hx : Copies n x) (y : Seen R b B) (s : Sonde R b C) :
    s.sense.len ((Seen.tensor h).obj x y s) =
      n s.i * (s.withBlock B).sense.len (y (s.withBlock B)) := by
  let Y := y (s.withBlock B)
  refine (many_len (s.tensor h).day s.sense.len Y (n s.i) (hx.power (s.withBlock A)).some).trans ?_
  refine congrArg ((n s.i : ENNReal) * ·) ?_
  exact (s.sense.len.len_iso ((s.lunit h).day.iso.app Y)).trans (s.len_grow _ Y)

namespace Many

abbrev Fits (b : Budget α) (n : α → ℕ) :=
  b.Fits (fun i => Log.Shape.of (Fin (n i)))

variable (R A) (hn : Fits b n)

abbrev basis : House R b A := VP.free _ _ _ hn

def obj : Seen R b A :=
  (saw R b A).obj ((reps _).obj (basis R A hn))

def rig : Rig (saw R b A) (obj R A hn) := .taut ..

lemma represented : (rig R A hn).Represented :=
  ⟨basis R A hn, ⟨.refl _⟩⟩


section raw

variable {T : Type*} [Ring T] {L : Plot T} {S : α → Subring T}

/-- The raw free module is a biproduct. -/
private lemma raw (i : α) :
    Nonempty ((VP.evalOver i).obj (VP.free L S _ hn) ≅
      ⨁ fun _ : Fin (n i) => vunit _) := by
  let X : Fin (n i) → RawOver (S i) := fun _ => vunit _
  let Y := (VP.evalOver i).obj (VP.free L S _ hn)
  suffices r : Nonempty (Proj.Relabel Y (RawOver.sum X)) from
    ⟨r.some.iso ≪≫ biproduct.uniqueUpToIso _ (RawOver.sumIsBilimit X)⟩
  refine ⟨⟨fun _ => ⟨fun j => ⟨j,()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
  intro _ x y
  change Matrix.blockDiagonal' (fun _ : Fin (n i) => (1 : Matrix Unit Unit T)) ⟨x,()⟩ ⟨y,()⟩ =
    (1 : Matrix (Fin (n i)) (Fin (n i)) T) x y
  rw [Matrix.one_apply]
  split
  · subst y
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply_eq]
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ ‹_›

end raw


lemma copies : Copies n (obj R A hn) where
  power s := by
    let G := (R.refine s.p).point ((A s.i).map phy) s.n
    let F := G ⋙ reps s.sense.P
    obtain ⟨e⟩ := raw (S:=fun i => R.live (A i).s) (L:=R.plot) hn s.i
    exact ⟨without_expected_type F.mapIso e ≪≫ F.mapBiproduct _ ≪≫
      biproduct.mapIso (fun _ => (reps _).mapIso (Vec.pushIso G).symm)⟩

end Many
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
