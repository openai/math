module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.First
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Axis
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree

/-! # The diagonal mapped to de Rham by powers of a Chern class -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Axis

variable {K : Type} [Field K] {X Y : Over (spec K)} {p n : ℕ}

def liftT (x : H (tail p) X n) := (tailMap X p).H n x

lemma liftT_bij (X : Over (spec K)) (p n) : Function.Bijective (liftT (X:=X) (p:=p) (n:=n)) :=
  (tailMap X p).qi_of_bijective (tailMap_bij X p) n

lemma lower_liftT (x : H (tail p) X n) :
    ((total X).incl p).H n (liftT x) = lower (full_tail p) X n x := by
  induction x using Cx.induction (chain (tail p) X).cx with
  | cls => rfl

lemma liftT_pull (f : Y ⟶ X) (x : H (tail p) X n) :
    liftT (pull _ f n x) = ((move f).fil p).H n (liftT x) := by
  induction x using Cx.induction (chain (tail p) X).cx with
  | cls => exact Cx.cls_congr _ (tailMap_move p f n _).symm

namespace First

open HTheory
variable (F : First K) {d : ℕ}

def Labels (L : Pic X.left) (a : (δ K d).Hom (total X)) : Prop :=
  ∀ i < d, probe a (le_refl (2*i)) 1 = liftT (F.pow X L i)

lemma labels (L : Pic X.left) (d : ℕ) : ∃ a : (δ K d).Hom (total X), F.Labels L a :=
  exists_hom _

variable {F} {L : Pic X.left} {a b : (δ K d).Hom (total X)}

lemma Labels.move (h : F.Labels L a) [IsScheme X.left] [IsScheme Y.left] (f : Y ⟶ X) :
    F.Labels (Pic.pull f.left L) ((move f).comp a) := by
  intro i l
  rw [← F.pull_pow, liftT_pull, ← h i l]
  rfl

lemma Labels.step (h : F.Labels L a) (k : F.Labels L b) :
    ∃ s, FCx.Step.Between s a b :=
  homotopy a b fun i l => (h i l).trans (k i l).symm

lemma Labels.probe (h : F.Labels L a) (i) (l : i < d) (w : p ≤ i) (t : K) :
    Axis.probe a (Nat.mul_le_mul_left 2 w) t =
      liftT (t • lower (tail_le w) X _ (F.pow X L i)) := by
  obtain ⟨z,hz,u,v⟩ := probe_cycle a (le_refl (2*i))
  obtain ⟨x,rfl⟩ := (tailMap_bij ..).2 z
  have hx : (chain (tail i) X).cx.d _ x = 0 :=
    (tailMap_bij ..).1 (by rw [← Cx.Hom.comm,hz,map_zero])
  have eq : F.pow X L i = (chain (tail i) X).cx.cls x hx :=
    (liftT_bij ..).1 (by rw [← h i l,← v]; rfl)
  rw [eq]
  change downT (full_tail i) X _ x = _ at u
  have val : a.f _ (t • e (2*i)) =
      downT (full_tail p) X _ (t • downT (tail_le w) X _ x) := by
    erw [map_smul,map_smul,downTT, u]
    rfl
  exact Cx.cls_congr _ (Subtype.ext val)

lemma Labels.power (h : F.Labels L a) (i) (l : i < d) :
    a.cx.H (2*i) ((δ K d).cx.cls (e _) rfl) =
      (alg X).pow (F.chern X L) i := by
  rw [← F.lower_pow, ← lower_liftT, ← h i l]
  exact Cx.cls_congr _ (congrArg (a.f (2*i)) (one_smul ..).symm)

lemma Proj.good (h : F.Proj) (hd : 0 < d)
    {a : (δ K d).Hom (total (proj K d))} (k : F.Labels (projO K d) a) : a.Good := by
  apply Axis.good
  · intro i l p w
    have w' : p ≤ i := by omega
    rw [funext (k.probe i l w')]
    exact (liftT_bij ..).comp (h.main d i l p w')
  · intro p n fail x
    obtain ⟨y,rfl⟩ := (liftT_bij ..).2 x
    rw [h.off d hd p n _ y]
    · exact map_zero _
    · rintro ⟨i,l,t,rfl⟩; exact fail ⟨⟨i,l,rfl⟩,Nat.mul_le_mul_left 2 t⟩

end First
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
