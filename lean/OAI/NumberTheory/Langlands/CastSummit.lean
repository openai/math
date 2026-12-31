module

public import OAI.NumberTheory.Langlands.PriceCast
public import OAI.NumberTheory.Langlands.DG.SeqTri
import OAI.NumberTheory.Langlands.DG.Graph.GlueVertex
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.PriceCost

/-!
# Completeness of pointwise prices on a quiver

We glue summits at different vertices assuming cross-edge sequential
compatibility, phrased by Δ invertibility on mass-null sequences.
-/

public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

private theorem telescope_iff {A : ℕ → Type} [∀ n, AddCommGroup (A n)]
    (u : ∀ n, A (n+1) → A n) (dif : ∀ n x y, u n (x-y) = u n x - u n y) :
    Function.Bijective (fun x : ∀ n, A n => fun n => x n - u n (x (n+1))) ↔
      (∀ x : ∀ n, A n, (∀ n, u n (x (n+1)) = x n) → ∀ n, x n = 0) ∧
      (∀ b : ∀ n, A n, ∃ x : ∀ n, A n, ∀ n, x n = b n + u n (x (n+1))) := by
  constructor
  · rintro ⟨m,e⟩
    refine ⟨fun x w i => ?_, fun b => ?_⟩
    · have z (n) : u n 0 = 0 := by simpa using dif n 0 0
      have : x = 0 := m (by ext n; simp [z,w])
      rw [this]; rfl
    · obtain ⟨x,h⟩ := e b
      exact ⟨x, fun n => sub_eq_iff_eq_add.mp (congrFun h n)⟩
  · rintro ⟨z,s⟩
    refine ⟨?_, fun b => ?_⟩
    · intro x y h
      ext i
      exact sub_eq_zero.mp (z (fun n => x n - y n) (fun n => by
        rw [dif]
        exact (sub_eq_sub_iff_sub_eq_sub.mp (congrFun h n)).symm) i)
    · obtain ⟨x,h⟩ := s b
      exact ⟨x,funext fun n => sub_eq_iff_eq_add.mpr (h n)⟩

lemma seq.contract_iff_delta {D : DGCat} {X : Diag seq D} {A : D.Obj} :
    seq.Contract X A ↔ Function.Bijective (fun f : seq.Family X A =>
      fun i => f i - X.step i ≫ f (i+1)) := by
  rw [telescope_iff (fun i x => X.step i ≫ x) (fun _ _ _ => Preadditive.comp_sub ..)]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,b⟩

lemma twr.contract_iff_delta {D : DGCat} {X : Diag twr D} {A : D.Obj} :
    twr.Contract X A ↔ Function.Bijective (fun f : twr.Family X A =>
      fun i => f i - f (i+1) ≫ X.back i) := by
  rw [telescope_iff (fun i x => x ≫ X.back i) (fun _ _ _ => Preadditive.sub_comp ..)]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,b⟩

end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory DG Filter Topology

variable {D : DGCat.{0}} [Stable D]

section Extend

variable {S T : TriCat.Subworld D.triCat} {P : Price S.cat} {Q : Price T.cat}

lemma PairNull.seq_extend (n : P.PairNull Q S.inc T.inc)
    {X : Diag seq D} {A : S.cat} {B : T.cat}
    (x : ∀ i, S.prop (X.ob i))
    (b : P.Bounded (fun i => ⟨_,x i⟩))
    {t : X ⟶ seq.const A.obj}
    (c : Tendsto (fun i => P.cost (⟨atV t i⟩ : (⟨_,x i⟩ : S.cat) ⟶ A)) atTop (𝓝 0))
    (f : X ⟶ seq.const B.obj) : ∃ g, t ≫ g = f := by
  obtain ⟨Y,s,r⟩ := (seq ⤇ D).triCat.fiber t
  let y (i) : S.cat :=
    ⟨Y.ob i, S.stable.left (r.vertex i).ext (x i) A.2⟩
  have a (i) : S.cat.tri (⟨atV s i⟩ : y i ⟶ ⟨_,x i⟩) (⟨atV t i⟩ : _ ⟶ A) := r.vertex i
  have by' : P.Bounded y := by
    obtain ⟨A',e⟩ := S.cat.exists_loop A
    exact (P.bounded_const A').ext b (fun i => (a i).ext.rot' e)
  have m : Tendsto (fun i => P.mass (y i)) atTop (𝓝 0) :=
    c.congr (fun i => P.cost_eq' (a i))
  have h (C : T.cat) : seq.Contract Y C.obj :=
    seq.contract_iff_delta.mpr (n.left (X := y) (fun i => ⟨Y.step i⟩) C by' m)
  obtain ⟨B',e⟩ := T.cat.exists_loop B
  exact r.desc ((h B).vanish (e.map T.exact) (h B') (s ≫ f))

lemma PairNull.twr_extend (n : P.PairNull Q S.inc T.inc)
    {X : Diag twr D} {A : S.cat} {B : T.cat}
    (x : ∀ i, T.prop (X.ob i))
    (b : Q.Bounded (fun i => ⟨_,x i⟩))
    {t : twr.const B.obj ⟶ X}
    (c : Tendsto (fun i => Q.cost (⟨atV t i⟩ : B ⟶ ⟨_,x i⟩)) atTop (𝓝 0))
    (f : twr.const A.obj ⟶ X) : ∃ g, g ≫ t = f := by
  obtain ⟨Y,s,r⟩ := (twr ⤇ D).triCat.cone t
  let y (i) : T.cat :=
    ⟨Y.ob i, T.stable.right (r.vertex i).ext B.2 (x i)⟩
  have a (i) : T.cat.tri (⟨atV t i⟩ : B ⟶ ⟨_,x i⟩) (⟨atV s i⟩ : _ ⟶ y i) := r.vertex i
  have by' : Q.Bounded y := by
    obtain ⟨B',e⟩ := T.cat.exists_susp B
    exact b.ext (Q.bounded_const B') (fun i => (a i).ext.rot e)
  have m : Tendsto (fun i => Q.mass (y i)) atTop (𝓝 0) :=
    c.congr (fun i => Q.cost_eq (a i))
  have h (C : S.cat) : twr.Contract Y C.obj :=
    twr.contract_iff_delta.mpr (n.right (Y := y) (fun i => ⟨Y.back i⟩) C by' m)
  obtain ⟨A',e⟩ := S.cat.exists_susp A
  exact r.lift ((h A).vanish (e.map S.exact) (h A') (f ≫ s))

end Extend

namespace Cast

variable {G : DG.Graph} {R : Cast G D}

@[expose] def Cross (R : Cast G D) (P : ∀ i, Price (R.v i)) : Prop :=
  ∀ ⦃i j⦄, G.edge i j → (P i).PairNull (P j) (R.atVtx i).inc (R.atVtx j).inc

variable {P : ∀ i, Price (R.v i)}

section Direct

variable (X : Diag seq (G.shape ⤇ D)) (x : ∀ n, R.all.prop (X.ob n))

private noncomputable def focusCost (P : ∀ i, Price (R.v i)) (i) (A : R.v i)
    (t : (G.focus D seq i).obj X ⟶ seq.const A.obj) (n : ℕ) : ℝ :=
  (P i).cost (⟨atV t n⟩ : (R.ev i).obj ⟨_,x n⟩ ⟶ A)

private theorem seq_apex (i : G.Obj) (c : (P i).Complete)
    (s : (P i).DirectSummit (fun n => (R.ev i).obj ⟨_,x n⟩)
      (fun n => (R.ev i).map (⟨X.step n⟩ : (⟨_,x n⟩ : R.cat) ⟶ ⟨_,x (n+1)⟩))) :
    ∃ (A : R.v i) (t : (G.focus D seq i).obj X ⟶ seq.const A.obj),
      Tendsto (focusCost X x P i A t) atTop (𝓝 0) := by
  obtain ⟨A,f,e,m⟩ := c.direct s
  obtain ⟨t,k⟩ := seq.to_const ((G.focus D seq i).obj X) A.obj (fun n => (f n).hom)
    (fun n => by
      rw [G.focus_step]
      exact (R.atVtx i).prop.ι.congr_map (e n))
  refine ⟨A,t,m.congr (fun n => ?_)⟩
  unfold focusCost
  exact congrArg _ ((R.atVtx i).prop.hom_ext (k n).symm)

private def CheapOut {C : TriCat} (Q : Price C) (Y : ℕ → C) (g : ∀ n, Y n ⟶ Y (n+1)) : Prop :=
  ∃ (Z : C) (l : ∀ n, Y n ⟶ Z),
    (∀ n, g n ≫ l (n+1) = l n) ∧ Tendsto (fun n => Q.cost (l n)) atTop (𝓝 0)

private theorem seq_direct [Fintype G.Obj] {Q : Price R.cat}
    (u : Q.SumPrice P R.ev) (c : ∀ i, (P i).Complete) (k : R.Cross P)
    (s : Q.DirectSummit (fun n => ⟨_,x n⟩) (fun n => ⟨X.step n⟩)) :
    CheapOut Q (fun n => ⟨_,x n⟩) (fun n => ⟨X.step n⟩) := by
  have h (i) := s.map (R.exact i) (u.mapBounded i)
  choose A t m using fun i => seq_apex X x i (c i) (h i)
  obtain ⟨B,l,e,w⟩ := G.glue_seq X (fun i => (A i).obj) t
    (fun i j a => (k a).seq_extend (X := (G.focus D seq i).obj X) (A := A i) (B := A j)
      (fun n => x n i) (h i).bounded (t := t i) (m i))
  have b : R.all.prop B := fun i => (R.atVtx i).stable.of_iso (A i).2 (w 0 i).choose.symm
  refine ⟨⟨B,b⟩,fun n => ⟨l n⟩,fun n => R.all.prop.hom_ext (e n),u.tendsto_cost (fun i => ?_)⟩
  refine (m i).congr (fun n => ?_)
  obtain ⟨d,r⟩ := w n i
  let d' : (R.ev i).obj ⟨B,b⟩ ≅ A i := (R.atVtx i).prop.isoMk d
  unfold focusCost
  rw [← (P i).cost_comp_iso _ d'.hom]
  exact congrArg _ ((R.atVtx i).prop.hom_ext r.symm)

end Direct

private theorem direct [Fintype G.Obj] {Q : Price R.cat}
    (u : Q.SumPrice P R.ev) (c : ∀ i, (P i).Complete) (k : R.Cross P)
    {Y : ℕ → R.cat} {g : ∀ n, Y n ⟶ Y (n+1)}
    (s : Q.DirectSummit Y g) : CheapOut Q Y g := by
  let X := seq.mk (fun n => (Y n).obj) (fun n => (g n).hom)
  have e : g = fun n => ⟨X.step n⟩ :=
    funext fun n => R.all.prop.hom_ext (seq.mk_step
      (fun n => (Y n).obj) (fun n => (g n).hom) n).symm
  rw [e] at s ⊢
  exact seq_direct X (fun n => (Y n).2) u c k s

section Inverse

variable (X : Diag twr (G.shape ⤇ D)) (x : ∀ n, R.all.prop (X.ob n))

private noncomputable def focusCost' (P : ∀ i, Price (R.v i)) (i) (A : R.v i)
    (t : twr.const A.obj ⟶ (G.focus D twr i).obj X) (n : ℕ) : ℝ :=
  (P i).cost (⟨atV t n⟩ : A ⟶ (R.ev i).obj ⟨_,x n⟩)

private theorem twr_apex (i : G.Obj) (c : (P i).Complete)
    (s : (P i).InverseSummit (fun n => (R.ev i).obj ⟨_,x n⟩)
      (fun n => (R.ev i).map (⟨X.back n⟩ : (⟨_,x (n+1)⟩ : R.cat) ⟶ ⟨_,x n⟩))) :
    ∃ (A : R.v i) (t : twr.const A.obj ⟶ (G.focus D twr i).obj X),
      Tendsto (focusCost' X x P i A t) atTop (𝓝 0) := by
  obtain ⟨A,f,e,m⟩ := c.inverse s
  obtain ⟨t,k⟩ := twr.from_const ((G.focus D twr i).obj X) A.obj (fun n => (f n).hom)
    (fun n => by
      rw [G.focus_back]
      exact (R.atVtx i).prop.ι.congr_map (e n))
  refine ⟨A,t,m.congr (fun n => ?_)⟩
  unfold focusCost'
  exact congrArg _ ((R.atVtx i).prop.hom_ext (k n).symm)

private def CheapIn {C : TriCat} (Q : Price C) (Y : ℕ → C) (g : ∀ n, Y (n+1) ⟶ Y n) : Prop :=
  ∃ (Z : C) (l : ∀ n, Z ⟶ Y n),
    (∀ n, l (n+1) ≫ g n = l n) ∧ Tendsto (fun n => Q.cost (l n)) atTop (𝓝 0)

private theorem twr_inverse [Fintype G.Obj] {Q : Price R.cat}
    (u : Q.SumPrice P R.ev) (c : ∀ i, (P i).Complete) (k : R.Cross P)
    (s : Q.InverseSummit (fun n => ⟨_,x n⟩) (fun n => ⟨X.back n⟩)) :
    CheapIn Q (fun n => ⟨_,x n⟩) (fun n => ⟨X.back n⟩) := by
  have h (i) := s.map (R.exact i) (u.mapBounded i)
  choose A t m using fun i => twr_apex X x i (c i) (h i)
  obtain ⟨B,l,e,w⟩ := G.glue_twr X (fun i => (A i).obj) t
    (fun i j a => (k a).twr_extend (X := (G.focus D twr j).obj X) (A := A i) (B := A j)
      (fun n => x n j) (h j).bounded (t := t j) (m j))
  have b : R.all.prop B := fun i => (R.atVtx i).stable.of_iso (A i).2 (w 0 i).choose
  refine ⟨⟨B,b⟩,fun n => ⟨l n⟩,fun n => R.all.prop.hom_ext (e n),u.tendsto_cost (fun i => ?_)⟩
  refine (m i).congr (fun n => ?_)
  obtain ⟨d,r⟩ := w n i
  let d' : A i ≅ (R.ev i).obj ⟨B,b⟩ := (R.atVtx i).prop.isoMk d
  unfold focusCost'
  rw [← (P i).cost_iso_comp d'.hom _]
  exact congrArg _ ((R.atVtx i).prop.hom_ext r.symm)

end Inverse

private theorem inverse [Fintype G.Obj] {Q : Price R.cat}
    (u : Q.SumPrice P R.ev) (c : ∀ i, (P i).Complete) (k : R.Cross P)
    {Y : ℕ → R.cat} {g : ∀ n, Y (n+1) ⟶ Y n}
    (s : Q.InverseSummit Y g) : CheapIn Q Y g := by
  let X := twr.mk (fun n => (Y n).obj) (fun n => (g n).hom)
  have e : g = fun n => ⟨X.back n⟩ :=
    funext fun n => R.all.prop.hom_ext (twr.mk_back
      (fun n => (Y n).obj) (fun n => (g n).hom) n).symm
  rw [e] at s ⊢
  exact twr_inverse X (fun n => (Y n).2) u c k s


theorem complete [Fintype G.Obj] {Q : Price R.cat}
    (u : Q.SumPrice P R.ev) (c : ∀ i, (P i).Complete) (k : R.Cross P) :
    Q.Complete :=
  ⟨fun _ _ => direct u c k, fun _ _ => inverse u c k⟩

end Cast
end OAI.NumberTheory.Langlands.Price
