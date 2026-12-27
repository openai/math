module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals.RemovalsContract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RailTint


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.P3.Telescope

open SharedCat Stars Meter
attribute [local instance] piBip

variable {C : Type*} [Category* C] [Preadditive C]
variable {m : Meter C} [m.Lawful] {D : ℕ → ℝ}
variable {ι G : Type} [Group G] [LinearOrder ι]
variable {P : Aster ι G → Prop} {bw : ι → ℝ} {ℓ c : ℝ} {J Q : Finset ι}
variable {X : Subtype P ⥤ C} {n : ℤ}

/-! ### Diagonal sum of removals -/

namespace Fleet

variable {I : Type} {X : I → (Subsets J ⥤ C)} {Y : Subsets J ⥤ C}
variable (p : Parts X Y) (r : ∀ i, Removals (X i))
variable {s t : Subsets J} {d : ι}
omit [LinearOrder ι]

private def cut (h : AddsFr d s t) : Y.obj t ⟶ Y.obj s :=
  (p.map ((evaluation ..).obj t)).diag
    (p.map ((evaluation ..).obj s)) (fun i => (r i).r h)


@[reassoc]
private lemma cut_π (h : AddsFr d s t) (i) :
    cut p r h ≫ (p.π i).app s = (p.π i).app t ≫ (r i).r h :=
  (p.map ((evaluation ..).obj t)).diag_π
    (p.map ((evaluation ..).obj s)) (fun i => (r i).r h) i

private lemma ext (s : Subsets J) {T : C} {f g : T ⟶ Y.obj s}
    (e : ∀ i, f ≫ (p.π i).app s = g ≫ (p.π i).app s) :
    f = g :=
  (p.map ((evaluation ..).obj s)).π_ext e

private def merge : Removals Y where
  r h := cut p r h
  retract h := ext p _ fun i => by
    rw [Category.assoc,cut_π,NatTrans.naturality_assoc,Removals.retract,
      Category.comp_id,Category.id_comp]
  naturality h h' l := ext p _ fun i => by
    rw [Category.assoc,cut_π,NatTrans.naturality_assoc,Removals.naturality,
      Category.assoc,NatTrans.naturality,cut_π_assoc]

private lemma proj (i) : (merge p r).Rel (r i) (p.π i) :=
  ⟨fun h => cut_π p r h i⟩

end Fleet

namespace Convoy

variable {I : ℕ → Type} {Y : ∀ j, I j → (Subsets J ⥤ C)}
  {Z : ℕ → Subsets J ⥤ C}
variable (p : ∀ j, Parts (Y j) (Z j))
  (r : ∀ j i, Removals (Y j i))

private def pack : Removals (bus Z) where
  r h j := (Fleet.merge (p j) (r j)).r h
  retract _ := funext fun _ => Removals.retract ..
  naturality _ _ _ := funext fun _ => Removals.naturality ..

variable {d : ι} {s t : Subsets J}

omit [LinearOrder ι] in
private lemma push (b) (h : AddsFr d s t) (j i) :
    (((pack p r).residual b).app t ≫ (pack p r).r h) j ≫ ((p j).π i).app s =
      ((p j).π i).app t ≫ ((r j i).residual b).app t ≫ (r j i).r h := by
  rw [Pi.comp_apply]
  have E := ((pack p r).residual_map (Pi.eval _ j) b).symm
  have e : ((pack p r).residual b).app t j =
      ((Fleet.merge (p j) (r j)).residual b).app t := NatTrans.congr_app E t
  rw [e]
  change (_ ≫ (Fleet.merge (p j) (r j)).r h) ≫ _ = _
  erw [Category.assoc,(Fleet.proj ..).comm,(Fleet.proj ..).residual_app_assoc]

variable (map : ∀ s t (f : s ⟶ t),
    m.Good (D ∘ Sigma.fst) (fun i : Sigma I => (Y i.1 i.2).map f))
variable (cut : ∀ d s t (h : AddsFr d s t),
    m.Good (D ∘ Sigma.fst) (fun i : Sigma I => (r i.1 i.2).r h))

include map cut in
omit [LinearOrder ι] in
private lemma good (b t) :
    m.Good (D ∘ Sigma.fst)
      (fun i : Sigma I => ((r i.1 i.2).residual b).app t) := by
  have iden := (map t t (𝟙 _)).congr (fun _ => CategoryTheory.Functor.map_id _ _)
  induction b with
  | nil => exact iden
  | cons d b ih =>
    have q : m.Good (D ∘ Sigma.fst) (fun i : Sigma I => ((r i.1 i.2).proj d).app t) := by
      by_cases ht : d ∈ t.val
      · obtain ⟨s,h⟩ := AddsFr.of_mem ht
        exact (iden.sub ((cut _ _ _ h).comp (map _ _ h.hom))).congr
          fun _ => (Removals.proj_eq _ h).symm
      · simp only [Removals.proj_zero _ ht]
        exact .zero _
    exact q.comp ih

private def dye (m : Meter C) [m.Lawful] (D : ℕ → ℝ) (Q : Finset ι) (s) :
    Color flat ((bus Z).obj s) :=
  swatch m D (¬ s.val ⊆ Q) (fun j i => ((p j).π i).app s)

include map in
private def tint (Q : Finset ι) : Tint flat (bus Z) where
  app := dye p m D Q
  map {s t} f := by
    intro W w h
    rw [dye,mem_swatch] at h ⊢
    exact ((h.mono (fun hs (ht : t.val ⊆ Q) => hs ((show s.val ⊆ t.val from f.le).trans ht))).post (map s t f)).congr fun i => by
      rw [Pi.comp_apply]
      change _ = (w i.1 ≫ (Z i.1).map f) ≫ _
      erw [Category.assoc,Category.assoc,NatTrans.naturality]

variable [∀ j, Fintype (I j)]

include map cut in
private lemma removal (b : List ι) (h : AddsFr d s t)
    (few : Few D I)
    (thin : m.Thin (D ∘ Sigma.fst)
      (fun i : Sigma I => ((r i.1 i.2).residual Q.toList).app t))
    (before : d ∉ Q → Q.toList ⊆ b) :
    Color.Good (dye p m D Q t) (dye p m D Q s)
      (((pack p r).residual b).app t ≫ (pack p r).r h) := by
  intro W w hw
  rw [dye,mem_swatch] at hw ⊢
  have after := (good r map cut b t).comp (cut _ _ _ h)
  have out := hw.post after
  refine (Permit.mk out.good ?_).congr ?_
  · intro hs
    by_cases ht : t.val ⊆ Q
    · exact out.sparse (not_not.mpr ht)
    have hd : d ∉ Q := by
      intro hh
      apply ht
      rw [← h.insert_eq]
      exact Finset.insert_subset hh (not_not.mp hs)
    refine (Sparse.diagonal few hw.good thin after).congr fun i => ?_
    have e := (r i.1 i.2).residual_comp_residual (r i.1 i.2) (before hd)
    have E := NatTrans.congr_app e t
    rw [NatTrans.comp_app] at E
    erw [← Category.assoc ((Removals.residual _ Q.toList).app t), E]
  · intro i
    erw [Pi.comp_apply,Category.assoc,Category.assoc,push]

include map cut in
private lemma clears [HasFiniteBiproducts C] (few : Few D I) (sub : Q ⊆ J)
    (thin : ∀ t, m.Thin (D ∘ Sigma.fst)
      (fun i : Sigma I => ((r i.1 i.2).residual Q.toList).app t))
    (hn : n < (J.card : ℤ)) :
    (cubeFr J).Contractible n (tint p map Q) := by
  refine (pack p r).contractible_ordered (Q.toList ++ J.toList)
    (by simp; exact fun _ h => h.elim (fun x => sub x) id) (by simpa [Finset.union_eq_right.mpr sub]) ?_
  intro b d after e s t h
  refine removal p r map cut b h few (thin t) (fun hd => ?_)
  rcases List.append_eq_append_iff.mp e with ⟨l,rfl,-⟩|⟨l,el,eq⟩
  · exact fun i hi => List.mem_append_left _ hi
  cases l with
  | nil => rw [el,List.append_nil]
  | cons x xs =>
    obtain rfl := (List.cons.inj eq).1
    exact (hd (Finset.mem_toList.mp (by rw [el]; simp))).elim

end Convoy

variable (hd : ∀ j, 0 ≤ D j) (est : Estimates m X bw Q.card)

include hd est in
private lemma list_done [HasFiniteBiproducts C] {I : ℕ → Type} [∀ j, Fintype (I j)]
    (sub : Q ⊆ J) (hn : n < (J.card : ℤ))
    (e : ∀ j, I j → Insertion P J)
    (meas : ∀ j i, (e j i).Measured ℓ bw c (D j))
    (few : Few D I)
    {Z : ℕ → Subsets J ⥤ C}
    (p : ∀ j, Parts (fun i => (e j i).diagram X) (Z j)) :
    ∃ z : Tint flat (bus Z), (cubeFr J).Contractible n z ∧
      ∀ s, z.app s = Convoy.dye p m D Q s := by
  let e' (i : Sigma I) := e i.1 i.2
  have gap (i : Sigma I) : Gap bw c (D i.1) (e' i) := {
    ctrl := fun s => ((meas _ _).plates s).ctrl (hd _)
    const := fun _ h _ => ((meas _ _).large _ h).2 _ _
    mass := (meas _ _).mass }
  obtain ⟨r,cut,thin⟩ := est.remove (d := D ∘ Sigma.fst) (fun _ => hd _) e'
    (fun i => (gap i).excess (hd _))
  have map (s t) (f : s ⟶ t) :
      m.Good (D ∘ Sigma.fst) (fun i => ((e' i).diagram X).map f) :=
    est.restrict (d := D ∘ Sigma.fst) (fun _ => hd _) (fun i => (gap i).ctrl s) (fun i => (gap i).ctrl t)
      (fun i => (e' i).stars.map f)
  exact ⟨_, Convoy.clears p (fun j i => r ⟨j,i⟩) map cut few sub
    (thin gap _ (by simp) Q.nodup_toList (fun _ h => sub (by simpa using h))) hn, fun _ => rfl⟩

/-! ### Splitting of a family of rails at one cell -/

namespace Drops

variable {E O : ℕ → C}
variable {l : ℕ → ℕ} (r : ∀ j, Rail (l j) C)
variable (e : ∀ j, Parts (r j).piece (E j)) (o : ∀ j, Parts (r j).overlap (O j))

/-- Strictly split difference. -/
private def Split (m : Meter C) [m.Lawful] (D : ℕ → ℝ) (t : Prop)
    (f : E ⟶ O) : Prop :=
  let x := swatch m D t (fun j => (e j).π)
  let y := swatch m D t (fun j => (o j).π)
  Color.Good x y f ∧ ∃ g : O ⟶ E, g ≫ f = 𝟙 _ ∧ Color.Good y x g

private abbrev diffs : E ⟶ O := fun j => (r j).diff (e j) (o j)

private abbrev I (l : ℕ → ℕ) := Σ j, Fin (l j + 1)
private abbrev L (l : ℕ → ℕ) := Σ j, Fin (l j)

private lemma forward (t)
    (hl : m.Good (D ∘ Sigma.fst) (fun i : L l => (r i.1).left i.2))
    (hr : m.Good (D ∘ Sigma.fst) (fun i : L l => (r i.1).right i.2)) :
    Color.Good (swatch m D t (fun j => (e j).π)) (swatch m D t (fun j => (o j).π))
      (diffs r e o) := by
  intro W f hf
  rw [mem_swatch] at hf ⊢
  have a := (hf.pull (fun i : L l => ⟨i.1,i.2.castSucc⟩)).post hl
  have b := (hf.pull (fun i : L l => ⟨i.1,i.2.succ⟩)).post hr
  refine (b.sub a).congr fun i => ?_
  unfold diffs
  erw [Pi.comp_apply,Category.assoc,Category.assoc,Category.assoc,
    Rail.diff_π, comp_sub]

variable {r} {V : ℕ → C}
variable (legs : ∀ j, (r j).Legs (V j)) (lift : ∀ j i, (r j).overlap i ⟶ V j)

private def prefixSum (j) (s : Fin (l j + 1)) : O j ⟶ V j :=
  ∑ i, if i.val < s.val then (o j).π i ≫ lift j i else 0

private lemma jump (j) (s : Fin (l j)) :
    prefixSum o lift j s.succ - prefixSum o lift j s.castSucc =
      (o j).π s ≫ lift j s := by
  unfold prefixSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
  · simp
  · intro b _ ne
    simp only [Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> first | omega | exact sub_self _
  · simp

private def back : O ⟶ E :=
  fun j => (e j).lift fun s => prefixSum o lift j s ≫ (legs j).π s

private lemma right
    (h : ∀ j i, lift j i ≫ (legs j).π i.succ ≫ (r j).right i = 𝟙 _) :
    back e o legs lift ≫ diffs r e o = 𝟙 _ := by
  unfold back diffs
  refine funext fun j => (o j).π_ext fun i => ?_
  rw [Pi.id_apply,Pi.comp_apply,Category.assoc,Rail.diff_π,comp_sub,
    Parts.lift_π_assoc,Parts.lift_π_assoc,Category.assoc,Category.assoc,
    Rail.Legs.eq,← sub_comp,jump,Category.assoc,h,Category.comp_id,Category.id_comp]

private lemma backward (t)
    (hl : m.Good (D ∘ Sigma.fst) (fun i : I l => (legs i.1).π i.2))
    (hp : m.Good (D ∘ Sigma.fst) (fun i : L l => lift i.1 i.2))
    (few : Few D (fun j => Fin (l j))) :
    Color.Good (swatch m D t (fun j => (o j).π)) (swatch m D t (fun j => (e j).π))
      (back e o legs lift) := by
  intro W f hf
  rw [mem_swatch] at hf ⊢
  have a : m.Permit D Sigma.fst t (S := W)
      (fun i : I l => f i.1 ≫ prefixSum o lift i.1 i.2) := by
    simp only [prefixSum,comp_sum]
    refine Permit.sum _ ?_ (few.moderate.comp Sigma.fst)
    refine Permit.supports (fun x => x.2.val < x.1.2.val) ?_ ?_
    · refine ((hf.post hp).pull (fun x :
          {x : Σ i : I l, Fin (l i.1) // x.2.val < x.1.2.val} => ⟨x.val.1.1,x.val.2⟩)).congr fun x => ?_
      rw [_root_.ite_eq_left x.property]
      exact Category.assoc ..
    · intro x hx
      rw [_root_.ite_eq_right hx,comp_zero]
  refine (a.post hl).congr fun i => ?_
  unfold back
  erw [Pi.comp_apply,Category.assoc,Category.assoc,Parts.lift_π]

end Drops

open Drops

omit [LinearOrder ι] in
private lemma few {t : ℕ → Thread P} (meas : ∀ j, (t j).Measured c (D j)) :
    Few D (fun j => Fin ((t j).len+1)) ∧ Few D (fun j => Fin ((t j).len)) := by
  have h j : (t j).len + 1 ≤ Real.exp c * Real.exp |D j| :=
    (meas j).length.trans (by
      rw [← Real.exp_add,add_comm (D j) c]
      gcongr
      exact le_abs_self _)
  refine ⟨⟨Real.exp c,by positivity,fun j => ?_⟩,⟨Real.exp c,by positivity,fun j => ?_⟩⟩
  · simpa using h j
  · rw [Fintype.card_fin]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (h j)

include hd est in
omit [LinearOrder ι] in
private lemma dominant {t : ℕ → Thread P} (meas : ∀ j, (t j).Measured c (D j))
    {E O : ℕ → C}
    (e : ∀ j, Parts ((t j).eval X).piece (E j))
    (o : ∀ j, Parts ((t j).eval X).overlap (O j)) (tag : Prop) :
    Drops.Split (fun j => (t j).eval X) e o m D tag (diffs _ e o) := by
  let l j := (t j).len
  have cp j i := ((meas j).piece i).ctrl (hd j)
  have co j i := ((meas j).overlap i).ctrl (hd j)
  constructor
  · refine forward (fun j => (t j).eval X) e o tag ?_ ?_
    · exact est.restrict (d := D ∘ Sigma.fst) (fun _ => hd _) (fun _ => cp _ _) (fun _ => co _ _)
        (fun i : L l => (t i.1).rail.left i.2)
    · exact est.restrict (d := D ∘ Sigma.fst) (fun _ => hd _) (fun _ => cp _ _) (fun _ => co _ _)
        (fun i : L l => (t i.1).rail.right i.2)
  choose V v pieces overlaps using fun j => (meas j).dominant
  have cv j := (v j).ctrl (hd j)
  let left j i : V j ⟶ (t j).piece i := homOfLE (pieces j i).le
  let right j i : V j ⟶ (t j).overlap i := homOfLE (overlaps j i).le
  have sub j i : Subwindows (V j).val ((t j).overlap i).val :=
    ⟨(overlaps j i).face,(overlaps j i).root,(overlaps j i).wind⟩
  obtain ⟨lift,p,g⟩ := est.split (d := D ∘ Sigma.fst)
    (fun _ => hd _) (fun _ => cv _) (fun _ => co _ _) (fun _ => sub _ _)
    (fun i : L l => right i.1 i.2)
  let legs (j) : ((t j).eval X).Legs (X.obj (V j)) := {
    π := fun i => X.map (left j i)
    eq := fun i => by
      change _ ≫ X.map _ = _ ≫ X.map _
      rw [← X.map_comp,← X.map_comp]; rfl }
  refine ⟨back e o legs (fun j i => lift ⟨j,i⟩), Drops.right _ _ _ _ ?_,
    backward _ _ _ _ tag ?_ p (few meas).2⟩
  · intro j i
    change _ ≫ X.map _ ≫ X.map _ = _
    rw [← X.map_comp]
    exact g _
  · exact est.restrict (d := D ∘ Sigma.fst) (fun _ => hd _) (fun _ => cv _) (fun _ => cp _ _)
      (fun i : I l => left i.1 i.2)

/-! ### Assembling colors over a rail kernel -/

section

variable {l : ℕ → ℕ} (r : ∀ j, Rail (l j) (Subsets J ⥤ C))
variable {Y E O : ℕ → Subsets J ⥤ C}
variable (w : ∀ j, (r j).Legs (Y j))
variable (p : ∀ j, Parts (r j).piece (E j)) (o : ∀ j, Parts (r j).overlap (O j))

private def inc : bus Y ⟶ bus E where
  app s j := ((w j).app s).ι ((p j).map ((evaluation ..).obj s))
  naturality s t f := funext fun j => by
    erw [Pi.comp_apply, Pi.comp_apply, ← Rail.Legs.ι_app, ← Rail.Legs.ι_app]
    exact ((w j).ι (p j)).naturality f

private def diff : bus E ⟶ bus O where
  app s := diffs (fun j => (r j).app s)
    (fun j => (p j).map ((evaluation ..).obj s)) (fun j => (o j).map ((evaluation ..).obj s))
  naturality s t f := funext fun j => by
    rw [Pi.comp_apply, Pi.comp_apply]
    unfold diffs
    erw [← Rail.diff_app, ← Rail.diff_app]
    exact ((r j).diff (p j) (o j)).naturality f

variable [HasFiniteBiproducts C]
variable (y : Tint flat (bus Y)) (piece : Tint flat (bus E)) (overlap : Tint flat (bus O))

private lemma stitch (core : ∀ j s, Rail.Core ((w j).app s))
    (hy : ∀ s, y.app s = swatch m D (¬ s.val ⊆ Q) (fun j => ((w j).app s).π))
    (hp : ∀ s, piece.app s = Convoy.dye p m D Q s)
    (ho : ∀ s, overlap.app s = Convoy.dye o m D Q s)
    (cp : (cubeFr J).Contractible n piece)
    (co : (cubeFr J).Contractible n overlap)
    (split : ∀ s, Split (fun j => (r j).app s)
      (fun j => (p j).map ((evaluation ..).obj s)) (fun j => (o j).map ((evaluation ..).obj s))
      m D (¬ s.val ⊆ Q) ((diff r p o).app s)) :
    (cubeFr J).Contractible n y := by
  let P (j s) : Parts ((r j).app s).piece ((E j).obj s) := (p j).map ((evaluation ..).obj s)
  let O' (j s) : Parts ((r j).app s).overlap ((O j).obj s) := (o j).map ((evaluation ..).obj s)
  choose b left carry using fun s => (split s).2
  refine Cell.Contractible.of_kernel _ (inc r w p) (diff r p o) b cp co ?_ ?_ ?_ left ?_ ?_ ?_
  · exact NatTrans.ext (funext fun s => funext fun j => ((w j).app s).ι_diff (P j s) (O' j s))
  · exact fun s => (Pi.mono_iff _).mpr fun j => (core j s).mono_ι (P j s)
  · intro s T f h
    choose g hg using fun j => (core j s).factor (P j s) (O' j s) (f j) (congrFun h j)
    exact ⟨g,funext hg⟩
  · intro s Z f
    rw [hp,hy]
    erw [Convoy.dye,mem_swatch,mem_swatch]
    have e (j i) :
        (f ≫ (inc r w p).app s) j ≫ ((p j).π i).app s =
          f j ≫ ((w j).app s).π i := by
      change (f j ≫ _) ≫ (P j s).π i = _
      exact (Category.assoc ..).trans (congrArg (f j ≫ ·) (((w j).app s).ι_π (P j s) i))
    exact ⟨fun h => h.congr (fun _ => e _ _),fun h => h.congr (fun _ => (e _ _).symm)⟩
  · intro s
    rw [hp,ho]
    exact (split s).1
  · intro s
    rw [hp,ho]
    exact carry s

end

variable [HasFiniteBiproducts C]

include hd est

public lemma Estimates.rows : Rows m D X Q ℓ bw c := by
  intro R J tape sub meas Y w core y hy n hn
  let r j := (tape j).eval X
  suffices ∀ {E O : ℕ → Subsets J ⥤ C}
      (_ : ∀ j, Parts (r j).piece (E j)) (_ : ∀ j, Parts (r j).overlap (O j)),
      (cubeFr J).Contractible n y from
    this (fun _ => Parts.product .finite) (fun _ => Parts.product .finite)
  intro E O p o
  obtain ⟨fewP,fewO⟩ := few fun j => (meas j).thread ⟨_,Finset.empty_subset _⟩
  obtain ⟨piece,cp,hp⟩ := list_done hd est sub hn (fun j => (tape j).piece)
    (fun j => (meas j).piece) fewP p
  obtain ⟨overlap,co,ho⟩ := list_done hd est sub hn (fun j => (tape j).overlap)
    (fun j => (meas j).overlap) fewO o
  refine stitch r w p o y piece overlap core hy hp ho cp co fun s =>
    dominant hd est (fun j => (meas j).thread s) _ _ _

end BSD.P3.Telescope

end OAI.NumberTheory.BirchSwinnertonDyer
