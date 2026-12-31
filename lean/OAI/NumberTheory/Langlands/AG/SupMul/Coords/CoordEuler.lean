module

public import OAI.NumberTheory.Langlands.AG.SupMul.SupEuler
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Coordinate normalization for supported Euler products -/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.SupMul

open Space locus QC

variable {k : Type} [Field k] {X Y : Space k} {ι : Type}

/-- Relative affine coordinates, on test points. The index may contain
extra functions (not in the list). -/
structure Coords (f : X ⟶ Y) (x : ι → (QC.unit X).Sec) (l : List ι) : Prop where
  nodup : l.Nodup
  ext {A : CommAlgCat.{0} k} (u v : X A) :
    f.app u = f.app v → (∀ i ∈ l, (x i).eval u = (x i).eval v) → u = v
  lift {A : CommAlgCat.{0} k} (y : Y A) (w : ι → A) :
    ∃ u, f.app u = y ∧ ∀ i ∈ l, (x i).eval u = w i

lemma Coords.aff (Y : Space k) {l : List ι} (hd : l.Nodup) (ha : ∀ i, i ∈ l) :
    Coords (AffSpace.π Y ι) (AffSpace.coord Y) l :=
  ⟨hd, fun _ _ e h ↦ Prod.ext e (funext (fun i ↦ h i (ha i))), fun y w ↦
    ⟨⟨y, w⟩, rfl, fun _ _ ↦ rfl⟩⟩

namespace Coords

variable {f : X ⟶ Y} {x : ι → (QC.unit X).Sec} {l : List ι} {i : ι}

lemma liftMap (h : Coords f x l) {Z : Space k} (g : Z ⟶ Y) (y : ι → (QC.unit Z).Sec) :
    ∃ p : Z ⟶ X, p ≫ f = g ∧ ∀ {A : CommAlgCat.{0} k} (z : Z A) i,
      i ∈ l → (x i).eval (p.app z) = (y i).eval z := by
  choose w e t using fun {A : CommAlgCat.{0} k} (z : Z A) ↦
    h.lift (g.app z) (fun i ↦ (y i).eval z)
  refine ⟨⟨w, ?_⟩, Space.hom_ext @e, t⟩
  intro A B φ z
  refine h.ext _ _ (by rw [f.naturality, e, e, g.naturality]) ?_
  intro i hi
  rw [t _ i hi, ← (x i).naturality_unit φ rfl, t _ i hi, (y i).naturality_unit φ rfl]

lemma tail (h : Coords f x (i :: l)) :
    Coords ((x i).zeros.ι ≫ f) (fun j ↦ (x j).pull (x i).zeros.ι) l := by
  classical
  obtain ⟨hn, hd⟩ := List.nodup_cons.mp h.nodup
  refine ⟨hd, ?_, ?_⟩
  · intro A u v e ht
    refine Subtype.ext (h.ext _ _ e (List.forall_mem_cons.mpr ⟨?_, ht⟩))
    rw [(x i).mem_zeros.mp u.prop, (x i).mem_zeros.mp v.prop]
  · intro A y w
    obtain ⟨u, hu, hi⟩ := h.lift y (Function.update w i 0)
    obtain ⟨e, t⟩ := List.forall_mem_cons.mp hi
    rw [Function.update_self] at e
    exact ⟨⟨u, (x i).mem_zeros.mpr e⟩, hu, fun j hj ↦ (t j hj).trans
      (Function.update_of_ne (fun (he : j = i) ↦ hn (he ▸ hj)) ..)⟩

lemma empty (h : Coords f x []) : IsIso f := by
  rw [Space.isIso_iff_bijective]
  intro A
  exact ⟨fun u v e ↦ h.ext u v e (by simp), fun y ↦ (h.lift y 0).imp fun _ => And.left⟩

lemma split (h : Coords f x (i :: l)) :
    ∃ p : X ⟶ (x i).zeros.space, p ≫ (x i).zeros.ι ≫ f = f ∧ (x i).zeros.ι ≫ p = 𝟙 _ ∧
      IsIso (totalLift (M := QC.unit _) p (x i)) := by
  classical
  let j := (x i).zeros.ι
  let g := j ≫ f
  obtain ⟨p, hp, hpx⟩ := h.tail.liftMap f x
  have ef {A : CommAlgCat.{0} k} (u : X A) : g.app (p.app u) = f.app u := by
    change (p ≫ j ≫ f).app u = _
    rw [hp]
  refine ⟨p, hp, Space.hom_ext (fun _ z ↦ h.tail.ext _ _ (ef (j.app z)) (hpx (j.app z))), ?_⟩
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · intro u v e
    obtain ⟨ep, ei⟩ := Sigma.mk.inj e
    refine h.ext _ _ (by rw [← ef, ← ef, ep]) (List.forall_mem_cons.mpr ⟨ei.eq, ?_⟩)
    intro m hm
    rw [← hpx u m hm, ← hpx v m hm, ep]
  · rintro ⟨z, a⟩
    let w (m) := (x m).eval (j.app z)
    obtain ⟨u, eu, ex⟩ := h.lift (g.app z) (Function.update w i a)
    obtain ⟨ei, em⟩ := List.forall_mem_cons.mp ex
    rw [Function.update_self] at ei
    refine ⟨u, Sigma.mk.inj_iff.mpr ⟨h.tail.ext _ _ ((ef u).trans eu) ?_, heq_of_eq ei⟩⟩
    intro m hm
    exact (hpx u m hm).trans ((em m hm).trans (Function.update_of_ne (fun he ↦
      (List.nodup_cons.mp h.nodup).1 ((show m = i from he) ▸ hm)) ..))

private lemma rank (X : Space k) : (QC.unit X).HasRank 1 := (Line.one X).isLine

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatAPI k] [TotalChowAPI k]

lemma smooth (h : Coords f x l) : BSmooth f l.length := by
  induction l generalizing X with
  | nil => have := h.empty; exact BSmooth.iso _
  | cons i l ih =>
    obtain ⟨p, e, -, hj⟩ := h.split
    have hp : BSmooth p 1 :=
      (BSmooth.iso (totalLift (M := QC.unit _) p (x i))).comp (rank _).bsmooth
    have hh := hp.comp (ih h.tail)
    rw [e, add_comm] at hh
    exact hh

open Sec

private lemma zero_base {E : QC Y} {r} (he : E.HasRank r)
    (p : X ⟶ Y) (t : ((QC.pull p).obj E).Sec) (g)
    (sq : IsPullback g t.zeros.ι (toTotal (0 : E.Sec)) (totalLift p t))
    (e : t.zeros.ι ≫ p = g) :
    (zeroEuler E).base sq = euler t := by
  subst g
  let s : ((QC.pull p).obj E).Sec := 0
  have a := isPullback_total p E
  have b : IsPullback p s.toTotal (toTotal (0 : E.Sec)) (totalPull p E) :=
    .of_bot (.id_vert p) rfl a
  have hs := he.bsmooth
  have h := hs.strong.divide_base (hs.rep.of_section (toTotal_proj 0)) (toTotal_proj 0)
    a b (toTotal_proj s) (.id_vert p) (Op.unit Y)
  rw [flatOp_base hs.flat, Op.unit_base] at h
  change (zeroEuler E).base b = zeroEuler _ at h
  rw [euler, ← h, Op.base_base]
  rfl

private lemma flat_euler (t : (QC.unit X).Sec) (p : X ⟶ t.zeros.space)
    (e : t.zeros.ι ≫ p = 𝟙 _) (hj : IsIso (totalLift (M := QC.unit _) p t)) :
    (flatOp p).thenAs (euler t) e = Op.unit _ := by
  let E := QC.unit t.zeros.space
  let j := totalLift (M := E) p t
  let z := toTotal (0 : E.Sec)
  have b : IsPullback p (toTotal (0 : (QC.unit X).Sec)) z (totalPull p E) :=
    .of_bot (.id_vert p) rfl (isPullback_total p E)
  have s : IsPullback (𝟙 _) t.zeros.ι z j := by
    rw [← e]
    exact t.zeros_pb.paste_horiz b
  have hbase : (zeroEuler E).base s = euler t := zero_base (rank _) p t _ s e
  have hm := (rank t.zeros.space).bsmooth
  have hz : BRep z := hm.rep.of_section (toTotal_proj 0)
  have r := Op.interchange (zeroEuler E) (flatOp j) hz (BSmooth.iso j).rep s
    (Category.id_comp _) (s.w.symm.trans (Category.id_comp _))
  rw [hbase, flatOp_base (BSmooth.iso j).flat, flatOp_id, Op.thenAs_unit _ hz] at r
  have ej : j ≫ E.totalProj = p := rfl
  erw [← flatOp_thenAs hm.flat (BSmooth.iso j).flat ej,
    Op.assoc _ _ _ hm.rep (BSmooth.iso j).rep (hz.base s) ej e
      (s.w.symm.trans (Category.id_comp _)) (toTotal_proj 0), r]
  exact then_zeroEuler (rank _)

lemma then_head (h : Coords f x (i :: l)) :
    (flatOp f).thenOp (euler (x i)) = flatOp ((x i).zeros.ι ≫ f) := by
  obtain ⟨p, ep, e, hj⟩ := h.split
  have hp : BSmooth p 1 :=
    (BSmooth.iso (totalLift (M := QC.unit _) p (x i))).comp (rank _).bsmooth
  have g := h.tail.smooth
  rw [Op.thenOp, ← flatOp_thenAs g.flat hp.flat ep,
    Op.assoc _ _ _ g.rep hp.rep (hp.rep.of_section e) ep rfl e (Category.id_comp _),
    flat_euler _ p e hj, Op.thenAs_unit _ g.rep]

variable [CycleAPI k]

lemma then_single (h : Coords f x (i :: l)) :
    (flatOp f).thenOp (single (x i)) =
      (flatOp ((x i).zeros.ι ≫ f)).post ((x i).zerosIn subset_rfl) rfl := by
  let t := x i
  rw [single, eulerOn_of _ subset_rfl, ← h.then_head]
  exact Op.thenAs_post _ _ h.smooth.rep (t.zerosIn_proper (rank _) subset_rfl)
    (proper (t.isClosed_zeroSet (rank _).isBundle)).rep _ _ _ _

/-- Coordinate normalization: cutting successively reduces the smooth
orientation to identity, on supports. -/
lemma normalize (h : Coords f x l) :
    ∃ w : Y ⟶ locus (zeros x l), ∃ e : w ≫ incl _ ≫ f = 𝟙 _,
      (∀ (A : CommAlgCat.{0} k) (y : Y A) i, i ∈ l → (x i).eval ((w ≫ incl _).app y) = 0) ∧
      (flatOp f).thenOp (eulerList x l) = (Op.unit Y).post w e := by
  induction l generalizing X with
  | nil =>
    have := h.empty
    refine ⟨inv f ≫ univLift X, IsIso.inv_hom_id f, by simp, ?_⟩
    have g := (BSmooth.iso (inv f))
    have e := Op.thenEquiv_post h.smooth.rep (BEquiv.iso (inv f)) (flatOp f) (IsIso.inv_hom_id f)
    rw [← flatOp_iso, flatOp_thenAs h.smooth.flat g.flat, flatOp_id] at e
    have p := (proper (X := X) isClosed_univ).rep
    erw [eulerList, unit, Op.thenOp, Op.thenAs_post _ _ h.smooth.rep (proper_univLift X) p rfl
      rfl (Category.id_comp _) rfl, Op.thenAs_unit _ h.smooth.rep, ← e]
    exact Op.post_post _ (BEquiv.iso _).proper (proper_univLift X) (p.comp h.smooth.rep) _ _ _
  | cons i l ih =>
    let t := x i
    let j := t.zeros.ι
    let a := t.zeroSet
    let b := zeros x l
    let c := zeros x (i :: l)
    let d := zeros (fun m ↦ (x m).pull j) l
    have hd : ptMap j ⁻¹' b = d := (zeros_pull x l j).symm
    have mp : Set.MapsTo (ptMap j) d c := fun z hz ↦ ⟨⟨z, rfl⟩, hd.ge hz⟩
    let m := locus.map j mp
    obtain ⟨w, ew, tw, hw⟩ := ih h.tail
    refine ⟨w ≫ m, ew, ?_, ?_⟩
    · intro A y
      exact List.forall_mem_cons.mpr ⟨t.mem_zeros.mp ((w ≫ incl d).app y).prop, tw A y⟩
    have ha := (proper (t.isClosed_zeroSet (rank _).isBundle)).rep
    have hb := (proper (closed_zeros (rank _).isBundle x l)).rep
    have hc := (proper (closed_zeros (rank _).isBundle x (i :: l))).rep
    let R := interPB (s := a) (t := b) (u := c) rfl
    let z : _ ⟶ locus a := t.zerosIn subset_rfl
    have hz := t.zerosIn_proper (rank _) subset_rfl
    have sq : IsPullback m (incl d) (sub (show c ⊆ a from Set.inter_subset_left)) z :=
      .of_right (by exact pbEq j hd) rfl R
    have hm := hz.base sq.flip
    let β := (eulerList x l).base R
    have hy : β.base sq = eulerList (fun i ↦ (x i).pull j) l := by
      rw [← eulerList_pull (rank _) x l j]
      exact Op.base_base ..
    rw [eulerList]
    refine ( Op.assoc (flatOp f) (single t) β h.smooth.rep ha (hb.base R) rfl rfl
      (sub_incl _) rfl).symm.trans ?_
    have eo := h.then_single
    unfold Op.thenOp at eo hw
    erw [eo,
      Op.post_thenAs _ β hz (ha.comp h.smooth.rep) (hb.base R) sq rfl rfl rfl rfl, hy, hw]
    have q := hc.comp h.smooth.rep
    exact Op.post_post _ (.of_comp (ew.symm ▸ BProper.id Y) (hm.rep.comp q)) hm q ew rfl ew

end Coords
end OAI.NumberTheory.Langlands.AG.SupMul
