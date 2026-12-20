module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck.Construct
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxSubmodel
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI

/-!
# Relay and cube deck

On generic fibers, reorder factors to split off the vertical
renewal spectator on the right. This comparison is global and natural,
so allows transporting flat cuts by external cylinder on **any** positive
marker tail. No integral claim is needed here.

Concludes Deal.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.DeckBuild

open Sheet Pen Finset Mix Translation Conservation

section
variable {T : Tower} {D : Coh} [D.Coords]

lemma gen_mixed {F : Pen T D.C} {m u t} (f : F.IsMixed m u t) :
    F.gen.IsMixed m u t :=
  ⟨f.ex.gen,f.linear.gen,f.disjoint,f.tail,f.supp,f.dom⟩

lemma pd_mixed {F : Pen T D.C} {m} (f : F.PD m) :
    F.gen.IsMixed m ∅ 0 :=
  gen_mixed ⟨f.ex,f.linear,disjoint_empty_right _,.zero,
    by rw [union_empty,f.supp],
    by rw [mixedDom.empty_right_zero,f.dom]⟩

lemma ready {F G : Pen T D.G} {m n u v s t}
    (f : F.IsMixed m u t) (g : G.IsMixed n v s) (d : Disjoint (m ∪ u) (n ∪ v)) :
    F.Ready G :=
  .of_biexact (by rw [f.supp,g.supp]; exact d) f.lex g.lex f.linear g.linear

section
variable [T.Laws] [Pen.Laws]

/-- Global reordering iso, in generic fibers.

Here V is the renewed vertical factor, V₀ the old vertical factor,
Z the horizontal marker factor, J the renewal spectator.
A = V * Z; P = V₀ * Z. We replace V by V₀ * J and
then interchange to reach P * J. -/
lemma reorder {A P V Z V₀ J : Pen T D.G} {y z u : Finset ℕ}
    (hA : A.IsMixed (y ∪ z) u 0)
    (hP : P.IsMixed (y ∪ z) ∅ 0)
    (hV : V.IsMixed y u 0) (hZ : Z.IsMixed z ∅ 0)
    (h₀ : V₀.IsMixed y ∅ 0) (hJ : J.IsMixed ∅ u 0)
    (ap : A.Product V Z) (pj : P.Joint V₀ Z)
    {f} (cmp : (V₀.prod J).Iso V f) :
    ∃ (R : Pen T D.G), ∃ g,
      R.IsMixed (y ∪ z) u 0 ∧ R.Joint P J ∧ A.IsoOn R g A.dom ∧
      ∀ ⦃a b c⦄, a ∈ V₀.dom → b ∈ J.dom → c ∈ Z.dom →
        f (a+b) = (V.obj (a+b)).id →
        g (a+b+c) = (V₀.obj a).id * (J.obj b).swap (Z.obj c) := by
  -- Prepare products, support and domains
  let L := V₀.prod J
  have l := ready h₀ hJ (by simpa using hV.disjoint)
  have hL : L.IsMixed y u 0 := by
    simpa only [union_empty,empty_union,add_zero] using
      mixed_prod h₀ hJ l.product (l.ex h₀.ex hJ.ex) l.linear
  have sv : V.supp = L.supp := hV.supp.trans hL.supp.symm
  have dv : V.dom = L.dom := hV.dom.trans hL.dom.symm
  let B := L.prod Z
  have b := ready hL hZ (by rw [← hV.supp, ← hZ.supp]; exact ap.disjoint)
  have hB : B.IsMixed (y ∪ z) u 0 := by
    simpa only [union_empty,add_zero] using
      mixed_prod hL hZ b.product (b.ex hL.ex hZ.ex) b.linear
  let R := P.prod J
  have r := ready hP hJ (by simpa using hA.disjoint)
  have hR : R.IsMixed (y ∪ z) u 0 := by
    simpa only [union_empty,empty_union,add_zero] using
      mixed_prod hP hJ r.product (r.ex hP.ex hJ.ex) r.linear
  -- A ≅ B
  obtain ⟨ib,beq⟩ := ap.prodIso b.product
    hV.toDomain hZ.toDomain hL.toDomain hZ.toDomain sv rfl
    hA.lex hB.lex (Pen.Iso.symm cmp) (Pen.Iso.refl _)
  -- B ≅ R; use fourth unit to apply middle-four interchange
  let U : Pen T D.G := constant T 1
  have hu : U.IsOne := constant_isOne
  have zero : 0 ∈ U.dom := rfl
  obtain ⟨k,ik,keq⟩ := b.product.toJoint.middle
    l.product.toJoint (hu.joint_right hZ.act hZ.linear)
    r.product.toJoint pj (hu.joint_right hJ.act hJ.linear)
    hB.lex hR.lex (board h₀) (board hJ) (board hZ) (hu.toDomain.board ⟨_,zero⟩)
  have bi : A.dom ⊆ B.dom := (hA.dom.trans hB.dom.symm).subset
  have ri : A.dom ⊆ R.dom := (hA.dom.trans hR.dom.symm).subset
  refine ⟨R,_,hR,r.product.toJoint,IsoOn.trans (Pen.Iso.left ib bi)
    (IsoOn.mono ik (fun _ hx => ⟨bi hx,ri hx⟩)),?_⟩
  intro a j c ha hj hc he
  have ab := l.product.mem ha hj
  have av := dv.symm.subset ab
  have src := (cmp.on ⟨ab,av⟩).src
  rw [he, Ob.src_id, l.product.obj ha hj] at src
  have iid (x : D.G.Ob) : x.id.inv = x.id :=
    (Ob.iso_id _).inv_eq_of_right rfl (by simp)
  have braid := keq ha hj hc zero
  rw [add_zero, Ob.interchange, constant_obj, Ob.id_one, mul_one] at braid
  rw [beq ⟨av,ab⟩ ⟨hc,hc⟩, braid, he, iid, Pen.id, src, ← Ob.id_mul]
  exact Arr.comp_id (by rw [mul_assoc]; simp)

/-- Restrict to a marker tail, obtaining isomorphism there
and the cylinder-flat lift. -/
lemma restrict {A R P J : Pen T D.G} {m u : Finset ℕ}
    (a : A.IsMixed m u 0) (r : R.IsMixed m u 0)
    (p : P.IsMixed m ∅ 0) (j : J.IsMixed ∅ u 0)
    (joint : R.Joint P J) {g} (iso : A.IsoOn R g A.dom)
    {t : HMat ℕ} (w : t.Width m) (t0 : 0 ≤ t) :
    let B := A.over (mixedDom m u t)
    let Q := P.over (mixedDom m ∅ t)
    Q.IsMixed m ∅ t ∧ B.IsoOn (Q.tensR (J.obj 0)) g (mixedDom m ∅ t) ∧
    ∀ ⦃Y⦄, Q.FlatCut Y → ∃ X, B.FlatCut X ∧ ∀ ⦃x y⦄, x ∈ Q.dom → y ∈ J.dom →
      (g (x+y)).map (X (x+y)) = Y x * J.full y := by
  intro B Q
  let S := R.over (mixedDom m u t)
  have prod : S.Product Q J := by
    have h := shrink_prod p j joint t0 w
    rw [empty_union] at h
    exact h
  have s := shrink r t0 w
  have q := shrink p t0 w
  have i : B.IsoOn S g B.dom := (iso.mono (shrink_sub a t0)).over _ _
  refine ⟨q,?_,?_⟩
  · have sub : mixedDom m ∅ t ⊆ B.dom := mixedDom.mono_free (empty_subset _)
    have z : 0 ∈ J.dom := j.mem (by rw [mixedDom.empty_left]; exact HMat.Width.zero)
    refine (i.mono sub).of_eqOn (.refl ..) ?_
    apply Pen.EqOn.symm
    constructor
    · intro x hx
      have eq := prod.obj hx z
      rw [add_zero] at eq
      exact eq
    · intro x x' b hx hx' hb
      have eq := prod.map_left j.act hx hx' z hb
      rw [add_zero, add_zero] at eq
      exact eq
  · intro Y f
    have cyl := prod.cylR_flat s.lex q.lex j.ex q.linear j.linear (fun _ _ => Ob.flat _) f
    refine ⟨_,cyl.comap_iso (by exact fun _ h => h) i,?_⟩
    intro x y hx hy
    have xy := prod.mem hx hy
    rw [(i.isIso xy).epi.map_comap (by rw [(i.on xy).tgt]; exact cyl.le xy)]
    exact cyl.split hx hy
end

variable [T.Laws] [T.Levels] [T.Bridge] [Pen.Laws] [VMark.JointTheory]
    {Ps : GoodSet} [D.RRegular Ps] {G : QGroup}
    {n d : ℕ} {M : Mix T D n} [M.Core]
    {p : Fin d → Post n} {s : PhaseV T D Ps G} {ta tw : ℚ}

lemma Full.relay {V J A F : Pen T D.C} (h : Full M p V A F)
    (act : s.Actions (Y d)) (ju : Renew.Unary va J) (B : Box)
    {f} (cmp : ((s.vertical B B.mass).gen.prod J.gen).Iso V.gen f)
    (id : ∀ ⦃x u : HMat ℕ⦄, x.DP (Y d) → u.Width {va} →
      f (x+u) = (V.gen.obj (x+u)).id)
    (ta0 : 0 < ta) (tw0 : 0 < tw) :
    ∃ g, Relay s M J p B ta tw (core p ta tw A) g := by
  -- Inputs to reordering
  let V₀ := s.vertical B B.mass
  let P := s.slot (zs p) B B.mass
  let Z := M.pen (zFrame p)
  have v : V₀.PD (Y d) :=
    ⟨act.pd.ex.pushT _, act.pd.linear.pushT _, act.pd.supp, act.pd.dom⟩
  have law := act.jointLaw (room p).disjoint
  have joint : P.Joint V₀ Z := by
    unfold Z
    rw [M.pen_marker (apart_frames p).left rfl]
    exact (law.slot_product ..).toJoint
  have a := gen_mixed h.left.toIsMixed
  have j : J.IsMixed ∅ {va} 0 :=
    ⟨ju.toEx, ju.toLinear, disjoint_empty_left _, .zero,
      by rw [ju.supp, empty_union], by rw [ju.dom_eq, mixedDom.empty_left]⟩
  have pm := pd_mixed (law.slot_pd B B.mass)
  rw [marks_markers] at a
  -- Reorder globally; then restrict
  obtain ⟨R,g,r,both,iso,braid⟩ := reorder a pm (gen_mixed h.vert.toIsMixed)
    (gen_mixed (zFrame_mixed M p).toIsMixed) (pd_mixed v) (gen_mixed j)
    (h.mid.pushT _) (joint.pushT _) cmp
  have key : Y d ∪ zs p = (marks p).markers := (marks_markers p).symm
  rw [key] at pm r
  have t := tail_dp h.spread ta0 tw0
  obtain ⟨q,i,lift⟩ := restrict (gen_mixed h.left.toIsMixed) r pm (gen_mixed j) both iso
    t.width (t.pd.nonneg t.width.on)
  have uj {u : HMat ℕ} (hu : u.Width {va}) : u ∈ J.dom := by
    rw [ju.dom_eq]; exact hu
  refine ⟨g,q,i,?_,?_⟩
  · intro a w ha hw u hu
    have y := yWidth_dp (fun k => ta0.trans (ha k))
    have hy : yWidth a ∈ V₀.gen.dom := v.mem y.toPD
    have val : V₀.gen.obj (yWidth a) =
        D.η.ob ((s.phase (yWidth a)).fam.S B B.mass) := by
      change D.η.ob ((D.rf (s.V.obj (yWidth a))).S B B.mass) = _
      rw [act.obj y]; rfl
    have eq := braid hy (uj hu) (z_mem M h.spread (fun k => tw0.trans (hw k))) (id y hu)
    rw [val] at eq
    rw [diag, ← add_assoc, add_comm u]
    exact eq
  · intro X₀ x
    obtain ⟨X,flat,split⟩ := lift x
    refine ⟨X,flat,?_⟩
    intro a w ha hw u hu b
    rw [add_comm u]
    exact split (diag_mem_tail h.spread ha hw) (uj hu)
end

public theorem deal [Pen.Laws] [VMark.JointTheory] : Deal where
  exists_deck := by
    intro T _ _ _ W D _ _ _ _ _ _ Ps _ _ _ G i _ Q R K n M _ _ j o d v V Q' s p B ta tw
      axis gen hp _ bal ta0 tw0
    have vt := axis.vertical
    obtain ⟨A,F,h⟩ := full M hp ⟨vt.mixed B B.mass, vt.bun ..⟩
    have cmp : ((s.vertical B B.mass).gen.prod o.J.gen).Iso
        (V.pen B B.mass).gen (V.cmp B B.mass) := by
      rw [gen]; exact vt.cmp_iso ..
    obtain ⟨g,relay⟩ := h.relay axis.finalStage.toActions axis.renewal.valid.neutral B
      cmp (fun {_ _} => vt.cmp_id B B.mass) ta0 tw0
    exact ⟨_,F,g,h.deck bal,h.panel bal axis.pos ta0 tw0,relay⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.DeckBuild
