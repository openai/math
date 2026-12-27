module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonDawn

/-!
# Pin soundness and activation at critical width

Two-axis specialization of Dawn. Lay out a stage with a single leaf.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat WX

variable {C : Context} {W : WX C}

@[expose] public section
structure Pair (i j : W.I) : Prop where
  ne : i ≠ j
  all (k) : k = i ∨ k = j

lemma Pair.flip {i j : W.I} (P : Pair i j) : Pair j i :=
  ⟨P.ne.symm,fun k => (P.all k).symm⟩

def Centered (i : W.I) (x : Wrd W.I) : Prop :=
  ∃ y : Wrd Unit, x = y.reaxis (fun _ => i)

lemma centered_one (i : W.I) : Centered i 1 := ⟨1,rfl⟩

structure Border (t : W.T) (j : W.I) (d : ℝ) : Prop where
  leg : t.leg = 0
  seam : t.twist.seam = 0
  width (a) : t.twist.width j a = d
end

open Critical
open Ribbon.Glaze

private def Test (x y : W.Box) :=
  x.Sound ∧ ∃ r : x.Refines y, IsIso r.hom

private lemma Test.same {x y z : W.Box} (a : Test x y) (s : y.Same z) : Test x z := by
  obtain ⟨b,r,_⟩ := a
  have p := s.refines
  have q := s.symm.refines
  have := p.isIso q
  exact ⟨b,r.trans p,by rw [← r.hom_comp p]; infer_instance⟩


private lemma stage_test [Nonempty W.α] (S : Stage W) (v : W.Plc) (k l : W.Depth) :
    Test (S.port v k l []) (S.port v k l S.l) := by
  rw [← S.pane_port,S.port_eq]
  refine ⟨(S.pane.capB v k l).sound,S.pane_band ..,?_⟩
  have f : FitsAt C S.pane.X S.X v := fun i =>
    (Ribbon.Restrict.pane (S.X i)).fits (S.pane.h.valid i) (S.h.valid i) _
  have r := S.beam_lifts v k l f
  obtain ⟨m,e⟩ := S.crosses v k l f
  let n := (S.pane.capB v k l).rep.backIso (S.capB v k l).rep m
  have h := (S.pane.capB v k l).lifts_back (S.capB v k l) m.hom
  rw [funext e] at h
  rw [r.inject h]
  exact n.isIso_hom

private lemma to_spoke (E : Seam) (c : E.Compact) (h : 0 ≤ E) :
    ∃ w : Spoke, w.Valid ∧ w.seam = E := by
  let w : Spoke := fun g =>
    ⟨_,fun t => h _,E.smooth.contDiff g,by
      obtain ⟨L,t⟩ := c
      exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (fun _ h => abs_le.mp (t _ h))⟩
  have v : w.Valid := by
    obtain ⟨F,t⟩ := E.level'
    refine ⟨F,fun g g' e => ?_⟩
    ext l
    apply t
    ext <;> simp [e]
  exact ⟨w,v,by ext z; exact v.apply z⟩

variable [Subsingleton W.α] [Nonempty W.α] {i j : W.I}

private lemma layout (P : Pair i j) {E} (r : Route i j E) {t : W.T}
    (b : Border t j E.val.nu) (y : Wrd Unit) :
    ∃ S : Stage W, S.r = i ∧ S.l = [j] ∧ S.base = t ∧
      S.w = (fun _ => y.reaxis fun _ => i) ∧ S.cut j = edge i j E := by
  obtain ⟨w,v,e⟩ := to_spoke (revCut E).val r.flip.compact (revCut E).2
  let p : W.Pose := ⟨i,[j],by simp [P.ne]⟩
  let X (a : W.α) : Ribbon := {
    star := ⟨{W.k a i,W.k a j},W.k a i,by simp,fun _ => w⟩
    base := Function.extend (W.k a) (fun k => t.twist.pole k a) (fun _ => C.R.ref)
    coeff := y }
  have base (a k) : (X a).base (W.k a k) = _ :=
    (W.k a).injective.extend_apply (fun k => t.twist.pole k a) (fun _ => C.R.ref) k
  have outside (a x) (hx : x ∉ W.range a) : (X a).base x = C.R.ref :=
    Function.extend_apply' (fun k => t.twist.pole k a) (fun _ => C.R.ref) _ hx
  have face (a x) : x ∈ (X a).star.face ↔ x ∈ W.range a := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl) <;> exact ⟨_,rfl⟩
    · rintro ⟨k,rfl⟩
      simpa using P.all k

  have leaves (a) : (X a).leaves = {W.k a j} := by
    simp [X, Ribbon.leaves, P.ne]
  have axes (a) : (X a).axes C ⊆ W.range a := by
    rintro x (h|h)
    · exact (face a _).mp h
    · by_contra n; exact h (outside _ _ n)
  have valid (a) : (X a).Valid C := by
    refine ⟨(Set.finite_range _).subset (axes a),
      (axes a).trans (W.allows a).range_subset,fun _ _ => v,fun x hx => ?_,zero_lt_one⟩
    rw [Ribbon.width,outside a x ((face a x).not.mp hx)]
    exact C.R.width_ref.symm ▸ C.R.b_pos.le
  have sample : W.Sample X := by
    refine ⟨?_,.inl W.b.light_finite,axes⟩
    let a := Classical.arbitrary W.α
    rw [show X = fun _ => X a by funext k; rw [Subsingleton.elim k a]]
    exact .const _ (valid a)
  have h : p.Lays X := by
    refine ⟨sample,fun _ => rfl,fun a => ?_⟩
    have : p.leaves = {j} := by ext; simp [p,NodePose.mem_leaves]
    rw [leaves,this,Finset.map_singleton]
  have flat : Flat t := ⟨b.leg,b.seam⟩
  have m : w.mass = E.val.nu := by
    change w.seam.mu = _
    rw [e]
    exact E.val.mu_transpose
  have crit (a) : (X a).Critical := by
    intro x hx
    rw [leaves] at hx
    obtain rfl := Finset.mem_singleton.mp hx
    rw [Ribbon.width, base]
    have z := b.width a
    change width t j a = _ at z
    rw [flat.width_eq] at z
    exact z.trans m.symm
  refine ⟨⟨_,_,h,crit⟩,rfl,rfl,?_,rfl,?_⟩
  · have : sample.base = t.twist.pole := funext fun k =>
      Ctrl.ext (funext fun a => base a k)
    exact (congrArg LegTwist.rectangle this).trans flat.eq.symm
  · rw [← Route.edge_rev]
    apply Subtype.ext
    change LegTwist.pair j i (h.seam j) = LegTwist.pair j i _
    refine congrArg _ (Ctrl.ext (funext fun a => ?_))
    rw [h.seam_apply (show j ∈ p.leaves by simp [p,NodePose.mem_leaves])]
    exact e

private lemma pin_test (P : Pair i j) {E} (r : Route i j E) {t : W.T}
    (b : Border t j E.val.nu) {x} (h : Centered i x) (m : Msg) (s : Cut ℝ) :
    Test (((m.line i s).tray x).box t) (((r.joint m s).tray x).box t) := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨S,root,l,base,w,cut⟩ := layout P r b y
  let v : W.Plc := Places.const _ (.finite m.p)
  let d : W.Depth := Ctrl.const _ s.val
  have mark : S.mark v 0 d = m.q W i s := by
    apply Subtype.ext
    rw [Stage.mark,root,sub_zero,coe_pin,sup_eq_left.mpr (show 0 ≤ d from fun _ => s.2),
      pole_apply,Places.uniform_single]
    rfl
  have top : S.top (v.single (-0)) = t := by simp [Stage.top,base]
  have cell ks : S.port v 0 d ks =
      (⟨⟨_,m.q W i s :: ks.map S.cut⟩,t⟩ : W.Box) :=
    Box.ext w (congrArg (· :: ks.map S.cut) mark) top
  have z := stage_test S v 0 d
  rw [cell,cell,l,List.map_cons,cut] at z
  exact Test.same z ⟨⟨rfl,.swap ..⟩,rfl⟩

omit [Subsingleton W.α] [Nonempty W.α] in
private lemma Test.ink {p q : Sheet W} {t} {x} (a : p.Turn t q t)
    (h : Test ((p.tray x).box t) ((q.tray x).box t)) : IsIso (a.ink x) := by
  obtain ⟨_,f,g⟩ := h
  have e : IsIso f.sends.hom := g
  rw [Box.SendsG.hom_mk] at e
  exact e

public lemma Route.bright (P : Pair i j) {E} (r : Route i j E) {t : W.T}
    (b : Border t j E.val.nu) {x} (h : Centered i x) (m : Msg) (s : Cut ℝ) :
    IsIso (((r.reach m s).turn t).ink x) :=
  Test.ink _ (pin_test P r b h m s)

private lemma artificial (d : ℝ) (hd : 0 ≤ d) :
    ∃ E : Cut Seam, E.val.nu = d ∧ E.val.Compact := by
  obtain ⟨E,e,b,_⟩ := runway (Classical.arbitrary _) 0
  refine ⟨⟨(d / E.nu) • E,smul_nonneg (by positivity) b.nonneg⟩,?_,?_⟩
  · change ((d / E.nu) • E).nu = _
    simp [e.ne']
  · exact (b.span.compact b.nonneg).smul _

public lemma Msg.sunny (P : Pair i j) {t : W.T} {d : ℝ}
    (b : Border t j d) (hd : 0 ≤ d) {x} (h : Centered i x) (m : Msg) (s : Cut ℝ) :
    (((m.line i s).tray x).box t).Sound := by
  obtain ⟨E,rfl,k⟩ := artificial d hd
  exact (pin_test P (show Route i j E from ⟨P.ne,k⟩) b h m s).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
