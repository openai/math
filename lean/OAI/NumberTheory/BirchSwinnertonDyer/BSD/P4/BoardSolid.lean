module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ColorGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ZoneReads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# The single-color case of board accuracy

Assign labels independently to each spoke and pin. With colors
determined at F, the slot is tuned at such a labeling: for any
fitting operator read at F, all its keys are heard even with the
color fixed to that of the labeling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat WZone
open scoped Classical Cut
variable {p : Nat.Primes}
variable {I : Type} {B : WBoard I}

namespace WBoard

structure Solid (B : WBoard I) (F : Level) : Prop where
  pin {r v q} : (r,v,q) ∈ B.pins → (pinColors F v q).Subsingleton
  edge {i r e} : (i,r,e) ∈ B.edges → (edgeColors F e).Subsingleton

lemma WFAt.exists_labels (h : B.WFAt p)
    (hp : ∀ r v q, (r,v,q) ∈ B.pins → q ≠ 0)
    (he : ∀ i r e, (i,r,e) ∈ B.edges → e ≠ 0) :
    ∃ g, B.Labels g := by
  have one (r : I) : ∃ g : GQ, ∀ v q, (r,v,q) ∈ B.pins →
      0 < q.val (g • PlaceOver.origin v).lab := by
    by_cases hr : ∃ v q, (r,v,q) ∈ B.pins
    · obtain ⟨v,q,hq⟩ := hr
      obtain ⟨g,hg⟩ := (h.pin hq).over.pin_pos (hp _ _ _ hq)
      exact ⟨g,fun _ _ hq' => by obtain ⟨rfl,rfl⟩ := h.pin_unique hq hq'; exact hg⟩
    · exact ⟨1,fun _ _ hq => (hr ⟨_,_,hq⟩).elim⟩
  choose a ha using one
  obtain ⟨depth,hd⟩ := h.levels
  have step (i : I) (f : ∀ r, depth r < depth i → GQ) : ∃ g : GQ,
      (∀ v q, (i,v,q) ∈ B.pins → 0 < q.val (g • PlaceOver.origin v).lab) ∧
      ∀ r e, ∀ he : (i,r,e) ∈ B.edges, ∃ t, 0 < e.val ⟨t,g / f r (hd he)⟩ := by
    by_cases hi : ∃ r e, (i,r,e) ∈ B.edges
    · obtain ⟨r,e,he'⟩ := hi
      obtain ⟨t,g,hg⟩ := edge_pos (he _ _ _ he')
      refine ⟨g * f r (hd he'),fun _ _ hq =>
        (h.disj (pin_mem_fst hq) (child_mem he')).elim,fun _ _ he'' => ⟨t,?_⟩⟩
      obtain ⟨rfl,rfl⟩ := h.spoke_unique he' he''
      simpa
    · exact ⟨a i,ha i,fun _ _ he' => (hi ⟨_,_,he'⟩).elim⟩
  choose op hop using step
  let g := (measure depth).wf.fix (C := fun _ => GQ) op
  have eq (i) : g i = op i (fun r _ => g r) := WellFounded.fix_eq ..
  refine ⟨g,?_,?_⟩
  · intro i v q hq
    rw [labels_pin,eq i]
    exact (hop _ _).1 _ _ hq
  · intro i r e he'
    rw [labels_edge,eq i]
    exact (hop i (fun r _ => g r)).2 _ _ he'

end WBoard

namespace Sense

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] (S : Sense R p I)

lemma board_labels (h : B.WFAt p) :
    (∃ g, B.Labels g) ∨ S.Killed (B.scuts p) 0 := by
  refine or_iff_not_imp_right.mpr fun hn => h.exists_labels ?_ ?_
  · rintro r v _ hq rfl
    exact hn (by simpa using S.board_pin_killed hq)
  · rintro i r _ he rfl
    have := S.board_edge_killed he
    have hz : (LegTwist.edgeCut i r 0 : Cut (STw p I)) = 0 :=
      map_zero (TMap.ofHom (LegTwist.pair i r)).cut
    exact hn (hz ▸ this)

variable {F : Level} {g : I → GQ}

/-! To merge the listening and color arguments, make
the color constraints optional throughout (`hue`). -/

namespace Paint
open LegTwist

structure Thin (ps : List (Cut (STw p I))) (F : Level) (g : I → GQ) (hue : Prop)
    (i j : I) (e : Cut Seam) : Prop where
  wf : (WKey.edge i j e).WF
  killed : S.Killed ps (edgeCut i j e)
  color : hue → ∀ c ∈ edgeColors F e, c = F.res (g i / g j)

def Cover (ps : List (Cut (STw p I))) (F : Level) (g : I → GQ) (hue : Prop) :
    WKey I → Prop
  | .glob => True
  | .edge i j a => ∃ e, e ≤ a ∧ Thin S ps F g hue i j e
  | .pin i v _ => ∃ q, Over v q ∧ S.Killed ps (STw.ordPin p i q) ∧
      (hue → ∀ w ∈ pinColors F v q, w = pinColor F v (g i))

variable {S} {ps : List (Cut (STw p I))} {hue : Prop} {i j r : I} {e f : Cut Seam}

lemma Thin.rev (h : Thin S ps F g hue i j e) :
    Thin S ps F g hue j i (revCut e) where
  wf := (WKey.wf_rev _).mpr h.wf
  killed := by rw [edgeCut_rev]; exact h.killed
  color := by
    rintro col _ ⟨z,hz,rfl⟩
    rw [← inv_div, map_inv, ← h.color col _ (rev_mem_edgeColors F hz), map_inv, inv_inv]

lemma Cover.rev {k} (h : Cover S ps F g hue k) :
    Cover S ps F g hue k.rev := by
  cases k with
  | glob | pin => exact h
  | edge =>
    obtain ⟨_,hle,h⟩ := h
    exact ⟨_,revCut_mono hle,h.rev⟩

lemma Cover.along {v s}
    (he : Cover S ps F g hue (.edge i r e)) (hp : Cover S ps F g hue (.pin r v s)) :
    Cover S ps F g hue (.pin i v s) := by
  obtain ⟨e,-,he⟩ := he
  obtain ⟨q,hq,hk,hp⟩ := hp
  by_cases col : hue
  · have hc : ∀ d ∈ edgeColors F e, ∀ w ∈ pinColors F v q, d • w = pinColor F v (g i) := by
      intro d hd w hw
      rw [he.color col _ hd, hp col _ hw, ← pinColor_mul, div_mul_cancel]
    obtain ⟨t,ht⟩ := guard_pin_color he.rev.wf.2 hq hc
    refine ⟨_, over_piecePin _, S.killed_pin_guard he.rev.wf.1 he.rev.killed hk ht, ?_⟩
    rintro _ _ ⟨w,hw,rfl⟩
    exact by_contra fun ne => by rw [piecePin_lab, ite_eq_right ne] at hw; exact lt_irrefl _ hw
  · obtain ⟨u,hu⟩ := hq
    obtain ⟨t,ht⟩ := RefinesPole.exists_costPin Pole _ (Seam.Capped.of_edge he.rev.wf.2) v u
    exact ⟨_,⟨t,le_rfl⟩,S.killed_pin_guard he.rev.wf.1 he.rev.killed
      (hk.mono ((STw.ordPin _ _).monotone' hu)) ht, fun c => (col c).elim⟩

lemma Cover.third {a : Cut Seam}
    (he : Cover S ps F g hue (.edge i r e)) (hf : Cover S ps F g hue (.edge j r f))
    (ne : i ≠ j) (ha : a.val.Compact)
    (ht : Triangles.triangle (revCut e).val (revCut f).val a.val) :
    Cover S ps F g hue (.edge i j a) := by
  obtain ⟨e,ele,he⟩ := he
  obtain ⟨f,fle,hf⟩ := hf
  have ht' := triangle_mono ht ele fle
  suffices ∃ b : Cut Seam, b ≤ a ∧ Triangles.triangle (revCut e).val (revCut f).val b.val ∧
      (hue → ∀ c ∈ edgeColors F b, c = F.res (g i / g j)) by
    obtain ⟨b,ble,hb,col⟩ := this
    have bc := compact_of_le ha ble
    exact ⟨b,ble,⟨ne,bc⟩, (S.killed_rule (.triangle he.rev.wf.1 hf.rev.wf.1 ne
      he.rev.wf.2 hf.rev.wf.2 bc hb)).res (S.restr_cons.mpr ⟨he.rev.killed,
      S.restr_cons.mpr ⟨hf.rev.killed,S.restr_nil _⟩⟩), col⟩
  by_cases col : hue
  · refine ⟨_,pieceEdge_le F a (F.res (g i / g j)),triangle_color ht' ?_,?_⟩
    · intro c hc d hd
      rw [he.color col _ hc, hf.color col _ hd, ← map_div, div_div_div_cancel_right]
    · rintro _ _ ⟨z,hz,rfl⟩
      exact by_contra fun n => by rw [pieceEdge_apply,ite_eq_right n] at hz; exact lt_irrefl _ hz
  · exact ⟨a,le_rfl,ht',fun c => (col c).elim⟩

variable (S)
lemma board_zone (h : B.WFAt p)
    (hs : hue → B.Solid F) (hg : hue → B.Labels g) {k} (hk : B.Fits k) :
    ∃ z : WZone I, z.Fits k ∧ S.Restr (z.scuts p) (B.scuts p) ∧
      (hue → ∀ x, z.Labels x → z.Same F x g) := by
  have hcv : Cover S (B.scuts p) F g hue k := by
    induction hk with
    | glob => trivial
    | pin hq =>
      exact ⟨_,(h.pin hq).over,S.board_pin_killed hq,fun col _ hm =>
        (hs col).pin hq hm (((hg col).1 hq).pinColor_mem F)⟩
    | spoke he hle =>
      exact ⟨_,hle,⟨h.ne he,h.edge he⟩,S.board_edge_killed he,fun col _ hm =>
        (hs col).edge he hm (((hg col).2 he).edgeColor_mem F)⟩
    | rev _ ih => exact ih.rev
    | along _ _ e p => exact e.along p
    | third _ _ n c t e f => exact e.third f n c t
  cases k with
  | glob => exact ⟨.glob,fits_glob,S.restr_nil _,fun _ _ _ => trivial⟩
  | pin =>
    obtain ⟨_,⟨t,ht⟩,hk,hc⟩ := hcv
    exact ⟨_,⟨t,Under.pin ht⟩,by simpa,fun col _ hx => hc col _ (hx.pinColor_mem F)⟩
  | edge =>
    obtain ⟨_,hle,he⟩ := hcv
    exact ⟨_,fits_of_le (Under.edge hle),by simpa using he.killed,
      fun col _ hx => he.color col _ (hx.edgeColor_mem F)⟩

end Paint

lemma board_listens (h : B.WFAt p) {k} (hk : B.Fits k) : S.Listens (B.scuts p) k := by
  obtain ⟨F⟩ := (inferInstance : Nonempty Level)
  obtain ⟨_,hf,hr,_⟩ := Paint.board_zone (F := F) (g := 1) S h False.elim False.elim hk
  exact (S.listens_zone hf).res hr

lemma Impl.listens_board {ps} (h : B.WFAt p) (hr : S.Restr (B.scuts p) ps)
    {k} (hk : B.Fits k) :
    S.Listens ps k :=
  (S.board_listens h hk).res hr

lemma board_tuned (h : B.WFAt p) (hs : B.Solid F) (hg : B.Labels g)
    {x y} {f : WOp x y} (hf : f.ReadsAt p S.n F) (hk : ∀ k ∈ f.keys, B.Fits k) :
    f.Tuned S (B.scuts p) g := by
  rw [← WOp.all_keys] at hk
  refine WOp.All.imp ((WOp.all_and ..).mpr ⟨hf,hk⟩) (fun a ha => ?_)
  obtain ⟨z,hf,hr,hsame⟩ :=
    Paint.board_zone (hue := True) S h (fun _ => hs) (fun _ => hg) ha.2
  exact ⟨z,hr,ha.1.steady hf (fun _ hx => (hsame trivial _ hx).fits hf)⟩

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
