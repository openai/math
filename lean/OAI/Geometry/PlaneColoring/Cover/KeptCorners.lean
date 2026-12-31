module

public import OAI.Geometry.PlaneColoring.Cover.Token.PostPositions
public import OAI.Geometry.PlaneColoring.Cover.ProtectedSpokes

/-!
# Corners of kept shapes

We assign tokens to original colors by substituting the fill token for
any shape's center color. We prove that this substitution

* realizes legal pairs by special edges (or equalities),
* is compatible with AA-step companions in legal triples,
* preserves legal triples when still trichromatic.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}

namespace Token

variable (H) in
def corner (x : ℂ) (a : Color) : H.Token := by
  classical
  exact if h : ∃ S : H.Shape, x ∈ S.K ∧ a = S.center then fill (Classical.choose h)
    else H.tok x a

theorem corner_ext (he : H.Exterior x a) : corner H x a = H.tok x a := by
  rw [corner, dite_eq_right]
  rintro ⟨S,hs,e⟩
  exact he.ne S (kept_ground he.ground hs) hs e

theorem Occ.corner_color (h : s.Occ x) : corner H x s.color = s :=
  (corner_ext h.ext).trans h.at_color.tok_eq

theorem Occ.corner_eq (h : s.Occ x) (e : s.color = a) : corner H x a = s :=
  e ▸ h.corner_color

theorem corner_cases (hg : x ∈ H.ground) (ha : a ∈ H.M x) :
    ((corner H x a).Occ x ∧ (corner H x a).color = a) ∨
    ∃ S : H.Shape, x ∈ S.K ∧ a = S.center := by
  by_cases h : ∃ S : H.Shape, x ∈ S.K ∧ a = S.center
  · exact .inr h
  · have he : H.Exterior x a := ⟨hg,ha,fun S _ hs e => h ⟨S,hs,e⟩⟩
    rw [corner_ext he]
    exact .inl ⟨(H.at_tok ha).occ he, (H.at_tok ha).col⟩

variable [H.Shapes]

theorem corner_fill (hg : x ∈ H.ground) (S : H.Shape) (hs : x ∈ S.K) :
    corner H x S.center = fill S := by
  rw [corner]
  split
  case isTrue h =>
    obtain ⟨hk,e⟩ := Classical.choose_spec h
    exact congrArg fill (ground_unique hg _ _ hk hs e.symm)
  case isFalse h => exact (h ⟨S,hs,rfl⟩).elim

theorem corner_pos (hg : x ∈ H.ground) (ha : a ∈ H.M x) : (corner H x a).Pos x := by
  rcases corner_cases hg ha with ⟨ho,_⟩|⟨S,hs,rfl⟩
  · exact ho.pos
  rw [corner_fill hg S hs]
  exact fill_pos (kept_ground hg hs) hs

theorem orig_or_pod (hg : x ∈ H.ground) (ha : a ∈ H.M x) :
    (corner H x a).At x a ∨ ∃ P : H.Pod, x ∈ P.K ∧ a = P.center := by
  rcases corner_cases hg ha with ⟨ho,e⟩|⟨S,hs,rfl⟩
  · exact .inl ⟨ho.loc,e⟩
  rw [corner_fill hg S hs]
  cases S with
  | wheel W => exact .inl (W.boss_front (ground_front hg hs))
  | pod P => exact .inr ⟨P,hs,rfl⟩

end Token

namespace Pod

structure Corner (P : H.Pod) (x : ℂ) : Prop where
  crown : H.Crown x
  ground : x ∈ H.ground
  loc : x ∈ P.K

namespace Corner

variable (h : P.Corner x)
include h

theorem kept : P.Kept := kept_ground h.ground h.loc

variable [H.Shapes]

theorem cases_point : x = P.root.x ∨ ∃ i, x = (P.ear i).x := by
  obtain ⟨k,hk,rfl⟩ := Shapes.crown_vertex _ h.crown
    (ground_front (S := .pod P) h.ground h.loc)
  change k ∈ P.verts at hk
  rw [P.verts_eq] at hk
  rcases hk with (rfl : k = P.root)|⟨i,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

theorem fill_narrow : P.fill ∈ H.narrow x := by
  rcases h.cases_point with rfl|⟨i,rfl⟩
  · exact P.sg_F
  · exact pair_left (P.ear_narrow i)

theorem eq_low : corner H x P.center = P.low :=
  corner_fill h.ground (.pod P) h.loc

variable [H.Knots]

theorem col : (corner H x P.center).color = P.fill :=
  h.eq_low.symm ▸ P.low_choice.color

theorem neighbor (hne : P.center ≠ b) (hl : H.Legal x {P.center,b}) :
    b = P.fill ∨ ∃ i, b = P.wide i ∧ corner H x b = P.bar i := by
  rcases h.cases_point with rfl|⟨i,rfl⟩
  · rcases h.crown.mem_iff_pairs.mp (hl.subset (pair_right rfl)) with hn|hw
    · exact .inl (((pair_mem P.root_narrow).mp hn).resolve_left hne.symm)
    · obtain ⟨i,rfl⟩ := P.sg_wide_cases hw
      exact .inr ⟨i,rfl,(P.bar_root_occ h.kept i).corner_eq (P.bar_color i)⟩
  · have hn := legal_of_wide h.crown hl hne (pair_left (P.ear_wide i))
    rcases (pair_mem (P.ear_narrow i)).mp hn with rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨i,rfl,(P.bar_ear_occ h.kept i).corner_eq (P.bar_color i)⟩

/-- Entry for the fill color. -/
theorem fill_column :
    (P.Choice (corner H x P.fill) ∧ (H.Double P.root.x → corner H x P.fill = P.low)) ∨
    ∃ Q, P.Twin Q ∧ corner H x P.fill = Q.E := by
  rcases h.cases_point with rfl|⟨i,rfl⟩
  · by_cases hd : H.Double P.root.x
    · obtain ⟨Q,hq⟩ := P.twin_exists hd
      refine .inr ⟨Q,hq,?_⟩
      have h' : Q.Corner P.root.x :=
        ⟨h.crown,h.ground, hq.root.symm ▸ Q.sg_vertex Q.root_mem⟩
      rw [hq.fill, h'.eq_low, Pod.low_double hq.symm.double]
    · rw [(P.R_occ h.kept hd).corner_eq P.R_color]
      exact .inl ⟨.inl rfl,fun d => (hd d).elim⟩
  · rw [(P.E_occ h.kept i).corner_eq P.E_color]
    exact .inl ⟨.inr rfl,fun d => (Pod.low_double d).symm⟩

end Corner

variable [H.Knots] [H.Shapes]

theorem E_bar_special (P : H.Pod) (hp : P.Kept) (i) : Special P.E (P.bar i) :=
  (P.E_jump i).gate.special (P.ear i).crown (vertex_ground hp (P.ear_mem i))
    (P.E_posted hp) (P.bar_ear_occ hp i).posted

theorem low_bar_special (P : H.Pod) (hp : P.Kept) (i) : Special P.low (P.bar i) := by
  rcases P.low_cases with ⟨e,hd⟩|e
  · rw [e]
    exact (P.R_bar i).special P.root.crown (vertex_ground hp P.root_mem)
      (P.R_occ hp hd).posted (P.bar_root_occ hp i).posted
  · rw [e]
    exact P.E_bar_special hp i

end Pod

namespace Token

/-! ## Pairs -/

/-- Realization by a special edge; any third different color is a companion
in case of an AA edge. -/
private structure Link (H : Cover) (x : ℂ) (a b : Color) : Prop where
  edge : Special (corner H x a) (corner H x b)
  aa : (corner H x a).color = (corner H x b).color →
    ∃ J, AA (corner H x a) (corner H x b) J ∧
      ∀ c, H.Legal x {a,b,c} → (corner H x a).color ≠ (corner H x c).color →
        (corner H x c).color ∈ J

private theorem Link.of_ne (h : Special (corner H x a) (corner H x b))
    (hne : (corner H x a).color ≠ (corner H x b).color) : Link H x a b :=
  ⟨h,fun e => (hne e).elim⟩

variable [H.Shapes]

private theorem Link.symm (h : Link H x a b) : Link H x b a := by
  refine ⟨h.edge.symm,fun he => ?_⟩
  obtain ⟨J,ha,hj⟩ := h.aa he.symm
  exact ⟨J, ha.symm, fun _ hl hn =>
    hj _ (Finset.insert_comm b a _ ▸ hl) (he ▸ hn)⟩

variable [H.Knots]

private theorem pod_link (h : P.Corner x) (hl : H.Legal x {P.center,b})
    (hne : corner H x P.center ≠ corner H x b) : Link H x P.center b := by
  rcases h.neighbor (fun e => hne (e ▸ rfl)) hl with rfl|⟨i,rfl,he⟩
  · rcases h.fill_column with ⟨hc,hc'⟩|⟨Q,hq,he⟩
    · -- Different choices, joined by AA
      have ha : AA (corner H x P.center) (corner H x P.fill) P.mates :=
        (show P.Choice (corner H x P.center) from h.eq_low.symm ▸ P.low_choice).aa hc hne h.kept
          (fun hd => hne (h.eq_low.trans (hc' hd).symm))
      refine ⟨ha.special, fun e => ⟨_,ha,fun c hl' hn => ?_⟩⟩
      have hl'' : H.Legal x {P.center,c} := Legal.restrict hl' (pair_sub (by simp) (by simp))
      rcases h.neighbor (fun ec => hn (ec ▸ rfl)) hl'' with rfl|⟨i,rfl,he⟩
      · exact (hn e).elim
      · rw [he, P.bar_color]
        exact P.wide_mates i
    · -- E options of twins, joined by virtual
      apply Link.of_ne
      · rw [he, h.eq_low, Pod.low_double hq.double]
        exact .virtual ⟨P,Q,h.kept,hq,rfl,rfl⟩
      · rw [he, h.col, Q.E_color, hq.fill]
        exact Q.sg_CF
  · -- Bar
    apply Link.of_ne
    · rw [he, h.eq_low]
      exact P.low_bar_special h.kept i
    · rw [he, h.col, P.bar_color]
      exact P.sg_FW i

private theorem corner_link (hc : H.Crown x) (hg : x ∈ H.ground) (hl : H.Legal x {a,b})
    (hne : corner H x a ≠ corner H x b) : Link H x a b := by
  have ha := hl.subset (pair_left rfl)
  have hb := hl.subset (pair_right rfl)
  rcases orig_or_pod hg ha with ho|⟨P,hp,rfl⟩
  swap; · exact pod_link ⟨hc,hg,hp⟩ hl hne
  rcases orig_or_pod hg hb with ho'|⟨P,hp,rfl⟩
  swap; · exact (pod_link ⟨hc,hg,hp⟩ (Finset.pair_comm a _ ▸ hl) hne.symm).symm
  have h : a ≠ b := fun e => hne (e ▸ rfl)
  exact .of_ne ((Gate.mk ho ho' h hl).special hc hg (corner_pos hg ha).posted
    (corner_pos hg hb).posted) (by rwa [ho.col, ho'.col])

theorem corner_special (hc : H.Crown x) (hg : x ∈ H.ground) (hl : H.Legal x {a,b})
    (hne : corner H x a ≠ corner H x b) : Special (corner H x a) (corner H x b) :=
  (corner_link hc hg hl hne).edge

theorem corner_aa (hc : H.Crown x) (hg : x ∈ H.ground) {c} (hl : H.Legal x {a,b,c})
    (hne : corner H x a ≠ corner H x b) (he : (corner H x a).color = (corner H x b).color)
    (hn : (corner H x a).color ≠ (corner H x c).color) :
    ∃ J, AA (corner H x a) (corner H x b) J ∧ (corner H x c).color ∈ J := by
  obtain ⟨_,ha,hj⟩ := (corner_link hc hg (Legal.restrict hl (pair_sub (by simp) (by simp))) hne).aa he
  exact ⟨_,ha,hj _ hl hn⟩

theorem side_special (hs : S.Kept) (hk : k ∈ S.sides)
    (hne : fill S ≠ side k) : Special (fill S) (side k) := by
  have ht : k.tip false ∈ k.trace := k.arc.tip_mem _ _
  have hg := front_ground hs (S.side_front hk ht)
  have e := corner_fill hg S (S.side_K hk ht)
  have e' := (occ_side hs hk ht).corner_color
  have hl := ((side_arc S hk).gate ht).legal
  have hc := corner_special (k.tips false) hg hl
  rw [e,e'] at hc
  exact hc hne

theorem corner_tri (hc : H.Crown x) (hg : x ∈ H.ground) {q} (hl : H.Legal x q)
    (h : (q.image (color ∘ corner H x)).card = 3) :
    H.Legal x (q.image (color ∘ corner H x)) ∧
    (Calm H → ∀ a ∈ q, (corner H x a).Occ x) := by
  have h3 : q.card = 3 := by
    have hlt := Finset.card_lt_card ⟨hl.subset, fun he =>
      (hc.legal_iff.mp hl).2 (hc.wide_subset.trans he)⟩
    rw [hc.card_four] at hlt
    exact le_antisymm (by omega) (h.symm.trans_le Finset.card_image_le)
  have hn := hc.narrow_subset_legal hl h3
  constructor
  · refine Legal.restrict hl ?_
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [Function.comp_apply]
    rcases orig_or_pod hg (hl.subset ha) with ho|⟨P,hp,rfl⟩
    · exact ho.col.symm ▸ ha
    · have hP : P.Corner x := ⟨hc,hg,hp⟩
      exact hP.col.symm ▸ hn hP.fill_narrow
  · intro ht a ha
    rcases corner_cases hg (hl.subset ha) with ho|⟨S,hs,rfl⟩
    · exact ho.1
    exfalso
    cases S with
    | wheel W => exact ht.wheel W
    | pod P =>
      have hP : P.Corner x := ⟨hc,hg,hs⟩
      rcases hP.fill_column with ⟨hf,_⟩|⟨_,hq,_⟩
      · exact P.sg_CF (Finset.card_image_iff.mp (h.trans h3.symm)
          ha (hn hP.fill_narrow) (hP.col.trans hf.color.symm))
      · exact ht.double _ hq.double

end Token

/-! ## Wheel geometry -/

variable [H.Knots] [H.Shapes]

omit [H.Knots] in
theorem Wheel.corner_boss (W : H.Wheel) (i) :
    corner H (W.vert i).x W.center = W.boss :=
  corner_fill (W.sg_ground i) (.wheel W) (W.sg_vertex (W.vert_mem i))

theorem Wheel.corner_jump (W : H.Wheel) (i) :
    corner H (W.vert i).x (W.label i) = W.jump i :=
  (W.jump_occ i).corner_eq (W.jump_color i)

theorem Wheel.corner_arc (W : H.Wheel) {i j} (h : Nbr i j) :
    corner H (W.vert i).x (W.label j) = W.arc j :=
  (W.arc_occ h).corner_eq (W.arc_color j)

variable [H.Good] [H.HasParity]

private theorem local_pos {p : Color → Prop} (h : ∀ t : H.Token, t.Pos x → p t.color) :
    ∀ᶠ y in 𝓝 x, ∀ t : H.Token, t.Pos y → p t.color := by
  have hb : HasCompactBounds fun y (t : H.Token) => t.Pos y :=
    HasCompactBounds.of_compact fun _ => compact_pos
  have hc : IsClosed {y | ∃ t : H.Token, t.Pos y ∧ ¬p t.color} :=
    (hb.mono (fun _ _ ht => ht.1)).isClosed_exists
      ((closed_pos.preimage continuous_swap).inter
        ((isClosed_discrete {a | ¬p a}).preimage (lc_color.continuous.comp continuous_snd)))
  have he := hc.isOpen_compl.eventually_mem (x := x) (by rintro ⟨_,ht,hn⟩; exact hn (h _ ht))
  exact he.mono fun _ hy _ ht => of_not_not fun hn => hy ⟨_,ht,hn⟩

theorem Wheel.sg_test (W : H.Wheel) (i) :
    ∃ x p, dist x p = 1 ∧ W.boss.Pos x ∧ W.boss.Pos p ∧
      ∀ᶠ y in 𝓝 x, ∀ t : H.Token, t.Pos y → t.color = W.center ∨ t.color = W.label i := by
  obtain ⟨x,hx,hm,hu⟩ := Shapes.wheel_test W i
  have h := (W.vert i).arc.body_subset _ hx
  refine ⟨x, _, (dist_comm ..).trans ((W.vert i).arc.dist_mem h),
    (boss_pos W).mpr (W.side_K (W.vert_side i) h),
    (boss_pos W).mpr (W.sg_vertex (W.vert_mem i)),
    local_pos (p := fun a => a = W.center ∨ a = W.label i) ?_⟩
  rintro t (ho|⟨S,_,rfl,hs⟩)
  · exact (pair_mem hm).mp ho.ext.mem
  rw [hu S hs]
  exact .inl W.boss_color

theorem Wheel.sg_shield (W : H.Wheel) (i j) (hp : W.period = 5) (hy : y ∈ H.ground)
    (hl : H.Legal y (W.triple i)) (he : H.Exposed y (W.triple i)) (ht : t.Pos y) :
    (W.arc j).nu t = false := by
  have hf := Shapes.wheel_neighbor W hp hl he (hy _ (Shape.kept_wheel W))
  refine Bool.eq_false_iff.mpr fun hn => ?_
  have eq : (W.vert j).x = y := by
    refine trace_center fun z hz => ?_
    rw [dist_comm]
    exact le_antisymm
      (ht.reach_locus (W.arc_special j).symm.posted (nu_near_symm hn)
        ((W.spoke_arc j).right hz).loc)
      (hf z (W.side_K (W.vert_side j) hz))
  have := hf _ (W.sg_vertex (W.vert_mem j))
  rw [eq, dist_self] at this
  exact not_le_of_gt zero_lt_one this

end OAI.Geometry.PlaneColoring.Cover
