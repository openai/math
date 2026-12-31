module

public import OAI.Geometry.PlaneColoring.Cover.Pod.LowOption

/-!
# Post positions

Each position implies the token is post. Along with reach between positions
we record a mixed estimate between positions and original occurrences even
if not exterior.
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

def fill (S : H.Shape) : H.Token :=
  S.kind.elim (fun W => W.boss) Pod.low

def Pos (s : H.Token) (x : ℂ) : Prop :=
  s.Occ x ∨ ∃ S : H.Shape, S.Kept ∧ s = fill S ∧ x ∈ S.K

theorem Occ.pos (h : s.Occ x) : Pos s x := .inl h

theorem fill_pos (hs : S.Kept) (hx : x ∈ S.K) : Pos (fill S) x :=
  .inr ⟨S, hs, rfl, hx⟩

variable [H.Knots] [H.Shapes]

theorem fill_vertex (hs : S.Kept) : ∃ k ∈ S.verts, k.x ∈ (fill S).locus := by
  cases S with
  | wheel W =>
    exact ⟨_, W.vert_mem 0, (W.boss_vertex (W.vert_mem 0)).loc⟩
  | pod P =>
    obtain ⟨k,hk,h⟩ := P.low_occ hs
    exact ⟨k,hk,h.loc⟩

theorem fill_posted (hs : S.Kept) : (fill S).Posted := by
  cases S with
  | wheel W => exact (center_boss W).posted
  | pod P => exact P.low_posted hs

theorem fill_firm (hs : S.Kept) : (fill S).Firm := by
  obtain ⟨k,_,h⟩ := fill_vertex hs
  exact ⟨_,h,k.crown⟩

theorem Pos.posted (h : Pos s x) : s.Posted := by
  rcases h with h|⟨_,hs,rfl,_⟩
  · exact h.posted
  · exact fill_posted hs

theorem Pos.occ_or_firm (h : Pos s x) : s.Occ x ∨ s.Firm := by
  rcases h with h|⟨_,hs,rfl,_⟩
  · exact .inl h
  · exact .inr (fill_firm hs)

theorem boss_fill (W : H.Wheel) (hs : S.Kept) (h : fill S = W.boss) : S = .wheel W := by
  cases S with
  | wheel V => exact boss_inj _ _ h
  | pod P =>
    obtain ⟨_,_,ho⟩ := P.low_occ hs
    exact (ho.ne_boss (.wheel W) h).elim

theorem boss_pos (W : H.Wheel) : W.boss.Pos x ↔ x ∈ W.K := by
  refine ⟨?_, fill_pos (Shape.kept_wheel W)⟩
  rintro (ho|⟨S,hs,h,hx⟩)
  · exact (ho.ne_boss (.wheel W) rfl).elim
  · rwa [boss_fill W hs h.symm] at hx

theorem Posted.exists_pos (h : s.Posted) : ∃ x, Pos s x := by
  rcases h with ⟨x,ho⟩|⟨W,rfl⟩
  · exact ⟨_,ho.pos⟩
  · exact ⟨_, (boss_pos W).mpr (W.sg_vertex (W.vert_mem 0))⟩

variable [H.Good] [H.HasParity]

/-! ## Reach -/

theorem Pos.reach_locus (h : Pos s x) (ht : t.Posted) (hn : s.nu t = true)
    (hy : y ∈ t.locus) : dist x y ≤ 1 := by
  rcases h with ho|⟨S,_,rfl,hx⟩
  · exact near_le hn ho.loc hy
  cases S with
  | wheel W =>
    obtain rfl := (center_boss W).eq_of_near ht hn
    exact Shapes.diameter _ hx (W.boss_sub hy)
  | pod P =>
    rw [dist_comm]
    refine Shapes.spindle_near P.toCell (fun _ hk => ?_) x hx
    obtain ⟨_,hc,ha⟩ := P.choice_vertex hk
    exact near_le (nu_near_symm (Pod.monotone ht hn hc)) hy ha.loc

omit [H.Good] [H.HasParity] in
private theorem Pos.wheel (h : Pos s x) (W : H.Wheel) (hy : y ∈ W.K)
    (hn : W.boss.nu s = true) : dist x y ≤ 1 := by
  obtain rfl := (center_boss W).eq_of_near h.posted hn
  exact Shapes.diameter _ ((boss_pos W).mp h) hy

theorem Pos.reach (hx : Pos s x) (hy : Pos t y) (hn : s.nu t = true) : dist x y ≤ 1 := by
  rcases hy with ho|⟨T,ht,rfl,hy⟩
  · exact hx.reach_locus ho.posted hn ho.loc
  cases T with
  | wheel W => exact hx.wheel W hy (nu_near_symm hn)
  | pod Q =>
    have hy' := fill_pos ht hy
    rw [dist_comm]
    rcases hx with ho|⟨S,hs,rfl,hx⟩
    · exact hy'.reach_locus ho.posted (nu_near_symm hn) ho.loc
    cases S with
    | wheel W => exact hy'.wheel W hx hn
    | pod P =>
      refine Shapes.spindle_near _ (fun _ hk => ?_) x hx
      rw [dist_comm]
      refine Shapes.spindle_near _ (fun _ hl => ?_) y hy
      obtain ⟨_,hc,ha⟩ := P.choice_vertex hk
      obtain ⟨_,hc',ha'⟩ := Q.choice_vertex hl
      exact near_le (Pod.both_near hs ht hn hc hc') ha.loc ha'.loc

/-! ## Position topology -/

omit [H.Knots] [H.Good] [H.HasParity] in
theorem closed_pos : IsClosed {p : H.Token × ℂ | Pos p.1 p.2} := by
  unfold Pos
  rw [ofPred_or, ofPred_exists]
  refine closed_occ.union (LocallyFinite.isClosed_iUnion ?_ fun S => ?_)
  · exact ((Shapes.locallyFinite H).preimage_continuous continuous_snd).subset fun _ _ h => h.2.2
  · exact isClosed_const.inter ((isClosed_eq continuous_fst continuous_const).inter
      (S.closed.preimage continuous_snd))

theorem bounds_pos : HasCompactBounds (Pos (H := H)) := by
  intro s
  obtain ⟨K,hK,h⟩ := bounds s
  refine ⟨_,hK.cthickening (r := 1),h.mono fun t ht x hx => ?_⟩
  obtain ⟨y,hy⟩ := t.nonempty
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (ht y hy)
    (hx.reach_locus hx.posted (nu_diag t) hy)

theorem compact_pos {K : Set ℂ} (h : IsCompact K) :
    IsCompact {s : H.Token | ∃ x ∈ K, Pos s x} := by
  refine (compact_over (h.cthickening (r := 1))).of_isClosed_subset ?_ ?_
  · exact (bounds_pos.mono (fun _ _ h => h.2)).isClosed_exists
      ((h.isClosed.preimage continuous_snd).inter closed_pos)
  · rintro s ⟨x,hx,hp⟩
    obtain ⟨y,hy⟩ := s.nonempty
    exact ⟨y, Metric.mem_cthickening_of_dist_le _ _ _ _ hx
      ((dist_comm x y) ▸ hp.reach_locus hp.posted (nu_diag s) hy), hy⟩

end Token

/-! ## Tame case -/

namespace Token

structure Calm (H : Cover) : Prop where
  wheel : H.Wheel → False
  double : ∀ x, ¬H.Double x

theorem Calm.noCenter (h : Calm H) : ¬s.Center :=
  fun ⟨W,_⟩ => h.wheel W

private theorem numeric :
    (0.72 : ℝ) < Real.sqrt (0.999^2 - 1/4) + Real.sqrt 3/2 - 1 := by
  have h : 0.86 < Real.sqrt (0.999^2 - 1/4) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h' : 1.72 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

variable [H.Knots] [H.Shapes]

private theorem pod_spindle (h : Calm H) (hp : P.Kept) (hy : y ∈ P.K) (hx : x ∈ H.ground)
    (hR : ∀ z, Occ P.R z → 0.999 ≤ dist x z) (hE : ∀ z, Occ P.E z → 0.999 ≤ dist x z) :
    0.72 < dist x y := by
  refine numeric.trans_le (Shapes.spindle_far _ (hx _ hp) (by norm_num) ?_ y hy)
  intro k hk
  change k ∈ P.verts at hk
  rw [P.verts_eq] at hk
  rcases hk with (rfl : k = P.root)|⟨i,rfl⟩
  · exact hR _ (P.R_occ hp (h.double _))
  · exact hE _ (P.E_occ hp i)

theorem Calm.spindle (h : Calm H) (pos : Pos s y) (ho : ¬Occ s y) :
    ∃ t J, AA s t J ∧ ∀ x ∈ H.ground, (∀ z, Occ s z → 0.999 ≤ dist x z) →
      (∀ z, Occ t z → 0.999 ≤ dist x z) → 0.72 < dist x y := by
  obtain ⟨S,hp,he,hy⟩ := Or.resolve_left pos ho
  cases S with
  | wheel W => exact (h.wheel W).elim
  | pod P =>
    have hc : P.Choice s := he.symm ▸ P.low_choice
    have ha := AA.intro hp (h.double _)
    rcases hc with rfl|rfl
    · exact ⟨_, _, ha, fun _ hx => pod_spindle h hp hy hx⟩
    · exact ⟨_, _, ha.symm, fun _ hx hE hR => pod_spindle h hp hy hx hR hE⟩

end Token
end OAI.Geometry.PlaneColoring.Cover
