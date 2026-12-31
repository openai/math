module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Window
public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Pin

/-!
# Validity of the test rules

Palette normalization, short skips, aliases, tie table and
comparison, crossings, and hypotheses, in the order of `Schema`.
The two windows are allowed to overlap arbitrarily and to have
coincidences of positions or knots. Index spacing is irrelevant
to all but the short-skip and final previous-diagonal rules.
-/

public section
noncomputable section

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid.Window

variable {H : Cover} (v : Window H) {i j : I}

private theorem gray (a : stage.Slot) (h : inner i) :
    (v.sig.gray a i ↔ v.sig.pos a i) ↔ v.sig.bend a i ∨ v.sig.bend a (i+1) := by
  simp only [eval_gray, Gray, Bend, Sig.bend, eval_pos, show i+1-1=i by bv_omega,
    (v.both h).1,(v.both h).2,add_sub_cancel_right]
  tauto

private theorem toStripe {p q : I} (a : stage.Slot) :
    v.sig.stripe a i p q j → Stripe (v.knot i) (v.knot p) (v.knot q) (v.knot j) := by
  have mem (c) : ¬v.sig.J a j c → v.f.color c ∈ (v.knot j).M :=
    fun h => not_not.mp (mt mem_outside.mpr h)
  rintro ⟨hp,hq,h⟩
  refine ⟨hp, hq, fun hd => ?_⟩
  obtain ⟨hs,⟨c,-,h₁,h₂,h₃⟩,⟨d,-,h₄,h₅,h₆⟩⟩ := h hd
  exact ⟨hs, ⟨_,h₁,h₂,mem c h₃⟩, ⟨_,h₄,h₅,mem d h₆⟩⟩

variable [H.Knots]

private theorem pair_card (t : Tag) : (v.pair i t).card = 2 := by
  unfold pair
  split
  · exact (v.knot i).crown.narrow_card
  split
  · exact (v.knot i).crown.wide_card
  · exact (v.knot i).crown.outside_card

private theorem star (h : inner i) (c : C) (a : stage.Slot) :
    (v.sig.P a i c → ((v.sig.P a (i-1) c ↔ v.sig.P a (i+1) c) ↔ ¬ v.sig.bend a i)) ∧
    (v.sig.R a i c → ((v.sig.P a (i-1) c ↔ v.sig.P a (i+1) c) ↔ v.sig.bend a i)) := by
  simp only [Sig.bend, not_not, eval_pos, Cover.Chain.pos,
    show v.index (i-1)+1=v.index i by rw [(v.both h).1,sub_add_cancel],
    ← (v.both h).2]
  exact (v.skip h).table (v.f.color c)

private theorem stripe (h : safe 4 i) (a : stage.Slot)
    (hb : v.sig.bend a (i+2)) (ne : ¬v.sig.same a i (i+4))
    (s : v.sig.stripe a i (i+1) (i+3) (i+4))
    (s' : v.sig.stripe a (i+4) (i+3) (i+1) i) : False := by
  have add1 : v.index (i+1) = v.index i + 1 := v.add h 1
  rw [Sig.bend,eval_pos,eval_pos,show i+2-1=i+1 by bv_omega,add1,v.add h 2] at hb
  have s₁ := v.toStripe a s
  have s₂ := v.toStripe a s'
  rw [eval_same] at ne
  simp only [knot,add1,v.add h 3,v.add h 4] at ne s₁ s₂
  exact stripeAt v.w (v.index i)
    (by rw [Bend,show v.index i+2-1=v.index i+1 by omega]; exact hb) ne s₁ s₂

private theorem toVisible (a : stage.Slot) (hi : inner i) :
    v.sig.visible a i j → Visible (v.knot i) (v.knot j) := by
  simp only [Sig.visible, eval_gt, not_lt]
  intro h hd b
  rcases (v.skip hi).tip b with h₁|h₁
  · exact h₁.symm ▸ (h hd).1
  · exact h₁.symm ▸ (h hd).2

private theorem ofBracket (a : stage.Slot) (hi : inner i) :
    Bracket (v.knot i) (v.knot j) → v.sig.bracket a i j := by
  simp only [Sig.bracket, eval_gt, eval_lt, not_lt]
  rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
  constructor
  · rcases (v.skip hi).tip c with e|e
    · exact .inl (by rwa [← e])
    · exact .inr (by rwa [← e])
  · rcases (v.skip hi).tip b with e|e
    · exact .inl (by rwa [← e])
    · exact .inr (by rwa [← e])

omit [H.Knots] in
private theorem outside_hit {y : ℂ} {p : Palette} (h : ¬p ⊆ H.M y) :
    (p ∩ H.outside y).Nonempty := by
  obtain ⟨c,hp,hc⟩ := Finset.not_subset.mp h
  exact ⟨c,Finset.mem_inter.mpr ⟨hp,mem_outside.mpr hc⟩⟩

private theorem crystal {x y : ℂ} (h : H.Shaft x y) :
    ¬(H.narrow x ∩ H.narrow y).Nonempty ∧
    ¬(H.narrow x ∩ H.outside y).Nonempty ∧
    ¬(H.narrow y ∩ H.wide x).Nonempty := by
  rw [h.match_eq,h.crystal.2]
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨c,hc⟩ <;>
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hc
  · exact Finset.disjoint_left.mp h.rightC.narrow_disjoint h₂ h₁
  · exact mem_outside.mp h₂ (h.rightC.wide_subset h₁)
  · exact mem_outside.mp h₂ (h.rightC.narrow_subset h₁)

theorem rules (hn : v.w.period ≠ 6) (hf : v.f.Normal (v.knot 8) (v.knot 9)) :
    Rules v.sig where
  partition i c _ := by
    change v.f.color c ∉ (v.knot i).J ↔ v.f.color c ∈ (v.knot i).P ∨ v.f.color c ∈ (v.knot i).R
    rw [Knot.J,mem_outside,not_not]
    exact (v.knot i).crown.mem_iff_pairs
  exclusive i _ _ h := Finset.disjoint_left.mp (v.knot i).crown.narrow_disjoint h.1 h.2
  lower i t c _ := v.f.lower (v.pair_card (i := i) t)
  upper i t c d e hc hd he _ := v.f.upper (v.pair_card (i := i) t) hc hd he
  meet i j t u _ := v.f.meet (p := v.pair i t) (q := v.pair j u)
  normalize _ := hf

  edge i h _ := by
    simp only [eval_n,eval_dbl,eval_pos,Cover.Chain.pos,← v.succ h]
    have n := (v.edge h).ntie
    exact ⟨n, fun h => h.elim n.pos_of_double
      (fun d => n.toCTie.npos_symm.mpr (n.symm.pos_of_double d))⟩
  skip i h _ := by
    simp only [eval_lt,eval_same,knot,v.add h 2]
    have k := skipFrom v.w (v.index i)
    exact ⟨k.lt,k.distinct⟩
  triple i h _ := by
    simp only [eval_same,eval_pos,eval_lt,eval_gt,knot,v.add h 3,v.add h 1]
    obtain ⟨hp,-,h₁,h₂⟩ := tripleAt v.w (v.index i)
    exact ⟨dist_pos.mp hp,h₁,h₂⟩
  starP i c h a := (v.star h c a).1
  starR i c h a := (v.star h c a).2
  gray i h a := v.gray a h
  stripe _ h := v.stripe h

  refl _ _ := by simp only [eval_eqK]
  shift i j hi hj _ := by
    simp only [eval_eqK,knot,v.succ hi,v.succ hj,v.w.eq_iff_dvd]
    rw [add_sub_add_right_eq_sub]
  six i h _ := by
    simp only [eval_eqK,knot,v.add h 6]
    exact Ribbon.six v.w hn _
  coarser _ _ _ := by simp only [eval_eqK,eval_same]; exact congrArg _
  single i j _ := by
    simp only [eval_same,eval_dbl,eval_eqK]
    exact fun e h => not_not.mp (fun ne => h ((v.knot i).double_of_ne e ne))
  zero _ _ _ := by
    simp only [eval_same,eval_lt]; intro e; rw [e,dist_self]; exact zero_lt_one
  congr _ _ _ _ := by simp only [eval_same,eval_plus]; intro e; rw [e]; exact id

  near _ _ _ := by simp only [eval_lt,eval_plus]; exact Or.inl
  far _ _ _ := by simp only [eval_gt,eval_plus]; exact fun h p => h.not_ge p.le
  narrow _ _ _ := by
    simp only [eval_n,eval_gt,eval_plus,eval_pp,eval_pr]
    exact fun h => ⟨not_lt.mpr h.dist_eq.le, Plus.blocked h.toCTie h.left_sub,
      nonempty_of_one h.n_meet, nonempty_of_one h.corner⟩
  crystal _ _ _ := by
    simp only [eval_shaft,eval_gt,eval_plus,eval_pp,eval_pj,eval_pr]
    exact fun h => ⟨not_lt.mpr h.dist_eq.le, Plus.blocked h.toCTie h.left_sub, crystal h⟩
  wide _ _ _ := by
    simp only [eval_w,eval_lt,eval_gt,eval_rr,eval_pr,eval_pj]
    intro h
    refine ⟨not_lt.mpr h.dist_eq.ge, not_lt.mpr h.dist_eq.le, nonempty_of_one h.w_meet,
      ?_, outside_hit h.not_narrow⟩
    rw [Finset.inter_comm]
    exact nonempty_of_one h.symm.corner
  quiet i j _ := by
    simp only [eval_lt,eval_gt,Sig.ordinary,eval_n,eval_shaft,eval_w,eval_pj,eval_rj,not_lt]
    rintro hlo hhi ⟨hn,h₁,h₂⟩ hw
    have t : H.CTie (v.knot i).x (v.knot j).x :=
      ⟨(v.knot i).crown, (v.knot j).crown, hhi.antisymm hlo⟩
    rcases t.cases_table with q|_|_|_|_ <;> try contradiction
    exact ⟨outside_hit q.left_n, outside_hit q.left_w⟩
  backside i _ h _ := by
    simp only [eval_n,eval_same,eval_dbl,eval_gt]
    exact (v.skip h).backside
  shaft_one _ _ _ _ := by simp only [eval_shaft,eval_n,eval_gt]; exact fun h => h.far_one
  shaft_two _ _ _ _ _ := by simp only [eval_shaft,eval_n,eval_gt]; exact fun h => h.far_two
  front i j u h _ := by
    simp only [eval_same,eval_pm,Sig.ordinary,eval_n,eval_shaft,
      eval_plus,eval_w,eval_pp,eval_pj]
    exact fun ne pm ok => Front.rule (v.step h) ne pm ok.1 ok.2.1 ok.2.2

  crossed i j _ := by
    simp only [eval_pr,eval_pj,eval_rj,eval_large]
    intro a b c d e f
    rw [Finset.inter_comm] at d e f
    exact (v.knot i).crown.crossed (v.knot j).crown a b d c e f
  triangle i j k _ := by
    simp only [eval_large,eval_lt,eval_gt]
    rw [dist_comm (v.knot j).x]
    intro h h'
    linarith only [h,h',dist_triangle (v.knot i).x (v.knot k).x (v.knot j).x]
  pin i j hi hj a := by
    simp only [eval_gt,eval_pm,eval_rr,not_lt]
    intro hd vi vj pm rr
    obtain ⟨bi,bj⟩ := Pin.both (v.toVisible a hi vi) (v.toVisible a hj vj) hd pm rr
    exact ⟨v.ofBracket a hi bi,v.ofBracket a hj bj⟩

  alt _ h _ := by
    simp only [eval_gray,v.succ h]
    exact fun halt => halt _
  prev i j hl hr h _ := by
    simp only [eval_good]
    exact fun hp => hp _ _ (v.previous hl hr h)

end OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid.Window
