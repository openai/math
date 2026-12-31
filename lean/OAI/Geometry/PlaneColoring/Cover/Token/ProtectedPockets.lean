module

public import OAI.Geometry.PlaneColoring.Cover.PostTokenSystem

/-!
# Pocket construction by test sets

The pocket will consist of tokens near some member of a given set of testers.
To ensure closure across distinct-color edges we require each tester to have
an edge into the set in each of the other colors, and include all relevant spokes
(the latter is needed only at wheels).
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}
variable {I : Palette}

namespace Token

structure Beacon (I : Palette) (x : ℂ) (B : Set H.Token) : Prop where
  color : ∀ ⦃s⦄, s ∈ B → s.color ∈ I
  firm : ∀ ⦃s⦄, s ∈ B → s.Firm
  heavy : ∀ ⦃s⦄, s ∈ B → s.Heavy
  close : ∀ ⦃s⦄, s ∈ B → ∃ y, s.Pos y ∧ dist y x ≤ 1
  adj : ∀ ⦃s⦄, s ∈ B → ∀ ⦃a⦄, a ∈ I → s.color ≠ a →
    ∃ t ∈ B, t.color = a ∧ Special s t
  spoke : ∀ ⦃s t⦄, s ∈ B → s.Center → Step s t → t.color ∈ I → t ∈ B

variable [H.Good] [H.HasParity] [H.Knots] [H.Shapes]
variable {p q : H.post.Token} {B : Set H.Token}

def cloud (B : Set H.Token) : Set H.post.Token :=
  {p | ∃ s ∈ B, s.nu p.val = true}

theorem mem_cloud (h : p.val ∈ B) : p ∈ cloud B :=
  ⟨_,h,nu_diag _⟩

/-- Dangerous token. -/
def Risk (I : Palette) (p : H.post.Token) : Prop :=
  p.val.color ∈ I ∧ ∀ A, H.post.IsPocket I A → p ∉ A

theorem dangerous (h : H.post.Dangerous I x) :
    ∃ p : H.post.Token, Risk I p ∧ p.val.Pos x := by
  obtain ⟨p,hc,hp,hn⟩ := h
  exact ⟨p,⟨hc,hn⟩,hp⟩

theorem pocket_mk (x : ℂ) (A : Set H.post.Token)
    (hc : ∀ ⦃p⦄, p ∈ A → p.val.color ∈ I)
    (ht : IsClopen A)
    (hd : ∀ ⦃p y⦄, p ∈ A → p.val.Pos y → dist y x ≤ 2)
    (he : ∀ ⦃p q : H.post.Token⦄, Step p.val q.val → p ∈ A → q.val.color ∈ I → q ∈ A) :
    H.post.IsPocket I A := by
  refine ⟨hc,ht,?_,he⟩
  intro p q y z hp hq hy hz
  calc dist y z
    _ ≤ dist y x + dist z x := dist_triangle_right y z x
    _ ≤ 2+2 := add_le_add (hd hp hy) (hd hq hz)
    _ ≤ 10 := by norm_num

namespace Beacon
variable (bcn : Beacon I x B)
include bcn

theorem stable (hp : p ∈ cloud B)
    (e : ∀ t, H.post.Firm t → H.post.nu p t = H.post.nu q t) :
    q ∈ cloud B := by
  obtain ⟨s,hs,hn⟩ := hp
  obtain ⟨_,hy,_⟩ := bcn.close hs
  have e' : p.val.nu s = q.val.nu s := e ⟨_,hy.posted⟩ (bcn.firm hs)
  exact ⟨s,hs,nu_near_symm (e'.symm.trans (nu_near_symm hn))⟩

theorem clopen : IsClopen (cloud B) := by
  have h : IsLocallyConstant (fun p => p ∈ cloud B) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
    refine (H.post.lc_firm_row.eventually_eq p).mono fun q h => propext ⟨?_,?_⟩
    · exact fun hq => bcn.stable hq fun t ht => congrFun h ⟨t,ht⟩
    · exact fun hp => bcn.stable hp fun t ht => congrFun h.symm ⟨t,ht⟩
  exact ⟨⟨h {x | ¬x}⟩, h {x | x}⟩

theorem pocket : H.post.IsPocket I (cloud B) := by
  refine pocket_mk x _ ?_ bcn.clopen ?_ ?_
  · rintro p ⟨s,hs,hn⟩
    exact nu_color hn ▸ bcn.color hs
  · rintro p y ⟨s,hs,hn⟩ hy
    obtain ⟨z,hz,hd⟩ := bcn.close hs
    exact (dist_triangle y z x).trans
      ((add_le_add (hy.reach hz (nu_near_symm hn)) hd).trans (by norm_num))
  · rintro p q e ⟨s,hs,hn⟩ hq
    have hc := nu_color hn
    by_cases he : s.color = q.val.color
    · obtain ⟨_,ha⟩ := e.aa (hc.symm.trans he)
      exact ⟨s,hs,(bcn.heavy hs ha).symm.trans hn⟩
    obtain ⟨t,ht,htc,f⟩ := bcn.adj hs hq he
    by_cases hn' : t.nu q.val = true
    · exact ⟨t,ht,hn'⟩
    rcases f.share e (htc.symm ▸ he) hc htc (by rwa [hn, ne_comm]) with ⟨hc,rfl⟩|⟨_,rfl⟩
    · exact mem_cloud (bcn.spoke hs hc e hq)
    · exact mem_cloud ht

theorem far (hp : Risk I p) (hs : s ∈ B) : s.nu p.val = false :=
  Bool.eq_false_iff.mpr fun hn => hp.2 _ bcn.pocket ⟨s,hs,hn⟩

end Beacon

/-- Short threshold. -/
def rStar : ℝ := Real.sqrt 3 - 1

theorem rStar_lt : rStar < 1 := by
  have h : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold rStar; linarith

theorem rStar_gt : 0.7 < rStar := by
  have h : 1.7 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold rStar; linarith

omit [H.Good] [H.HasParity] in
/-- A short position of a pod fill forces a near comparison with one of its options. -/
theorem short_fill (hx : x ∈ H.ground) (hs : s.At x P.fill)
    (hp : P.Kept) (hy : y ∈ P.K) (hd : dist x y < rStar) :
    ∃ t, P.Choice t ∧ s.nu t = true := by
  by_contra hn
  refine not_lt_of_ge (Shapes.spindle_one _ (hx _ hp) ?_ y hy) hd
  intro k hk
  obtain ⟨t,hc,ht⟩ := P.choice_vertex hk
  exact le_of_not_gt fun h => hn ⟨t,hc,hs.near ht h⟩

omit [H.Good] [H.HasParity] in
theorem Protected.long (h : s.Protected) (hf : s.nu t = false)
    (hx : x ∈ H.ground) (hs : s.At x t.color) (hy : t.Pos y) :
    rStar ≤ dist x y := by
  rcases hy with ho|⟨S,hp,rfl,hy⟩
  · exact rStar_lt.le.trans (far_ge hf hs.col hs.loc ho.loc)
  cases S with
  | wheel W =>
    exact Shapes.spindle_one _ (hx _ hp)
      (fun _ hk => far_ge hf hs.col hs.loc (W.boss_vertex hk).loc) y hy
  | pod P =>
    change s.At x P.low.color at hs
    rw [P.low_choice.color] at hs
    by_contra! hd
    obtain ⟨_,hc,hn⟩ := short_fill hx hs hp hy hd
    change s.nu P.low = false at hf
    exact h P (P.low_choice.detect hc (clash_symm (by rw [hf, hn]; decide)))

end Token

/-! ## Selecting a palette -/

theorem Token.select_triple (R : Palette → ℂ → Prop)
    (h : ∀ r : ℝ, ∃ I : Palette, I.card = 3 ∧ ∃ x, r < ‖x‖ ∧ R I x) :
    ∃ I : Palette, I.card = 3 ∧ ∀ r : ℝ, ∃ x, r < ‖x‖ ∧ R I x := by
  obtain ⟨I,hI⟩ := frequently_exists.mp ((Eventually.of_forall h).frequently (f := atTop))
  refine ⟨I,hI.exists.choose_spec.1,fun r => ?_⟩
  obtain ⟨_,hr,_,x,hx,h⟩ := frequently_atTop.mp hI r
  exact ⟨x,hr.trans_lt hx,h⟩

end OAI.Geometry.PlaneColoring.Cover
