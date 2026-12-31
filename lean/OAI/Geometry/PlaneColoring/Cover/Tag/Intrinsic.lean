module

public import OAI.Geometry.PlaneColoring.Pipes.Score.KnotsQuiet
public import OAI.Geometry.PlaneColoring.Cover.ArcRuleAtNoncrown
public import OAI.Geometry.PlaneColoring.Cover.TieSignatures

/-!
# Intrinsic tag

We show the `WideTest` criterion exactly characterizes the tag among the
diagonals under the Valid hypotheses. Shared diagonals are oriented by
the offset heat witness. A noncrown witness to the test for the narrow
diagonal would contradict the arc rule at noncrowns.
-/

public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.Tag
open Pipes

variable {H : Cover} {s : Score H} {x y : ℂ} {a : Ang} {t : ℝ}
variable {p q : Palette}

theorem C.no_left (c : C s x y p q a) (hp : p.Nonempty) : ¬ p ⊆ H.M y := by
  obtain ⟨i,hi⟩ := hp
  intro ss
  have h := ss hi
  rw [c.j', Finset.mem_compl] at hi
  exact hi h

theorem C.no_right (c : C s x y p q a) (hk : (other H y q).Nonempty) :
    ¬ other H y q ⊆ H.M x := by
  obtain ⟨i,hi⟩ := hk
  intro ss
  have h := ss hi
  rw [← c.j, Finset.mem_compl] at hi
  exact hi h

namespace Valid
variable [H.Good] [H.HasParity] {w : ℂ → Palette} (v : Valid s w)
include v

theorem narrow_blocker (hx : H.Crown x) : H.Blocker x (other H x (w x)) :=
  (v.split hx).crown_iff.mp hx

theorem active_if_narrow (hx : H.Crown x) (hy : H.Crown y) (he : y = x+dir a)
    (hk : other H x (w x) ⊆ H.M y) : s.active x a :=
  s.active_if_split (v.split hx) hx hy (v.four_eq hy) he hk

theorem active_if_wide (hx : H.Crown x) (hy : H.Crown y) (he : y = x+dir a)
    (hk : w x ⊆ H.M y) : s.active x a :=
  s.active_if_split ((v.split hx).symm hx) hx hy (v.four_eq hy) he hk

theorem narrow_edge (hx : H.Crown x) (hy : H.Crown y) (he : y = x+dir a)
    (hk : other H x (w x) ⊆ H.M y) :
    N s x y (w x) (w y) a ∨ C s x y (w x) (w y) a := by
  rcases v.edge _ _ _ he (v.active_if_narrow hx hy he hk) hx hy with n|r|c|c
  · exact .inl n
  · have ss : H.M x ⊆ H.M y :=
      (v.split hx).union ▸ Finset.union_subset hk r.left
    have := r.card
    rw [Finset.inter_eq_left.mpr ss,v.four_eq hx] at this
    contradiction
  · exact .inr c
  · exact (c.no_right (v.narrow_blocker hx).letter.nonempty hk).elim

theorem shared_edge (hx : H.Crown x) (hy : H.Crown y) (he : y = x+dir a)
    (hk : H.Blocker y (other H x (w x))) :
    C s x y (w x) (w y) a := by
  apply (v.narrow_edge hx hy he hk.subset).resolve_left
  intro n
  have := n.meet
  rcases (v.split hy).blocker_cases hk with eq|eq

  · rw [eq,Finset.inter_self,(v.split hy).cardK] at this
    contradiction
  · rw [eq,Finset.disjoint_iff_inter_eq_empty.mp (v.split hy).disjoint.symm] at this
    contradiction

theorem hit_edge (hx : H.Crown x) (hy : H.Crown y) (he : y = x+dir a)
    (eq : H.M x ∩ H.M y = w x) :
    C s y x (w y) (w x) (a+3) := by
  have ss : w x ⊆ H.M y := by rw [← eq]; exact Finset.inter_subset_right
  rcases v.edge _ _ _ he (v.active_if_wide hx hy he ss) hx hy with n|r|c|c
  · obtain ⟨_,hi⟩ := (v.narrow_blocker hx).letter.nonempty
    exact (Finset.disjoint_left.mp (v.split hx).disjoint hi
      (eq ▸ Finset.mem_inter.mpr ⟨(v.split hx).subK hi,n.left hi⟩)).elim
  · have := r.card
    rw [eq,(v.split hx).cardP] at this
    contradiction
  · exact (c.no_left (v.split hx).blocker.letter.nonempty ss).elim
  · exact c

theorem not_narrow_test (hx : H.Crown x) : ¬ H.WideTest x (other H x (w x)) := by
  rintro ⟨y,h|h⟩
  · obtain ⟨hy,hk,t,rfl,hn⟩ := h
    exact hn ((v.at_noncrown hx hy hk).mono (fun u hu =>
      (hu false) ▸ s.letter_subset x u false))
  · obtain ⟨hy,hk,t,rfl,hn⟩ := h
    have c := v.shared_edge hx hy (a := t) rfl hk
    obtain ⟨b,hb⟩ := c.hot
    rcases hb with ⟨-,p,pay,d⟩|⟨h,-⟩
    · cases b
      · apply hn (t-1) (.inr rfl) p pay.blocker d
        apply (pay_iff.mp _).2
        simpa [sub_eq_add_neg, Pipes.coe_one] using pay
      · apply hn (t+1) (.inl rfl) p pay.blocker d
        apply (pay_iff.mp _).2
        simpa [Pipes.coe_one] using pay
    · rw [v.four_eq hx] at h
      contradiction

private theorem ice (hx : H.Crown x) (hy : H.Crown y)
    (hp : H.Blocker x p) (hp' : H.Blocker y p) : H.Ice x y := by
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp hp.card
  exact ⟨v.four_eq hx,v.four_eq hy,i,j,ne,Finset.subset_inter hp.subset hp'.subset,
    fun e => hp.not_live e.live, fun e => hp'.not_live e.live⟩

theorem test (hx : H.Crown x) : H.WideTest x (w x) := by
  have cc : (H.M x)ᶜ.card = 2 := by rw [Finset.card_compl,v.four_eq hx]; decide
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (cc.ge.trans' (by decide))
  obtain ⟨a,y,rfl,ha,he,-,hl⟩ := (v.node x hx).hit i (Finset.mem_compl.mp hi)
  refine ⟨x+dir a,?_⟩
  induction a using QuotientAddGroup.induction_on with | _ t =>
    by_cases h : H.Crown (x+dir (t : Ang))
    · have c := v.hit_edge hx h rfl he
      have bl := c.shared ▸ v.narrow_blocker h
      have ic := v.ice hx h (v.split hx).blocker bl
      have cold := c.cold
      rw [add_three_add_three] at cold
      right
      refine ⟨h,bl,t,rfl,?_⟩
      rintro u (rfl|rfl) p hp d hr
      · refine cold ⟨true,.inl ⟨ic,p,?_,d⟩⟩
        simpa [Pipes.coe_one] using pay_iff.mpr ⟨hp.card,hr⟩
      · refine cold ⟨false,.inl ⟨ic,p,?_,d⟩⟩
        simpa [sub_eq_add_neg,Pipes.coe_one] using pay_iff.mpr ⟨hp.card,hr⟩
    · left
      refine ⟨h,(hl h).mono (Finset.subset_insert ..),t,rfl,fun hw => ?_⟩
      have eq := s.letters_of_arc (v.split hx).cardP hw
      exact (ha.resolve_right (fun hf => h hf.1)).2.1 ((eq false).trans (eq true).symm)

theorem test_iff (hx : H.Crown x) :
    H.Blocker x p ∧ H.WideTest x p ↔ p = w x := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ((v.split hx).blocker_cases hp).resolve_left
      (fun eq => v.not_narrow_test hx (eq ▸ ht))
  · rintro rfl
    exact ⟨(v.split hx).blocker,v.test hx⟩

theorem intrinsic (hx : H.Crown x) : H.wide x = w x :=
  (v.test_iff hx).mp
    (Classical.epsilon_spec (p := fun p => H.Blocker x p ∧ H.WideTest x p)
      ⟨_,(v.test_iff hx).mpr rfl⟩)

theorem canonical : Valid s H.wide where
  four := v.four
  node x hx := by rw [v.intrinsic hx]; exact v.node _ hx
  edge x y a he ha hx hy := by
    rw [v.intrinsic hx,v.intrinsic hy]
    exact v.edge _ _ _ he ha hx hy

end Valid
namespace Valid

variable [H.Good] [H.HasParity] (v : Valid s H.wide)
include v

theorem signature : SignatureRules H where
  card_le_four := v.four
  narrow_card hx := (v.split hx).cardK
  wide_card hx := (v.split hx).cardP
  narrow_union hx := (v.split hx).union
  blocker_iff_pair hx :=
    ⟨(v.split hx).blocker_cases,
      by rintro (rfl|rfl); exact v.narrow_blocker hx; exact (v.split hx).blocker⟩
  wide_test_iff hx := v.test_iff hx
  legal_iff hx :=
    ⟨fun h => h.elim
      (fun l => ⟨l.subset, fun ss => (v.split hx).blocker.not_live (l.mono ss)⟩)
      And.right, fun h => .inr ⟨hx,h⟩⟩
  edge_iff_mixed hx := (v.split hx).edge_iff hx

theorem free_hit (hx : H.Crown x) (i : Color) (hi : i ∈ H.outside x) :
    ∃ y, dist x y = 1 ∧ H.M x ∩ H.M y = H.wide x ∧
      H.Legal y (insert i (H.wide x)) ∧ (H.Crown y → H.Shaft y x) := by
  obtain ⟨a,y,he,-,eq,-,hl⟩ := (v.node _ hx).hit i (mem_outside.mp hi)
  have hd : dist x y = 1 := by simp [he,dist_eq_norm]
  refine ⟨y,hd,eq,?_⟩
  by_cases hy : H.Crown y
  · let := v.signature
    have c := v.hit_edge hx hy he eq
    have matchEq : H.narrow y = H.wide x := c.shared
    refine ⟨?_,fun _ => ⟨⟨hy,hx,(dist_comm ..).trans hd⟩,matchEq⟩⟩
    rw [← matchEq]
    exact hy.legal_insert (by rw [c.j']; exact hi)
  · exact ⟨.inl (hl hy),fun h => (hy h).elim⟩

end Valid
end OAI.Geometry.PlaneColoring.Cover.Tag
