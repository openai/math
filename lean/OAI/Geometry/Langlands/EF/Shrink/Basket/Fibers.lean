module

public import OAI.Geometry.Langlands.EF.Shrink.Basket
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Local inversion for baskets
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Basket

variable {d k : ℕ} {A B C : Basket d k}
variable {f : ∀ G, A.Obj G → B.Obj G}

/-- Every object over the first target of a good match has a matching copy
over the second target. Crucially there are no hypotheses on cycles: to
produce the copy we *reverse the same walk*. -/
theorem Reach.liftMatch (hf : A.Reach B f) (r : ℕ) :
    ∃ s, ∀ {G H} {x : A.Obj G} {y : B.Obj H},
      B.Match s (f G x) y → ∃ z : A.Obj H, A.Match r x z ∧ f H z = y := by
  obtain ⟨⟨m, hk⟩, n, p, ⟨l, hp⟩, hf⟩ := hf
  obtain ⟨c, hc⟩ := A.copies
  refine ⟨n + (m + l + c + r), ?_⟩
  intro G H x y h
  have len : (Base.rev (p G x).word).length + (m + l + c + r) ≤ n + (m + l + c + r) := by
    rw [Base.length_rev]
    exact Nat.add_le_add_right (p G x).bound _
  obtain ⟨u, hu, hv⟩ := Base.view_follow h.view len ((G.follow_rev _ _ _).mpr (hf G x))
  obtain ⟨z, rfl, hz⟩ := hc G H x u (Base.view_mono (by omega) hv)
  have hm : A.Match (m + l + c + r) x z := ⟨hz.symm, hv⟩
  refine ⟨z, hm.mono (by omega), B.ext ?_ ?_⟩
  · rw [hp (hm.mono (by omega)), Base.follow_rev, hf] at hu
    exact Option.some.inj hu
  · exact (hk (hm.mono (by omega))).symm.trans h.key

theorem Reach.fiber_image {T : Type*} (hf : A.Reach B f)
    {g : ∀ G, A.Obj G → T} (hg : A.Here g) :
    B.Here (fun G y => {t : T | ∃ x, f G x = y ∧ g G x = t}) := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨s, hs⟩ := hf.liftMatch r
  refine ⟨s, fun h => Set.ext fun t => ?_⟩
  constructor
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨z, m, e⟩ := hs h
    exact ⟨z, e, (hr m).symm⟩
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨z, m, e⟩ := hs h.symm
    exact ⟨z, e, (hr m).symm⟩

theorem Reach.range (hf : A.Reach B f) :
    B.Here (fun G y => y ∈ Set.range (f G)) := by
  obtain ⟨s, hs⟩ := hf.liftMatch 0
  refine ⟨s, fun h => propext ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩; exact (hs h).imp fun _ => And.right
  · rintro ⟨x, rfl⟩; exact (hs h.symm).imp fun _ => And.right

/-- Cancel an injective local map to recognize a local map. -/
theorem Reach.of_comp {g : ∀ G, C.Obj G → A.Obj G}
    (hf : A.Reach B f) (hi : ∀ G, Function.Injective (f G))
    (h : C.Reach B (fun G x => f G (g G x))) : C.Reach A g := by
  obtain ⟨n, p, ⟨r, hp⟩, hfollows⟩ := hf.route
  obtain ⟨s, hs⟩ := hf.liftMatch r
  obtain ⟨t, ht⟩ := h.uniform s
  have hg : ∀ {G H} {x : C.Obj G} {y : C.Obj H},
      C.Match t x y → A.Match r (g G x) (g H y) := by
    intro G H x y m
    obtain ⟨z, hm, hz⟩ := hs (ht m)
    rwa [← hi H hz]
  refine ⟨⟨t, fun m => (hg m).key⟩, ?_⟩
  have hp' : C.Here (fun G x => p G (g G x)) := ⟨t, fun m => hp (hg m)⟩
  obtain ⟨l, q, hq, hfollowq⟩ := h.route
  let join (w : Base.Trail d l × Base.Trail d n) : Base.Trail d (l + n) :=
    ⟨w.1.word ++ Base.rev w.2.word, by
      rw [List.length_append, Base.length_rev]
      exact Nat.add_le_add w.1.bound w.2.bound⟩
  refine ⟨_, _, (hq.pair hp').map join, fun G x => ?_⟩
  dsimp only [join]
  rw [Base.follow_append, hfollowq]
  exact (G.follow_rev _ _ _).mpr (hfollows _ _)

theorem Reach.symm (e : ∀ G, A.Obj G ≃ B.Obj G)
    (he : A.Reach B (fun G x => e G x)) :
    B.Reach A (fun G y => (e G).symm y) := by
  refine he.of_comp (fun G => (e G).injective) ?_
  simpa only [Equiv.apply_symm_apply] using B.reach_id

/-- Finite local address: key and view. -/
abbrev Address (A : Basket d k) (r : ℕ) := A.Key × (Base.Trail d r → Option (Base.Label d k))

def address (A : Basket d k) (r : ℕ) {G} (x : A.Obj G) : A.Address r :=
  (A.key x, G.view r (A.root x))

theorem Here.decode {T : Type*} [Nonempty T] {g : ∀ G, A.Obj G → T} (hg : A.Here g) :
    ∃ r, ∃ decoder : A.Address r → T, ∀ G x, decoder (A.address r x) = g G x := by
  obtain ⟨r, hr⟩ := hg
  refine ⟨r, ?_⟩
  have h (addr : A.Address r) : ∃ y : T, ∀ G x, A.address r x = addr → y = g G x := by
    by_cases he : ∃ G, ∃ x : A.Obj G, A.address r x = addr
    · obtain ⟨G, x, rfl⟩ := he
      refine ⟨g G x, fun H y hy => ?_⟩
      exact hr ⟨(Prod.mk.inj hy.symm).1, (Prod.mk.inj hy.symm).2⟩
    · exact ⟨Classical.ofNonempty, fun G x hx => False.elim (he ⟨G, x, hx⟩)⟩
  exact ⟨fun a => (h a).choose, fun G x => (h _).choose_spec G x rfl⟩

theorem Here.bounded {f : ∀ G, A.Obj G → ℕ} (h : A.Here f) :
    ∃ n, ∀ G x, f G x ≤ n := by
  obtain ⟨r, g, hg⟩ := h.decode
  refine ⟨Finset.univ.sup g, fun G x => ?_⟩
  rw [← hg]
  exact Finset.le_sup (Finset.mem_univ _)

/-! ### Numbering the fibers -/

def size (A B : Basket d k) (f : ∀ G, A.Obj G → B.Obj G)
    (G) (y : B.Obj G) : ℕ :=
  Nat.card {x // f G x = y}

/-- Numbering each fiber by an initial segment. -/
structure Numbering (A B : Basket d k) (f : ∀ G, A.Obj G → B.Obj G) where
  num : ∀ G, A.Obj G → ℕ
  here : A.Here num
  bound : ∀ G x, num G x < A.size B f G (f G x)
  unique {G} {x z : A.Obj G} : f G x = f G z → num G x = num G z → x = z
  all (G) (y : B.Obj G) (i) : i < A.size B f G y → ∃ x, f G x = y ∧ num G x = i

theorem Reach.has_code (hf : A.Reach B f) :
    ∃ (T : Type), Finite T ∧ ∃ c : ∀ G, A.Obj G → T,
      A.Here c ∧ ∀ G x z, f G x = f G z → c G x = c G z → x = z := by
  obtain ⟨n, p, hp, hfp⟩ := hf.route
  refine ⟨A.Key × Base.Trail d n, inferInstance, _, A.here_key.pair hp,
    fun G x z e h => ?_⟩
  obtain ⟨hk, hw⟩ := Prod.mk.inj h
  refine A.ext ?_ hk
  have hx := (G.follow_rev _ _ _).mpr (hfp G x)
  have hz := (G.follow_rev _ _ _).mpr (hfp G z)
  rw [hw, e, hz] at hx
  exact (Option.some.inj hx).symm

theorem Reach.exists_numbering (hf : A.Reach B f) :
    B.Here (A.size B f) ∧ Nonempty (A.Numbering B f) := by
  classical
  obtain ⟨T, _, c, hc, hu⟩ := hf.has_code
  let S (G) (y : B.Obj G) : Set T := {t | ∃ x, f G x = y ∧ c G x = t}
  have hS : B.Here S := hf.fiber_image hc
  have card (G y) : A.size B f G y = Nat.card (S G y) := by
    refine Nat.card_congr <| Equiv.ofBijective
      (fun x => (⟨c G x.1, x.1, x.2, rfl⟩ : S G y)) ⟨?_, ?_⟩
    · intro x z h
      exact Subtype.ext <| hu G _ _ (x.2.trans z.2.symm) (Subtype.mk.inj h)
    · rintro ⟨_, x, e, rfl⟩
      exact ⟨⟨x, e⟩, rfl⟩
  constructor
  · rw [show A.size B f = _ from funext fun G => funext (card G)]
    exact hS.map (fun s => Nat.card s)
  let := Fintype.ofFinite T
  let idx (s : Set T) : s ≃ Fin (Nat.card s) :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let num (s : Set T) (t : T) :=
    if h : t ∈ s then (idx s ⟨t, h⟩).val else 0
  have member (G x) : c G x ∈ S G (f G x) := ⟨x, rfl, rfl⟩
  refine ⟨⟨fun G x => num (S G (f G x)) (c G x), ?_, ?_, ?_, ?_⟩⟩
  · exact ((hS.comp hf).pair hc).map (fun p => num p.1 p.2)
  · intro G x
    rw [card]
    dsimp only [num]
    rw [dite_eq_left (member G x)]
    exact Fin.isLt _
  · intro G x z e h
    apply hu G x z e
    have hz := member G z
    rw [← e] at h hz
    dsimp only [num] at h
    rw [dite_eq_left (member G x), dite_eq_left hz] at h
    exact Subtype.mk.inj ((idx _).injective (Fin.ext h))
  · intro G y i hi
    rw [card] at hi
    obtain ⟨⟨_, x, rfl, rfl⟩, h⟩ := (idx _).surjective ⟨i, hi⟩
    refine ⟨x, rfl, ?_⟩
    dsimp only [num]
    rw [dite_eq_left (member G x), h]

theorem Reach.size (hf : A.Reach B f) : B.Here (A.size B f) :=
  hf.exists_numbering.1

def Reach.numbering (hf : A.Reach B f) : A.Numbering B f :=
  Classical.choice hf.exists_numbering.2

variable (N : A.Numbering B f) {n : ℕ}

def Numbering.slot (h : ∀ G y, A.size B f G y ≤ n) (G) (x : A.Obj G) : Fin n :=
  ⟨N.num G x, (N.bound G x).trans_le (h ..)⟩

theorem Numbering.slot_here (h : ∀ G y, A.size B f G y ≤ n) : A.Here (N.slot h) := by
  obtain ⟨r, hr⟩ := N.here
  exact ⟨r, fun m => Fin.ext (hr m)⟩

theorem Numbering.mem_slot (h : ∀ G y, A.size B f G y ≤ n) (G) (y : B.Obj G) (i : Fin n) :
    (∃ x, f G x = y ∧ N.slot h G x = i) ↔ i.val < A.size B f G y := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    exact N.bound G x
  · intro hi
    obtain ⟨x, e, he⟩ := N.all G y i hi
    exact ⟨x, e, Fin.ext he⟩

theorem Numbering.slot_inj (h : ∀ G y, A.size B f G y ≤ n) (G) :
    Function.Injective (fun x => (f G x, N.slot h G x)) :=
  fun _ _ he => N.unique (Prod.mk.inj he).1 (Fin.mk.inj (Prod.mk.inj he).2)

end Basket

end OAI.Geometry.Langlands.EF.Shrink
