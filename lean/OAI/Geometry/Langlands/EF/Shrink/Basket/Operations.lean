module

public import OAI.Geometry.Langlands.EF.Shrink.Basket.Fibers

/-!
# Operations on baskets: restriction, sums and branching
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Basket

variable {d k : ℕ} (A B : Basket d k)

/-! ### Restricting a basket -/

section
variable {p : ∀ G, A.Obj G → Prop} [∀ G, DecidablePred (p G)]

/-- Restrict to a local predicate, leaving keys unchanged. -/
abbrev sub (hp : A.Here p) : Basket d k where
  Key := A.Key
  Obj G := {x : A.Obj G // p G x}
  root x := A.root x.val
  key x := A.key x.val
  ext h g := Subtype.ext (A.ext h g)
  copies := by
    obtain ⟨r, hr⟩ := A.copies
    obtain ⟨s, hs⟩ := hp
    refine ⟨max r s, fun G H x v h => ?_⟩
    obtain ⟨y, rfl, hk⟩ := hr G H x.val v (Base.view_mono (le_max_left ..) h)
    have hm : A.Match s x.val y := ⟨hk.symm, Base.view_mono (le_max_right ..) h⟩
    exact ⟨⟨y,(hs hm).mp x.property⟩, rfl, hk⟩

theorem reach_sub_val (hp : A.Here p) :
    (A.sub hp).Reach A (fun _ x => x.val) :=
  .rooted _ _ (fun _ _ => rfl) (A.sub hp).here_key

end

/-! ### Coproduct -/

abbrev sum : Basket d k where
  Key := A.Key ⊕ B.Key
  Obj G := A.Obj G ⊕ B.Obj G
  root := Sum.elim A.root B.root
  key := Sum.map A.key B.key
  ext := by
    rintro G (a | a) (b | b) hr hk
    · exact congrArg _ (A.ext hr (Sum.inl.inj hk))
    · cases hk
    · cases hk
    · exact congrArg _ (B.ext hr (Sum.inr.inj hk))
  copies := by
    obtain ⟨r, hr⟩ := A.copies
    obtain ⟨s, hs⟩ := B.copies
    refine ⟨max r s, ?_⟩
    rintro G H (a | b) v h
    · obtain ⟨x, rfl, hk⟩ := hr G H a v (Base.view_mono (le_max_left ..) h)
      exact ⟨Sum.inl x, rfl, congrArg Sum.inl hk⟩
    · obtain ⟨y, rfl, hk⟩ := hs G H b v (Base.view_mono (le_max_right ..) h)
      exact ⟨Sum.inr y, rfl, congrArg Sum.inr hk⟩

theorem reach_inl : A.Reach (A.sum B) (fun _ => Sum.inl) :=
  .rooted _ _ (fun _ _ => rfl) (A.here_key.map Sum.inl)

theorem reach_inr : B.Reach (A.sum B) (fun _ => Sum.inr) :=
  .rooted _ _ (fun _ _ => rfl) (B.here_key.map Sum.inr)

variable {A B} {C D : Basket d k}

theorem Here.cases {T : Sort*} {f : ∀ G, (A.sum B).Obj G → T}
    (hl : A.Here (fun G x => f G (.inl x)))
    (hr : B.Here (fun G x => f G (.inr x))) : (A.sum B).Here f := by
  obtain ⟨r, hl⟩ := hl
  obtain ⟨s, hr⟩ := hr
  refine ⟨max r s, ?_⟩
  rintro G H (x | x) (y | y) ⟨hk, hv⟩
  · exact hl ⟨Sum.inl.inj hk, Base.view_mono (le_max_left ..) hv⟩
  · cases hk
  · cases hk
  · exact hr ⟨Sum.inr.inj hk, Base.view_mono (le_max_right ..) hv⟩

theorem Reach.cases {f : ∀ G, (A.sum B).Obj G → C.Obj G}
    (hl : A.Reach C (fun G x => f G (.inl x)))
    (hr : B.Reach C (fun G x => f G (.inr x))) : (A.sum B).Reach C f where
  key := .cases hl.key hr.key
  route := by
    obtain ⟨r, p, hp, hl⟩ := hl.route
    obtain ⟨s, q, hq, hr⟩ := hr.route
    let cast {n} (h : n ≤ max r s) (w : Base.Trail d n) : Base.Trail d (max r s) :=
      ⟨w.word, w.bound.trans h⟩
    refine ⟨_, fun G => Sum.elim (cast (le_max_left ..) ∘ p G)
      (cast (le_max_right ..) ∘ q G),
      .cases (hp.map (cast (le_max_left ..))) (hq.map (cast (le_max_right ..))), ?_⟩
    rintro G (x | y)
    · exact hl G x
    · exact hr G y

theorem Reach.sumElim {f : ∀ G, A.Obj G → C.Obj G} {g : ∀ G, B.Obj G → C.Obj G}
    (hf : A.Reach C f) (hg : B.Reach C g) :
    (A.sum B).Reach C (fun G => Sum.elim (f G) (g G)) :=
  .cases hf hg

theorem Reach.congr {f g : ∀ G, A.Obj G → B.Obj G} (hf : A.Reach B f)
    (eq : ∀ G x, f G x = g G x) : A.Reach B g := by
  rwa [← show f = g from funext fun G => funext (eq G)]

theorem Reach.partition {i : ∀ G, A.Obj G → C.Obj G} {j : ∀ G, B.Obj G → C.Obj G}
    {f : ∀ G, C.Obj G → D.Obj G}
    (hi : A.Reach C i) (hj : B.Reach C j)
    (part : ∀ G, Function.Bijective (Sum.elim (i G) (j G)))
    (hl : A.Reach D (fun G x => f G (i G x)))
    (hr : B.Reach D (fun G x => f G (j G x))) :
    C.Reach D f := by
  let e (G) : (A.sum B).Obj G ≃ C.Obj G := Equiv.ofBijective _ (part G)
  have hp : (A.sum B).Reach D (fun G x => f G (e G x)) := .cases hl hr
  refine (hp.comp ((hi.sumElim hj).symm e)).congr fun G x => ?_
  rw [Equiv.apply_symm_apply]

theorem Reach.split {f : ∀ G, A.Obj G → B.Obj G}
    {p : ∀ G, A.Obj G → Prop} [∀ G, DecidablePred (p G)] (hp : A.Here p)
    (h : (A.sub hp).Reach B (fun G x => f G x.val))
    (k : (A.sub (hp.map Not)).Reach B (fun G x => f G x.val)) :
    A.Reach B f :=
  .partition (A.reach_sub_val hp) (A.reach_sub_val (hp.map Not))
    (fun G => (Equiv.sumCompl (p G)).bijective) h k

theorem Reach.ite {p : ∀ G, A.Obj G → Prop} [∀ G, DecidablePred (p G)] (hp : A.Here p)
    {f g : ∀ G, A.Obj G → B.Obj G} (hf : A.Reach B f) (hg : A.Reach B g) :
    A.Reach B (fun G x => if p G x then f G x else g G x) := by
  apply Reach.split hp
  · exact (hf.comp (A.reach_sub_val hp)).congr fun _ x => (ite_eq_left x.property).symm
  · exact (hg.comp (A.reach_sub_val (hp.map Not))).congr fun _ x => (ite_eq_right x.property).symm

/-! ### Completing local injections with equal images -/

private theorem part_aux {X Y : Type} (f : X → Y) (hf : Function.Injective f)
    (s : Set Y) (hs : s = Set.range f) :
    Function.Bijective (Sum.elim f (Subtype.val (p := fun y => y ∉ s))) := by
  subst s
  classical
  let p := fun y => y ∈ Set.range f
  let e : X ⊕ {y // ¬ p y} ≃ Y :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl p)
  exact (show e.toFun = Sum.elim _ _ by ext (_ | _) <;> rfl) ▸ e.bijective

theorem Reach.complete {f g : ∀ G, A.Obj G → B.Obj G}
    (hf : A.Reach B f) (hg : A.Reach B g)
    (fi : ∀ G, Function.Injective (f G))
    (gi : ∀ G, Function.Injective (g G))
    (eq : ∀ G, Set.range (f G) = Set.range (g G)) :
    ∃ rot : ∀ G, Equiv.Perm (B.Obj G),
      B.Reach B (fun G x => rot G x) ∧
      ∀ G x, rot G (f G x) = g G x := by
  classical
  have hn := hf.range.map Not
  let S := A.sum (B.sub hn)
  let pf (G) : S.Obj G ≃ B.Obj G :=
    Equiv.ofBijective _ (part_aux (f G) (fi G) _ rfl)
  let pg (G) : S.Obj G ≃ B.Obj G :=
    Equiv.ofBijective _ (part_aux (g G) (gi G) _ (eq G))
  have hj := B.reach_sub_val hn
  have pf_local : S.Reach B (fun G x => pf G x) := hf.sumElim hj
  have pg_local : S.Reach B (fun G x => pg G x) := hg.sumElim hj
  refine ⟨fun G => (pf G).symm.trans (pg G), pg_local.comp (pf_local.symm pf), ?_⟩
  intro G x
  change pg G ((pf G).symm (pf G (.inl x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Transfer locality along a root-preserving map, given locality of the
new key. -/
theorem Reach.change_target {f : ∀ G, A.Obj G → B.Obj G} {g : ∀ G, A.Obj G → C.Obj G}
    (hf : A.Reach B f)
    (hr : ∀ G x, C.root (g G x) = B.root (f G x))
    (hk : A.Here (fun G x => C.key (g G x))) :
    A.Reach C g := by
  obtain ⟨r, p, hp, h⟩ := hf.route
  exact ⟨hk, r, p, hp, fun G x => by rw [hr]; exact h G x⟩

theorem Here.const (A : Basket d k) {T : Sort*} (t : T) :
    A.Here (fun _ _ => t) := ⟨0, fun _ => rfl⟩

end Basket

end OAI.Geometry.Langlands.EF.Shrink
