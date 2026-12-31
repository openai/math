module

public import OAI.Geometry.Langlands.EF.Shrink.ShapeBase

/-!
# Finite baskets and local maps
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

variable {d k : ℕ}

/-- A `Basket` describes objects living at vertices of any `Base d k`.
At each vertex there may be several objects, identified there by keys from
a fixed finite type. Which keys occur must be locally determined (uniformly
bounded dependence on the unfolded neighborhood). -/
structure Basket (d k : ℕ) where
  Key : Type
  [fintypeKey : Fintype Key]
  Obj (G : Base d k) : Type
  [fintypeObj (G : Base d k) : Fintype (Obj G)]
  root {G : Base d k} : Obj G → G.V
  key {G : Base d k} : Obj G → Key
  ext {G : Base d k} {x y : Obj G} : root x = root y → key x = key y → x = y
  copies : ∃ r, ∀ (G H : Base d k) (x : Obj G) (v : H.V),
    G.view r (root x) = H.view r v → ∃ y : Obj H, root y = v ∧ key y = key x

attribute [instance] Basket.fintypeKey Basket.fintypeObj

namespace Basket
variable (A B : Basket d k) {T : Sort*} {G H : Base d k} {r s : ℕ}

/-- Objects with same key and same radius-`r` view. -/
structure Match (r : ℕ) (x : A.Obj G) (y : A.Obj H) : Prop where
  key : A.key x = A.key y
  view : G.view r (A.root x) = H.view r (A.root y)

/-- A value determined by local data of an object. -/
def Here (f : ∀ G, A.Obj G → T) : Prop :=
  ∃ r, ∀ {G H} {x y}, A.Match r x y → f G x = f H y

/-- An object map is local if the target key can be determined locally, and
there is a locally determined bounded walk from the object's root to that
of its target. (Cycles are allowed; a walk need not be unique.) -/
structure Reach (f : ∀ G, A.Obj G → B.Obj G) : Prop where
  key : A.Here (fun G x => B.key (f G x))
  route : ∃ r, ∃ p : ∀ G, A.Obj G → Base.Trail d r, A.Here p ∧
    ∀ G x, G.follow (p G x).word (A.root x) = some (B.root (f G x))

theorem here_key : A.Here (fun _ x => A.key x) := ⟨0, fun h => h.key⟩

theorem Reach.rooted {f : ∀ G, A.Obj G → B.Obj G}
    (hr : ∀ G x, B.root (f G x) = A.root x)
    (hk : A.Here (fun G x => B.key (f G x))) :
    A.Reach B f where
  key := hk
  route := ⟨0, fun _ _ => ⟨[], Nat.le_refl 0⟩, ⟨0, fun _ => rfl⟩,
    fun G x => by rw [hr]; rfl⟩

theorem reach_id : A.Reach A (fun _ x => x) :=
  Reach.rooted A A (fun _ _ => rfl) A.here_key

variable {A B} {x : A.Obj G} {y : A.Obj H}

theorem Match.mono (h : A.Match r x y) (le : s ≤ r) : A.Match s x y :=
  ⟨h.key, Base.view_mono le h.view⟩

theorem Match.symm (h : A.Match r x y) : A.Match r y x :=
  ⟨h.key.symm, h.view.symm⟩

theorem Here.map {U : Sort*} {f : ∀ G, A.Obj G → T} (h : A.Here f) (g : T → U) :
    A.Here (fun G x => g (f G x)) :=
  h.imp fun _ hf _ _ _ _ hx => congrArg g (hf hx)

theorem Here.pair {T U : Type*} {f : ∀ G, A.Obj G → T} {g : ∀ G, A.Obj G → U}
    (h : A.Here f) (i : A.Here g) :
    A.Here (fun G x => (f G x, g G x)) := by
  obtain ⟨r, hf⟩ := h
  obtain ⟨s, hg⟩ := i
  exact ⟨max r s, fun h =>
    Prod.ext (hf (h.mono (le_max_left ..))) (hg (h.mono (le_max_right ..)))⟩

variable {f : ∀ G, A.Obj G → B.Obj G}

theorem Reach.uniform (h : A.Reach B f) (r : ℕ) :
    ∃ s, ∀ {G H} {x y}, A.Match s x y → B.Match r (f G x) (f H y) := by
  obtain ⟨⟨a, hkey⟩, n, p, ⟨b, hp⟩, hf⟩ := h
  refine ⟨a + b + n + r, ?_⟩
  intro G H x y h
  refine ⟨hkey (h.mono (by omega)), ?_⟩
  refine Base.view_follow' h.view ?_ (hf G x) ?_
  · have := (p G x).bound; omega
  · rw [hp (h.mono (by omega))]
    exact hf H y

theorem Here.comp {g : ∀ G, B.Obj G → T} (hg : B.Here g) (hf : A.Reach B f) :
    A.Here (fun G x => g G (f G x)) := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨s, hs⟩ := hf.uniform r
  exact ⟨s, fun h => hr (hs h)⟩

theorem Reach.comp {C : Basket d k} {g : ∀ G, B.Obj G → C.Obj G}
    (hg : B.Reach C g) (hf : A.Reach B f) :
    A.Reach C (fun G x => g G (f G x)) where
  key := hg.key.comp hf
  route := by
    obtain ⟨a, p, hp, hfp⟩ := hf.route
    obtain ⟨b, q, hq, hgq⟩ := hg.route
    let join (w : Base.Trail d a × Base.Trail d b) : Base.Trail d (a + b) :=
      ⟨w.1.word ++ w.2.word, by
        rw [List.length_append]
        exact Nat.add_le_add w.1.bound w.2.bound⟩
    refine ⟨_, _, (hp.pair (hq.comp hf)).map join, fun G x => ?_⟩
    dsimp only [join]
    rw [Base.follow_append, hfp]
    exact hgq _ _

/-! ### Basic baskets -/

variable (A)

/-- Decorate each object with an additional choice depending on its key. -/
abbrev sigma (S : A.Key → Type) [∀ k, Fintype (S k)] : Basket d k where
  Key := Σ k, S k
  Obj G := Σ x : A.Obj G, S (A.key x)
  root x := A.root x.1
  key x := ⟨A.key x.1, x.2⟩
  ext := by
    intro G ⟨x, a⟩ ⟨y, b⟩ hr hk
    have : x = y := A.ext hr (congrArg Sigma.fst hk)
    subst y
    cases eq_of_heq (Sigma.mk.inj hk).2
    rfl
  copies := by
    obtain ⟨r, hr⟩ := A.copies
    refine ⟨r, ?_⟩
    intro G H ⟨x, a⟩ v hv
    obtain ⟨y, hyr, hyk⟩ := hr G H x v hv
    exact ⟨⟨y, hyk.symm ▸ a⟩, hyr, Sigma.ext hyk (by simp)⟩

theorem reach_sigma_fst (S : A.Key → Type) [∀ k, Fintype (S k)] :
    (A.sigma S).Reach A (fun _ x => x.1) :=
  Reach.rooted _ _ (fun _ _ => rfl) ((A.sigma S).here_key.map Sigma.fst)

section
variable (S : Type) [Fintype S]

abbrev prod : Basket d k where
  Key := A.Key × S
  Obj G := A.Obj G × S
  root x := A.root x.1
  key x := (A.key x.1, x.2)
  ext hr hk := Prod.ext (A.ext hr (congrArg Prod.fst hk)) (Prod.mk.inj hk).2
  copies := by
    obtain ⟨r, hr⟩ := A.copies
    refine ⟨r, fun G H x v h => ?_⟩
    obtain ⟨y, hyr, hyk⟩ := hr G H x.1 v h
    exact ⟨(y, x.2), hyr, Prod.ext hyk rfl⟩

theorem reach_fst : (A.prod S).Reach A (fun _ x => x.1) :=
  Reach.rooted _ _ (fun _ _ => rfl) ((A.prod S).here_key.map Prod.fst)

theorem here_snd : (A.prod S).Here (fun _ x => x.2) :=
  (A.prod S).here_key.map Prod.snd

variable {A S}

theorem Reach.pair {g : ∀ G, A.Obj G → S} (hf : A.Reach B f) (hg : A.Here g) :
    A.Reach (B.prod S) (fun G x => (f G x, g G x)) :=
  ⟨hf.key.pair hg, hf.route⟩

end

abbrev vertex (d k : ℕ) : Basket d k where
  Key := Unit
  Obj G := G.V
  root x := x
  key _ := ()
  ext h _ := h
  copies := ⟨0, fun _ _ _ v _ => ⟨v,  rfl, rfl⟩⟩

theorem reach_root : A.Reach (vertex d k) (fun _ x => A.root x) :=
  Reach.rooted _ _ (fun _ _ => rfl) ⟨0, fun _ => rfl⟩

/-- All keys at every vertex. -/
abbrev full (d k : ℕ) (S : Type) [Fintype S] : Basket d k where
  Key := S
  Obj G := G.V × S
  root x := x.1
  key x := x.2
  ext := Prod.ext
  copies := ⟨0, fun _ _ x v _ => ⟨(v, x.2), rfl, rfl⟩⟩

abbrev arc (d k : ℕ) := full d k (Fin d)
abbrev old (d k : ℕ) := full d k (Copies k)
abbrev oldArc (d k : ℕ) := (old d k).prod (Fin d)

theorem here_mark (d k : ℕ) : (vertex d k).Here (fun G => G.mark) :=
  ⟨0, fun h => congrArg Prod.fst (Base.view_label h.view)⟩

theorem here_mask (d k : ℕ) : (arc d k).Here (fun G => G.mask) := by
  refine ⟨0, ?_⟩
  rintro G H ⟨u, i⟩ ⟨v, j⟩ ⟨rfl', hv⟩
  change i = j at rfl'
  subst j
  exact congrFun (congrArg Prod.snd (Base.view_label hv)) i

theorem reach_rot (d k : ℕ) : (arc d k).Reach (arc d k) (fun G p => G.rot p) := by
  have h : (arc d k).Here (fun G p => (G.rot p).2) := by
    refine ⟨1, ?_⟩
    rintro G H ⟨u, i⟩ ⟨v, j⟩ ⟨rfl', hv⟩
    change i = j at rfl'
    subst j
    exact (Base.view_across (s := 0) hv (by decide) false i).1
  let p (ij : Fin d × Fin d) : Base.Trail d 1 := ⟨[(false, ij)], by simp⟩
  refine ⟨h, 1, _, ((arc d k).here_key.pair h).map p, ?_⟩
  intro G x
  dsimp only [p]
  rw [Base.follow_singleton, Base.step_eq_some]
  rfl

theorem reach_base (d k : ℕ) :
    (oldArc d k).Reach (arc d k) (fun G => G.base) :=
  Reach.rooted _ _ (fun _ _ => rfl) ((old d k).here_snd _)

theorem reach_oldRot (d k : ℕ) :
    (oldArc d k).Reach (oldArc d k) (fun G x => G.oldRot x) := by
  have hr := (reach_rot d k).comp (reach_base d k)
  have h : (oldArc d k).Here (fun G x => x.1.2 + G.mask (G.base x)) := by
    have ha := (oldArc d k).here_key.map Prod.fst
    have hb := (here_mask d k).comp (reach_base d k)
    exact (ha.pair hb).map (fun p => p.1 + p.2)
  exact ⟨h.pair hr.key, hr.route⟩

end Basket

end OAI.Geometry.Langlands.EF.Shrink
