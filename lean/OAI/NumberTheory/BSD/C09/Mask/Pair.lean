module

public import OAI.NumberTheory.BSD.C09.Mask.Finite
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Defs
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Relating pre- and post-limit data

Pairs of bundle links to a common intermediate bundle. Matching cuts.
We will use

* pre: system on which we run varying mesh plans along a free filter;
* middle: full limit of this system;
* post: trimmed limit.

This span allows direct comparisons between evaluations of expressions
in pre and post.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj Filter Topology

variable {A B C : AC} [A.Tensor] [B.Tensor] [C.Tensor]

structure Path (A B C : AC) [A.Tensor] [B.Tensor] [C.Tensor] where
  P : AC.Transport ultra (fun _ => A) B
  j : AC.Strong C B
  [limit : P.IsLimit]
  surj (y : B.Bundle) : ∃ x, Nonempty (j.Link x y)
  lift {x y} (r : j.Link x y) {v : y.Cut} :
    y.Clear v → ∃ u, r.fiber.cut u = v ∧ x.Clear u

attribute [instance] Path.limit

structure Pair (p : Path A B C) (X : Index → A.Bundle) (Y : C.Bundle) where
  mid : B.Bundle
  pre : p.P.Link X mid
  post : p.j.Link Y mid

variable {p : Path A B C}
variable {X : Index → A.Bundle} {Y : C.Bundle}

namespace Pair

def Match (r : Pair p X Y) (U : (i : Index) → (X i).Cut) (u : Y.Cut) : Prop :=
  r.pre.fiber.relCut U (r.post.fiber.cut u)

variable {r : Pair p X Y}
variable {U V : (i : Index) → (X i).Cut} {u v : Y.Cut}

lemma Match.rel (h : r.Match U u) : r.pre.fiber.relCut U (r.post.fiber.cut u) := h

lemma Match.eq_mid (h : r.Match U u) : r.pre.fiber.cut U = r.post.fiber.cut u := h

lemma top (r : Pair p X Y) : r.Match (fun _ => ⊤) ⊤ := by
  rw [Match, AddFun.Link.cut_top]; exact r.pre.fiber.rel_top

lemma bot (r : Pair p X Y) : r.Match (fun _ => ⊥) ⊥ := by
  rw [Match, AddFun.Link.cut_bot]; exact r.pre.fiber.rel_bot

lemma Match.inf (h : r.Match U u) (k : r.Match V v) :
    r.Match (fun i => U i ⊓ V i) (u ⊓ v) := by
  rw [Match, AddFun.Link.cut_inf]; exact h.rel.inf k.rel

lemma Match.sup (h : r.Match U u) (k : r.Match V v) :
    r.Match (fun i => U i ⊔ V i) (u ⊔ v) := by
  rw [Match, AddFun.Link.cut_sup]; exact h.rel.sup k.rel

lemma Match.len (h : r.Match U u) :
    Tendsto (fun i => len (U i)) net (𝓝 (len u)) := by
  simpa only [Pi.one_apply, one_mul, AddFun.Link.len_cut] using
    p.P.limit.tendsto_len h.rel

lemma Match.le (h : r.Match U u) (k : r.Match V v) (e : ∀ i, U i ≤ V i) :
    u ≤ v :=
  r.post.fiber.cut_le_cut.mp <| p.P.limit.le h.rel k.rel (.of_forall e)

lemma Match.eq (h : r.Match U u) (k : r.Match V v) (e : ∀ i, U i = V i) :
    u = v :=
  le_antisymm (h.le k fun i => (e i).le) (k.le h fun i => (e i).ge)

lemma tendsto_rank (r : Pair p X Y) :
    Tendsto (fun i => (X i).rank) net (𝓝 Y.rank) :=
  r.top.len

lemma lift_good (r : Pair p X Y) {u} (hu : Y.Good u) :
    ∃ U, r.Match U u ∧ ∀ i, (X i).Good (U i) := by
  obtain ⟨U,hU⟩ := r.pre.lift_recover (r.post.good hu)
  exact ⟨U,hU.rel,hU.all⟩

lemma tagInf {α : Type*} (r : Pair p X Y) (P : Tags α)
    (f : (i : Index) → Portion → α → (X i).Cut) (g : Portion → α → Y.Cut)
    (h : ∀ x ∈ P, r.Match (fun i => f i x.1 x.2) (g x.1 x.2)) :
    r.Match (fun i => P.inf (f i)) (P.inf g) := by
  induction P with
  | nil => simpa only [Tags.inf_nil] using r.top
  | cons x P ih =>
    obtain ⟨hx,h⟩ := List.forall_mem_cons.mp h
    simp only [Tags.inf_cons]
    exact hx.inf (ih h)

lemma finite_inf {κ : Type*} [Finite κ] (r : Pair p X Y)
    {f : (i : Index) → κ → (X i).Cut} {g : κ → Y.Cut}
    (h : ∀ j, r.Match (fun i => f i j) (g j)) :
    r.Match (fun i => ⨅ j, f i j) (⨅ j, g j) := by
  classical
  let := Fintype.ofFinite κ
  simp only [← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using r.top
  | @insert j s _ ih =>
    simp only [Finset.inf_insert]
    exact (h j).inf ih

section

variable {Z : A.Bundle} (r : Pair p (fun _ => Z) Y)

/-- Arbitrary (possibly infinite) intersection transfer when the
families on the left are all constant. -/
lemma constant_inf {κ : Sort*} {f : κ → Z.Cut} {g : κ → Y.Cut}
    (h : ∀ j, r.Match (fun _ => f j) (g j)) :
    r.Match (fun _ => ⨅ j, f j) (⨅ j, g j) := by
  let F (x : Z.Cut) := r.pre.fiber.cut fun _ => x
  let J := r.post.fiber.cut
  have hF (x y) : F (x ⊓ y) = F x ⊓ F y :=
    r.pre.fiber.cut_inf _ _
  have hFc : Continuous F := by
    refine continuous_of_len_scale (c:=1) hF ?_
    intro x
    have h := p.P.limit.tendsto_len
      (show r.pre.fiber.relCut (fun _ => x) (F x) from rfl)
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hJc : Continuous J := continuous_of_len_scale (c:=1)
    r.post.fiber.cut_inf (by intro x; rw [one_mul]; exact r.post.fiber.len_cut x)
  change F _ = J _
  rw [map_iInf_of_continuous hFc r.pre.fiber.rel_top hF,
    map_iInf_of_continuous hJc r.post.fiber.cut_top r.post.fiber.cut_inf]
  exact iInf_congr h

end

lemma descend (r : Pair p X Y)
    (hn : r.mid.Neutral) (U : (i : Index) → (X i).Cut)
    (h : (0 : WithBot ℝ) ≤ r.mid.deg (r.pre.fiber.cut U)) :
    ∃ u, r.Match U u ∧ Y.Clear u := by
  have hc : r.mid.Clear (r.pre.fiber.cut U) :=
    ⟨hn, le_antisymm (by simpa using hn.2 _) h⟩
  obtain ⟨u,he,hu⟩ := p.lift r.post hc
  exact ⟨u,he.symm,hu⟩

lemma mid_deg_nonneg (r : Pair p X Y)
    {U : (i : Index) → (X i).Cut}
    (hg : ∀ i, (X i).Good (U i))
    (hp : Tendsto (fun i => (X i).price (U i)) net (𝓝 0)) :
    (0 : WithBot ℝ) ≤ r.mid.deg (r.pre.fiber.cut U) :=
  r.mid.coe_le_deg.mpr (r.pre.upper_tendsto U (.of_forall hg) hp)

lemma mid_deg_clear (r : Pair p X Y)
    {U : (i : Index) → (X i).Cut} (hc : ∀ i, (X i).Clear (U i)) :
    (0 : WithBot ℝ) ≤ r.mid.deg (r.pre.fiber.cut U) := by
  rw [← WithBot.coe_zero, AC.Bundle.coe_le_deg]
  refine r.pre.upper _ _ (fun s hs => .of_forall fun i => (X i).coe_le_deg.mp ?_)
  rw [(hc i).2]
  exact WithBot.coe_le_coe.mpr hs.le

/-- Nonnegative mid degree persists from a dense subset if inputs vary
nonexpansively. -/
lemma mid_deg_dense {K : Type*} [PseudoMetricSpace K] (r : Pair p X Y)
    {U : K → (i : Index) → (X i).Cut} {s : Set K} (hs : Dense s)
    (hl : ∀ x y i, dist (U x i) (U y i) ≤ dist x y)
    (h : ∀ x ∈ s, (0 : WithBot ℝ) ≤ r.mid.deg (r.pre.fiber.cut (U x))) (x : K) :
    (0 : WithBot ℝ) ≤ r.mid.deg (r.pre.fiber.cut (U x)) := by
  let f (x : K) := r.pre.fiber.cut (U x)
  have hc : Continuous f := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_d1]
    have rel (x) : r.pre.fiber.relCut (U x) (f x) := rfl
    apply le_of_tendsto (p.P.limit.tendsto_d1 (rel x) (rel y))
    exact .of_forall fun i => by simpa only [Pi.one_apply, one_mul, ← dist_eq_d1] using hl x y i
  exact closure_minimal (fun x hx => h x hx) ((r.mid.deg_closed 0).preimage hc) (hs x)

end Pair

lemma Path.of_post (p : Path A B C) (Y : C.Bundle) :
    ∃ X, Nonempty (Pair p X Y) := by
  obtain ⟨X, ⟨l⟩⟩ := p.P.lift (p.j.bundle Y)
  exact ⟨X, ⟨⟨_, l, p.j.root Y⟩⟩⟩

namespace Pair

/-! ## Synchronized families

For comparing two expressions obtained differently, e.g. ordinary
profile kernels and their varying translates.
-/

private lemma equal_len_inf {L : Type*} [RankLat L] {κ : Type*}
    (R : L → L → Prop) (rt : R ⊤ ⊤)
    (ri : ∀ {x y x' y'}, R x y → R x' y' → R (x ⊓ x') (y ⊓ y'))
    (re : ∀ {x y}, R x y → len x = len y)
    {f g : κ → L} (h : ∀ j, R (f j) (g j)) :
    len (⨅ j, f j) = len (⨅ j, g j) := by
  classical
  have t (u : κ → L) :
      Tendsto (fun s : Finset κ => len (s.inf u)) atTop (𝓝 (len (⨅ j, u j))) :=
    (continuous_len.tendsto _).comp (tendsto_finset_sup_iSup (A:=Lᵒᵈ) u)
  refine tendsto_nhds_unique ((t f).congr (fun s => re ?_)) (t g)
  induction s using Finset.induction_on with
  | empty => simpa using rt
  | @insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact ri (h j) ih

/-- If corresponding factors have witnesses related by a meet-stable,
length-preserving relation before taking limits, the lengths of the
infima *after taking limits* agree. No need for the relation to already
be closed or complete. -/
lemma sync_len {κ : Type*} (r : Pair p X Y)
    (R : (i : Index) → (X i).Cut → (X i).Cut → Prop)
    (rt : ∀ i, R i ⊤ ⊤)
    (ri : ∀ i {x y x' y'}, R i x y → R i x' y' → R i (x ⊓ x') (y ⊓ y'))
    (re : ∀ i {x y}, R i x y → len x = len y)
    {f g : κ → Y.Cut}
    (h : ∀ j, ∃ U V, r.Match U (f j) ∧ r.Match V (g j) ∧ ∀ i, R i (U i) (V i)) :
    len (⨅ j, f j) = len (⨅ j, g j) := by
  refine equal_len_inf (fun u v =>
    ∃ U V, r.Match U u ∧ r.Match V v ∧ ∀ i, R i (U i) (V i))
    ⟨_,_,r.top,r.top,rt⟩ ?_ ?_ h
  · rintro x y x' y' ⟨_,_,a,b,c⟩ ⟨_,_,a',b',c'⟩
    exact ⟨_,_,a.inf a',b.inf b', fun i => ri i (c i) (c' i)⟩
  · rintro x y ⟨_,_,a,b,c⟩
    exact tendsto_nhds_unique (a.len.congr fun i => re i (c i)) b.len

end Pair

structure Frame {G : PhaseGroup} (p : Path A B C) (T : Kernel A G) (S : Kernel C G) where
  cost : T.cost = S.cost
  tape (w : ℝ) : Pair p (fun _ => T.tape w) (S.tape w)
  K (w k) : (tape w).Match (fun _ => T.K w k) (S.K w k)

lemma free : UFree ultra := ⟨Prod.fst, tendsto_fst⟩

end OAI.NumberTheory.BSD.C09.Mask
