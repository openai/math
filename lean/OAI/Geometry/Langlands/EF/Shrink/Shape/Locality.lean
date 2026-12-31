module

public import OAI.Geometry.Langlands.EF.Shrink.Shape.Loom.Raw
public import OAI.Geometry.Langlands.EF.Shrink.FusionAPI

/-!
# Locality of spatial fusion

Everything before applying pins. Near old actors have the same factor
as functions with pins and port wires supplied; similarly node actors,
and strands have the same width. Near fused sites thus have equal raw
tables by fiber matching.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Shape

open Basket

variable {d k d' s : ℕ} (S : Shape d k d' s)

private theorem sigma_fun_eq {I : Type} (A : I → Type) {B : Type}
    {i j : I} (e : i = j) (f : A i → B) (g : A j → B)
    (h : ∀ a b, Sigma.mk i a = Sigma.mk j b → f a = g b) :
    (⟨i, f⟩ : Σ i, A i → B) = ⟨j, g⟩ := by
  subst j
  exact congrArg _ (funext fun a => h _ _ rfl)

private theorem widthAgree_arc {G H : Base d k} {x : G.OldArc → ℕ} {x' : H.OldArc → ℕ}
    {a : G.OldArc} {a' : H.OldArc}
    (e : (oldArc d k).key a = (oldArc d k).key a')
    (h : WidthAgree x x' a.1.1 a'.1.1) :
    x a = x' a' := by
  rcases a with ⟨⟨u, i⟩, j⟩
  rcases a' with ⟨⟨v, i'⟩, j'⟩
  change (i, j) = (i', j') at e
  cases e
  exact h ..

theorem demand_local :
    ∃ radius, ∀ {G H : Base d k} {x : G.OldArc → ℕ} {x' : H.OldArc → ℕ} {t t'},
      S.pat.events.Near radius (WidthAgree x x') t t' →
      S.demandSpec x t = S.demandSpec x' t' := by
  obtain ⟨R, hR⟩ := S.reach_chain.near 0
  refine ⟨R, ?_⟩
  intro G H x x' t t' h
  refine sigma_fun_eq (fun i => (S.pat.tile i).Dem) h.key _ _ fun a b e => ?_
  have hm : S.pat.demands.Near R (WidthAgree x x') ⟨t, a⟩ ⟨t', b⟩ := ⟨e, h.root⟩
  exact widthAgree_arc (congrArg Prod.fst (hR hm).key) (hR hm).root.here

namespace Loom

variable {S} {b : Bool} (L : S.Loom b)

/-- Dependent congruence by event key: equal demand widths, record numbers
and port names give equal supply widths and node factors. -/
private theorem entry_match (r : S.Rules) {i j}
    {x : (S.pat.tile i).Dem → ℕ} {y : (S.pat.tile j).Dem → ℕ}
    (n : Fin ((r i).records x)) (m : Fin ((r j).records y))
    (a : (S.pat.tile i).Dem → Bool → L.Port) (c : (S.pat.tile i).Sup → Bool → L.Port)
    (a' : (S.pat.tile j).Dem → Bool → L.Port) (c' : (S.pat.tile j).Sup → Bool → L.Port)
    (h : (⟨i, x⟩ : Σ k, (S.pat.tile k).Dem → ℕ) = ⟨j, y⟩)
    (hn : n.val = m.val)
    (ha : ∀ e e', (⟨i, e⟩ : S.pat.demands.Key) = ⟨j, e'⟩ → a e = a' e')
    (hc : ∀ e e', (⟨i, e⟩ : S.pat.supplies.Key) = ⟨j, e'⟩ → c e = c' e') :
    (∀ e e', (⟨i, e⟩ : S.pat.supplies.Key) = ⟨j, e'⟩ →
      ((r i).stamp x n).y e = ((r j).stamp y m).y e') ∧
    ∀ v v', (⟨i, v⟩ : S.pat.nodes.Key) = ⟨j, v'⟩ → ∀ f : L.Port → Wire,
      ((r i).stamp x n).entry v (fun e z => f (a e z)) (fun e z => f (c e z)) =
      ((r j).stamp y m).entry v' (fun e z => f (a' e z)) (fun e z => f (c' e z)) := by
  cases h
  cases Fin.ext hn
  cases (funext fun e => ha e e rfl : a = a')
  cases (funext fun e => hc e e rfl : c = c')
  constructor
  · rintro _ _ ⟨⟩; rfl
  · rintro _ _ ⟨⟩ _; rfl

/-- Old factors, node factors and strand widths are determined locally. -/
private theorem factors :
    ∃ R, ∀ {G H : Base d k}
      {x : G.OldArc → ℕ} {x' : H.OldArc → ℕ} {P : Type} {r : S.Rules}
      {T : G.Old → P → Table d} {T' : H.Old → P → Table d}
      {q : S.Recs r x} {q' : S.Recs r x'},
    let p := S.FuseAgree T q T' q'
    (∀ {v v'}, (old d k).Near R p v v' →
      L.oldFactor T v = L.oldFactor T' v') ∧
    (∀ {n n'}, S.pat.nodes.Near R p n n' →
      L.nodeFactor q n = L.nodeFactor q' n') ∧
    (∀ {w w'}, S.strands.Near R p w w' →
      S.strandWidth q w = S.strandWidth q' w') := by
  obtain ⟨rd, hd⟩ := S.demand_local
  obtain ⟨ra, ha⟩ := L.here_demPort
  obtain ⟨rc, hc⟩ := L.here_supPort
  obtain ⟨re, he⟩ := L.here_endPort
  obtain ⟨rp, hp⟩ := S.pinSlot_here b
  let R := rd + ra + rc + re + rp
  refine ⟨R, ?_⟩
  intro G H x x' P r T T' q q' p
  -- Every matched pair of events.
  have events {t t'} (h : S.pat.events.Near R p t t') :=
    L.entry_match r (q t) (q' t')
      (fun e => L.demPort ⟨t, e⟩) (fun e => L.supPort ⟨t, e⟩)
      (fun e => L.demPort ⟨t', e⟩) (fun e => L.supPort ⟨t', e⟩)
      (hd (t := t) (t' := t')
        ⟨h.key, (h.root.mono (by omega)).imp (fun _ _ a => a.width)⟩)
      (h.root.here.record _ _ rfl rfl h.key)
      (fun _ _ e => ha ⟨e, (h.root.mono (by omega)).view⟩)
      (fun _ _ e => hc ⟨e, (h.root.mono (by omega)).view⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro v v' h
    have hT : T v = T' v' := by
      rcases v with ⟨u, i⟩
      rcases v' with ⟨u', i'⟩
      cases (show i = i' from h.key)
      exact h.root.here.table i
    have ha (i) : L.endPort (v, i) = L.endPort (v', i) :=
      he ⟨Prod.ext h.key rfl, (h.root.mono (by omega)).view⟩
    unfold oldFactor
    simp only [hT, ha, hp (h.asMatch.mono (by omega))]
  · intro n n' h
    have ht : S.pat.events.Near R p n.1 n'.1 :=
      ⟨congrArg Sigma.fst h.key, h.root⟩
    exact funext ((events ht).2 n.2 n'.2 h.key)
  · rintro (j | u) (j' | u') ⟨hk, h⟩
    · exact widthAgree_arc (congrArg Prod.fst (Sum.inl.inj hk)) h.here.width
    · cases hk
    · cases hk
    · have ht : S.pat.events.Near R p u.1 u'.1 :=
        ⟨congrArg Sigma.fst (Sum.inr.inj hk), h⟩
      exact (events ht).1 u.2 u'.2 (Sum.inr.inj hk)

open Fuse

theorem raw_local :
    ∃ R, ∀ {G H : Base d k}
      {x : G.OldArc → ℕ} {x' : H.OldArc → ℕ} {P : Type} {r : S.Rules}
      {T : G.Old → P → Table d} {T' : H.Old → P → Table d}
      {q : S.Recs r x} {q' : S.Recs r x'}
      {o o'}, S.out.Near R (S.FuseAgree T q T' q') o o' →
      L.raw T q o = L.raw T' q' o' ∧
      ∀ a, S.outWidth q b (o, a) = S.outWidth q' b (o', a) := by
  obtain ⟨m, hm⟩ := L.factors
  obtain ⟨rs, hs⟩ := (S.reach_send b).near_fibers m
  obtain ⟨rp, hp⟩ := (S.reach_place b).near_fibers m
  obtain ⟨ra, ha⟩ := L.reach_addr.near_fibers m
  refine ⟨rs + rp + ra, ?_⟩
  intro G H x x' P r T T' q q' o o' h
  obtain ⟨hold, hnode, hw⟩ := hm (T := T) (T' := T') (q := q) (q' := q')
  -- All factors pooled here match.
  have hsite : L.siteFactor T q o = L.siteFactor T' q' o' := by
    obtain ⟨i, hi⟩ := hs (h.mono (by omega))
    obtain ⟨j, hj⟩ := hp (h.mono (by omega))
    funext pin u
    unfold siteFactor
    exact congrArg₂ (· * ·)
      (pool_congr i (fun v => congrFun (congrFun (hold (hi v)) pin) u))
      (pool_congr j (fun n => congrFun (hnode (hj n)) u))
  -- Widths on posts match by corresponding strands, if any.
  have hwidth {p p'} (e : L.posts.Near ra (S.FuseAgree T q T' q') p p') :
      L.postWidth q p = L.postWidth q' p' := by
    obtain ⟨i, hi⟩ := ha e
    by_cases hr : p ∈ Set.range L.addr
    · obtain ⟨w, rfl⟩ := hr
      let w' := i ⟨w, rfl⟩
      calc
        L.postWidth q (L.addr w) = S.strandWidth q w := L.postWidth_addr ..
        _ = S.strandWidth q' w'.val := hw (hi ⟨w, rfl⟩)
        _ = L.postWidth q' (L.addr w'.val) := (L.postWidth_addr ..).symm
        _ = L.postWidth q' p' := congrArg _ w'.property
    · have hr' : p' ∉ Set.range L.addr := by
        rintro ⟨w, hw'⟩
        exact hr ⟨_, (i.symm ⟨w, hw'⟩).property⟩
      rw [postWidth_zero _ _ _ hr, postWidth_zero _ _ _ hr']
  have hid (a) : L.postWidth q (.inr (o, a)) = L.postWidth q' (.inr (o', a)) :=
    hwidth ⟨congrArg Sum.inr (Prod.ext h.key rfl), h.root.mono (by omega)⟩
  constructor
  · unfold raw
    simp only [hsite, hid]
  · intro a
    rw [← L.postWidth_inl, ← L.postWidth_inl]
    exact hwidth ⟨congrArg Sum.inl (Prod.ext h.key rfl), h.root.mono (by omega)⟩

end Loom

end Shape

end OAI.Geometry.Langlands.EF.Shrink
