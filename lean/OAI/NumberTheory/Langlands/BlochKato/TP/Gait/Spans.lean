module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Read

/-!
# Comparison of passes

Downgrade and port criteria by clearing meromorphic versions.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio CX REC Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {L : Set (HD I K)}
  {r s a b a' b' : HD I K}

open Fabric.Op

lemma see_up (p : a ≤ a') (v : Voice F J a) :
    see L (voiceUp p v) = fun j => (F.up L p).H 1 (see L v j) :=
  funext fun _ => cov_up (F.covers_subset (Set.empty_subset L)) p _

lemma see_cover {D} (c : F.Covers L D) (v : Voice F J a) :
    see D v = fun j => (c.map a).H 1 (see L v j) := by
  funext j
  have h := F.covers_subset (Set.empty_subset L)
  have eq : (c.map a).comp (h.map a) = (h.trans c).map a := by
    ext z
    exact h.map_trans c a z
  change _ = (c.map a).H 1 ((h.map a).H 1 (v j))
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, eq]
  rfl

variable [Fintype J]
  {f : Mat F J L r} {g : Mat F J L s}

lemma Ready.cost (e : Ready F L r a b) (f : Mat F J L r) :
    ∃ s, ∃ i : Mat F J L s, Same pureFees f i ∧ b+s ≤ a := by
  classical
  obtain ⟨_,_,op,h,k,l,p⟩ := e
  exact ⟨_,_, Same.relay_comp f op h k l, p⟩

section

variable {va : Voice F J a} {vb : Voice F J b}
  {D : Set (HD I K)}

lemma Span.through (hi : Span f va vb) (e : Ready F L r a b) (c : F.Covers L D) :
    ∃ t, ∃ i : Mat F J D t, Same pureFees (mrestrict f c) i ∧
      ∃ p : b+t ≤ a, mh i 1 p (see D vb) = see D va := by
  obtain ⟨_,i,s,p⟩ := e.cost f
  refine ⟨_,_, s.restrict c, p, ?_⟩
  rw [see_cover c, mh_mrestrict, hi _ s _, ← see_cover c]

lemma Span.shrink {k : Mat F J D s}
    (hi : Span f va vb) (e : Ready F L r a b) (c : F.Covers L D)
    (mono : Strong pureFees F D)
    (same : Same pureFees (mrestrict f c) k) (p : a ≤ a') (q : b ≤ b') :
    Span k (voiceUp p va) (voiceUp q vb) := by
  intro _ i hs t
  obtain ⟨_,j,s,v,h⟩ := hi.through e c
  rw [see_up, mh_pre, see_up, ← h, mh_post]
  rw [((same.trans hs).symm.trans s).mh_eq mono _ (v.trans p)]

lemma Span.turn [DecidableEq J] {k : Mat F J D s}
    (hi : Span f va vb) (e : Ready F L r a b) (c : F.Covers L D)
    (mono : Strong pureFees F D)
    (same : Same pureFees (mcomp k (mrestrict f c)) (mid F D J))
    (q : b ≤ b') (p : a ≤ a') :
    Span k (voiceUp q vb) (voiceUp p va) := by
  intro _ i hs t
  obtain ⟨_,j,s,v,h⟩ := hi.through e c
  rw [see_up, mh_pre, ← h, ← LinearMap.comp_apply, ← mh_mcomp]
  rw [((hs.comp s).symm.trans same).mh_eq mono _ ((add_zero _).le.trans q), see_up]
  exact funext fun _ => mh_mid ..

end

lemma Span.push {va : Voice F J a} {vb : Voice F J b}
    (e : Ready F L r a b) (mono : Strong pureFees F L)
    (hi : Span f va vb) (same : Same pureFees f g) (p : a ≤ a') (q : b ≤ b') :
    Span g (voiceUp p va) (voiceUp q vb) := by
  exact hi.shrink e (.refl _ _) mono (by rwa [mrestrict_refl]) p q

variable {d : Desk K} {x y : ℕ}
  {u : d.Rollup F J x} {v : d.Rollup F J y}

private lemma price_jump
    (low : ∃ n, nest d.S (offset I d.v) y n ≤ b)
    (same : Same pureFees g f) (p : b+r ≤ a) :
    Jump pureFees g (inc F L v) (mh f 1 p (see L (d.atPrice y b v))) := by
  obtain ⟨n,h⟩ := low
  rw [Desk.atPrice_eq v h, see_up, mh_pre]
  exact ⟨n,_,f,_,same,rfl⟩

lemma span_of_step
    (low : ∃ n, nest d.S (offset I d.v) x n ≤ a)
    (low' : ∃ n, nest d.S (offset I d.v) y n ≤ b)
    (mono : Strong pureFees F L)
    (same : Same pureFees g f)
    (h : Step pureFees g (inc F L v) (inc F L u)) :
    Span f (d.atPrice x a u) (d.atPrice y b v) := by
  intro _ i hi p
  obtain ⟨n,j⟩ := low
  apply Jump.unique (nest_anti ..) mono (price_jump low' (same.trans hi) p)
  rw [Desk.atPrice_eq u j, see_up]
  exact (h n).down j

lemma Span.jump
    (low : ∃ n, nest d.S (offset I d.v) x n ≤ a)
    (low' : ∃ n, nest d.S (offset I d.v) y n ≤ b)
    (e : Ready F L r a b)
    (same : Same pureFees g f)
    (h : Span f (d.atPrice x a u) (d.atPrice y b v))
    {n} (q : a ≤ nest d.S (offset I d.v) x n) :
    Jump pureFees g (inc F L v) ((inc F L u).val n) := by
  obtain ⟨_,i,s,p⟩ := e.cost f
  have j : Jump pureFees g (inc F L v) (see L (d.atPrice x a u)) := by
    rw [← h _ s p]
    exact price_jump low' (same.trans s) p
  change Jump _ _ _ (see L (u.val n))
  rw [← Desk.atPrice_nest, ← Desk.atPrice_up u low q, see_up]
  exact j.down q

lemma Span.see_eq (e : Ready F L r a b) {va va' : Voice F J a} {vb : Voice F J b}
    (h : Span f va vb) (h' : Span f va' vb) : see L va = see L va' := by
  obtain ⟨_,i,s,p⟩ := e.cost f
  rw [← h _ s p, ← h' _ s p]

variable {S : Finset (Place ℚ)}

private lemma pure_cost {e : HS I K} {r} (er : Envoy S x y e r) :
    r ∈ pureFees := by
  rcases er.2 with ⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ <;> rfl

variable [DecidableEq J] {M : Roll F J}

lemma same_smaller (g : M.Glides (Envoy S))
    {e f : HS I K} {r t} (er : Envoy S x y e r) (ft : Envoy S x y f t) (le : f ≤ e)
    (c : F.Covers {seam x y e} {seam x y f}) :
    Same pureFees (M.moveAt x y e r c) (M.move x y f t) := by
  have a : r ≤ r+t := le_add_of_nonneg_right ft.fee_nonneg
  have b : t ≤ r+t := le_add_of_nonneg_left er.fee_nonneg
  exact ⟨r+t,a,b,by simpa using pure_cost ft,by simpa using pure_cost er,
    g.smaller er ft le c a b⟩

lemma same_turn (g : M.Glides (Envoy S))
    {e f : HS I K} {r t} (er : Envoy S x y e r) (ft : Envoy S y x f t) (eq : turn e = f)
    (c : F.Covers {seam x y e} {seam y x f}) :
    Same pureFees (mcomp (M.move y x f t) (M.moveAt x y e r c)) (mid F _ J) := by
  subst f
  have h := g.flipAt er ft c (add_nonneg er.fee_nonneg ft.fee_nonneg)
  rw [M.moveAt_refl] at h
  rw [h]
  exact Same.symm (Same.pay _ _ (by simpa using add_mem (pure_cost er) (pure_cost ft)))

lemma same_move (g : M.Glides (Envoy S))
    {e : HS I K} {r t} (er : Envoy S x y e r) (et : Envoy S x y e t) :
    Same pureFees (M.move x y e r) (M.move x y e t) := by
  simpa only [Roll.moveAt_refl] using same_smaller g er et le_rfl (.refl _ _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
