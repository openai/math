module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Night

/-!
# Subdivision into tiny tests
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {D : Deck} {A : Pack D} {I : Finset ℕ}

namespace Query

open scoped Classical ContDiff

def bit (q : Query A I) (i : ℕ) (p : Node D) : Win :=
  if p ∈ D.batch then
    (q.wind i).times (fun x => p.tile (x+A.offset)) (fun _ => p.tile_nonneg _)
      (p.tile_smooth.comp (contDiff_id.add contDiff_const))
  else 0

variable {q : Query A I} {i : ℕ} {p : Node D} {x : ℝ}

lemma bit_pos (h : 0 < q.bit i p x) :
    p ∈ D.batch ∧ p.tile (x+A.offset) ≠ 0 := by
  unfold bit at h
  split at h
  · rw [Win.times_apply] at h
    exact ⟨by assumption,right_ne_zero_of_mul h.ne'⟩
  · simp at h

def enamel (q : Query A I) : Pigment (Node D) where
  dash := q.bit
  apart a b i := by
    obtain ⟨ε,e,k⟩ := Node.separated a b
    refine ⟨ε,e,fun u v hu hv => ?_⟩
    obtain ⟨m,n⟩ := bit_pos hu
    obtain ⟨s,t⟩ := bit_pos hv
    simpa using k _ _ (Node.tile_ne m n) (Node.tile_ne s t)

variable {G : Finset (Node D)}

lemma enamel_total (g : G ⊆ D.batch) :
    q.enamel.total i G x = ∑ p ∈ G, q.wind i x * p.tile (x+A.offset) := by
  rw [Pigment.total,Win.sum_apply]
  exact Finset.sum_congr rfl fun _ hp => by
    change q.bit _ _ _ = _
    rw [bit,ite_eq_left (g hp)]
    rfl

lemma enamel_batch (n : (q i).Neutral) :
    q.enamel.total i D.batch = q.wind i := by
  ext x
  rw [enamel_total le_rfl,← Finset.mul_sum]
  obtain h|h := ((q.wind i).nonneg x).eq_or_lt
  · rw [← h,zero_mul]
  rw [Node.batch_sum (n.pos _ (q.hull h)) (n.le _ (q.hull h)),mul_one]

lemma enamel_tiny (hp : p ∈ D.batch) (peak : ∀ x ∈ G, x ≤ p)
    (h : 0 < q.enamel.total i G x) :
    |(x+A.offset) - p.center| ≤ 3 * D.mesh D.fine := by
  obtain ⟨_,hm,pos⟩ := q.enamel.exists_pos i h
  obtain ⟨m,n⟩ := bit_pos pos
  exact Node.tiny m hp (peak _ hm) n

variable {E : Point} {X : Sys E.R Area} (c : Run X D)

lemma enamel_small (n : (q i).Neutral) (g : G ⊆ D.batch) :
    c.a.Small (q.enamel.total i G) := by
  have small : c.a.Small (q.wind i) := c.spot_paid n le_rfl
  have le := (q.enamel.total_mono i g).trans_eq (enamel_batch n)
  refine ⟨small.short.of_le le,fun x h => small.range x (h.trans_le (le _)),?_⟩
  have j := c.button.tile (Finset.Iic (q i))
    (fun _ hm => n.lower (Finset.mem_Iic.mp hm)) G g
  refine (j.translate A.offset).congr (fun x => ?_)
  rw [enamel_total g, show q.wind i = A.oil.spot i (q i) from rfl,A.oil_spot]

end Query

namespace Deck

def pupil (D : Deck) := D.mesh D.limit / 32

lemma pupil_pos : 0 < D.pupil := div_pos (D.mesh_pos _) (by norm_num)

lemma pupil_small : D.pupil ≤ D.η := by
  unfold pupil; linarith [D.mesh_le D.limit,D.scales]

lemma pupil_double : D.pupil + D.pupil ≤ D.σ := by
  unfold pupil; linarith [D.mesh_le D.limit,D.scales]

end Deck

namespace Run

variable {E : Point} {X : Sys E.R Area} (c : Run X D)
  {hr : A.r ∈ I} {q : Query A I} {z : ℝ} {x : ambient X I}

/-- Detect the query at its scheduled depth. -/
lemma pupil (fi : I ⊆ D.base) (n : q.Neutral) (deep : D.threshold c.toll ≤ z)
    (look : ∀ u, c.a.Good I A.r u → ∀ b ∈ (fan hr u).mask,
      Target q b.t D.pupil u → x ∈ c.ky hr u ↑(A.listen c.toll z)) :
    x ∈ c.ky hr q.wind (c.depth z q) := by
  let s : Box (A.leaves I) (Node D) := Vec.of _ (fun _ => D.batch)
  have se {i} (hi : i ∈ A.leaves I) : s i = D.batch := Vec.of_apply hi _
  have cost := Box.size_le_work (s:=s) fi (fun i hi => by rw [se hi]; exact Deck.batch_stock)
  have sub {t} (ht : t ≤ s) {i} (hi : i ∈ A.leaves I) : Vec.val t i ⊆ D.batch :=
    (Box.sub ht i).trans (se hi).le
  let g := q.enamel
  have pay : ∀ t ≤ s, c.a.Good I A.r (g.ink t) := by
    refine fun t ht => ⟨c.face fi,fun i hi => ?_⟩
    have hi : i ∈ A.leaves I := hi
    rw [g.ink_on hi]
    exact Query.enamel_small c (n i hi) (sub ht hi)
  have eq {i} (hi : i ∈ A.leaves I) : g.ink s i = q.wind i := by
    rw [g.ink_on hi,se hi]; exact Query.enamel_batch (n i hi)
  apply c.clear.thin (pay s le_rfl).tight (fun _ hi => (eq hi).ge)
  change x ∈ c.ky hr (g.ink s) ↑(A.rd c.toll z q.charge)
  have hd : c.toll ≤ A.rd c.toll z q.charge :=
    (A.send_ge c.nonneg deep).trans (A.send_le c.nonneg (n.charge fi))
  refine c.box_hear pay hd (e:=A.listen c.toll z)
    (add_le_add (A.rd_le c.nonneg z _) (mul_le_mul_of_nonneg_right cost c.nonneg)) ?_
  intro t ht p hp hpeak
  obtain hempty|⟨b,hb⟩ := Set.eq_empty_or_nonempty (fan hr (g.ink t)).mask
  · exact c.clear.ky_vacant (pay t ht).tight hempty
  refine look _ (pay t ht) _ hb ⟨fun i hi => (g.ink_mono ht i).trans_eq (eq hi),
    Deck.pupil_pos.le,Deck.pupil_small,fun i hi y hy => ?_⟩
  have u : 0 < g.ink t i (b.t i - b.t A.r) := Fan.pos hb hi
  rw [g.ink_on hi] at u hy
  have m := sub ht hi (hp i hi)
  have a := abs_le.mp (Query.enamel_tiny m (hpeak i hi) u)
  have j := abs_le.mp (Query.enamel_tiny m (hpeak i hi) hy)
  rw [abs_le, Deck.pupil]
  constructor <;> linarith [D.mesh_small,D.mesh_pos D.limit]

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
