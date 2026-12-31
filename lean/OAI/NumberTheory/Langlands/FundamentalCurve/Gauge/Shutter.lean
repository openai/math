module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Plug
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal.IdealPlace

/-! A family of captured meters with time. One cheap shot suffices to blind
all grade meters of the given width, regardless of prior grade. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
open ArithmeticIntersections Arith Filter
open scoped Topology

variable {R S : Arith}

structure Shutter (m : ℝ → ℝ → R.C → ℝ) (w : ℝ) : Prop where
  pos : 0 < w
  grade {u s : ℝ} : 0 ≤ u → 0 < s → Meter (m u s) (s*w)
  paid {s : ℝ} : 0 < s → Paid (m 0 s) (s*w)
  blend {s t : ℝ} : 0 < s → 0 < t → Blend (m 0 (s+t)) (m 0 s) (m s t)
  shot {s ε : ℝ} : 0 < s → 0 < ε →
    ∃ f : Gauge R, (∀ u ≥ 0, f.Spent (m u s)) ∧ f.mass ≤ s*w + ε

variable {w : ℝ} {m : ℝ → ℝ → R.C → ℝ} {i : Map R S}

namespace Shutter
variable (h : Shutter m w)
include h

lemma captured {s} (hs : 0 < s) : Captured (m 0 s) (s*w) where
  toPaid := h.paid hs
  cheap _ he := (h.shot hs he).imp fun _ h => ⟨h.1 _ le_rfl,h.2⟩

private lemma repeat_shot {s} (hs : 0 < s) :
    ∃ f : ℕ → Gauge R, (∀ n u, 0 ≤ u → (f n).Spent (m u s)) ∧
      Tendsto (fun n => (f n).mass) atTop (𝓝 (s*w)) := by
  obtain ⟨u,_,pos,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f b k using fun n => h.shot hs (pos n)
  refine ⟨f,b,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (h.paid hs).mass (b n _ le_rfl)) k⟩
  simpa using t.const_add (s*w)

lemma product {s t} (hs : 0 < s) (ht : 0 < t) {I J K}
    (p : Plug i (m 0 s) (s*w) I) (q : Plug i (m 0 t) (t*w) J)
    (r : Plug i (m 0 (s+t)) ((s+t)*w) K) :
    K = I * J := by
  obtain ⟨f,bs,x⟩ := (h.captured hs).ladder
  obtain ⟨g,bt,y⟩ := h.repeat_shot ht
  let v := unitFare i
  choose a la using fun n => v.takes (f n)
  choose b lb using fun n => v.takes (g n)
  have l := p.lands (h.grade le_rfl hs) bs x (fun n => v.sent (la n))
  have l' := q.lands (h.grade le_rfl ht) (fun n => bt n 0 le_rfl) y (fun n => v.sent (lb n))
  have meter := h.grade le_rfl (add_pos hs ht)
  refine Eq.symm ((l.product l').unique (r.lands meter ?_ ?_
    (fun n => v.sent ((la n).product i.toTMap (lb n)))))
  · intro n
    exact Spent.product (h.grade le_rfl hs) (h.grade hs.le ht) (h.blend hs ht) meter.read
      (bs n) (bt n s hs.le)
  · simpa only [mass_product, add_mul] using x.add y

lemma place (i : Map R S) [CompleteReplica S] [LinesInvertible S] :
    ∃ v : S.Place, v.weight = w ∧ ∀ s, 0 < s → Plug i (m 0 s) (s*w) (v.lock s) := by
  have fill (s : ℝ) : ∃ I, (s = 0 → I = 1) ∧ (0 < s → Plug i (m 0 s) (s*w) I) := by
    by_cases hs : 0 < s
    · obtain ⟨I,p⟩ := (h.captured hs).plug i
      exact ⟨I, fun e => (hs.ne' e).elim, fun _ => p⟩
    · exact ⟨1, fun _ => rfl, fun p => (hs p).elim⟩
  choose I z p using fill
  have zero := z 0 rfl
  have mass (s) (hs : 0 ≤ s) : (I s).mass = s*w :=
    hs.eq_or_lt.elim (by rintro rfl; rw [zero, zero_mul, Arith.Ideal.mass_one]) (fun k => (p s k).mass)
  have mul (s t) (hs : 0 ≤ s) (ht : 0 ≤ t) : I (s+t) = I s * I t := by
    rcases hs.eq_or_lt with e|a
    · rw [← e, zero_add, zero, one_mul]
    rcases ht.eq_or_lt with e|b
    · rw [← e, add_zero, zero, mul_one]
    exact h.product a b (p _ a) (p _ b) (p _ (add_pos a b))
  obtain ⟨v,k,e⟩ := Ideal.place I h.pos zero mass mul
  refine ⟨v,k,fun s hs => ?_⟩
  rw [show v.lock s = I s from Arith.Ideal.form_injective ((v.form_lock hs.le).trans (e _ hs.le))]
  exact p _ hs

end Shutter
end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
