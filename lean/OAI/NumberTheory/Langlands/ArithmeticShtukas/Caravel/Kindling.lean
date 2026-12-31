module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Burn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Ignite
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Heartwood
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Beacon

/-! # Kindle an alarm -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open Filter Topology Confluence Diagonal
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [Serre.Available.{0}] [Brew]
  {r : s.Repeat}

section

variable {t d : ℝ} {j : s.Day t} {R : S.Region} {X Y : K}

/-- Ignite a dummy if necessary. -/
private theorem kindle (laws : j.Laws d) (hd : 0 ≤ d) (ex : j.Extracts r) (bank : S.Bank R)
    (n : s.Ray X X) (f : s.Ray X Y) :
    ∃ (c : s.I → Crack j d R X Y) (q : s.Ray X X),
      q.IsIso ∧ Held s R q ∧ Tendsto (fun i => (c i).flaw) s.U.f (𝓝 0) ∧
      (Marked s.D.W t (t - d) n ∧ Held s R n ∧ Held s R f →
        Replays r (q ≫ₐ n ≫ₐ f) (fun i => (c i).liveL)) := by
  by_cases h : Marked s.D.W t (t - d) n ∧ Held s R n ∧ Held s R f
  · obtain ⟨c, q, a, b, p, m⟩ := ignite laws hd ex bank h.1 h.2.1 h.2.2
    exact ⟨c, q, a, b, m, fun _ => p⟩
  obtain ⟨n', ht, hn⟩ := heartwood s.D (s.root X) t (t - d) (berth_bank s bank)
  have z : Held s R (0 : s.Ray X Y) := s.D.R.stored.supports_zero ..
  obtain ⟨c, q, a, b, _, m⟩ := ignite laws hd ex bank ht hn z
  exact ⟨c, q, a, b, m, fun e => (h e).elim⟩

end

namespace Chart
variable [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}]
  {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}
  {z : Chart x} {a : x.Flag} {h : x.Helm} {u : z.slow.Rate}
  {g : z.Gust h} {l : z.Live a}

theorem Alarm.exists_burn (A : Alarm q g l u P B)
    (vq : q.Valid)
    (laws : ∀ m, (j m).Laws (q.depth (x.width m)))
    (ex : ∀ m, (j m).Extracts r)
    (bank : S.Bank x.seed) :
    ∃ c : Plan.Burn q j P B, A.Lit r c := by
  have k (i : x.tide.Slow) := kindle (X := P.X i.1) (Y := B.X i.1) (laws i.2)
    (mul_pos vq.res.1 (x.width i.2).2).le (ex i.2) bank (A.n i) (A.f i)
  choose c w iso held small replay using k
  refine ⟨⟨c, small⟩, w, iso, Eventually.of_forall held, ?_⟩
  filter_upwards [A.mark, A.hn, A.hf] with i p n f
  exact replay i ⟨p, n, f⟩

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
