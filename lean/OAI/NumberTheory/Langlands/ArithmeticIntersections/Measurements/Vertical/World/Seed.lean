module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Ladder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails.Fare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Seeding

For a compact signal, bid zero for some reading at a site. The
intercept reached may of course get worse with lower slack.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Filter Topology

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {D : Stage p N (.fixed L)}
variable {w : World D} {x : Book N} {Y Z : FixedRaw p L} {b d : ℝ}

variable [Engine] [Nontrivial N] {v : World D}

lemma Mark.extend (h : w.Mark x Y b) (hs : w ≤ v) : v.Mark x Y b :=
  ⟨h.compact.extend hs,BaseLaw.read_ext (h.compact.live 0) hs h.read⟩

lemma seed (h : w.Compact Y) (x : Book N) : w.Ladder 0 (fun v => ∃ b, v.Mark x Y b) where
  extend _ hu k := k.imp fun _ h => h.extend hu
  run {v} hv := by
    intro r hr
    obtain ⟨d,l,u,hl,hu⟩ := (h.extend hv).at_time 0
    have k : v.Rails Y l u d := ⟨hl,hu⟩
    obtain ⟨a,⟨z,rfl⟩,_⟩ := Book.exists_apt x x
    obtain ⟨b,hb,hb'⟩ := (((toll_low l u (z,0)).eventually (ge_mem_nhds hr)).and
      (eventually_gt_atTop 0)).exists
    have neg : ((z,0) - vert 0 b).2 < 0 := sub_neg.mpr hb'
    obtain ⟨u,hu,hread⟩ := k.buy (.inr neg) a
    refine ⟨u, hu.mono hb, d + (0 - b), (k.extend hu.le).compact, ?_⟩
    simpa [World.Secured, Data.Secured,vert] using hread


end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
