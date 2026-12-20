module
public import OAI.NumberTheory.EllipticRank.Engine.Detection

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

/-- Impose further constraints. -/
def Card.plus {a : Target s} (E : Card b a) {g} (hg : b.Ok g) : Card b a :=
  ⟨E.g ⊔ g,E.x,E.ok.sup hg,E.good⟩

@[legal] theorem Card.legal_plus : Legal (@Card.plus _ _ b) := by unfold plus; legal

namespace Motor
variable {E : H.Ticket A} {g : Guard s} {u v : Op s}

theorem plays_more (pu : H.Plays o u) (silent : H.Silent o (u ▷ E.g)) (hg : b.Ok g)
    (more : H.Silent o (u ▷ g)) :
    H.snap o (u ⋆ₑ E.x) ∈ H.pts (E.plus hg) o :=
  plays_mem (E.plus hg) pu (by rw [Card.plus,Op.load_sup]; exact silent.both more)

/-- A locked test: silence is a function of the delivered point, across
all solutions (players). -/
theorem locked (k : H.Knows o (E.full (H.eye A)) g) (pu : H.Plays o u)
    (silent : H.Silent o (u ▷ E.g)) (hg : b.Ok g) :
    H.snap o (u ⋆ₑ E.x) ∈ H.pts (E.plus hg) o ↔ H.Silent o (u ▷ g) := by
  refine ⟨?_,plays_more pu silent hg⟩
  rintro ⟨v,pv,h,e⟩
  change H.Silent o (v ▷ (E.g ⊔ g)) at h
  rw [Op.load_sup] at h
  have lock := ((pv.live E.good).snap_eq (pu.live E.good)).mp e
  have diff : H.Silent o ((v-u) ▷ E.full (H.eye A)) := by
    rw [Card.full,Op.load_sup,Op.load_only,Op.run_see,Op.sub_act]
    exact (h.fst.load_sub silent E.ok pv.stable pu.stable).both lock
  simpa using h.snd.load_sub (diff.trans (k.play (pv.sub pu))) hg pv.stable (pv.sub pu).stable

theorem pts_plus (hg : b.Ok g) : H.pts (E.plus hg) o ≤ H.pts E o := by
  rintro _ ⟨u,p,h,rfl⟩
  change H.Silent o (u ▷ (E.g ⊔ g)) at h
  rw [Op.load_sup] at h
  exact plays_mem E p h.fst

theorem dim_plus (k : H.Knows ⊤ (E.full (H.eye A)) g) (hg : b.Ok g) :
    H.dim (E.plus hg) = H.dim E - H.delta E.g g := by
  have e : (E.plus hg).full (H.eye A) = E.full (H.eye A) ⊔ g := sup_right_comm ..
  unfold dim width delta
  rw [e,k.exactTop]
  simp [Card.plus]
