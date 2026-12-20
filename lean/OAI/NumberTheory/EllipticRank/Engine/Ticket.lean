module
public import OAI.NumberTheory.EllipticRank.Engine.Point
public import OAI.NumberTheory.EllipticRank.Engine.Hit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

/-- Card with wire output; will give zone. -/
abbrev Ticket (H : Motor b K) (A : K.Wire) := Card b (H.port A)

variable {E : H.Ticket A} {i : Socket s} {u : Op s} {x : H.Signal A} {p : H.Point o A}

/-- Points delivered by a ticket. -/
def pts (H : Motor b K) (E : H.Ticket A) (o : Obs G) : AddSubgroup (H.Point o A) :=
  subgroup
    (fun p => ∃ u : Op s, H.Plays o u ∧ H.Silent o (u ▷ E.g) ∧ H.snap o (u ⋆ₑ E.x) = p)
    ⟨0,.zero,.load_zero E.ok,by simp⟩
    (by
      rintro _ _ ⟨u,a,g,rfl⟩ ⟨v,d,h,rfl⟩
      exact ⟨_,a.sub d,g.load_sub h E.ok a.stable d.stable,by
        rw [Op.sub_act,(a.live E.good).snap_sub (d.live E.good)]⟩)

theorem plays_mem (E : H.Ticket A) (a : H.Plays o u) (g : H.Silent o (u ▷ E.g)) :
    H.snap o (u ⋆ₑ E.x) ∈ H.pts E o :=
  ⟨_,a,g,rfl⟩

theorem snap_mem (hx : H.Live o x) :
    H.snap o x ∈ H.pts E o ↔ H.Hit o (H.eye A) E x :=
  ⟨fun ⟨_,a,g,k⟩ => ⟨_,a,g,((a.live E.good).snap_eq hx).mp k⟩,
   fun ⟨_,a,g,k⟩ => ⟨_,a,g,((a.live E.good).snap_eq hx).mpr k⟩⟩

/-- Canonical fresh socket witness owner for a member with given representative. -/
def solver (H : Motor b K) {A : K.Wire} (E : H.Ticket A) (x : H.Signal A) :=
  E.mint x.home (H.eye A) x

@[legal] theorem legal_solver : Legal (@solver _ _ _ _ H) := by unfold solver; legal

@[simp] theorem solver_nonce (E : H.Ticket A) (x) (n) : (H.solver E x n).nonce = n := by
  simp [solver,Card.mint]

theorem solver_works (hx : H.Live o x) (m : H.snap o x ∈ H.pts E o) (n) :
    H.Ready o (H.solver E x n).socket ∧
    H.Silent o (plug (H.solver E x n).socket ▷ E.g) ∧
    H.snap o (plug (H.solver E x n).socket ⋆ₑ E.x) = H.snap o x := by
  obtain ⟨v,l⟩ := hx.home
  have z := (v.hit_iff (H.sense_eye _) hx.good l).mp ((snap_mem hx).mp m)
  obtain ⟨w,g⟩ := v.mint (H.sense_eye _) hx.good l z n
  exact ⟨w,g.fst,((w.plays.live E.good).snap_eq hx).mpr g.snd⟩

theorem owned (m : p ∈ H.pts E o) (n : ℕˢ) :
    ∃ j : Owner s, j.nonce = n ∧ H.Ready o j.socket ∧
      H.Silent o (plug j.socket ▷ E.g) ∧ H.snap o (plug j.socket ⋆ₑ E.x) = p := by
  obtain ⟨_,h,rfl⟩ := p.rep
  exact ⟨_,solver_nonce ..,solver_works h m n⟩

/-- Membership via socket solution. So we can work with these simpler substitutions! -/
theorem mem_pts :
    p ∈ H.pts E o ↔ ∃ i, H.Ready o i ∧ H.Silent o (plug i ▷ E.g) ∧
      H.snap o (plug i ⋆ₑ E.x) = p :=
  ⟨fun m => let ⟨_,_,h⟩ := owned m 0; ⟨_,h⟩,
   by rintro ⟨_,w,g,rfl⟩; exact plays_mem E w.plays g⟩

/-- Legal choice of socket solutions with specified nonces. -/
theorem legal_owned {I : NSA.Obj} [Testable I] {W : I → K.Wire}
    (T : ∀ i, H.Ticket (W i)) (p : ∀ i, H.Point o (W i))
    (m : ∀ i, p i ∈ H.pts (T i) o) (n : I → ℕˢ)
    (lw : Legal W := by legal) (lt : Legal T := by legal)
    (lp : Legal p := by legal) (ln : Legal n := by legal) :
    ∃ j : I → Owner s, Legal j ∧
      ∀ i, (j i).nonce = n i ∧ H.Ready o (j i).socket ∧
        H.Silent o (plug (j i).socket ▷ (T i).g) ∧
        H.snap o (plug (j i).socket ⋆ₑ (T i).x) = p i := by
  obtain ⟨x,_,h,rfl⟩ := rep_point lp
  exact ⟨fun i => H.solver (T i) (x i) (n i),by legal,
    fun i => ⟨solver_nonce ..,solver_works (h i) (m i) _⟩⟩
