module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Link

/-!
# Clear duplication

The span for duplication: from a larger seam two projections,
one to a smaller seam and the other onto a tape after passive
amplification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat


variable {A : Arith} [Gigs A] {U V Z : Glass A} {m : Scale}

abbrev across (f : Drop U Z) (V : Glass A) := f ⧓ₑ reflDrop V

section

variable {S : Seam m U V} {T : Seam m Z V} {f : Drop U Z}

omit [Gigs A] in
lemma pre_across (f : Drop U Z) (x : Cut Z) (y : Cut V) :
    pre (across f V) (x ⊞ₑ y) = pre f x ⊞ₑ y := by rw [across,pre_pair_plus,pre_refl]

namespace Onto

def drop {S : Frame m U} {T : Frame m Z} (h : Onto S T f) : Drop (carrier S) (carrier T) :=
  (Gigs.realize_drop f h).choose

lemma pre_res {S : Frame m U} {T : Frame m Z} (h : Onto S T f) (y : Series Z) :
    pre h.drop (res T y) = res S (fun n => pre f (y n)) :=
  (Gigs.realize_drop f h).choose_spec y

lemma pre_cap (h : Onto S T (across f V)) (y z) :
    pre h.drop (T.cap y z) = S.cap (fun n => pre f (y n)) z := by
  simp only [Frame.cap,h.pre_res,pre_across]

lemma pre_lc (h : Onto S T (across f V)) (k y) :
    pre h.drop (T.Lc k y) = S.Lc k (pre f y) := h.pre_cap _ _

lemma represent {S : Frame m U} {T : Frame m Z} (h : Onto S T f)
    (x : Cut (carrier T)) (p : Series U) (e : pre h.drop x = res S p) :
    ∃ q : Series Z, x = res T q := by
  choose q eq using fun n => pre_full f (le_sup_left (b := S.d n ⊓ p n))
  refine ⟨q,?_⟩
  rw [← pre_eq_pre h.drop,h.pre_res]
  have z := S.dr (fun _ => pre f ⊥) p
  rw [← h.pre_res (fun _ => ⊥),res_bot,← e,dirDist_pre,bot_dirDist] at z
  rw [e]
  refine le_antisymm (S.le_res (Eventually.of_forall fun n => by rw [← eq]; exact le_sup_right)) ?_
  refine dirDist_nonpos.mp ((S.dr _ _).le z (Eventually.of_forall fun n => ?_))
  rw [← eq,← inf_sup_assoc_of_le _ inf_le_left,dirDist_sup_of_le _ inf_le_right]

end Onto
end

/-- Kernel comparison enabling duplication. -/
structure Dup (S : Seam m U V) (T : Seam m Z V) (r : Series V) (f : Drop U Z) : Prop where
  fill : S.LFill r
  cheap : Cheap m r
  onto : Onto S T (across f V)
  kernel : S.Lc r ⊥ = S.Lc (fun _ => ⊥) (pre f ⊥)

namespace Dup
variable {S : Seam m U V} {T : Seam m Z V} {r : Series V} {f : Drop U Z}
variable (D : Dup S T r f)

lemma exists_lens :
    ∃ i : Lens U (carrier T), i.Pure ∧ i ⊥ = ⊥ ∧
      ∀ x, pre D.onto.drop (i x) = S.Lc r x := by
  obtain ⟨P,d,hd⟩ := D.fill.amp D.cheap
  have bot : T.Lc (fun _ => ⊥) ⊥ = ⊥ := by simp [Frame.Lc,Frame.cap,res_bot]
  -- Factor the projections. The small seam is thus clearly
  -- isomorphic to the amplified tape.
  obtain ⟨k,hk,hb,-⟩ := D.onto.drop.equate d
    (by rw [← P.full, hd,D.kernel, ← D.onto.pre_lc, bot])
  exact ⟨P.view.through k, P.pure.through k, by simp [P.full,hb],
    fun _ => by rw [Lens.through_app,← pre_chain,hk,hd]⟩

/-- Tape cuts duplicated inside the small seam. -/
def chart := D.exists_lens.choose

lemma pure : D.chart.Pure := D.exists_lens.choose_spec.1

lemma full : D.chart ⊥ = ⊥ := D.exists_lens.choose_spec.2.1

lemma pre_chart (x) : pre D.onto.drop (D.chart x) = S.Lc r x :=
  D.exists_lens.choose_spec.2.2 _

lemma le_cap (x y z) :
    D.chart x ≤ T.cap y z ↔ S.Lc r x ≤ S.cap (fun n => pre f (y n)) z := by
  rw [← pre_le_pre D.onto.drop,D.pre_chart,D.onto.pre_cap]

lemma eq_cap (x y z) :
    D.chart x = T.cap y z ↔ S.Lc r x = S.cap (fun n => pre f (y n)) z := by
  rw [← pre_eq_pre D.onto.drop,D.pre_chart,D.onto.pre_cap]

variable {k : Series V} (h : T.LFill k)

/-- Horizontal projection. -/
def link : Link U Z (Gigs.limit A) := ⟨_, D.chart, D.full, h.lens⟩

lemma sends (x y) :
    (D.link h).Sends x y ↔ D.chart x ≤ T.Lc k y := .rfl

lemma sends_of {x y} {z : Cut V}
    (incl : D.chart x ≤ T.cap (fun _ => y) (fun _ => z))
    (hz : ∀ᶠ n in ultra, z ≤ k n) :
    (D.link h).Sends x y :=
  (D.sends ..).mpr (incl.trans (T.cap_mono (hz.mono fun _ i => ⟨le_rfl,i⟩)))

lemma integral (cheap : Cheap m k) : (D.link h).Integral :=
  ⟨D.pure,h.amp cheap⟩

variable {U' Z' : Glass A} {S' : Seam m U' V} {T' : Seam m Z' V} {f' : Drop U' Z'}

/-- Compatibility with drops of widths. -/
lemma square (D' : Dup S' T' r f') (h' : T'.LFill k)
    (u : Drop U' U) (v : Drop Z' Z) (comm : u ≫ₑ f = f' ≫ₑ v)
    (g : Onto S' S (across u V)) :
    (D.link h).Square (D'.link h') u v := by
  -- The larger-seam projection induces a projection on the smaller seams.
  obtain ⟨d,e⟩ := D'.onto.drop.factor (g.drop ≫ₑ D.onto.drop)
    (by rw [← D.full,pre_chain,D.pre_chart,g.pre_lc,← D'.full,D'.pre_chart]
        exact S'.Lc_mono _ bot_le)
  refine ⟨d, ?_, ?_⟩
  · intro x
    change pre d (D.chart _) = D'.chart _
    rw [← pre_eq_pre D'.onto.drop,← pre_chain,e,pre_chain,D.pre_chart,g.pre_lc,D'.pre_chart]
  · intro y
    change pre d (T.Lc ..) = T'.Lc ..
    rw [← pre_eq_pre D'.onto.drop,← pre_chain,e,pre_chain,D.onto.pre_lc,g.pre_lc,
      ← pre_chain,comm,pre_chain,D'.onto.pre_lc]

/-- Representatives on the smaller seam. -/
lemma represent {x z} (i : D.chart x ≤ res T z) :
    ∃ y, D.chart x = res T y ∧ y ≤ z := by
  obtain ⟨y,e⟩ := D.onto.represent _ _ (D.pre_chart x)
  exact ⟨_, by rw [res_inf,← e,inf_of_le_left i], fun _ => inf_le_right⟩

end Dup

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
