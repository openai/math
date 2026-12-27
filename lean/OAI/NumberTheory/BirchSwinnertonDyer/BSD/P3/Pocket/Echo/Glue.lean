module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Grain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Measure

/-!
Gluing among states using strict change of reference.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m s s' : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {x y : a.E s}

variable {t : ℝ → ℝ}

lemma Driver.drop {θ} (d : Driver s A B θ t) : Y.δ / 2 < B.p t - A.p t :=
  lt_sub_iff_add_lt'.mpr d.ahead

lemma trigger_open : Open s (Trigger k s A B) := by
  refine open_of_lagFilter fun t h => ?_
  filter_upwards [Pack.score_eventually (show s ⊆ s by rfl) (h.packed B.mem) h.score] with u hu
  exact ⟨h.packed, h.prior, hu⟩

lemma driver_open {θ : ℝ} (e : s ⊆ s') (p : A.U ⊆ s') :
    Open s' (Driver s A B θ) := by
  refine open_of_lagFilter fun t h => ?_
  filter_upwards [Pack.score_eventually e (h.packed B.mem) h.score,
    Pack.drop_eventually (p A.mem) (e (h.packed B.mem)) h.drop] with u hu vu
  exact ⟨h.packed, lt_sub_iff_add_lt'.mp vu, hu⟩

/-- Where a state can have nontrivial germs: must meet this score threshold. -/
def Eligible (k : Dial Y) (s : Finset ℝ) (A : Pack Y) (t : ℝ → ℝ) : Prop :=
  A.U ⊆ s ∧ -(k A).l < A.score s t

variable (g : k.Good f)
include g

lemma Eligible.active (h : Eligible k s A t) : A.Active s t :=
  ⟨h.1, lt_of_le_of_lt (by rw [neg_div]; exact neg_le_neg (g.l A).2) h.2⟩

lemma On.eligible (h : On k s o A z) (r : (z.slot A s).Foot t) :
    Eligible k s A t :=
  ⟨h.packed, (h.play.admissible g h.face (Tile.foot_slot.mpr r)).1⟩

lemma On.trigger (h : On k s true A z) (r : (z.slot A s).Foot t) :
    ∃ B, Trigger k s A B t := by
  obtain ⟨B, p, q, w⟩ :=
    h.play.trigger g (h.shade rfl) h.face h.packed (Tile.foot_slot.mpr r)
  exact ⟨B, q.trans h.packed, p, w⟩

lemma hill_low : -(k A).l ≤ (k A).h := by
  linarith only [g.clears A A, Y.η_pos]

lemma trigger_scene (ok : Eligible k s A t) (h : Trigger k s A B t) :
    B.U ⊆ A.U ∧ A.r ∈ B.U ∧ (k B).h + Y.η ≤ (k A).h - 2 * Y.η ∧
    ∀ t', Near s t Y.box t' → Driver s A B ((k A).h - 2 * Y.η) t' := by
  have pa := ok.active g
  obtain ⟨lt, adv⟩ := g.trigger_box pa h.prior h.packed h.score
  have pb := g.relaxed_active h.packed (adv _ (.refl Y.box_pos)).1
  exact ⟨pb.packed_sub pa lt.le, pb.root_mem pa, g.relaxed lt,
    fun t' hn => ⟨h.packed, lt_sub_iff_add_lt'.mp (adv t' hn).2, (adv t' hn).1⟩⟩

lemma greedy_donor (e : s ⊆ s') (ns : s.Nonempty) (ws : s' ⊆ Y.V)
    (ok : Eligible k s' A t) (ins : ¬ A.U ⊆ s) :
    ∃ B, (A.r ∈ s → (k B).h + Y.η ≤ (k A).h - 2 * Y.η) ∧
      ∀ t', Near s' t Y.box t' → Driver s A B (Y.ρ / 2) t' := by
  obtain ⟨B, p, lt, adv⟩ := Pack.active_box (e.trans ws) ns e (ok.active g) ins
  exact ⟨B, fun hr => g.relaxed (lt hr),
    fun t' hn => ⟨p, lt_sub_iff_add_lt'.mp (adv t' hn).2, (adv t' hn).1⟩⟩

variable (q : k.Show s) (e : s ⊆ s') (ws : s' ⊆ Y.V)
include q ws

/-- Strict factorization, including through sending overlap. -/
lemma strict_via (d : Driver s A B (-(k B).l + Y.η) t)
    (extra : o = true → k.Backed s B t)
    (h : Heard a k s o B t x y) :
    Heard a k s' false A t (a.via e x) (a.via e y) := by
  intro z hz
  by_cases ft : (z.slot A s').Foot t
  · have way : Way k f s B s' A z t :=
      ⟨g, q, d.packed, e, ws, hz.root, hz.play, Tile.foot_slot.mpr ft, d.score, d.drop⟩
    exact way.strict a x y fun w off play ov =>
      h w ⟨⟨play, fun e => ov (extra e)⟩, q.sub, d.packed, off⟩
  · exact .of_not_foot hz.live ft

/-- Finite-depth descent. At full depth this is also immediate from `strict_via`.
Only descent through sending cells (not sending overlaps) is needed here. -/
lemma strict_cut (h : On k s' o A z) {v : a.E s'}
    (p : ∀ t, (z.slot A s').Foot t →
      ∃ B x, x ∈ blank a k s false B ∧
        ∀ t', Near s' t Y.box t' →
          Driver s A B (-(k B).l + Y.η) t' ∧
          a.Mute (z.slot A s') t' v (a.via e x)) :
    v ∈ cut a k s' A z := by
  apply LinearMap.mem_ker.mpr
  refine a.measure g q e ws h.root h.play v fun t ft => ?_
  obtain ⟨B, x, hx, near⟩ := p t (Tile.foot_slot.mp ft)
  have d := (near _ (.refl Y.box_pos)).1
  refine ⟨B, x, d.packed, d.score, fun u n _ => ⟨(near u n).1.drop, (near u n).2⟩, ?_⟩
  intro w off play _
  exact LinearMap.mem_ker.mp (mem_blank.mp hx w
    ⟨⟨play, by simp⟩, q.sub, d.packed, off⟩)

end Echo
end BSD.P3.Pocket

/-!
Gluing compatible cells.
-/

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m s s' : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {x y : a.E s}

variable {θ : ℝ} {t : ℝ → ℝ} {u : Tuple a s}

/-- Driver whose own overlap threshold is low enough compared with θ.
Drivers qualified for a common θ can be compared with each other. -/
structure Qualified (k : Dial Y) (s : Finset ℝ) (A B : Pack Y) (θ : ℝ) (t : ℝ → ℝ) :
    Prop extends Driver s A B θ t where
  price : (k B).h + Y.η ≤ θ

lemma Driver.mono {ψ : ℝ} (d : Driver s A B θ t) (le : ψ ≤ θ) : Driver s A B ψ t :=
  { d with score := le.trans_lt d.score }

lemma Driver.trans {ψ : ℝ} (d : Driver s B D θ t) (d' : Driver s' A B ψ t) :
    Driver s A D θ t := by
  refine { d with ahead := d'.ahead.trans ?_ }
  exact lt_trans (lt_add_of_pos_right _ (half_pos Y.δ_pos)) d.ahead

lemma Driver.face (e : s ⊆ s') (p : B.U ⊆ s) (d : Driver s' A B θ t) :
    Driver s A B θ t :=
  ⟨p, d.ahead, d.score.trans_le (B.shrink_score _ e)⟩

lemma Trigger.face (e : s ⊆ s') (p : B.U ⊆ s) (d : Trigger k s' A B t) :
    Trigger k s A B t :=
  ⟨p, d.prior, d.score.trans_le (B.shrink_score _ e)⟩

variable (g : k.Good f)
include g

lemma Qualified.strict (d : Qualified k s A B θ t) :
    Driver s A B (-(k B).l + Y.η) t :=
  d.toDriver.mono ((add_le_add_left (hill_low g) _).trans d.price)

lemma Qualified.eligible (d : Qualified k s A B θ t) : Eligible k s B t :=
  ⟨d.packed, (lt_add_of_pos_right _ Y.η_pos).trans (d.strict g).score⟩

lemma Driver.high (d : Driver s A B (Y.ρ / 2) t) :
    Qualified k s A B (Y.ρ / 2) t := ⟨d, g.high _⟩

lemma Driver.lower (d : Driver s A B (Y.ρ / 2) t) :
    Driver s A B ((k A).h - 2 * Y.η) t :=
  d.mono (le_trans ((sub_le_self _ (mul_nonneg zero_le_two Y.η_pos.le)).trans
    (le_add_of_nonneg_right Y.η_pos.le)) (g.high _))

/-- A trigger (for an eligible state) gives a qualified driver nearby. -/
lemma Trigger.near (ok : Eligible k s A t) (d : Trigger k s A B t)
    {t'} (n : Near s t Y.box t') : Qualified k s A B ((k A).h - 2 * Y.η) t' := by
  obtain ⟨_, _, p, r⟩ := trigger_scene g ok d
  exact ⟨r t' n, p⟩

lemma Trigger.now (ok : Eligible k s A t) (d : Trigger k s A B t) :
    Qualified k s A B ((k A).h - 2 * Y.η) t :=
  d.near g ok (.refl Y.box_pos)

/-- Equalizing readings is trivial off the eligible region. -/
lemma Heard.at_eligible (h : Eligible k s A t → Heard a k s o A t x y) :
    Heard a k s o A t x y := by
  intro z hz
  by_cases ft : (z.slot A s).Foot t
  · exact h (hz.eligible g ft) z hz
  · exact .of_not_foot hz.live ft

lemma heard_blank (h : ∀ t, Heard a k s o A t x y) :
    x - y ∈ blank a k s o A :=
  mem_blank.mpr fun z hz => hz.whole_le_cut g
    (sub_mem_whole.mpr (Arena.Mute.detect hz.live fun t _ => h t z hz))

variable (q : k.Show s)
include q

/-- Restriction when adding only outside vertices, including on overlap. -/
lemma Heard.out (e : s ⊆ s') (p : A.U ⊆ s) (h : Heard a k s o A t x y) :
    Heard a k s' o A t (a.via e x) (a.via e y) := by
  intro z hz
  have j := hz.toKey.trim_on g q p
  exact (h _ j).path j.live hz.live (.strict e rfl trim_over)

/-!
### Comparing drivers
-/

lemma Heard.strict (e : s ⊆ s') (ws : s' ⊆ Y.V) (d : Qualified k s A B θ t)
    (h : Heard a k s false B t x y) :
    Heard a k s' false A t (a.via e x) (a.via e y) :=
  strict_via g q e ws (d.strict g) (by simp) h

lemma Heard.strict_here (d : Qualified k s A B θ t)
    (h : Heard a k s false B t x y) : Heard a k s false A t x y := by
  simpa only [Vox.via_refl] using h.strict g q Finset.Subset.rfl q.sub d

lemma consequence_prior (e : s ⊆ s') (ws : s' ⊆ Y.V)
    (d : Qualified k s A B θ t) (d' : Qualified k s A D θ t)
    (lt : B < D) (b : Binds a k s u D) :
    Heard a k s' false A t (a.via e (u B)) (a.via e (u D)) := by
  have score : (k D).h + Y.η < B.score s t := d'.price.trans_lt d.score
  have tr : Trigger k s D B t :=
    ⟨d.packed, lt, (lt_add_of_pos_right _ Y.η_pos).trans score⟩
  exact strict_via g q e ws (d'.strict g) (fun _ => ⟨B, lt, d.packed, score⟩) (b B t tr).symm

/-- Germ compatibility for any pair of qualified drivers.
Even with only partial compatibility assumed in the source (at B and D). -/
lemma consequence (e : s ⊆ s') (ws : s' ⊆ Y.V)
    (d : Qualified k s A B θ t) (d' : Qualified k s A D θ t)
    (b : Binds a k s u B) (b' : Binds a k s u D) :
    Heard a k s' false A t (a.via e (u B)) (a.via e (u D)) := by
  rcases lt_trichotomy B D with lt | rfl | lt
  · exact consequence_prior g q e ws d d' lt b'
  · exact .refl _
  · exact (consequence_prior g q e ws d' d lt b).symm

lemma consequence_here
    (d : Qualified k s A B θ t) (d' : Qualified k s A D θ t)
    (b : Binds a k s u B) (b' : Binds a k s u D) :
    Heard a k s false A t (u B) (u D) := by
  simpa only [Vox.via_refl] using consequence g q Finset.Subset.rfl q.sub d d' b b'

/-- Even under relaxed score comparison, compatible tuples agree on overlap. -/
lemma Compatible.relaxed (c : Compatible a k s u)
    (d : Qualified k s A B ((k A).h - 2 * Y.η) t) :
    Heard a k s true A t (u A) (u B) := by
  intro z hz
  by_cases ft : (z.slot A s).Foot t
  · obtain ⟨D, r⟩ := hz.trigger g ft
    have d' := r.now g (hz.eligible g ft)
    have h := (c A D t r).trans (consequence_here g q d' d (c _) (c _)).loosen
    exact h z hz
  · exact .of_not_foot hz.live ft

/-!
### Overlap determination and extension
-/

/-- Vanishing on applicable ancestor cells forces vanishing on overlap. -/
lemma Compatible.ancestor (c : Compatible a k s u)
    (hx : ∀ B, B < A → B.U ⊆ A.U → u B ∈ blank a k s false B) :
    u A ∈ blank a k s true A := by
  apply mem_blank.mpr
  intro z hz
  apply strict_cut g q Finset.Subset.rfl q.sub hz
  intro t ft
  obtain ⟨B, r⟩ := hz.trigger g ft
  have ok := hz.eligible g ft
  refine ⟨B, u B, hx B r.prior (trigger_scene g ok r).1, fun t' n => ?_⟩
  rw [Vox.via_refl]
  have d := r.near g ok n
  exact ⟨d.strict g, c.relaxed g q d z hz⟩

open CategoryTheory.Limits
variable [limits : HasLimitsOfSize.{0,0} C] [exactLim : AB5StarOfSize.{0,0} C]
  [pres : PreservesLimitsOfSize.{0,0} (FM.embedding C)]
omit limits exactLim pres

include limits exactLim pres in
/-- Prescribe all overlap germs from the prior states, and lift. -/
lemma glue_overlap (c : ∀ B < A, Binds a k s u B) :
    ∃ x, ∀ B t, Trigger k s A B t → Heard a k s true A t x (u B) := by
  apply paste g
  · intro; exact trigger_open
  · intro z hz _ ft
    exact hz.trigger g ft
  · intro B D t rb rd
    apply Heard.at_eligible g
    intro ok
    exact (consequence_here g q (rb.now g ok) (rd.now g ok)
      (c B rb.prior) (c D rd.prior)).loosen

omit g q in
lemma Binds.congr {v} (b : Binds a k s u A) (ev : ∀ B ≤ A, u B = v B) :
    Binds a k s v A := by
  intro B t r
  rw [← ev _ le_rfl, ← ev _ r.prior.le]
  exact b B t r

include limits exactLim pres

/-- Any bound initial segment extends to all cells. -/
lemma extend_compatible (A : Pack Y) (b : ∀ B ≤ A, Binds a k s u B) :
    ∃ v, Compatible a k s v ∧ ∀ B ≤ A, v B = u B := by
  let P (S : Set (Pack Y)) :=
    ∃ v, (∀ D ∈ S, Binds a k s v D) ∧ ∀ B ≤ A, v B = u B
  suffices P univ by
    obtain ⟨v, bv, eq⟩ := this
    exact ⟨v, fun D => bv D trivial, eq⟩
  apply through Set.finite_univ P
  · exact ⟨u, by simp, fun _ _ => rfl⟩
  intro D _
  rw [univ_inter, univ_inter]
  rintro ⟨v, bv, eq⟩
  rcases le_or_gt D A with le | lt
  · exact ⟨u, fun B bd => b B (le_trans bd le), fun _ _ => rfl⟩
  obtain ⟨x, p⟩ := glue_overlap g q bv
  refine ⟨Function.update v D x, ?_, fun B le =>
    (Function.update_of_ne (le.trans_lt lt).ne ..).trans (eq B le)⟩
  intro B bd
  rcases (mem_Iic.mp bd).eq_or_lt with rfl | bl
  · intro E t r
    rw [Function.update_self, Function.update_of_ne r.prior.ne]
    exact p E t r
  · exact (bv _ bl).congr fun _ le => (Function.update_of_ne (le.trans_lt bl).ne ..).symm

/-- Realize any kernel reading (zero on overlap at the assigned depths),
by a compatible tuple with prior entries zero. -/
lemma compatible_piece (hx : x ∈ blank a k s true A) :
    ∃ u, Compatible a k s u ∧
      x - u A ∈ blank a k s false A ∧ ∀ B < A, u B = 0 := by
  obtain ⟨y, xy, ys⟩ := lift_blank_full g g rfl hx
  let v : Tuple a s := Function.update 0 A y
  have b : ∀ B ≤ A, Binds a k s v B := by
    intro B le E t r
    unfold v
    rw [Function.update_of_ne (r.prior.trans_le le).ne]
    rcases le.eq_or_lt with rfl | lt
    · rw [Function.update_self]
      intro z hz
      have hy : y - 0 ∈ whole a s B z := by simpa using ys z hz
      exact .of_read hz.live (sub_mem_whole.mp hy)
    · rw [Function.update_of_ne lt.ne]
      exact .refl _
  obtain ⟨u, c, eq⟩ := extend_compatible g q A b
  refine ⟨u, c, ?_, fun B lt => (eq _ lt.le).trans (Function.update_of_ne lt.ne ..)⟩
  simpa only [eq A le_rfl, v, Function.update_self]

end Echo
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
