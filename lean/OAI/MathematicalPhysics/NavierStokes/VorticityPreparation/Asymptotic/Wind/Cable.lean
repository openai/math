module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Taper.Pulse
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory
import OAI.Analysis.AsymptoticField.Hyperfinite.Ticket
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List

/-!
# Telescoping tapered increments through many steps

Links here are indexed by words (hyperfinite lists of angles). They
need not all be the same step: there can be rotations. The
single-step parameters set a scale budget as a function of word
length. The cable assumptions apply also to all eligible subwords.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Taper

open Set Filter Function
open scoped FastCol Topology Hyper

variable [Scale] {A : Gate} {n : Hyper ℕ}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Returns.maps
    {F} (h : Returns A.scope A.core n F) :
    MapsTo F A.scope A.scope ∧ MapsTo F A.core A.core :=
  let a : A.core ⊆ A.scope := fun _ => A.mem
  ⟨h.mapsTo Subset.rfl a, h.mapsTo a Subset.rfl⟩

/-- Required properties of each link. -/
structure Link (A : Gate) (s : Single) (n : Hyper ℕ)
    (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  truss : Truss A F
  seated : Seated A F
  returns : Returns A.scope A.core n F
  bound : ∀ p ∈ A.scope, ‖stretch F p‖ ≤ ‖s.len n‖

/-- A cable: composable links nearly internal across words. -/
structure Cable (A : Gate) (s : Single)
    (F : Hyper (List Ang) → AsymptoticVector3 → AsymptoticVector3) : Prop where
  curved : A.curved
  link {l} : s.fits (Hyper.length l) → Link A s l.length (F l)
  append {l m} : s.fits (Hyper.length l) → s.fits (Hyper.length m) →
    ∀ p ∈ A.scope, F (l ++ m) p = F m (F l p)
  ni : NearlyInternalOn (uncurry F) ({l | s.fits (Hyper.length l)} ×ˢ A.scope)

/-! ## Ticketed families

To justify summing the extended pulses we will organize them
into a jointly regular family indexed by a ticket: the scalar
encoding an index, allowed to vary in an open disk around it.
-/

/-- Summation with no losses. -/
private theorem pulse_sum {k : Hyper ℕ} {f : 𝓡 → Signal} (sk : k.Small)
    (hr : RegularOn (fun z => f z.1 z.2.1 z.2.2) (k.tickets ×ˢ disk ×ˢ univ))
    (pulse : ∀ i, i < k → Pulse (f i.colNat)) :
    Pulse (fun t y => k.range.sum fun i => f i.colNat t y) := by
  have ok := sk.poly.open_tickets.isOpen
  have ot := open_disk.isOpen
  have ou := ot.prod (isOpen_univ (X := AsymptoticVector3))
  have ni := NearlyInternalOn.colNat (NearlyInternalOn.id (S := k.range.carrier)) (fun i hi =>
    sk.poly.mono (Hyper.mem_range.mp hi).le)
  have rg := RegFamily.slice hr (ok.prod ou).uniqueDiffOn ni ou.uniqueDiffOn
    (fun _ hi _ hz => ⟨Hyper.ticket (Hyper.mem_range.mp hi), hz⟩)
  have c : k.range.card.Small := by simpa
  refine ⟨rg.hyperSum c.poly (.of_isOpen ou) ou.uniqueDiffOn, ?_, ?_, ?_⟩
  · intro t ht y
    exact c.norm_sum_le (rg.eval (x := (t, y)) ⟨ht, trivial⟩) (norm_nonneg _)
      (fun i hi => (pulse i (Hyper.mem_range.mp hi)).small t ht y)
  · intro t ht p q
    have np := rg.eval (x := (t, p)) ⟨ht, trivial⟩
    have nq := rg.eval (x := (t, q)) ⟨ht, trivial⟩
    exact le_of_eq_of_le (congrArg norm (Hyper.sum_sub c.poly np nq).symm)
      (c.norm_sum_le (np.sub nq) (by positivity)
        (fun i hi => (pulse i (Hyper.mem_range.mp hi)).lip t ht p q))
  · intro t ht p
    have h : RegularOn (fun z => f z.1 z.2 p) (k.tickets ×ˢ disk) :=
      hr.comp (RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const p)))
        (fun _ hz => ⟨hz.1, hz.2, trivial⟩)
    have j := (RegFamily.slice h (ok.prod ot).uniqueDiffOn ni ot.uniqueDiffOn
      (fun _ hi _ ht => ⟨Hyper.ticket (Hyper.mem_range.mp hi), ht⟩)).jetNorm_hyperSum
      c.poly (.of_isOpen ot) ot.uniqueDiffOn (ot.mem_nhds ht)
      (fun i hi => (pulse i (Hyper.mem_range.mp hi)).jet t ht p)
    exact j.mono (by rw [mul_one]; exact c.norm_colNat_le)

/-- Regular dependence on ticket survives the longitude adjustment.
We apply Align in one more dimension, with the ticket as a parameter
(this costs nothing, because the decoded index is locally constant). -/
private theorem reg_tags {k : Hyper ℕ} {C : 𝓡}
    (hc : 1 ≤ ‖C‖) (pk : k.Poly)
    (F : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3)
    (hr : RegularOn (fun z => F (k.stub z.1) z.2) (k.tickets ×ˢ A.scope))
    (h : ∀ i, Rail A (F i)) :
    RegularOn (fun z => thread (F (k.stub z.1.1)) C z.1.2 z.2)
      ((k.tickets ×ˢ disk) ×ˢ A.scope) := by
  let l (z : 𝓡 × AsymptoticVector3) := lon (F (k.stub z.1)) z.2
  let v : 𝓡 × AsymptoticVector3 := (0, asymptoticUnitVec 2)
  have close {x y : 𝓡 × AsymptoticVector3} (hx : x ∈ k.tickets ×ˢ A.scope) (hy : ‖y - x‖ < 1) :
      y ∈ k.tickets ×ˢ A.scope ∧ k.stub y.1 = k.stub x.1 := by
    rw [Prod.norm_def, max_lt_iff] at hy
    have e := pk.same_ticket hx.1 hy.1
    exact ⟨⟨e.1, A.near hx.2 hy.2⟩, e.2⟩
  have d {x} (hx : x ∈ k.tickets ×ˢ A.scope) :
      dirDerivWithin univ v l x = stretch (F (k.stub x.1)) x.2 := by
    have r := hr.apply 2
    have a := r.regAt ((pk.open_tickets.prod A.openRep).isOpen.mem_nhds hx)
    exact (((HasRegularDerivAlongAt.const x.1).prod
      (HasRegularDerivAlongAt.id (v := asymptoticUnitVec 2))).after l a).eqn.symm
  have al : Align (k.tickets ×ˢ A.scope) v l := by
    refine ⟨fun _ hx _ hy => (close hx hy).1, ?_, hr.apply 2, ?_, ?_⟩
    · simp [v, Prod.norm_def, norm_asymptoticUnitVec]
    · intro x hx
      rw [d hx]
      exact (h _).fast _ hx.2
    · intro x hx
      rw [d hx]
      refine ((varJet x).snd.feed
        ((h _).stretch_jet _ hx.2)).congr ?_
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      obtain ⟨hy, e⟩ := close hx (mem_ball_iff_norm.mp hy)
      rw [d hy, e]
  let U := (k.tickets ×ˢ disk) ×ˢ A.scope
  have a : RegularOn (fun z => tuck (F (k.stub z.1.1)) C z.1.2 z.2) U := by
    refine (al.reg_adjust.comp
      (f := fun z : (𝓡 × 𝓡) × AsymptoticVector3 => ((z.1.1, z.2), z.1.2 / C))
      ((RegularOn.id.fst.fst.prod RegularOn.id.snd).prod
        (RegularOn.id.fst.snd.div (.const C) (fun _ _ => speed_ne hc)))
      (fun _ hz => ⟨⟨hz.1.1, hz.2⟩, div_disk hc hz.1.2⟩)).congr ?_
    intro z _
    simp [tuck, wiggle, uncurry, adjust, v, l]
  have b : RegularOn (fun z => slide (F (k.stub z.1.1)) C z.1.2 z.2) U :=
    RegularOn.id.snd.add (RegOn.mk3 (RegularOn.const 0) a)
  have c := hr.comp (RegularOn.id.fst.fst.prod b) (fun _ hz =>
    ⟨hz.1.1, (h _).slide_mem hz.2 hc hz.1.2⟩)
  exact (c.sub (hr.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd)
    (fun _ hz => ⟨hz.1.1, hz.2⟩))).clm hor

-- Spread with an extra parameter; do this for general lenses before
-- specializing to ring coordinates.
private theorem raw {A : Gate} {T : Set 𝓡} (op : OpenRep T)
    (G : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 → Signal)
    (g : RegularOn (uncurry G) (T ×ˢ A.scope))
    (r : RegularOn (fun z => f z.1.1 z.1.2 z.2) ((T ×ˢ disk) ×ˢ A.scope))
    (l : ∀ x ∈ T, Lens A (G x))
    (e : ∀ x ∈ T, ∀ t ∈ disk, Echo A (f x t)) :
    RegularOn (fun z => spread A (G z.1) (f z.1 z.2.1) z.2.2) (T ×ˢ disk ×ˢ univ) := by
  have gb := g.comp (S := (T ×ˢ disk) ×ˢ A.scope)
    (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ hz => ⟨hz.1.1, hz.2⟩)
  have ext := reg_spread (op.prod open_disk) gb r
    (fun _ hz => l _ hz.1)
    (fun _ hz => e _ hz.1 _ hz.2)
  exact ext.comp (f := fun z : 𝓡 × 𝓡 × AsymptoticVector3 => ((z.1, z.2.1), z.2.2))
    ((RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd)
    (fun _ hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩)

private theorem tag_song {A : Gate} {T : Set 𝓡} (op : OpenRep T)
    (G : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 → Signal)
    (g : RegularOn (uncurry G) (T ×ˢ A.scope))
    (r : RegularOn (fun z => f z.1.1 z.1.2 z.2) ((T ×ˢ disk) ×ˢ A.scope))
    (l : ∀ x ∈ T, Lens A (ring ∘ G x))
    (n : ∀ x ∈ T, Note A (G x) (f x)) :
    RegularOn (fun z => sing A (G z.1) (f z.1) z.2.1 z.2.2) (T ×ˢ disk ×ˢ univ) := by
  unfold sing
  exact raw op (fun x => ring ∘ G x) f (ring_regular.comp g (fun _ _ => trivial)) r l
    (fun _ hx => (n _ hx).echo)

/-! ## Writing the song -/

variable {s : Single} {F : Hyper (List Ang) → AsymptoticVector3 → AsymptoticVector3}

namespace Cable

variable (h : Cable A s F)
  {l : Hyper (List Ang)} (fit : s.fits l.length)

omit [Scale] in
private theorem drop_le {i} : (l.drop i).length ≤ l.length := by transfer j; simp

include fit in
private theorem drop (i) : s.fits (l.drop i).length := fit.mono drop_le

include fit in
private theorem take (i) : s.fits (l.take i).length :=
  fit.mono (by transfer j; simp)

private theorem letter (a : Hyper Ang) : s.fits a.pureList.length := by
  rw [Hyper.length_pureList]; exact s.fits_one

include h fit

-- Factor the i'th suffix into one letter and the next suffix.
private theorem factor {i} (hi : i < l.length) :
    Factor A A (F (l.get i).pureList) (F (l.drop (i + 1))) (F (l.drop i)) where
  first := (h.link (letter _)).truss.toRail
  last := (h.link (drop fit _)).truss.toRail
  total := (h.link (drop fit _)).truss.toRail
  maps := (h.link (letter _)).returns.maps.1
  eq _ hp := by rw [Hyper.drop_eq hi, h.append (letter _) (drop fit _) _ hp]

variable {C : 𝓡} (hc : 1 ≤ ‖C‖)
include hc

-- One contribution from each index; then extension.
section
variable (A F l C)
private def tick (i) := chime (F (l.drop i)) (F (l.get i).pureList) (F (l.drop (i + 1))) C
private def song (i) := sing A (F (l.drop i)) (tick F l C i)
end

private theorem note {i} (hi : i < l.length) : Note A (F (l.drop i)) (tick F l C i) := by
  refine (h.factor fit hi).chime_note (h.link (drop fit _)).truss h.curved ?_ hc
  -- A single letter is short.
  intro p hp
  have f := h.link (letter (l.get i))
  exact le_antisymm ((f.bound p hp).trans_eq (by rw [Hyper.length_pureList, s.norm_len_one]))
    (f.truss.fast p hp)

private theorem pulse {i} (hi : i < l.length) : Pulse (song A F l C i) :=
  let f := h.link (drop fit i)
  (h.note fit hc hi).pulse f.truss.toRail f.seated f.truss.lower

omit fit in
-- Family of links with uniform budget, recorded at tickets for indices
-- 0 .. k-1. Jointly regular; same for the vertical thread.
private theorem records {k : Hyper ℕ} (pk : k.Poly) (hn : s.fits n)
    (u : Hyper ℕ → Hyper (List Ang))
    (nat : NearlyInternal u) (le : ∀ i, (u i).length ≤ n) :
    let f i := F (u i)
    RegularOn (fun z => f (k.stub z.1) z.2) (k.tickets ×ˢ A.scope) ∧
    RegularOn (fun z => thread (f (k.stub z.1.1)) C z.1.2 z.2)
      ((k.tickets ×ˢ disk) ×ˢ A.scope) := by
  intro f
  have g i := hn.mono (le i)
  have r i := (h.link (g i)).truss.toRail
  suffices hr : RegularOn (fun z => f (k.stub z.1) z.2) (k.tickets ×ˢ A.scope) from
    ⟨hr, reg_tags hc pk f hr r⟩
  -- Uniform jet bounds at scale given by n.
  have small := inv_le_one_of_one_le₀ (s.norm_len_ge hn)
  refine regularOn_ticket (A := 1) pk A.openRep ?_
    (inv_pos.mpr (one_pos.trans_le (s.norm_len_ge hn)))
    small ?_ (fun i _ => (r i).reg.mono (subset_univ _)) ?_
  · exact h.ni.comp ((nat.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      (fun _ hz => ⟨g _, hz.2⟩)
  · exact fun _ hx _ hy => A.near hx ((mem_ball_iff_norm.mp hy).trans_le small)
  · exact fun i _ p hp => ((r i).jet p hp).mono_set fun _ hv => le_trans hv
      (inv_anti₀ ((r i).stretch_pos hp)
       (((h.link (g i)).bound p hp).trans (s.norm_len_mono hn (le i))))

private theorem song_reg :
    RegularOn (fun z => song A F l C (l.length.stub z.1) z.2.1 z.2.2)
      (l.length.tickets ×ˢ disk ×ˢ univ) := by
  have pk := fit.small.poly
  obtain ⟨suffix, thread₁⟩ := h.records hc pk fit (fun i => l.drop i)
    (by ni_hyper) (fun _ => drop_le)
  obtain ⟨step, -⟩ := h.records hc pk s.fits_one (fun i => (l.get i).pureList)
    (by ni_hyper) (fun _ => (Hyper.length_pureList _).le)
  obtain ⟨-, thread₂⟩ := h.records hc pk fit (fun i => l.drop (i + 1))
    (by ni_hyper) (fun _ => drop_le)
  let U := (l.length.tickets ×ˢ disk) ×ˢ A.scope
  have step' := step.comp (S := U)
    (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ hz => ⟨hz.1.1, hz.2⟩)
  have j := thread₂.comp (RegularOn.id.fst.prod step') (fun _ hz =>
    ⟨hz.1, (h.link (letter _)).returns.maps.1 hz.2⟩)
  have f : RegularOn (fun z => tick F l C (l.length.stub z.1.1) z.1.2 z.2) U :=
    thread₁.sub j
  refine tag_song pk.open_tickets (fun x => F (l.drop (l.length.stub x))) _ suffix f
    ?_ (fun _ hx => h.note fit hc (Hyper.stub_spec hx).1)
  intro x hx
  have g := h.link (drop fit (l.length.stub x))
  exact g.seated.lens g.truss.toRail g.truss.lower

/-! ## Telescoping -/

variable {p : AsymptoticVector3} {t : 𝓡}

section
variable (F l C p t)
/-- Vertical contribution remaining at index i. -/
private def residue (i) := thread (F (l.drop i)) C t (F (l.take i) p)
end

private theorem residue_ni (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    NearlyInternalOn (residue F l C p t) {i | i ≤ l.length} := by
  -- Also record the terminal suffix.
  have pc := fit.small.poly.add Hyper.poly_one
  obtain ⟨-, a⟩ := h.records hc pc fit (fun i => l.drop i)
    (by ni_hyper) (fun _ => drop_le)
  let U := {i : Hyper ℕ | i ≤ l.length}
  have less {i} (hi : i ≤ l.length) : i < l.length + 1 :=
    hi.trans_lt (lt_add_one _)
  have ca : NearlyInternalOn Hyper.colNat U :=
    NearlyInternalOn.colNat NearlyInternalOn.id (fun _ hi => fit.small.poly.mono hi)
  have b : NearlyInternalOn (fun i => F (l.take i) p) U := by
    have n : NearlyInternalOn (fun i => l.take i) U := by ni_hyper
    exact h.ni.comp (n.prod (.const p)) (fun _ _ => ⟨take fit _, hp⟩)
  refine (a.ni.comp ((ca.prod (.const t)).prod b)
    (fun _ hi => ⟨⟨Hyper.ticket (less hi), ht⟩, (h.link (take fit _)).returns.maps.1 hp⟩)).congr ?_
  intro i hi
  dsimp only
  rw [residue, pc.stub_ticket (less hi)]

private theorem residue_step (hp : p ∈ A.core) (ht : ‖t‖ < 1)
    {i} (hi : i < l.length) :
    song A F l C i t (ring (F l p)) = residue F l C p t i - residue F l C p t (i + 1) := by
  have e := h.append (take fit i) (drop fit i) p (A.mem hp)
  rw [Hyper.take_append_drop] at e
  have g := h.link (drop fit i)
  unfold song residue
  rw [e, (h.note fit hc hi).core g.truss.toRail g.seated g.truss.lower ht
    ((h.link (take fit i)).returns.maps.2 hp),
    tick, chime, Hyper.take_succ hi, h.append (take fit i) (letter _) p (A.mem hp)]

omit hc fit in
private theorem empty : Link A s 0 (F .nil) := by
  simpa using h.link (l := .nil) (by simpa using s.fits_zero)

private theorem residue_end (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    residue F l C p t l.length = 0 := by
  have q := (h.link fit).returns.maps.1 hp
  rw [residue, Hyper.drop_length, Hyper.take_length, thread,
    h.empty.returns.self rfl _ (h.empty.truss.toRail.slide_mem q hc ht),
    h.empty.returns.self rfl _ q]
  simp [slide]

private theorem play :
    ∃ f, Pulse f ∧ ∀ p ∈ A.core, ∀ t, ‖t‖ < 1 →
      f t (ring (F l p)) = thread (F l) C t p := by
  have pk := fit.small.poly
  refine ⟨_, pulse_sum (f := fun x => song A F l C (l.length.stub x))
    fit.small (h.song_reg fit hc) ?_, ?_⟩
  · intro i hi
    rw [pk.stub_ticket hi]
    exact h.pulse fit hc hi
  intro p hp t ht
  have e := Hyper.sum_range_sub pk (h.residue_ni fit hc (A.mem hp) ht).neg
  refine Eq.trans ((Hyper.sum_congr pk.card_range ?_).trans e) ?_
  · intro i hi
    have hi' := Hyper.mem_range.mp hi
    rw [pk.stub_ticket hi', h.residue_step fit hc hp ht hi', neg_sub_neg]
  · rw [h.residue_end fit hc (A.mem hp) ht, residue, Hyper.drop_zero, Hyper.take_zero,
      h.empty.returns.self rfl p (A.mem hp)]
    simp

omit hc in
/-- Push through a cable link with any uniform minimum stretch. -/
theorem push {L : ℝ} (min : ∀ p ∈ A.scope, L ≤ ‖stretch (F l) p‖) :
    CanPush A (F l) L :=
  (h.link fit).truss.push_of_thread (h.link fit).seated min (fun _ => h.play fit)

end Cable

/-- Special case: the links depend only on length, not on the letters. -/
theorem push_length {G : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3} (fit : s.fits n)
    (c : A.curved)
    (g : ∀ i, s.fits i → Link A s i (G i))
    (add : ∀ {i j}, s.fits i → s.fits j → ∀ p ∈ A.scope, G (i + j) p = G j (G i p))
    (ni : NearlyInternalOn (uncurry G) ({i | s.fits i} ×ˢ A.scope)) :
    CanPush A (G n) 1 := by
  have h : Cable A s (fun l => G l.length) := by
    refine ⟨c, fun hi => g _ hi, fun hi hj p hp => ?_, ?_⟩
    · rw [Hyper.length_append]; exact add hi hj p hp
    exact ni.comp ((ni_length.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      (fun _ hz => hz)
  obtain ⟨l, rfl⟩ : ∃ l : Hyper (List Ang), l.length = n :=
    ⟨⌜List.replicate ↧n 0⌝, by transfer i; simp⟩
  exact h.push fit (g _ fit).truss.fast

end VorticityPreparation.Asymptotic.Wind.Taper

end

end OAI.MathematicalPhysics.NavierStokes
