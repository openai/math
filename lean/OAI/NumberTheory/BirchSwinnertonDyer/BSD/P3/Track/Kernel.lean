module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Screen

/-!
Limiting kernels in V for refined decreases. `Laced` expresses
convergence at all twists. `Valid` records consequences of the frame
check: shape (length), guard incidence, and intersections and binary
spanning. For the two proofs, see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stage.laced` and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stage.valid`, respectively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Track.Screen

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Filter
open scoped Cut Topology

variable {p : Nat.Primes} {I : Type} [Finite I] {C : Type*} [Category* C] [Abelian C] [Length C]
variable (F : Screen p I C)

def K (D : Root I) (q : Cut (Fine p I)) :=
  mesh.limUnder fun k => F.mix D ((exists_lifts F.b q).choose k)

def window (D : Root I) (i : I) (f : Cut (Duration p)) :=
  F.K D (leaf i f)

def Near (D : Root I) (q : Cut (Fine p I)) (c : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {n} (x : I → PhaseBlock p n → Stamp),
    (∀ i B, Close F.b B (frond i q).val (x i B) ε) →
      dist (F.K D q) (F.mix D (fun B => sprout (trunk q) + bundle (fun i => x i B))) ≤ ε*c

class Laced : Prop extends F.Shuttle where
  near (D q) : ∃ c, F.Near D q c

/-- Cut pairs for which we will use the intersection rule. -/
inductive Seesaw : Cut (Fine p I) → Cut (Fine p I) → Prop where
  | contact {x y} (h : Contact x y) : Seesaw x y
  | unary (i : I) {u v : Cut (RefinedPole p)} (h : apart u.val v.val) :
      Seesaw (unaryCut i u) (unaryCut i v)

class Valid : Prop extends F.Laced where
  K_size {D q} (h : Fits (shapeZ D - shape q.val)) :
    size (F.K D q) = vol F.scale (shapeZ D - shape q.val)
  K_incidence {D q x y g} (rule : CanRule F.b x y g)
      (h : Fits (shapeZ D - shape (q+x+y).val)) :
    F.K D (q+g) ≤ F.K D (q+x) ⊔ F.K D (q+y)
  K_binary_span {D q} (i : I) (u v : Cut (RefinedPole p)) (ha : apart u.val v.val)
      (h : Fits (shapeZ D - shape q.val))
      (e : mass u.val + mass v.val = (shapeZ D - shape q.val).1 i) :
    F.K D (q + unaryCut i u) ⊔ F.K D (q + unaryCut i v) = F.K D q
  K_meet (D q) {x y} (h : Seesaw x y) :
    F.K D (q+x) ⊓ F.K D (q+y) = F.K D (q+x+y)

export Laced (near)
export Valid (K_size K_incidence K_binary_span K_meet)

variable {D E : Root I} {q x y g : Cut (Fine p I)}

section

variable [F.Laced]

theorem tendsto_K {X} (hx : Lifts F.b q X) :
    Tendsto (fun k => F.mix D (X k)) mesh (𝓝 (F.K D q)) := by
  obtain ⟨x,hx,e⟩ := hx
  obtain ⟨c,hc⟩ := F.near D q
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hp,h1,h⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ*c < ε := by
    have u : ∀ᶠ δ in 𝓝[>] 0, δ*c < ε :=
      (continuousWithinAt_id.mul continuousWithinAt_const).eventually
        (gt_mem_nhds (by simpa))
    have v : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
    exact (eventually_mem_nhdsWithin.and (v.and u)).exists
  filter_upwards [eventually_all.mpr (fun i => hx i δ hp)] with k hk
  rw [show X k = _ from funext (e k), dist_comm]
  exact (hc hp h1 (fun i => x i k) hk).trans_lt h

theorem tendsto_window (i : I) (f : Cut (Duration p)) {x} (hx : Follows F.b f.val x) :
    Tendsto (fun k => F.oneAxis D i (x k)) mesh (𝓝 (F.window D i f)) :=
  F.tendsto_K (lift_leaf i f hx)

theorem K_anti (le : x ≤ y) : F.K D y ≤ F.K D x := by
  obtain ⟨z,rfl⟩ := exists_add_of_le le
  obtain ⟨X,h⟩ := exists_lifts F.b x
  obtain ⟨Z,h'⟩ := exists_lifts F.b z
  exact le_of_tendsto_of_tendsto' (F.tendsto_K (h.add h')) (F.tendsto_K h)
    (fun _ => F.mix_anti D fun _ => le_self_add)

theorem K_zoom (D) (a : Cut (Plain I)) :
    F.K D (zoomCut p a) = F.dec D (sprout a) :=
  tendsto_nhds_unique_of_eventuallyEq (F.tendsto_K (lift_zoom _ _ a))
    tendsto_const_nhds (Eventually.of_forall fun _ => F.mix_const ..)

theorem K_zero (D) : F.K D 0 = ⊤ := by
  simpa using F.K_zoom D 0

theorem window_zero (D) (i) : F.window D i 0 = ⊤ := by
  have h : leaf i (0 : Cut (Duration p)) = 0 := map_zero _
  rw [window,h,K_zero]

theorem push_K (le : D ≤ E) (a : Cut (Plain I)) (e : E - (sprout a).val = D) :
    (F.K D q).push (F.inc le) = F.K E (zoomCut p a + q) := by
  obtain ⟨X,hx⟩ := exists_lifts F.b q
  refine tendsto_nhds_unique_of_eventuallyEq
    ((continuous_push _).continuousAt.tendsto.comp (F.tendsto_K hx))
    (F.tendsto_K ((lift_zoom ..).add hx)) ?_
  exact Eventually.of_forall fun k => F.push_mix le _ e _

/-- Any operation respecting the ordinary decreases and readout
also respects the limiting kernels. Only need the decreases of
the same shape. -/
theorem sends_K
    (f : F.V.obj D ⟶ F.V.obj E)
    (down : ∀ x, shapeZ x.val = shape q.val → ∃ g, F.down D x ≫ f = g ≫ F.down E x)
    (event : ∀ n B, (F.read D n).e B ≫ f = f ≫ (F.read E n).e B) :
    (F.K D q).push f ≤ F.K E q := by
  obtain ⟨X,lifts⟩ := exists_lifts F.b q
  refine le_of_tendsto_of_tendsto
    ((continuous_push f).continuousAt.tendsto.comp (F.tendsto_K lifts))
    (F.tendsto_K lifts) ?_
  filter_upwards [lifts.shape] with k hk
  simp only [Function.comp_apply, mix]
  rw [(F.read _ _).push_blend _ _ (event _)]
  refine (F.read _ _).blend_mono (fun B => ?_)
  obtain ⟨g,hg⟩ := down (X k B) (hk B)
  rw [dec, ← Subobject.push_top, ← Subobject.push_comp, hg, Subobject.push_top]
  exact imageSubobject_comp_le _ _

end

variable [F.Valid]

theorem K_binary_disjoint (h : Fits (shapeZ D - shape q.val))
    (i : I) (u v : Cut (RefinedPole p)) (ha : apart u.val v.val)
    (e : mass u.val + mass v.val = (shapeZ D - shape q.val).1 i) :
    Disjoint (F.K D (q + unaryCut i u)) (F.K D (q + unaryCut i v)) := by
  apply plus_disjoint
  rw [F.K_binary_span _ _ _ ha h e, F.K_size h, F.K_size, F.K_size]
  all_goals simp only [Nonneg.coe_add, coe_unaryCut, map_add, shape_unary, ← sub_sub]
  · exact vol_split _ e
  · exact h.sub_bar (by rw [← e]; exact le_add_of_nonneg_left (map_nonneg _ u.property))
  · exact h.sub_bar (by rw [← e]; exact le_add_of_nonneg_right (map_nonneg _ v.property))

end BSD.P3.Track.Screen

namespace BSD.P3.Track
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat
open scoped Cut

variable {p : Nat.Primes} {I : Type} {s : Shape I}

/-- Unary projection admissible at shape s, with complementary mass r. -/
structure Ticket (s : Shape I) (i : I) (f : Cut (Duration p)) (r : ℝ) : Prop where
  fits : Fits s
  eq : mass f.val + r = s.1 i
  nn : 0 ≤ r

def pinF (f : Cut (Duration p)) : Cut (RefinedPole p) :=
  ⟨RefinedPole.ofDuration f.val, map_nonneg _ f.property⟩

def dryF (p : Nat.Primes) (r : ℝ) : Cut (RefinedPole p) :=
  ⟨ordinary (RefinedPole p) (dry r).val, map_nonneg _ (dry r).property⟩

theorem apart_pinF (f : Cut (Duration p)) (r : ℝ) :
    apart (pinF f).val (dryF p r).val := by
  have h := RefinedPole.duration_localPart (p := p) (dry r).val
  rw [show RefinedPole.localPart p (dry r).val = 0 from away_dry p r, map_zero] at h
  simp [pinF, dryF, ← h]

variable {i j : I} {f g : Cut (Duration p)} {r t : ℝ}

theorem Ticket.left (h : Ticket s i f r) : Fits (s - bar i (mass f.val)) :=
  h.fits.sub_bar (by rw [← h.eq]; exact le_add_of_nonneg_right h.nn)

theorem Ticket.right (h : Ticket s i f r) : Fits (s - bar i r) :=
  h.fits.sub_bar (by rw [← h.eq]; exact le_add_of_nonneg_left (map_nonneg _ f.property))

variable [Finite I]

@[simp] theorem shape_leaf (i : I) (f : Cut (Duration p)) :
    shape (leaf i f).val = bar i (mass f.val) := by simp

theorem shape_dry (p) (i : I) (hr : 0 ≤ r) :
    shape (unaryCut i (dryF p r) : Cut (Fine p I)).val = bar i r := by
  rw [coe_unaryCut, shape_unary]
  rw [dryF, RefinesPole.mass_ordinary]
  exact congrArg (bar i) (mass_dry hr)

namespace Screen

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable (F : Screen p I C) [F.Valid]
variable {D : Root I}

def windows (D) (g : I → Cut (Duration p)) :=
  (axes I).inf (fun i => F.window D i (g i))

private theorem le_many (D : Root I) (x : I → Cut (Fine p I))
    (hx : ∀ i j, i ≠ j → Seesaw (x i) (x j)) (s : Finset I)
    (Y : Subobject (F.V.obj D)) (q)
    (hq : Y ≤ F.K D q)
    (h : ∀ i ∈ s, Y ≤ F.K D (q + x i)) :
    Y ≤ F.K D (q + ∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on generalizing q with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc]
    have hqi := h i (Finset.mem_insert_self ..)
    refine ih _ hqi (fun j hj => ?_)
    rw [← F.K_meet D q (hx i j (Ne.symm (ne_of_mem_of_not_mem hj hi)))]
    exact le_inf hqi (h j (Finset.mem_insert_of_mem hj))

theorem K_pure (D) {q} (h : trunk q = 0) :
    F.K D q = F.windows D (fun i => frond i q) := by
  let x (i : I) := leaf i (frond i q)
  have hx (i j) (hne : i ≠ j) : Seesaw (x i) (x j) :=
    .contact (.unary hne (pinF (frond i q)) (pinF (frond j q)))
  have e : 0 + ∑ i ∈ axes I, x i = q := by simpa [h] using leaves q
  conv_lhs => rw [← e]
  apply le_antisymm
  · refine Finset.le_inf fun i hi => F.K_anti ?_
    rw [zero_add]
    exact Finset.single_le_sum (f := x) (fun _ _ => zero_le) hi
  · refine F.le_many D x hx _ _ 0 (by rw [K_zero]; exact le_top) (fun i hi => ?_)
    rw [zero_add]
    exact Finset.inf_le (f := fun i => F.window D i (frond i q)) hi

theorem K_dry (D) (i : I) (r) :
    F.K D (unaryCut i (dryF p r)) = F.dec D (stamp i (aux r)) := by
  have e : zoomCut p (unaryCut i (dry r)) = unaryCut i (dryF p r) :=
    Subtype.ext (ordTw_unary ..)
  rw [← e, F.K_zoom, aux, stamp_u]

theorem window_compl (h : Ticket (shapeZ D) i f r) :
    IsCompl (F.window D i f) (F.dec D (stamp i (aux r))) := by
  rw [← F.K_dry]
  change IsCompl (F.K D (unaryCut i (pinF f))) _
  have hh : Fits (shapeZ D - shape (0 : Cut (Fine p I)).val) := by simpa using h.fits
  have e : mass (pinF f).val + mass (dryF p r).val =
      (shapeZ D - shape (0 : Cut (Fine p I)).val).1 i := by
    rw [dryF, RefinesPole.mass_ordinary, show (dry r).val.width = r from mass_dry h.nn]
    simpa [pinF] using h.eq
  constructor
  · simpa using F.K_binary_disjoint hh i _ _ (apart_pinF f r) e
  · simp only [codisjoint_iff]
    simpa [F.K_zero] using F.K_binary_span i _ _ (apart_pinF f r) hh e

def projector (h : Ticket (shapeZ D) i f r) : End (F.V.obj D) :=
  Subobject.splitProj (F.window_compl h)

theorem projector_image (h : Ticket (shapeZ D) i f r) :
    imageSubobject (F.projector h) = F.window D i f :=
  Subobject.image_splitProj _

theorem projector_idem (h : Ticket (shapeZ D) i f r) :
    IsIdempotentElem (F.projector h) := Subobject.splitProj_idem _

/-! Distinct-axis commutation, including **across** readout modes. -/

theorem projector_square {E : Root I} (u : F.V.obj D ⟶ F.V.obj E)
    (decrease : ∀ x, ∃ v, F.down D x ≫ u = v ≫ F.down E x)
    (event : ∀ n B, (F.read D n).e B ≫ u = u ≫ (F.read E n).e B)
    (h : Ticket (shapeZ D) i f r) (k : Ticket (shapeZ E) i f r) :
    (F.projector h) ≫ u = u ≫ (F.projector k) := by
  refine (Subobject.comm_splitProj_iff (F.window_compl h)
    (F.window_compl k) u).mpr ⟨?_,?_⟩
  · exact F.sends_K u (fun x _ => decrease x) event
  · obtain ⟨v,hv⟩ := decrease (stamp i (aux r))
    rw [dec, ← Subobject.image_comp, hv]
    exact imageSubobject_comp_le _ _

theorem lower_projector (h : Ticket (shapeZ D) i f r) (x)
    (fit : Fits (shapeZ D - shapeZ x.val)) (hi : (shapeZ x.val).1 i = 0) :
    ∃ v, F.down D x ≫ (F.projector h) = v ≫ F.down D x := by
  have k : Ticket (shapeZ (D - x.val)) i f r := by
    rw [map_sub]
    exact ⟨fit, by simpa [hi] using h.eq, h.nn⟩
  refine ⟨_,(F.projector_square _ ?_ (fun _ => F.natural _) k h).symm⟩
  intro y
  have e : D - x.val - y.val ≤ D - y.val := by
    rw [sub_right_comm]
    exact sub_le_self _ x.property
  exact ⟨F.inc e,(F.inc_comp ..).trans (F.inc_comp ..).symm⟩

abbrev reset (rd : ∀ D n, Partition (F.V.obj D) (PhaseBlock p n)) : Screen p I C :=
  { F with read := rd }

theorem projector_commute (rd) [(F.reset rd).Valid]
    (h : Ticket (shapeZ D) i f r) (k : Ticket (shapeZ D) j g t)
    (hij : i ≠ j)
    (cross : ∀ l m B B', (F.read D l).e B ≫ (rd D m).e B' = (rd D m).e B' ≫ (F.read D l).e B) :
    Commute (F.projector h) ((F.reset rd).projector k) := by
  let G := F.reset rd
  have stable (q) (hd : Fits (shapeZ D - shape q.val)) (hi : (shape q.val).1 i = 0) :
      (G.K D q).push (F.projector h) ≤ G.K D q := by
    refine G.sends_K _ (fun x hx => F.lower_projector h x (hx.symm ▸ hd) (hx.symm ▸ hi))
      (fun m B' => (F.projector_square ((G.read D m).e B')
        ?_ (fun l B => cross l m B B') h h).symm)
    intro x
    exact ⟨_, (G.natural _ B').symm⟩
  have c := G.window_compl k
  refine (Subobject.comm_splitProj_iff c c (F.projector h)).mpr ⟨?_,?_⟩
  · rw [window]
    exact stable _ (by rw [shape_leaf]; exact k.left) (by simp [hij])
  · rw [← G.K_dry]
    exact stable _ (by rw [shape_dry p j k.nn]; exact k.right)
      (by rw [shape_dry p j k.nn]; exact bar_ne _ _ hij _)

end Screen
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
