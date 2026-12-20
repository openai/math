module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Faces
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Coeff

/-!
# Coefficient hardware

Given public summary and a bank-sized guess, generate a
sign plus query packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

-- Large nested data types
set_option synthInstance.maxSize 2048

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)
variable [PairAPI]

@[oom_inline] abbrev Part := Finish f.b f.w (Relay c)
@[oom_inline] abbrev End := Finish f.b f.w (Fin (slots c))

section Stage
variable {b : ℕ}

/-- Sign includes legality, face factors and move tests. Relay calls for links. -/
@[wire_rule] def stage (u : LinkTags f) (k : g.Charts f b)
    (y : g.Rolls f) (legal : Prop)
    (face : g.Vertex → Slot f → SignType) (r : Receipts f) : Part f :=
  (check legal * (∏ v, ∏ s, face v s) * check (g.movesOK f k y),
   g.relay f u k y r)

variable (σ : Perm f) (K : g.Keys f b) (Y : g.Rolls f)

lemma stage_weight {D : Type} (l : g.Layer f D b) (z : l.Assign)
    (face : g.Vertex → Slot f → SignType)
    (h : ∀ v i, face v (g.place f σ v.1 i) =
      signet g.market (l.r i) (l.F i) v (K i) (z i) (Y i))
    (r : Receipts f) :
    weight (g.stage f (g.tags f σ) (g.chart f σ K) (g.paint f σ Y)
        (l.Legal K) face r) =
      if r = g.receipts f σ K Y then (l.panel z K Y : ℚ) else 0 := by
  have all_v (v : g.Vertex) : (∏ s, face v s) = _ :=
    (Equiv.prod_comp (g.place f σ v.1) (face v)).symm.trans
      (Finset.prod_congr rfl (fun i _ => h v i))
  rw [stage, weight_eq, g.pass_relay, g.moves_frames]
  simp only [all_v]
  by_cases e : r = g.receipts f σ K Y
  · rw [ite_eq_left e, and_iff_right e, Layer.panel, ← SignType.coe_mul]
  · simp [check, e]

end Stage

/-- Enforce score-test auth and put backbone call q first. -/
@[wire_rule] def dock (auth : Prop) (q : Query f.b f.w)
    (o i : Part f) : End f :=
  (check auth * (o.1 * i.1),
   widen (concat (fun _ : Unit => q) (concat o.2 i.2)))

section Dock

omit [PairAPI]
variable (auth : Prop) (q : Query f.b f.w) (o i : Part f)

lemma dock_weight :
    weight (dock f auth q o i) =
      if auth ∧ Good q then weight o * weight i else 0 := by
  rcases o with ⟨s, a⟩
  rcases i with ⟨t, b⟩
  rw [dock, weight_eq, pass_widen _ (by oom), pass_concat, pass_unit, pass_concat,
    ← check_pair, ← check_pair, weight_eq, weight_eq]
  simp only [SignType.coe_mul]
  by_cases h : auth <;> by_cases j : Good q <;> simp [h, j, check]
  ring

lemma dock_visits (call : Call f.b f.w) :
    visits (dock f auth (some call) o i) = 1 + (uses o.2 + uses i.2) := by
  change uses _ = _
  dsimp only [dock]
  rw [uses_widen _ (by oom), uses_concat, uses_unit, uses_concat]

end Dock

@[oom_inline] abbrev Witness := g.Passport f × Receipts f × Receipts f

@[oom_inline] abbrev Guess :=
  g.Book₁ f × g.Book₂ f × g.Rolls f × g.Rolls f × g.Witness f

def drive (s : BoxScore f) (x : g.Input f) (K : g.Book₁ f) (H : g.Book₂ f)
    (y z : g.Rolls f) (w : g.Witness f) : End f :=
  let q := g.backbone f x K H w.1
  let d := g.hist f K H w.1
  let k := g.firstKey f d
  let h := g.secondKey f d
  let u := g.addr f d
  let ps := g.pockets f x K w.1
  let o := g.stage f u k y (g.Valid₁ f K)
    (fun v i => g.face₁ f v x ps k y i) w.2.1
  let i := g.stage f u h z (g.Valid₂ f K H)
    (fun v j => g.face₂ f v x k h y z j) w.2.2
  dock f (s = g.score f K H) q o i

def run : BoxScore f × g.Input f × g.Guess f → End f :=
  fun p =>
    let t := p.2.2
    g.drive f p.1 p.2.1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

theorem gates : Gates (g.run f) (boxCost f) := by
  unfold run drive
  wire
  oom

omit [PairAPI] in
lemma small : width (g.Guess f) ≤ boxGuess f := by oom

variable (s : BoxScore f) (x : g.Input f) (π : Perm f)
variable (K : g.Book₁ f) (H : g.Book₂ f)

lemma authorize (y z) (w : g.Witness f)
    (nz : weight (g.drive f s x K H y z w) ≠ 0) :
    s = g.score f K H ∧ Good (g.backbone f x K H w.1) := by
  simp only [drive, dock_weight] at nz
  exact (ite_ne_right_iff.mp nz).1

lemma authorized_perm (r) (ok : Good (g.backbone f x K H r)) :
    Function.Bijective x.1.dst := by
  simp only [backbone, good_letter] at ok
  exact ok.1

variable (Y Z : g.Rolls f)

local notation "σ" => g.step f π K
local notation "pass" => g.passport f K H π
local notation "machine" => g.drive f s x K H (g.paint f σ Y) (g.paint f σ Z)

/-- Forced witness given books and supply variables, on permutation tags. -/
def ticket : g.Witness f :=
  (pass, g.receipts f σ K Y, g.receipts f σ H Z)

lemma accepted (m : g.Matches f x π) (r t : Receipts f) :
    weight (g.drive f (g.score f K H) x K H (g.paint f σ Y) (g.paint f σ Z) (pass, r, t)) =
    if r = g.receipts f σ K Y ∧ t = g.receipts f σ H Z
    then (g.ink f x π K H Y Z : ℚ)
    else 0 := by
  simp only [drive, dock_weight, g.backbone_iff _ _ _ _ _ m,
    history, addr_record, firstKey_record, secondKey_record, and_self, ↓reduceIte]
  rw [show g.Valid₁ f K = (g.outer f).Legal K from rfl,
      show g.Valid₂ f K H = (g.inner f K).Legal H from rfl,
      stage_weight g f σ K Y _ (g.pins₁ f x π),
      stage_weight g f σ H Z _ (g.pins₂ f x π K Y)]
  · simp [ink, ite_mul, mul_ite, ← ite_and, and_comm]
  · exact fun v i => g.face₂_place f v x π K H Y Z i
  · exact fun v i => g.face₁_place f v x π K H Y i

lemma machine_weight (m : g.Matches f x π) (w : g.Witness f) :
    weight (machine w) =
    if s = g.score f K H ∧ w = g.ticket f π K H Y Z then
      (g.ink f x π K H Y Z : ℚ) else 0 := by
  rcases w with ⟨p, r, t⟩
  simp only [ticket, Prod.mk.injEq, ← and_assoc]
  by_cases h : s = g.score f K H ∧ p = pass
  · rcases h with ⟨rfl, rfl⟩
    simpa using g.accepted f x π K H Y Z m r t
  · simp only [h, false_and, ↓reduceIte]
    by_contra nz
    obtain ⟨e, ok⟩ := g.authorize _ _ _ _ _ _ _ _ nz
    exact h ⟨e, (g.backbone_iff _ _ _ _ _ m _).mp ok⟩

/-- Calls: 1 plus two relays, under correct metadata. -/
lemma machine_visits (r t) :
    visits (machine (pass, r, t)) ≤ (g.score f K H).room.val := by
  simp only [drive, history, firstKey_record, secondKey_record, addr_record, backbone,
    letter, dock_visits, stage]
  have u₁ := g.uses_relay f σ K Y r
  have u₂ := g.uses_relay f σ H Z t
  have eq : g.transport f K H =
      (∑ t, ∑ i, g.traffic (K i) t) + (∑ t, ∑ i, g.traffic (H i) t) := by
    simp only [transport, flow, Finset.sum_add_distrib]
  have pos : 0 < f.hop := by oom
  change _ ≤ 32 + g.transport f K H / f.hop
  rw [← Nat.mul_add_div pos]
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [mul_comm, mul_add, mul_one, mul_add, eq]
  omega

/-- Can bijectively rearrange supply variables into slot coordinates
once the books (and tags) are fixed. -/
lemma trace_sum (m : g.Matches f x π) :
    ∑ y, ∑ z, ∑ w, weight (g.drive f s x K H y z w) =
      if s = g.score f K H then g.raw f x π K H else 0 := by
  rw [← Equiv.sum_comp (g.paint f σ)]
  conv =>
    lhs; arg 2; intro
    rw [← Equiv.sum_comp (g.paint f σ)]
  simp only [g.machine_weight _ _ _ _ _ _ _ _ m]
  split
  · simp [*, raw]
  · simp [*]

lemma spec :
    g.coeff f s x = ∑ u : g.Guess f, weight (g.run f (s, x, u)) := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨j, m⟩ := g.has_perm f x h
    rw [g.coeff_matches _ _ _ m, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fintype.sum_prod_type (α₁ := g.Rolls f), run,
      g.trace_sum f s x j k b m]
  · rw [g.coeff_bad _ _ h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨k, b, y, z, w⟩ -
    by_contra nz
    exact h (g.authorized_perm _ _ _ _ _ (g.authorize f s x k b y z w nz).2)

lemma visited (u : g.Guess f) (nz : weight (g.run f (s, x, u)) ≠ 0) :
    visits (g.run f (s, x, u)) ≤ s.room.val := by
  rcases u with ⟨k, b, y, z, p, r, t⟩
  obtain ⟨e, h⟩ := g.authorize f s x k b y z (p, r, t) nz
  obtain ⟨j, m⟩ := g.has_perm f x (g.authorized_perm f x k b p h)
  have eq := (g.backbone_iff _ _ _ _ _ m p).mp h
  subst p s
  obtain ⟨y, rfl⟩ := (g.paint f (g.step f j k)).surjective y
  obtain ⟨z, rfl⟩ := (g.paint f (g.step f j k)).surjective z
  exact g.machine_visits ..

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
