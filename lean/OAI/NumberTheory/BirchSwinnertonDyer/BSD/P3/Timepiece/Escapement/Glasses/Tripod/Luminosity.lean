module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Tripod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.Ground

/-!
# Luminosity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Glasses

open P2 Absolute SharedCat
open scoped Cut
open Strand

namespace Tripod

variable {I : Type} {p : Nat.Primes}
variable (T₀ : Tripod I p)
variable {C : Type*} [Category* C] [Abelian C]
variable [Fintype I] [LinearOrder I]

open Grid QSlot RefinesPole
variable {X : Sh I (T I p) C} (y z : Live p)
variable (d : RefinedPole p) (r : Strand p)

theorem shift_iso (m : Pin p) {g g'} (h : g ≤ g')
    (u : Cut (T I p))
    (hu : UnitCut (QSlot X (T₀.stack (some m) r.mark)) u)
    (e : T₀.wt T₀.j g + u.val = T₀.wt T₀.j g') :
    IsIso (thread ((T₀.arena X y z).line d r) (Strand.j (Live.mono m h))) := by
  let rel := T₀.mono (le_refl d) (Strand.j (Live.mono m h)) (le_refl r)
  dsimp only [scene, mark, glint] at rel
  change IsIso (Folio.sends X rel).res
  rw [Folio.Sends.res_of_deg]
  apply (hu.map (sections I C)).map_iso
  change T₀.tw d g _ + _ = T₀.tw d g' _
  rw [tw, tw, add_right_comm, e]

omit [Fintype I] in
theorem wet_kill (m : Pin p) :
    Killed (QSlot X (T₀.stack (some m) r.mark)) (unaryCut T₀.j m) :=
  killed _ (T₀.mem_stack.mpr (.inr (.inl ⟨_, rfl, rfl⟩)))

omit [Fintype I] in
theorem crown (a b : Option (Pin p)) :
    ∃ c, Killed (QSlot X (T₀.stack a b))
      (unaryCut T₀.i (pinCut (RefinedPole p) (.finite p) c)) := by
  have k := killed X ((T₀.mem_stack (a := a) (b := b)).mpr (.inl rfl))
  refine ⟨⟨‖T₀.depth.val‖, norm_nonneg _⟩, k.mono (Twist.unary_mono _ ?_)⟩
  simpa only [stamp, pinCut, RefinedPole.ordinary_uniform,
    RefinedPole.ofDuration_le_ofDuration] using
    (le_abs_self _).trans (Duration.abs_le_const_norm T₀.depth.val)

section
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

theorem dry (D : Deck X) (x : Live p) (u : Pin p) (hp : apart u.val x.pin.val) :
    IsIso (thread ((T₀.arena X y z).line d r) (Strand.j (x.le_shift u))) :=
  T₀.shift_iso y z d r x.pin (g := x.g) (g' := (x.shift u).g) (x.le_shift u).up
    (unaryCut T₀.j u) (D.unit_apart hp (T₀.wet_kill _ _)) (by
      simp [wt, Live.shift, add_right_comm])

theorem isolate (D : Deck X) (v : Place ℚ) (b : Cut ℝ) (ne : v ≠ .finite p)
    {g g' : Glint p} (h : g ≤ g')
    (hp : Belfry.Bright v (g'.1 - g.1)) :
    IsIso (thread ((T₀.arena X y z).line d r)
      (Strand.j (Live.mono (pinCut (RefinedPole p) v b) h))) := by
  let m := pinCut (RefinedPole p) v b
  obtain ⟨c, hc⟩ := T₀.crown (X := X) (some m) r.mark
  have wet := T₀.wet_kill (X := X) r m
  refine T₀.shift_iso y z d r m h
    (unaryCut T₀.j ⟨_, sub_nonneg.mpr h.1⟩ + seamCut T₀.j T₀.i ⟨_, sub_nonneg.mpr h.2⟩)
    ((Belfry.Bright.unit D hp wet).add (D.unit_isolated T₀.ij.symm
      (Isolated.places T₀.ij.symm ne b c) wet hc _)) ?_
  simp [wt]; abel

end

/-! ## Leaves and pin order -/

open Belfry

def carriers (b : Option (Pin p)) : List I :=
  match b with
  | none => [T₀.i]
  | some _ => [T₀.k, T₀.i]

omit [LinearOrder I] [Fintype I] in
theorem free (b) : T₀.j ∉ T₀.carriers b := by
  cases b <;> simp [carriers, T₀.ij.symm, T₀.jk]

theorem rack (b) : Rack (T₀.carriers b) (T₀.stack none b) := by
  have n : Rack ([] : List I) ([] : List (Cut (T I p))) := ⟨by constructor, by simp⟩
  have i := n.add (i := T₀.i) (by simp) (stamp T₀.depth)
  cases b with
  | none => exact i
  | some v => exact i.add (i := T₀.k) (by simp [T₀.ik.symm]) v

omit [LinearOrder I] [Fintype I] in
theorem hole (v) : Hole (T₀.carriers (some v)) T₀.j :=
  ⟨T₀.free _, fun l h => by
    rcases T₀.all l with rfl | rfl | rfl
    · simp [carriers]
    · exact (h rfl).elim
    · simp [carriers]⟩

theorem null (g g' b) :
    (T₀.tw d g g').seam.NullOn ((T₀.carriers b).toFinsetᶜ : Finset I) := by
  have ne {u} (hu : u ∈ ((T₀.carriers b).toFinsetᶜ : Finset I)) : u ≠ T₀.i := by
    rintro rfl
    cases b <;> simp [carriers] at hu
  intro u hu v hv
  simp [tw, wt, SeamTuple.pair_apply, ne hu, ne hv]

omit [Fintype I] in
theorem reread_mem {b m c} :
    c ∈ Belfry.pin T₀.j m (T₀.stack none b) ↔ c ∈ T₀.stack (some m) b := by
  simp [Belfry.pin, mem_stack, or_left_comm]

abbrev lamp (X : Sh I (T I p) C) (y z : Live p) (d : RefinedPole p) (r : Strand p) :=
  (T₀.arena X y z).line d r

abbrev pins (r : Strand p) := T₀.stack none r.mark

abbrev deg (d : RefinedPole p) (r : Strand p) (g : Glint p) :=
  T₀.tw d g r.glint

variable (X)

/-- Reorder pins to put the moving one first (iso oriented towards the stack order). -/
def reread (m : Pin p) (g) :
    Sec X (T₀.deg d r g) (Belfry.pin T₀.j m (T₀.pins r)) ≅
    (T₀.lamp X y z d r).obj (live ⟨g, m⟩) where
  hom := post X _ fun _ => T₀.reread_mem.mp
  inv := post X _ fun _ => T₀.reread_mem.mpr
  hom_inv_id := (Folio.Sends.res_comp _ _).trans (Folio.Sends.res_self _)
  inv_hom_id := (Folio.Sends.res_comp _ _).trans (Folio.Sends.res_self _)

@[reassoc]
theorem turn_reread (m) {g g'} (h : g ≤ g') :
    turn X _ (T₀.tw_mono le_rfl h le_rfl) ≫ (T₀.reread X y z d r m g').hom =
    (T₀.reread X y z d r m g).hom ≫ thread _ (Strand.j (Live.mono m h)) :=
  (Folio.Sends.res_comp _ _).trans (Folio.Sends.res_comp _ _).symm

@[reassoc]
theorem pluck_reread (m : Pin p) (s : Loose p) :
    pluck X (T₀.deg d r s.val) (T₀.pins r) T₀.j m ≫
      (T₀.reread X y z d r m s.val).hom =
    thread (T₀.lamp X y z d r) (Strand.pin s m) :=
  Folio.Sends.res_comp _ _

variable {X} [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

section
variable [LengthInf C] {c : ℝ} (A : Eco X c)
include A

theorem tuned : Tuned X := Tuned.measured A.price A.sheaf

theorem light : Light (T₀.lamp X y z d r) where
  focus s m h := by
    have : IsIso (pluck X (T₀.deg d r s.val) (T₀.pins r) T₀.j m) :=
      pluck_iso A.price A.sheaf (T₀.rack _) (T₀.free _) ((T₀.tw_width ..).trans h)
        (T₀.null _ _ _ _)
    rw [← pluck_reread]
    exact inferInstanceAs (IsIso (pluck X (T₀.deg d r s.val) (T₀.pins r) T₀.j m ≫
      (T₀.reread X y z d r m s.val).hom))
  isolate := T₀.isolate y z d r (tuned A).deck
  dry := T₀.dry y z d r (tuned A).deck

end

theorem high_exact (D : Deck X) {x : Live p} (h : x.High) :
    ExactPair (thread (T₀.lamp X y z d r) (Strand.l (Live.tail_le h)))
      (thread _ (wake h)) := by
  have step : Step T₀.j x.pin (T₀.deg d r x.low) (T₀.deg d r x.g) :=
    eq_sub_iff_add_eq.mp (T₀.tw_sub ..).symm
  refine (step.exact_turn D (T₀.rack r.mark) (T₀.free _)).1.of_iso
    (Iso.refl _) (Iso.refl _) (T₀.reread X y z d r x.pin x.g) ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (T₀.pluck_reread X y z d r _ (Live.openAt h)).symm

end Tripod

/-! ## Resolution via line transfer -/

namespace Tripod

variable {I : Type} {p : Nat.Primes}
variable {T₀ : Tripod I p}
variable {C : Type*} [Category* C] [Abelian C]
variable [Fintype I] [LinearOrder I]
open Belfry Focus

variable {X : Sh I (T I p) C} {y z : Live p} {d : RefinedPole p} {r : Strand p}

variable (m : Focus y) (a : Light (T₀.lamp X y z d r))
variable (G : Set (Place ℚ))

/-- Loose parameters allowing a stock of gates. -/
abbrev Scan :=
  { s : Loose p // ∀ v ∈ G, m.Clear s v }

variable (H : Hole (T₀.carriers r.mark) T₀.j)

/-- A Belfry line for reading through G where possible. -/
def scan :
    Line X T₀.j G y.size (Scan m G) ((T₀.lamp X y z d r).obj (live y)) where
  vs := T₀.carriers r.mark
  ps := T₀.pins r
  rack := T₀.rack _
  hole := H
  d s := T₀.deg d r s.val.val
  ear s v := T₀.reread X y z d r (RefinesPole.pinCut (RefinedPole p) v y.size) s.val.val ≪≫
    lens (s.property _ v.property).1 a ⟨s.val.val, (s.property _ v.property).2⟩
  coax {s t} h v := by
    have k := T₀.tw_reflect _ _ h
    have k' : (⟨s.val.val, (s.property _ v.property).2⟩ : Clears v.val p) ≤
        ⟨t.val.val, (t.property _ v.property).2⟩ := k
    exact (T₀.turn_reread_assoc X y z d r _ k _).trans
      (congrArg (_ ≫ ·) (walk_lens (s.property _ v.property).1 a k'))

variable {G}

theorem scan_width (s : Scan m G) :
    (scan m a G H).width s = width s.val.val := T₀.tw_width ..

theorem scan_hear (s : Scan m G) (v : G) :
    (scan m a G H).hear s v = shine a (s.property _ v.property) :=
  T₀.pluck_reread_assoc X y z d r _ s.val _

open Filter RefinesPole

theorem varied (u : Place ℚ)
    (hu : ∀ v ∈ m.openG, v ≠ u) :
    (scan m a G H).Varied u := by
  intro s x nn
  rw [scan_width] at nn
  let f := ordinary (RefinedPole p) (x • Pole.atBase u)
  have mass : mass f = x := by simp [f]
  let s' : Loose p := ⟨(s.val.val.1 + f, s.val.val.2), by
    simpa [width, mass, add_right_comm] using nn⟩
  have clear (v) (hv : v ∈ G) : m.Clear s' v :=
    let k := s.property v hv
    ⟨k.1, k.2.add (Bright.fill (hu v k.1) x)⟩
  refine ⟨⟨s', clear⟩, ?_⟩
  change T₀.deg d r (s.val.val.1 + f, s.val.val.2) =
    T₀.deg d r s.val.val + Twist.unary T₀.j f
  simp [deg, tw, wt]
  abel

private theorem many (h : G ∈ cofinite) : G.Infinite := by
  intro f
  exact Filter.nonempty_of_mem (inter_mem h f.compl_mem_cofinite) |>.elim
    (fun _ k => k.2 k.1)

variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

include H in
theorem detects (A : Grid.Deck X) (pos : 0 < y.size.val) :
    m.Detects a := by
  intro s _ f g e
  let gates := {v | ∃ hv : m.Clear s v, f ≫ shine a hv = g ≫ shine a hv}
  have cof : gates ∈ cofinite := by
    filter_upwards [e, m.clear_cofinite s] with v e h
    exact ⟨h, e h⟩
  let t : Scan m gates := ⟨s, fun _ h => h.choose⟩
  refine (scan m a gates H).ext_hear A (many cof) pos (u := t) ?_
  intro v
  rw [scan_hear m a H t v]
  exact v.property.choose_spec

theorem plays (A : Tuned X) (s : Scan m G)
    (h : (scan m a G H).width s = y.size.val) (v w : G) :
    ∃ t : m.Test, (scan m a G H).play A h v w = play a t := by
  let L := scan m a G H
  let t : m.Test := ⟨s.val, (scan_width m a H s).symm.trans h, v, w,
    s.property _ v.property, s.property _ w.property⟩
  refine ⟨t, ?_⟩
  have := L.hear_iso A h v
  refine (cancel_epi (L.hear s v)).mp ?_
  rw [L.hear_play,
    scan_hear m a H s v, scan_hear m a H s w]
  exact (play_spec a t).symm

include H in
theorem fills (A : Tuned X) (pos : 0 < y.size.val) :
    m.Fills a := by
  intro θ hθ s
  let gates := {v | m.Clear s v}
  have cof : gates ∈ cofinite := m.clear_cofinite s
  let t : Scan m gates := ⟨s, fun _ h => h⟩
  let L := scan m a gates H
  obtain ⟨f, e⟩ := L.extend L A A (many cof) pos
    (varied m a H (.finite p) (fun _ h => h.1))
    (varied m a H arch (fun _ h => h.2.1))
    (by simp [arch]) (fun _ => rfl) (fun h => h) θ (fun u hu v w => by
      obtain ⟨test, eq⟩ := plays m a H A u hu v w
      rw [eq]; exact hθ test) t
  refine ⟨f, ?_⟩
  intro v hv
  exact (scan_hear m a H t ⟨v, hv⟩) ▸ e ⟨v, hv⟩

include H in
theorem resolved (A : Tuned X) (pos : 0 < y.size.val) : m.Resolved a where
  high := ⟨a.epi, fun h => T₀.high_exact y z d r A.deck h⟩
  detects := detects m a H A.deck pos
  fills := fills m a H A pos

variable (T₀ y z)

/-- A positive leaf pin mass suffices to illuminate the diagram on that side. -/
theorem luminous [LengthInf C] {c : ℝ} (A : Eco X c) (pos : 0 < y.size.val) :
    (T₀.arena X y z).Luminous where
  light d r := T₀.light y z d r A
  resolves d := resolved _ (T₀.light y z d (live z) A) (T₀.hole _) (tuned A) pos

end Tripod

end BSD.P3.Timepiece.Escapement.Glasses

end OAI.NumberTheory.BirchSwinnertonDyer
