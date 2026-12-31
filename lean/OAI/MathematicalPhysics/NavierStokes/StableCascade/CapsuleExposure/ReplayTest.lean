module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Ignite
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Private
public import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed

/-!
# Private replay by proxy discrepancy tests

Paper IV §GM and §GS. For the interface see `Private`, `Medley`.
The test is a maximum (`colMax`) of echo discrepancies, over
times owned by a bank sheet.

* Use exact owner matching at representatives (same commands
  where the badges say the emission could see differences)
  to show sheet locality.
* Test passes for the actual play (`echo_at` from `Ignite`).
* If we change that bank's input and all these tests still
  pass, we replay with exactly the original proxy (`of_echo`).

These are *exact* tests at model level, include the derivative,
and are nearly-internal over the eligible menus.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol
open Packet LocalizedVorticity.SDK MemoryGeometry Cabin
open scoped FastVector Arrow.RawVS RawVS
open Studio (current)
open Grimoire (desk)
open Crew (Clerk)
open Booth (picked)

/-! ## Labels surviving at a given badge -/

abbrev Book.office (b : Book) : Clerk b.hall :=
  ⟨b.crew, by cases b <;> decide⟩

namespace PrivateTest

variable [Width] {a : Phase} {i : ℕ}

abbrev Stamp := Ultra fun i => Forge.Badge (Width.table i)

def stamp (c : Clerk a) (j : Ultra (Idx c)) : Stamp :=
  Ultra.map (fun _ k => Forge.keyBadge ⟨c, k⟩) j

def badge (b : Book) (r : Sheet) : Stamp :=
  Ultra.map (fun _ => Forge.Badge.sheet b.bank) r

lemma on_badge (b : Book) (j : Ultra (Idx b.crew)) :
    stamp b.office j = badge b (sheet j) := by
  obtain ⟨J, hj⟩ := exists_represents j
  exact (Ultra.represents_map (fun _ k => Forge.keyBadge ⟨b.office, k⟩) hj).eq
    (Ultra.represents_map (fun _ => Forge.Badge.sheet b.bank) (represents_sheet hj))

private lemma raw_bank (p : Phase) (q : (Width.table i).Tag) {r}
    (h : Forge.badge q = .sheet p r) : q.1 = .bank p := by
  obtain ⟨k, j⟩ := q
  cases k
  case data => cases j <;> contradiction
  case bank => cases j; cases h; rfl
  all_goals contradiction

lemma office_of (b : Book) {c : Clerk b.hall} {j r}
    (h : stamp c j = badge b r) : c = b.office := by
  obtain ⟨J, rfl⟩ := exists_represents j
  obtain ⟨R, rfl⟩ := exists_represents r
  simp only [stamp, badge, Ultra.map_mk, Ultra.mk_eq_mk] at h
  obtain ⟨i, hi⟩ := h.exists
  exact Subtype.ext (raw_bank _ (Dim.keyTag ⟨c, J i⟩) hi)

lemma badge_injective (b : Book) : Injective (badge b) := by
  intro r s h
  obtain ⟨R, rfl⟩ := exists_represents r
  obtain ⟨S, rfl⟩ := exists_represents s
  simpa only [badge, Ultra.map_mk, Ultra.mk_eq_mk,
    Forge.Badge.sheet.injEq, true_and] using h

variable [Scale]

/-- Agreement on commands readable for this badge. -/
def Match (a : Phase) (m : Stamp) (x y : (Cup a).X) :=
  ∀ (c : Clerk a) (j), stamp c j = m → cget (picked a c x) j = cget (picked a c y) j

lemma mix {w x y} (e : Match a w x y) {W X} (hw : Represents W w) (hx : Represents X x) :
    ∃ Y, Represents Y y ∧ ∀ i, Forge.Share (Booth.shout i a (X i)) (Booth.shout i a (Y i)) (W i) := by
  obtain ⟨Z, hz⟩ := exists_represents y
  let q (i) (j : Commands i a) :=
    if Forge.keyBadge j = W i then Booth.word i a (X i) j else Booth.word i a (Z i) j
  refine ⟨fun i => pack i a (q i), pack_represents
    (fun c => ColArray.represents_iff.mpr fun j => ?_), ?_⟩
  · by_cases h : Ev i, Forge.keyBadge ⟨c, j i⟩ = W i
    · have k : stamp c (Ultra.mk j) = w := (Ultra.mk_eq_mk.mpr h).trans hw
      rw [← e c _ k]
      exact ((word_represents hx c).cget (Ultra.represents_mk j)).congr
        (h.mono fun i hi => (ite_eq_left hi).symm)
    · exact ((word_represents hz c).cget (Ultra.represents_mk j)).congr
        ((holds_not.mpr h).mono fun i hi => (ite_eq_right hi).symm)
  · intro i j h
    rw [Booth.shout, Booth.shout, word_pack]
    exact congrArg _ (ite_eq_left h).symm

abbrev strand (c : Clerk a) (x : Dot (Cup a).X) : Dot (Qty c).X :=
  (picked a c x.val, picked a c x.vel)

lemma strand_beam (c : Clerk a) (x : Dot (Cup a).X) (t) :
    picked a c (beam x t) = beam (strand c x) t := by cases c using clerks <;> rfl

lemma strand_take (b : Book) (x) : strand b.office x = b.take x := by cases b <;> rfl

lemma take_pour (b : Book) (x β) : b.take (b.pour x β) = β := by cases b <;> rfl

lemma strand_pour (b : Book) (x β) {c} (h : c ≠ b.office) :
    strand c (b.pour x β) = strand c x := by
  obtain ⟨k, g⟩ := c
  cases k
  case bank p => cases p <;> cases b <;> first | rfl | exact (h rfl).elim
  all_goals cases b <;> rfl

/-- If two bank inputs agree on sheet r, then match through the pencil. -/
lemma tagged (b : Book) {x y : Dot (Cup b.hall).X} {r}
    (h : ∀ j, sheet j = r →
      cget (b.take x).val j = cget (b.take y).val j ∧
      cget (b.take x).vel j = cget (b.take y).vel j) (t) :
    Match b.hall (badge b r) (beam x t) (beam y t) := by
  intro c j e
  obtain rfl := office_of b e
  rw [on_badge] at e
  obtain ⟨v, u⟩ := h j (badge_injective b e)
  rw [strand_beam, strand_beam, strand_take, strand_take]
  simp only [beam, cget_add, cget_smul, v, u]

lemma outsider (b : Book) {m} (h : ∀ r, m ≠ badge b r) (x β t) :
    Match b.hall m (beam (b.pour x β) t) (beam x t) := by
  intro c j e
  have ne : c ≠ b.office := by
    rintro rfl
    exact h _ (e.symm.trans (on_badge b j))
  rw [strand_beam, strand_beam, strand_pour b _ _ ne]

variable [Grimoire]

def owner (a : Phase) : Hyper ℝ → Stamp :=
  Quotient.map (fun t i => ((desk i).forge a).owner (t i))
    (fun _ _ h => Filter.Eventually.mono h fun _ => congrArg _)

omit [Scale] in
lemma owns_iff (b : Book) {r R} (hr : Represents R r) {t : Hyper ℝ} {T} (ht : Represents T t) :
    owner b.hall t = badge b r ↔
      Ev i, ((desk i).forge b.hall).owner (T i) = .sheet b.bank (R i) := by
  obtain rfl := hr
  obtain rfl := ht
  exact Ultra.mk_eq_mk

/-! ## Discrepancy at fixed sheet -/

variable [p : Params]

abbrev tap (y : Dot Fax.X) (t : Hyper ℝ) :=
  (SmTime.trace y.val t, SmTime.trace y.vel t)

omit [Width] [Grimoire] in
lemma tap_ext {x y} (h : ∀ t, tap x t = tap y t) : x = y := by
  exact Prod.ext (SmTime.trace_ext fun t => congrArg Prod.fst (h t))
    (SmTime.trace_ext fun t => congrArg Prod.snd (h t))

open Classical in
/-- Discrepancy of the proxy and its velocity,
restricted to times owned by this sheet. -/
def discrepancy (b : Book) (r : Sheet) (x y : Dot Fax.X) (t : Hyper ℝ) : 𝓡 :=
  if owner b.hall t = badge b r then cmag (tap x t - tap y t) else 0

def price (b : Book) (r : Sheet) (x y : Dot Fax.X) : 𝓡 :=
  colMax univ (discrepancy b r x y)

lemma discrepancy_ni (b : Book) :
    NearlyInternal (fun z : (Sheet × Dot Fax.X × Dot Fax.X) × Hyper ℝ =>
      discrepancy b z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  refine ⟨fun i ((r, x, y), t) =>
    if ((desk i).forge b.hall).owner t = .sheet b.bank r then
      ‖(x.1 t, x.2 t) - (y.1 t, y.2 t)‖ else 0, ?_⟩
  intro u z _ h
  dsimp only [discrepancy]
  have e := owns_iff b h.fst.fst h.snd
  have x := h.fst.snd.fst
  have y := h.fst.snd.snd
  split
  next g =>
    have X := (SmTime.trace_at x.fst h.snd).prod (SmTime.trace_at x.snd h.snd)
    have Y := (SmTime.trace_at y.fst h.snd).prod (SmTime.trace_at y.snd h.snd)
    exact (X.sub Y).cmag.congr ((e.mp g).mono fun _ hi => (ite_eq_left hi).symm)
  next g =>
    exact Represents.zero.congr ((holds_not.mpr (mt e.mpr g)).mono fun _ hi => (ite_eq_right hi).symm)

lemma price_ni (b : Book) :
    NearlyInternal (fun z : Sheet × Dot Fax.X × Dot Fax.X => price b z.1 z.2.1 z.2.2) :=
  (without_expected_type Hyper.kSet_univ.ni_colMax univ_nonempty
    ((discrepancy_ni b).mono (subset_univ _)))

lemma price_zero (b r x y) :
    price b r x y = 0 ↔ ∀ t, owner b.hall t = badge b r → tap x t = tap y t := by
  have ni : NearlyInternal (discrepancy b r x y) :=
    (discrepancy_ni b).after ((NearlyInternalOn.const (r, x, y)).prod NearlyInternalOn.id)
  have k : IsGreatest (range (discrepancy b r x y)) (price b r x y) := by
    rw [← image_univ]
    exact Hyper.kSet_univ.colMax_spec univ_nonempty ni
  constructor
  · intro h t e
    have d := k.2 (mem_range_self t)
    rw [h, discrepancy, ite_eq_left e] at d
    exact sub_eq_zero.mp (cmag_eq_zero.mp (le_antisymm d (cmag_nonneg _)))
  · intro h
    obtain ⟨t, g⟩ := k.1
    rw [← g, discrepancy]
    split
    · exact cmag_eq_zero.mpr (sub_eq_zero.mpr (h _ ‹_›))
    · rfl

lemma price_same {b r x y z}
    (h : ∀ t, owner b.hall t = badge b r → tap x t = tap y t) :
    price b r x z = price b r y z := by
  apply congrArg (colMax univ)
  funext t
  unfold discrepancy
  split
  · rw [h t ‹_›]
  · rfl

/-! ## Pour into an independent trial -/

section
omit [Grimoire]

abbrev white (k) := tint k (blank k)

def stock : (a : Phase) → Dot (Cup a).X
  | .early => ((white _, white _), 0)
  | .late => ((white _, white _, white _), 0)

/-- Test a single bank in an otherwise blank menu. -/
def sample (b : Book) (β) := b.pour (stock b.hall) β

lemma primed_pour (b : Book) {s t} {α : Dot (Cup b.hall).X} {β : Dot (Qty b.crew).X}
    (h : Primed b.hall t α.val) (g : TrueColor b.crew s β.val) :
    Primed b.hall (b.retag t s) (b.pour α β).val := by
  cases b
  · exact ⟨g, h.2⟩
  · exact ⟨h.1, g, h.2.2⟩
  · exact ⟨g, h.2⟩

lemma color_take (b : Book) {t} {α : Dot (Cup b.hall).X} (h : Primed b.hall t α.val) :
    ∃ s, TrueColor b.crew s (b.take α).val := by
  cases b
  · exact ⟨_, h.1⟩
  · exact ⟨_, h.2.1⟩
  · exact ⟨_, h.1⟩

lemma stock_primed (a) : ∃ t, Primed a t (stock a).val := by
  cases a
  · exact ⟨(_, _, _), .tint .., .tint .., .tint ..⟩
  · exact ⟨(_, _), .tint .., .tint ..⟩

omit p in
lemma sample_ni (b : Book) : NearlyInternal (sample b) := by
  cases b <;> unfold sample Book.pour Dot.pair <;> fun_prop

end

/-! ## Locality in the open run -/

open Opera

variable [Rental] [Roster] [Fleet]

abbrev report (a) (w : Dot (Weather a).X) (f : Dot Fax.X) (α : Dot (Cup a).X) :=
  (echo a).run ⦗w, f, α⦘

/-- The private tests of this solution. -/
@[implicit_reducible] def tests : Private where
  test b w f β r := price b r (report b.hall w f (sample b β)) f

open Booth in
private lemma echo_raw (f : Floor i) {w x y z}
    (h : WeatherPoint i a w) (k : ProxyOK i a (tape i z))
    (hx : Forge.Ready (shout i a x)) (hy : Forge.Ready (shout i a y)) {t}
    (e : Forge.Share (shout i a x) (shout i a y) (((desk i).forge a).owner t)) :
    Booth.echo i a (w, z, x) t = Booth.echo i a (w, z, y) t := by
  have l := (f.license.forge a).locality (h.suit.pass f.license k.proxy) hx hy
  exact (h.emit f k.coil hx).dispatch.equal f (h.emit f k.coil hy).dispatch (fun _ => l.emissions t e)

variable [Funding]

lemma echo_equal {w f x y} (h : echoOk a (w, f, x)) (g : echoOk a (w, f, y)) {t}
    (e : Match a (owner a t) x y) :
    SmTime.trace ((echo a).out (w, f, x)) t = SmTime.trace ((echo a).out (w, f, y)) t := by
  obtain ⟨T, rfl⟩ := exists_represents t
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨W, hw⟩ := exists_represents w
  obtain ⟨F, hf⟩ := exists_represents f
  obtain ⟨Y, hy, d⟩ := mix e (Ultra.represents_mk (fun i => ((desk i).forge a).owner (T i))) hx
  have rx := SmTime.trace_represents_iff.mp ((echo_quote a).rep h (hw.prod (hf.prod hx))) T
  have ry := SmTime.trace_represents_iff.mp ((echo_quote a).rep g (hw.prod (hf.prod hy))) T
  obtain ⟨_, l⟩ := h.2.2
  obtain ⟨_, r⟩ := g.2.2
  refine (rx.congr ?_).eq ry
  filter_upwards [Funding.floor, weatherPoint_ev h.1 hw, proxyOK_ev a h.2.1 hf,
    shout_paid l hx, shout_paid r hy] with i p k c j m
  exact echo_raw p k c ⟨_, j⟩ ⟨_, m⟩ (d i)

section

variable {w : Dot (Weather a).X} {f : Dot Fax.X} {x y : Dot (Cup a).X}

abbrev Open (a) (w : Dot (Weather a).X) (f : Dot Fax.X) (α : Dot (Cup a).X) :=
  (echo a).Ok ⦗w, f, α⦘.val

lemma tapped (h : Open a w f x) (g : Open a w f y) {t}
    (e : ∀ z, Match a (owner a t) (beam x z) (beam y z)) :
    tap (report a w f x) t = tap (report a w f y) t := by
  let s := echo_stable a
  let L := (MCad.eval t).comp (show Fax.X →L[𝓡] _ from SmTime.trace)
  apply ((s.shoots ⟨h, rfl⟩).clm L).eq ((s.shoots ⟨g, rfl⟩).clm L)
  filter_upwards [s.near h, s.near g] with z h' g'
  exact echo_equal (w := beam w z) (f := beam f z) h' g' (e z)

end

/-! ## Test guarantees -/

attribute [local instance] tests
open Private

variable {b : Book} {w : Dot (Weather b.hall).X} {f : Dot Fax.X}
  {x y : Dot (Cup b.hall).X} {β γ : Dot (Qty b.crew).X}

lemma price_local (h : Open b.hall w f x) (g : Open b.hall w f y) {r}
    (e : ∀ j, sheet j = r →
      cget (b.take x).val j = cget (b.take y).val j ∧
      cget (b.take x).vel j = cget (b.take y).vel j) :
    price b r (report b.hall w f x) f = price b r (report b.hall w f y) f :=
  price_same fun _ t => tapped h g (fun _ => by rw [t]; exact tagged b e _)

omit [Funding] in
lemma sample_open (h : b.Clear w f β) : Open b.hall w f (sample b β) := by
  obtain ⟨_, g⟩ := stock_primed b.hall
  obtain ⟨_, s⟩ := h.color
  exact ⟨h.mute, h.faint, _, primed_pour b g s⟩

lemma locality (h : b.Clear w f β) (g : b.Clear w f γ) {r}
    (e : ∀ j, sheet j = r →
      cget β.val j = cget γ.val j ∧ cget β.vel j = cget γ.vel j) :
    test b w f β r = test b w f γ r :=
  price_local (sample_open h) (sample_open g) (by simpa only [sample, take_pour])

lemma test_take (h : Open b.hall w f x) (r) :
    test b w f (b.take x) r = price b r (report b.hall w f x) f := by
  obtain ⟨_, k⟩ := h.2.2
  exact price_local (sample_open ⟨h.1, h.2.1, color_take b k⟩) h (by simp [sample, take_pour])

lemma zero {t} (h : (flash b.hall t).At ⦗w, x⦘ f) (r) :
    test b w f (b.take x) r = 0 := by
  obtain ⟨ok, e⟩ := echo_at h
  change Open b.hall w f x at ok
  change report b.hall w f x = f at e
  rw [test_take ok, e, price_zero]
  exact fun _ _ => rfl

lemma replay {t} {s : Setting b.bank}
    (h : (flash b.hall t).At ⦗w, x⦘ f) (g : TrueColor b.crew s β.val)
    (passed : ∀ r, test b w f β r = 0) :
    (flash b.hall (b.retag t s)).At ⦗w, b.pour x β⦘ f := by
  obtain ⟨ok, e⟩ := echo_at h
  change Open b.hall w f x at ok
  change report b.hall w f x = f at e
  have p := primed_pour b (α := x) h.ok.2 g
  have o : Open b.hall w f (b.pour x β) := ⟨ok.1, ok.2.1, _, p⟩
  refine of_echo ⟨ok.1, p⟩ ⟨o, ?_⟩
  change report b.hall w f (b.pour x β) = f
  apply tap_ext
  intro u
  by_cases owns : ∃ r, owner b.hall u = badge b r
  · obtain ⟨r, m⟩ := owns
    apply (price_zero b r _ _).mp _ u m
    rw [← test_take o, take_pour]
    exact passed r
  · exact (tapped o ok (outsider b (not_exists.mp owns) x β)).trans (by rw [e])

lemma ni (b : Book) :
    NearlyInternalOn (fun z : Dot (Weather b.hall).X × Dot Fax.X × Dot (Qty b.crew).X × Sheet =>
      test b z.1 z.2.1 z.2.2.1 z.2.2.2)
      { z | b.Clear z.1 z.2.1 z.2.2.1 } := by
  obtain ⟨_, s⟩ := echo_stable b.hall
  have pack : NearlyInternalOn
    (fun z : Dot (Weather b.hall).X × Dot Fax.X × Dot (Qty b.crew).X × Sheet =>
      ⦗z.1, z.2.1, sample b z.2.2.1⦘) { z | b.Clear z.1 z.2.1 z.2.2.1 } := by
    have := sample_ni b
    unfold Dot.pair
    fun_prop
  have run := s.ni_run.comp pack (fun _ => sample_open)
  exact (without_expected_type (price_ni b).after
    (NearlyInternalOn.id.snd.snd.snd.prod (run.prod NearlyInternalOn.id.snd.fst)))

end PrivateTest
end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
