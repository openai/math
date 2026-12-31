module

public import OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof.Guard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Flare
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Uniform tests by common deletion; stage sharpness
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof

open ArithmeticIntersections FundamentalCurve _root_.Filter
open scoped Ac

section Hearing
variable {B : Base} [B.Valid] {T : Tower B} {q : LieQuotient T.K}

@[expose] public def ear (X Y : Deck q) (f : Pole T.K × Pole T.K) :=
  X.box Y f.1 0 ⊔ X.box Y 0 f.2

@[expose] public def tuned (q : LieQuotient T.K) (F : Profile T.K) (f : Pole T.K × Pole T.K) :=
  Reads F f.1 f.2 ∧ Pole.Valid q f.1 ∧ Pole.Valid q f.2

variable (T) in
/-- Detection at one stage. -/
@[expose] public def Hearing : Prop :=
  ∀ {q : LieQuotient T.K} (X Y : Deck q), 0 ≤ X.w → 0 ≤ Y.w →
    ∀ {F}, GentleAt q F →
      (∀ f, tuned q F f → X.J Y F ≤ ear X Y f) ∧
      ∀ ε > 0, ∃ s : Finset (Pole T.K × Pole T.K),
        (∀ f ∈ s, tuned q F f) ∧ gap (s.inf (ear X Y)) (X.J Y F) ≤ ε

end Hearing

private lemma linked_inf {A B : Type*} [Lattice A] [Lattice B] [Ranked A] [Ranked B]
    [OrderTop A] [OrderTop B] {L : Link A B} {a : A}
    (h : L.rel a ⊤) {I : Type*} (s : Finset I)
    (f : I → A) (g : I → B) (k : ∀ i ∈ s, L.rel (f i) (g i)) :
    L.rel (a ⊓ s.inf f) (s.inf g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_left_comm]
    exact (k i (Finset.mem_insert_self ..)).inf (ih fun j hj ↦ k j (Finset.mem_insert_of_mem hj))

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [HaveContactGuard] [PriorAPI]
  {R : Rates T.K} (τ : TicketBook R)

include τ in
private lemma uniform_tests (hears : Hearing T) {F : Profile T.K} (hf : Gentle F)
    {u v ε : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 < ε) :
    ∃ s : Finset (Pole T.K × Pole T.K), (∀ f ∈ s, Reads F f.1 f.2) ∧
      ∀ᶠ q : LieQuotient T.K in atTop, ∀ X Y : Deck q, X.w = u → Y.w = v →
        gap (s.inf (ear X Y)) (X.J Y F) ≤ ε := by
  by_cases h : ∃ q : LieQuotient T.K, GentleAt q F ∧ Nonempty (Deck q)
  swap
  · exact ⟨∅, by simp, hf.eventually.mono fun q hq X ↦ (h ⟨q, hq, ⟨X⟩⟩).elim⟩
  obtain ⟨r, hr, ⟨w⟩⟩ := h
  let x := w.resize u
  let y := w.resize v
  obtain ⟨s, hs, he'⟩ := (hears x y hu hv hr).2 ε he
  refine ⟨s, fun _ ha ↦ (hs _ ha).1, ?_⟩
  filter_upwards [eventually_ge_atTop r] with q h X Y hx hy
  have ux : 0 ≤ X.w := hx.symm ▸ hu
  have vy : 0 ≤ Y.w := hy.symm ▸ hv
  obtain ⟨g⟩ := τ.toTransitLaw.delete x y (X.lower h) (Y.lower h) .zero .zero
    (by rw [Deck.free_zero, Deck.lower_w, hx]; rfl)
    (by rw [Deck.free_zero, Deck.lower_w, hy]; rfl) ux vy
  have j {G} (hg : GentleAt r G) : g.L.rel (x.J y G) (X.J Y G) := by
    have l := g.only hg
    rwa [x.Z_master y hu hv, X.lower_J Y ux vy h hg.onLevel hg.continuous] at l
  have top : g.L.rel ⊤ ⊤ := by
    have l := j (GentleAt.zero r)
    rwa [x.J_zero y hu hv, X.J_zero Y ux vy] at l
  have box {a b} (ha : Pole.Valid r a) (hb : Pole.Valid r b) :
      g.L.rel (x.box y a b) (X.box Y a b) := by
    have l := g.box ha hb
    rw [zero_add, zero_add] at l
    unfold Deck.box at l
    rw [X.lower_prior ux h ha, Y.lower_prior vy h hb] at l
    exact l
  have l := linked_inf top s (ear x y) (ear X Y) (fun _ ha ↦
    (box (hs _ ha).2.1 .zero).sup (box .zero (hs _ ha).2.2))
  rw [top_inf_eq] at l
  exact (l.gap_eq (j hr)).symm.trans_le he'

section
omit [T.Valid] [HaveContactGuard] [PriorAPI]

variable (d : Desire T)
private def charge (p : Pole T.K) : Pole T.K := d.reserve (Pole.large p)
private def wall (X Y : Deck d.q) (p : Bool → Pole T.K) :=
  X.box Y (charge d (p false)) (charge d (p true))
private def ready (p : Bool → Pole T.K) : Prop :=
  Pole.Valid d.q (charge d (p false)) ∧ Pole.Valid d.q (charge d (p true))

omit [B.Valid] in
private lemma eventually_ready {I : Type} {d : I → Desire T} {l : Filter I}
    (h : Desire.Rises l d) (p : Bool → Pole T.K) :
    ∀ᶠ i in l, ready (d i) p := by
  filter_upwards [h.takes (Pole.large (p false)), h.takes (Pole.large (p true))] with i s t
  exact ⟨s.valid, t.valid⟩

omit [B.Valid] in
private lemma charge_sub (p q : Pole T.K) : charge d (p - q) = charge d p + q := by
  rw [charge, map_sub]
  exact d.reserve_pay _ _

omit [B.Valid] in
private lemma free {X : Deck d.q} (hw : X.w = Pole.width d.M) (p) :
    X.free (charge d p) = Pole.width p := by
  rw [Deck.free, hw, charge, d.reserve_large, map_sub]
  abel

private lemma seam (X Y : Deck d.q) (p : Bool → Pole T.K) (F) :
    X.J Y F ⊓ wall d X Y p = X.Z Y F (charge d (p false)) (charge d (p true)) := inf_comm ..

end

include τ in
private lemma echo (d : Desire T) {X Y : Deck d.q}
    (hx : X.w = Pole.width d.M) (hy : Y.w = Pole.width d.M)
    {p} (hp : ready d p)
    (hu : 0 ≤ Pole.width (p false)) (hv : 0 ≤ Pole.width (p true)) :
    ∃ x y : Deck d.q, x.w = Pole.width (p false) ∧ y.w = Pole.width (p true) ∧
      ∃ l : Link _ _,
      l.rel (wall d X Y p) ⊤ ∧
      (∀ F, GentleAt d.q F → l.rel (X.J Y F ⊓ wall d X Y p) (x.J y F)) ∧
      (∀ a b, Pole.Valid d.q a → Pole.Valid d.q b →
        l.rel (wall d X Y (p - Pi.single false a) ⊔ wall d X Y (p - Pi.single true b))
          (ear x y (a, b))) ∧
      (∀ F c, GentleAt d.q F → (∀ i, Pole.Valid d.q (c i)) →
        l.rel (X.J Y F ⊓ wall d X Y (p - c)) (x.Z y F (c false) (c true))) := by
  let x := X.resize (Pole.width (p false))
  let y := Y.resize (Pole.width (p true))
  obtain ⟨g⟩ := τ.toTransitLaw.delete X Y x y hp.1 hp.2 (free d hx _) (free d hy _) hu hv
  refine ⟨x, y, rfl, rfl, g.L, g.whole, ?_, ?_, ?_⟩
  · intro F h
    rw [seam]
    exact g.only h
  · intro a b ha hb
    simp only [wall, Pi.sub_apply, charge_sub]
    exact (g.box ha .zero).sup (g.box .zero hb)
  · intro F c h hc
    simp only [seam, Pi.sub_apply, charge_sub]
    exact g.z h (hc _) (hc _)

private lemma empty_wall (d : Desire T) {X Y : Deck d.q}
    (hx : X.w = Pole.width d.M) (hy : Y.w = Pole.width d.M)
    {p} (hp : ready d p) (h : ¬ (0 ≤ Pole.width (p false) ∧ 0 ≤ Pole.width (p true))) :
    wall d X Y p = ⊥ := by
  apply X.box_bot Y (hx.symm ▸ d.width_pos.le) (hy.symm ▸ d.width_pos.le) hp.1 hp.2
  rw [free d hx, free d hy]
  by_cases h' : 0 ≤ Pole.width (p false)
  · exact Or.inr (le_of_not_ge (fun hh ↦ h ⟨h', hh⟩))
  · exact Or.inl (le_of_not_ge h')

omit [B.Valid] [T.Valid] [HaveContactGuard] [PriorAPI] in
private lemma valid_pair {p : Bool → Pole T.K} (h : 0 ≤ p) :
    ∀ᶠ q : LieQuotient T.K in atTop, ∀ i, Pole.Valid q (p i) :=
  eventually_all.mpr fun i ↦ (Pole.Fits.eventually (p i)).mono fun _ hf ↦ ⟨hf, h i⟩

omit [B.Valid] [T.Valid] [HaveContactGuard] [PriorAPI] in
private lemma eventual_test {F : Profile T.K} {f : Pole T.K × Pole T.K} (h : Reads F f.1 f.2) :
    ∀ᶠ q : LieQuotient T.K in atTop, tuned q F f := by
  filter_upwards [Pole.Fits.eventually f.1, Pole.Fits.eventually f.2] with q a b
  exact ⟨h, ⟨a, h.left⟩, b, h.right⟩

variable [KnobDepthAPI] [HaveGuardDescent] [HavePinReverse] [B.R.PrefixKit] [B.R.TotalOnKit]
include τ

public theorem flare (D : Dial T) (L : LiftLaw T) (hears : Hearing T) :
    Flare R := by
  intro I U d rise X Y hx hy
  change R.catalog.RawSharp U.f (fun i ↦ wall (d i) (X i) (Y i)) _
  constructor
  · intro F p a b hf hab
    change Gentle F at hf
    filter_upwards [eventually_ready rise p, rise.q.eventually hf.eventually,
      rise.q.eventually (eventual_test (f := (a, b)) hab)] with i hp hf ht
    by_cases h : 0 ≤ Pole.width (p false) ∧ 0 ≤ Pole.width (p true)
    · obtain ⟨x, y, hx', hy', _, _, j, cmp, _⟩ := echo τ _ (hx i) (hy i) hp h.1 h.2
      exact ((j F hf).le (cmp a b ht.2.1 ht.2.2)).mpr
        ((hears x y (h.1.trans_eq hx'.symm) (h.2.trans_eq hy'.symm) hf).1 _ ht)
    · rw [empty_wall _ (hx i) (hy i) hp h]
      exact inf_le_right.trans bot_le
  · intro F p ε hf he
    change Gentle F at hf
    by_cases h : 0 ≤ Pole.width (p false) ∧ 0 ≤ Pole.width (p true)
    swap
    · refine ⟨∅, by simp, ?_⟩
      filter_upwards [eventually_ready rise p] with i hp
      rw [empty_wall _ (hx i) (hy i) hp h]
      simpa [gap] using he.le
    obtain ⟨s, hs, herr⟩ := uniform_tests τ hears hf h.1 h.2 he
    refine ⟨s, hs, ?_⟩
    have ready' : ∀ᶠ q : LieQuotient T.K in atTop, ∀ a ∈ s, tuned q F a :=
      (eventually_all_finset s).mpr fun a ha ↦ eventual_test (hs a ha)
    filter_upwards [eventually_ready rise p, rise.q.eventually hf.eventually,
      rise.q.eventually herr, rise.q.eventually ready'] with i hp hf err hs
    obtain ⟨x, y, hx', hy', l, top, j, cmp, _⟩ := echo τ _ (hx i) (hy i) hp h.1 h.2
    apply le_trans (gap_anti_right (inf_le_left (b := wall (d i) (X i) (Y i) p)) _)
    refine le_trans ?_ (err x y hx' hy')
    exact ((linked_inf top s _ _ (fun a ha ↦
      cmp _ _ (hs a ha).2.1 (hs a ha).2.2)).gap_eq (j F hf)).le
  · rintro F _ _ _ r p hf ⟨_, rfl, rfl, rfl⟩ a b
    change Gentle F at hf
    filter_upwards [eventually_ready rise p, rise.q.eventually hf.eventually] with i hp hf
    rw [seam]
    have h := τ.lower (X i) (Y i) hf hp.1 hp.2
    rw [free _ (hx i), free _ (hy i)] at h
    exact h a (F.moment_nonneg.trans b.le)
  · rintro F _ _ _ r p hf ⟨_, rfl, rfl, rfl⟩
    change Gentle F at hf
    filter_upwards [eventually_ready rise p, rise.q.eventually hf.eventually] with i hp hf
    rw [seam]
    have h := τ.upper (X i) (Y i) hf
      ((d i).width_pos.le.trans_eq (hx i).symm) ((d i).width_pos.le.trans_eq (hy i).symm) hp.1 hp.2
    rw [free _ (hx i), free _ (hy i)] at h
    exact h
  · rintro F _ _ _ r p _ ⟨s, rfl, rfl, rfl⟩ a b
    filter_upwards [eventually_ready rise p, rise.q.eventually s.eventually] with i hp s
    rw [seam]
    have h := τ.exact_cost (X i) (Y i) s hp.1 hp.2
    rw [free _ (hx i), free _ (hy i)] at h
    exact h a b
  · intro a b c r p h fa fb fc u v
    change Gentle _ at fa fb fc
    obtain ⟨hr, ha, hb, hc, g⟩ := guard_ok D τ.toLampLaw L h fa fb fc
    filter_upwards [eventually_ready rise p, rise.q.eventually fa.eventually,
      rise.q.eventually fb.eventually, rise.q.eventually fc.eventually,
      rise.q.eventually (valid_pair ha), rise.q.eventually (valid_pair hb),
      rise.q.eventually (valid_pair hc), rise.q.eventually g] with i hp fa fb fc ha hb hc g
    obtain ⟨x, y, hx', hy', _, _, _, _, pay⟩ := echo τ _ (hx i) (hy i) hp (hr.trans u.le) (hr.trans v.le)
    exact ((pay _ _ fc hc).le ((pay _ _ fa ha).sup (pay _ _ fb hb))).mpr
      (g x y (u.trans_eq hx'.symm) (v.trans_eq hy'.symm))

end OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
