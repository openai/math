module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Whistle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps

/-!
# Lag angle test

A generic horizontal mission run over escaped lags satisfies the
spin-lane test for the underlying excursion. In particular this is
the microscopic validity check for P5 pulses' change of station.
The stronger form allowing motion and terrain formulas holding only
a.e. is useful to produce the very crossing (`probe`) on branch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open LatticeModifications Filter _root_.Topology WireSys Hall

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {S : Finset Nat.Primes} {s : Stage g.d.N}
  (W : Pallas g)
  {I J : Type} {U : UFrame I} {V : UFrame J}

private lemma escape {A : Type} (d : Donor W.T.K)
    (p : A → W.T.Z) {k : I → A → ℤ} (hk : Lags.Escapes U k) :
    W.T.Escapes (extend ∘ (fun i => p * d.frobs (k i))) U.f := by
  -- As in Recording.escapes (ListenUL), but no good-prime assumption.
  intro u v ne
  let t a := (extend p a).1.toAdd
  let n i (a : Option A) := a.elim (0 : ℤ) (k i)
  have h : Tendsto (fun i => |n i u - n i v|) U.f atTop := by
    cases u <;> cases v
    · exact (ne rfl).elim
    · simpa [n] using tendsto_atTop_mono (fun _ => le_abs_self _) (hk.high _)
    · simpa [n] using tendsto_atTop_mono (fun _ => le_abs_self _) (hk.high _)
    · exact hk.sep (fun e => ne (congrArg some e))
  have hw i u : (extend (p * d.frobs (k i)) u).1.toAdd = t u + n i u * d.P := by
    cases u <;> simp [extend,t,n,d.time, Donor.P]
  have hf := (tendsto_intCast_atTop_atTop.comp h).atTop_mul_const d.P_pos
  apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _ (-|t u - t v|) hf)
  intro i
  simp only [Function.comp_apply,hw, Int.cast_abs, Int.cast_sub]
  rw [←abs_of_pos d.P_pos, ← abs_mul, abs_of_pos d.P_pos]
  have e : t u + n i u * d.P - (t v + n i v * d.P) =
      (↑(n i u) - ↑(n i v)) * d.P + (t u - t v) := by ring
  rw [e]
  exact abs_sub_abs_le_abs_add ..

variable [W.T.SecantLaws] [RankQuotients.{0}]

lemma flight_real (τ : Fold W.T (Option s.Packet))
    {b : U.Branch V} {h} (hc : g.Flyable S s b h) :
    (τ.flight (W.T.levelLock S) h).Real b := by
  obtain ⟨x,f⟩ := hc.buffets
  obtain ⟨p,e⟩ := f.offset
  filter_upwards [f.ok,e] with i ok hi
  apply τ.clear_fspec_of_near (h' := fun j => p * x.motion j)
  · have k := hi.mul_const p⁻¹
    simpa only [mul_inv_rev,mul_inv_cancel,mul_assoc] using k
  exact escape W x.d p ok.escapes

variable (τ : Fold W.T s.Axis)

/-- Escape test allowing a.e. overwrite (angle from the branch base). -/
lemma clear_probe {d : Donor W.T.K} (hd : d.p ∉ g.S₀)
    {k : I → s.Packet → ℤ} (hk : Lags.Escapes U k)
    (p : s.Packet → W.T.Z) {h : I → s.Packet → W.T.Z}
    (hh : ∀ᶠ i in U.f, h i = p * d.frobs (k i)) :
    Crystal U (fun i => W.pspec S s τ d hd (h i)) := by
  intro X u v
  refine (τ.clear_fspec (W.lock S) (escape W d p hk) u v).congr' ?_
  filter_upwards [hh] with i hi
  rw [hi]
  exact (Emb.dist_app (W.visitEmb d hd) _ _).symm

lemma probe_real
    {b : U.Branch V} {k x y} {e : Excursion g W.T.K s I}
    (hd : e.d.p ∉ g.S₀) (h : e.Exposure S b k x y) :
    (W.probe S s τ e.d hd (e.drives b k)).Real b := by
  filter_upwards [h.escapes] with i ok
  refine W.clear_probe τ hd ok (e.pre i) ?_
  filter_upwards [b.back i] with j hj
  exact congrArg (fun i => e.roll i (k j)) hj

omit [Arith.HaveSun] [GenericKit] [Wires.ExtensionKit] [RankQuotients] in
private lemma sub_escape {A : Type} {k : I → A → ℤ}
    (hk : Lags.Escapes U k) (n : A → ℤ) :
    Lags.Escapes U (fun i => k i - n) where
  high a := tendsto_atTop_add_const_right _ (-(n a)) (hk.high a)
  sep {a b} ne := by
    apply tendsto_atTop_mono _ (tendsto_atTop_add_const_right _
      (-|n b - n a|) (hk.sep ne))
    intro i
    rw [Pi.sub_apply,Pi.sub_apply, show k i a - n a - (k i b - n b) =
      (k i a - k i b) + (n b - n a) by ring]
    exact abs_sub_abs_le_abs_add ..

variable {e : Excursion g W.T.K s I} (hd : e.d.p ∉ g.S₀)
  {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

open FieldSetup Supply

/-- Race mission with angle field read at a.e. lag. -/
def raceAt (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (V : UFrame J) (k : J → s.Packet → ℤ)
    (h : J → s.Packet → W.T.Z)
    (Y : J → Col → g.clock.Color) :
    Mission (W.gsys S s) (W.o d hd) (W.scope d hd) (fun _ => g.slot (W.scope d hd)) where
  I := J
  U := V
  terrain j := g.plainLag (W.scope d hd) (k j ∘ s.pack) (Y j)
  crossing := facet V fun j => W.pspec S s τ d hd (h j)

lemma lane_race (hs : e.d.p ∉ S) (he : e.Eligible S U x)
    {V : I → UFrame J} {k : I → J → s.Packet → ℤ}
    {h : I → J → s.Packet → W.T.Z}
    {Y : I → J → Col → g.clock.Color}
    (ok : ∀ᶠ i in U.f, Lags.Escapes (V i) (k i) ∧ ∀ᶠ j in (V i).f,
      h i j = e.roll i (k i j) ∧ Y i j = (e.hues x).colors i) :
    Lane W U e hd hs (Emb.id _).spec x
      (fun i => W.raceAt τ e.d hd (V i) (k i) (h i) (Y i)) := by
  refine ⟨he,?_⟩
  filter_upwards [ok] with i hi
  obtain ⟨esc,tracks⟩ := hi
  refine ⟨Crystal.valid (W.clear_probe τ hd esc (e.pre i) (tracks.mono fun _ => And.left)),
    _,fun j => g.tags _ (g.d.highFold (k i j ∘ s.pack)).turn,
    .lag _ (fun j => W.pspec S s τ e.d hd (h i j)) (sub_escape esc e.n) ?_ ?_,
    g.tags_lids _ (fun j => esc.high (s.pack j)), ?_⟩
  · filter_upwards [tracks] with j hj ax R p
    rw [hj.1,e.roll_eq,W.pspec_axis]
    cases ax <;> rfl
  · intro R p
    exact tendsto_const_nhds.congr fun j => (dist_self _).symm
  · filter_upwards [tracks] with j hj
    refine ⟨?_,e.contact _ _ i false _⟩
    exact congrArg (g.plainLag _ _) hj.2

lemma lane_spin (hs : e.d.p ∉ S) (he : e.Eligible S U x) :
    Lane W U e hd hs (Emb.id _).spec x
      (fun i => spin W S s τ e.d hd (e.pre i) (x.colors i)) :=
  W.lane_race τ hd hs he (k := fun _ => id) (h := e.roll)
    (Y := fun i _ => (e.hues x).colors i)
    (.of_forall fun _ => ⟨(spinLags _).escapes,.of_forall fun _ => ⟨rfl,rfl⟩⟩)

lemma lane_drives (hs : e.d.p ∉ S) (he : e.Eligible S U x)
    {b : U.Branch V} {k : J → s.Packet → ℤ}
    (hk : ∀ᶠ i in U.f, Lags.Escapes (b.over i) k) :
    Lane W U e hd hs (Emb.id _).spec x
      (fun i => W.raceAt τ e.d hd (b.over i) k (e.drives b k)
        (fun j => (e.hues x).colors (b.base j))) := by
  apply W.lane_race τ hd hs he
  filter_upwards [hk] with i hi
  refine ⟨hi,?_⟩
  filter_upwards [b.back i] with j hj
  subst i
  exact ⟨rfl,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
