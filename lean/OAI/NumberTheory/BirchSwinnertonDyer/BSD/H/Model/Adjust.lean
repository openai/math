module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Film
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Changing width at one prime

A local activation over 2 detects exact generic rank. The saving for
narrowing to any tape wide enough over 2 is charged to a second prime,
at which the evaluation constraint may then be lost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open _root_.CategoryTheory CategoryTheory H2 P2 Count SharedCat Slot _root_.Filter Filter Topology
open scoped ENNReal

variable {σ : Scale} {F : Level}

/-- Local digit realizations in a fixed atlas. -/
structure Venue (A : Plan σ F) (S : Set (FPlace F)) where
  cinema (v : FPlace F) (hv : v ∈ S) : Cinema v.p (A.loc v)

variable {A : Plan σ F} {S : Set (FPlace F)}

namespace Venue

def shrink (V : Venue A S) (S' : Set (FPlace F)) (h : S' ⊆ S) : Venue A S' :=
  ⟨fun v hv => V.cinema v (h hv)⟩

/-- Local evaluation kernel of the request at duration h. -/
def eval (V : Venue A S) (r : Request σ F) (M : Radix σ)
    (v : FPlace F) (hv : v ∈ S) (h : ℝ) : (A.loc v h).Cut (r.reel M) :=
  (V.cinema v hv).eval h M ((r.wash v).job r.B r.c h)

/-- Native generic predicate with controlled price, reducing into
the specified kernel throughout. -/
structure Winner (V : Venue A S) (t : Tariff)
    (r : Request σ F) (M : Radix σ) (X : A.gen.Cut (r.reel M)) : Prop where
  rank : codim X = r.rank
  price : A.ht X ≤ ENNReal.ofReal (r.price t M.width)
  red (v) (hv : v ∈ S) (h : ℝ) (hh : 0 ≤ h) : A.red v h X ≤ V.eval r M v hv h
end Venue

def firstPrime : Nat.Primes := ⟨2,Nat.prime_two⟩

lemma weight_eq (F : Level) :
    (fun v : FPlace F => F.mass (.finite v)) = (places F).weight := rfl

lemma fiber_one (F : Level) (q : Nat.Primes) :
    ∃ s : Finset (FPlace F), (∀ v, v ∈ s ↔ v.p = q) ∧ (∑ v ∈ s, F.mass (.finite v)) = 1 := by
  let E := {v : FPlace F // v.below ℚ = ratPlace q}
  let : Fintype E := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset E).map (Function.Embedding.subtype _) , ?_, ?_⟩
  · simp [E,FPlace.below_rat]
  rw [Finset.sum_map]
  change (∑ v : E, ((v.1.localDegree : ℝ) / Module.finrank ℚ F)) = 1
  rw [← Finset.sum_div,← Nat.cast_sum,FPlace.sum_localDegree,
      FPlace.localDegree_rat,one_mul,div_self]
  exact_mod_cast Module.finrank_pos.ne'

lemma place_two (F : Level) : ∃ v : FPlace F, v.p = firstPrime := by
  obtain ⟨s,hs,h⟩ := fiber_one F firstPrime
  have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at h)
  obtain ⟨v,hv⟩ := hn
  exact ⟨v,(hs v).mp hv⟩

/-- A finite sample of places containing two and an auxiliary prime q.
We take complete initial segments. -/
structure Roll (F : Level) where
  q : Nat.Primes
  big : 2 < q.val
  all : Finset (FPlace F)
  mem (v) : v ∈ all ↔ v.p.val ≤ q.val

namespace Roll
variable (L : Roll F)

def core : Set (FPlace F) := {v | v.p.val < L.q.val}

lemma core_subset : L.core ⊆ L.all := fun v h => (L.mem v).mpr (le_of_lt h)

lemma mem_two {v : FPlace F} (h : v.p = firstPrime) : v ∈ L.core := by
  change v.p.val < _
  rw [h]
  exact L.big

lemma nonempty : L.all.Nonempty :=
  let ⟨v,h⟩ := place_two F; ⟨v,L.core_subset (L.mem_two h)⟩

private lemma far (F : Level) (n : ℕ) : ∃ L : Roll F, n < L.q.val := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (n+3)
  have hb : 2 < p := by omega
  have qfin : ({q : Nat.Primes | q.val ≤ p} : Set _).Finite :=
    (Set.finite_Iic _).preimage Subtype.val_injective.injOn
  have f (q : Nat.Primes) : {v : FPlace F | v.p = q}.Finite :=
    let ⟨s,hs,_⟩ := fiber_one F q
    s.finite_toSet.subset fun v hv => (hs v).mpr hv
  have H := qfin.biUnion (fun q _ => f q)
  refine ⟨⟨⟨p,h⟩,hb,H.toFinset,fun v => ?_⟩,by change n < p; omega⟩
  simp

lemma reaches (F : Level) :
    ∃ f : ℕ → Roll F, ∀ v : FPlace F, ∀ᶠ n in atTop, v ∈ (f n).core := by
  choose f hf using far F
  exact ⟨f,fun v => (eventually_ge_atTop v.p.val).mono fun n hn => hn.trans_lt (hf n)⟩

lemma active (B : FreqBox) (w : ℝ) (hw : B.h * logPeriod L.q ≤ w)
    (v : FPlace F) (hv : v ∈ L.all) : B.Active v.p w := by
  apply le_trans (mul_le_mul_of_nonneg_left _ B.pos.le) hw
  exact Real.log_le_log (by exact_mod_cast v.p.property.pos)
    (by exact_mod_cast (L.mem v).mp hv)

end Roll

lemma active_two (B : FreqBox) (w : ℝ) (hw : B.h * Real.log 2 ≤ w)
    {v : FPlace F} (h : v.p = firstPrime) : B.Active v.p w := by
  rwa [h, FreqBox.Active,logPeriod,show firstPrime.val = 2 from rfl, Nat.cast_ofNat]

namespace Venue
variable (V : Venue A S) {r : Request σ F} {M : Radix σ}

lemma eval_codim (v) (hv : v ∈ S) (ha : r.B.Active v.p M.width) (h) (hh : 0 ≤ h) :
    codim (V.eval r M v hv h) = h * r.rank :=
  (V.cinema _ hv).codim_basic _ _ _ ha hh

lemma pull_other (v) (hv : v ∈ S) {q : Nat.Primes} (hq : q ≠ v.p)
    {N : Radix σ} {f : r.reel M ⟶ r.reel N} {e : ℕ → ℕ}
    (hf : Digitizes v.p (scal r.s.K r.c (fun n => q.val ^ e n)) f)
    (h) (hh : 0 ≤ h) :
    (A.loc v h).pull f (V.eval r N v hv h) = V.eval r M v hv h := by
  have hu := ((r.wash v).steep r.B r.c).finishes hh
  change _ = ((V.cinema v hv).atTime h).eval h M _
  exact (((V.cinema v hv).good hh).eval_pull hu hf).trans (by rw [Job.pull_other _ hq])

lemma pull_saving (v) (hv : v ∈ S) {N : Radix σ} {f : r.reel M ⟶ r.reel N}
    {e : ℕ → ℕ} {w}
    (hf : Digitizes v.p (pScale v.p r.s.K r.c e) f)
    (hw : Tendsto (fun n => e n * Real.log v.p.val / σ.k n) σ.f (𝓝 w)) :
    ∀ᶠ h in atTop, codim ((A.loc v h).pull f (V.eval r N v hv h)) ≤
      h*r.rank - r.c.volume * r.B.ν * w := by
  filter_upwards [Wash.cost_saving (r.s.branch v) r.B r.c hw,
    eventually_ge_atTop (0:ℝ)] with h he hh
  have hu := ((r.wash v).steep r.B r.c).finishes hh
  have hg := (V.cinema v hv).good hh
  unfold eval Cinema.eval
  rw [hg.eval_pull hu hf]
  exact (hg.eval_le_cost _ (hu.pull _)).trans_eq he

variable {V} {t : Tariff}
lemma Winner.red_eq {X : A.gen.Cut (r.reel M)} (w : V.Winner t r M X)
    (v) (hv : v ∈ S) (ha : r.B.Active v.p M.width) (h) (hh : 0 ≤ h) :
    A.red v h X = V.eval r M v hv h := by
  refine eq_of_codim (w.red v hv h hh) ?_
  rw [A.codim_red _ hh,w.rank,V.eval_codim _ hv ha h hh]

private lemma pull_loss {D E : CountCat σ} (v : FPlace F)
    {h} (hh : 0 ≤ h) (f : D ⟶ E) (Y : A.gen.Cut E) :
    A.loss v h f ⊤ Y =
      h * codim (A.gen.pull f Y) - codim ((A.loc v h).pull f (A.red v h Y)) := by
  simp [Atlas.loss,A.red_top _ hh,codim,A.len_loc _ hh]
  ring

private lemma pull_price {D E : CountCat σ} (f : D ⟶ E) (Y : A.gen.Cut E)
    (q : Nat.Primes) {a b w : ℝ} (hd : b = a + w) (hb : 0 ≤ b)
    (price : A.ht Y ≤ ENNReal.ofReal b)
    (h : ∀ v : FPlace F, v.p = q → ∀ᶠ h in atTop, w ≤ A.loss v h f ⊤ Y) :
    A.ht (A.gen.pull f Y) ≤ ENNReal.ofReal a := by
  obtain ⟨s,hs,he⟩ := fiber_one F q
  obtain ⟨u,hu,hl⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all_finset s).mpr fun v hv => h v ((hs v).mp hv))).exists
  have hc : w ≤ ∑ v ∈ s, F.mass (.finite v) * A.loss v u f ⊤ Y := by
    nth_rw 1 [← one_mul w, ← he, Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hl v hv) (A.wt_nonneg v)
  have hy := (price.trans_lt ENNReal.ofReal_lt_top).ne
  have hx := ne_top_of_le_ne_top hy (A.ht_pull_le f Y)
  have hm := A.excess_real f (x := ⊤) (by rw [A.ht_top]; simp) hy s _ (fun _ => hu)
  rw [top_inf_eq,A.ht_top,ENNReal.toReal_zero,zero_add] at hm
  rw [← ENNReal.toReal_le_toReal hy ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb] at price
  rw [← ENNReal.ofReal_toReal hx]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hd,hc,price,hm,
    ENNReal.toReal_nonneg (a := A.ht (A.gen.push f ⊤ ⊔ Y))]

/-- Make the tape narrower by a multiplication supported at q.
The winner remains correct on the core (q dropped).
The full reduction condition is not needed for inactive-width places. -/
theorem adjust {L : Roll F} {V : Venue A L.all} {N : Radix σ}
    {Y : A.gen.Cut (r.reel N)} (w : V.Winner t r N Y)
    (hM : r.B.h * Real.log 2 ≤ M.width)
    (hN : r.B.h * logPeriod L.q ≤ N.width)
    (hlt : M.width < N.width) :
    ∃ X, (V.shrink L.core L.core_subset).Winner t r M X := by
  obtain ⟨e,he,hm⟩ := exists_powers hlt L.q
  let f : r.reel M ⟶ r.reel N := launch r.s.K r.c M N (fun n => L.q.val ^ e n)
  let X := A.gen.pull f Y
  have hf (v : FPlace F) := digitizes_launch (p := v.p) (A := r.s.K) (c := r.c) hm
  have red (v) (hv : v ∈ L.core) h (hh : 0 ≤ h) :
      A.red v h X ≤ V.eval r M v (L.core_subset hv) h := by
    have hq : L.q ≠ v.p := fun g => (ne_of_gt hv) (congrArg Subtype.val g)
    refine (A.red_le_pull v hh f Y).trans ?_
    rw [← V.pull_other _ (L.core_subset hv) hq (hf v) h hh]
    exact Subobject.pull_mono _ (w.red _ (L.core_subset hv) h hh)
  have rank : codim X = r.rank := by
    refine le_antisymm ((codim_pull_le ..).trans_eq w.rank) ?_
    obtain ⟨v,hv⟩ := place_two F
    have h := codim_anti (red _ (L.mem_two hv) _ zero_le_one)
    rwa [V.eval_codim _ _ (active_two _ _ hM hv) _ zero_le_one,A.codim_red v zero_le_one,
      one_mul,one_mul] at h
  refine ⟨X,rank,?_,red⟩
  have hd : r.price t N.width = r.price t M.width +
      r.c.volume * r.B.ν * (N.width - M.width) := Tariff.price_diff ..
  refine pull_price f Y L.q hd (r.price_nonneg t N.nonneg) w.price ?_
  intro v hv
  have hall : v ∈ L.all := (L.mem v).mpr (le_of_eq (congrArg _ hv))
  have hf' : Digitizes v.p (pScale v.p r.s.K r.c e) f := by
    unfold pScale
    exact (congrArg (fun q => Digitizes v.p (scal r.s.K r.c (fun n => q ^ e n)) f)
      (congrArg Subtype.val hv)).mpr (hf v)
  filter_upwards [V.pull_saving v hall hf' (w := N.width - M.width) (by rwa [hv]),
      eventually_ge_atTop (0:ℝ)] with h h1 h2
  rw [pull_loss _ h2,rank,w.red_eq v hall (L.active _ _ hN v hall) h h2]
  exact le_sub_comm.mp h1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Venue
