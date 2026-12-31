module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.UFrame.EpochBind

/-!
# Choosing a gentle height

Auxiliary to absolute-accuracy tests at a tall window. A countable
system of conditions, becoming harder at increased height. Allows
common lower height (including below any other prescribed tall window)
even if it must be frozen on coarser epoch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Supply

variable {I J : Type}

/-- Year's countable height tests. -/
structure Spray where
  passes : ℕ → ℝ → Prop
  down {n h k} : passes n h → k ≤ h → passes n k

variable {U : UFrame I} {V : UFrame J}

/-- Gentle height. -/
def Gentle (U : UFrame I) (s : I → Spray) (H : I → ℝ) : Prop :=
  ∀ n, ∀ᶠ i in U.f, (s i).passes n (H i)

def Temperate (U : UFrame I) (s : I → Spray) : Prop :=
  ∀ h, Gentle U s (fun _ => h)

variable {s : I → Spray} {H H' : I → ℝ}

lemma Gentle.down (e : Gentle U s H) (le : ∀ᶠ i in U.f, H' i ≤ H i) :
    Gentle U s H' := fun n =>
  ((e n).and le).mono fun i h => (s i).down h.1 h.2

lemma Gentle.pre (e : Gentle U s H) (r : V.Reindex U) :
    Gentle V (s ∘ r) (H ∘ r) :=
  fun n => r.tendsto.eventually (e n)

lemma Gentle.temperate (e : Gentle U s H) (t : Tendsto H U.f atTop) :
    Temperate U s :=
  fun h => e.down (t.eventually (eventually_ge_atTop h))

lemma Gentle.bind {J : I → Type} {V : ∀ i, UFrame (J i)}
    {s : Sigma J → Spray} {H : Sigma J → ℝ}
    (e : ∀ᶠ i in U.f, Gentle (V i) (s ∘ Sigma.mk i) (H ∘ Sigma.mk i)) :
    Gentle (U.bind V) s H :=
  fun n => U.eventually_bind.mpr (e.mono fun _ e => e n)

def Spray.all {K : Type} (s : K → Spray) : Spray where
  passes n h := ∀ k, (s k).passes n h
  down h le k := (s k).down (h k) le

lemma gentle_all {K : Type} [Finite K] {s : K → I → Spray} :
    Gentle U (fun i => Spray.all (fun k => s k i)) H ↔ ∀ k, Gentle U (s k) H :=
  ⟨fun e k n => (e n).mono fun _ h => h k,
    fun e n => eventually_all.mpr fun k => e k n⟩

lemma temperate_all {K : Type} [Finite K] {s : K → I → Spray} (e : ∀ k, Temperate U (s k)) :
    Temperate U (fun i => Spray.all (fun k => s k i)) :=
  fun h => gentle_all.mpr fun k => e k h

private lemma diag {E : U.Epoch} (P : I → ℕ → Prop)
    (p : ∀ n, ∀ᶠ i in U.f, P i n)
    (f : I → ℕ) (h : E.Frozen f) (t : Tendsto f U.f atTop) :
    ∃ g, E.Frozen g ∧ Tendsto g U.f atTop ∧ ∀ᶠ i in U.f, P i (g i) := by
  classical
  let S (i : I) (n : ℕ) := ∀ᶠ j in (E.inn i).f, P j n
  let g i := Nat.findGreatest (S i) (f i)
  have hg : E.Frozen g := ((show E.Frozen E.inn from E.fixed).pair h).comp
    (fun x => Nat.findGreatest (fun n => ∀ᶠ j in x.1.f, P j n) x.2)
  refine ⟨g,hg,tendsto_atTop.mpr fun n => ?_, E.eventually_iff.mpr ?_⟩
  · filter_upwards [E.eventually_iff.mp (p n), tendsto_atTop.mp t n] with i hi hf
    exact Nat.le_findGreatest hf (show S i n from hi)
  · filter_upwards [E.eventually_iff.mp (p 0), hg] with i hi he
    have hs : S i (g i) :=
      Nat.findGreatest_spec (Nat.zero_le _) (show S i 0 from hi)
    filter_upwards [hs, he] with j hj hj'
    rw [hj']
    exact hj

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {d : Deck U} {b : Base l y I}

lemma Temperate.exists_lower (e : Temperate U s) (v : d.Valid) (n : d.Nonempty)
    {W : ℝ} (w : ∀ i, b.width i = W)
    (tH : Tendsto H U.f atTop) (lower : ∀ i, W ≤ H i) :
    ∃ H', b.High U d H' ∧ Gentle U s H' ∧ H' ≤ H := by
  obtain ⟨a,ha⟩ := n
  let r (m : ℕ) := max W m
  let P i m := r m ≤ H i ∧ ∀ n ∈ Finset.Iic m, (s i).passes n (r m)
  have hp (m) : ∀ᶠ i in U.f, P i m :=
    (tendsto_atTop.mp tH (r m)).and ((eventually_all_finset _).mpr fun n _ => e _ n)
  obtain ⟨g,hg,tg,pg⟩ := diag P hp _ ((v.design_frozen ha).comp (fun x => x.n))
    (v.tempo _ ha).design.tendsto
  let h i := r (g i)
  let H' i := min (h i) (H i)
  have eq : h =ᶠ[U.f] H' := pg.mono fun _ p => (min_eq_left p.1).symm
  refine ⟨H', ⟨?_,?_,(hg.comp r).congr eq⟩, ?_,fun _ => min_le_right ..⟩
  · exact fun i => (w i).le.trans (le_min (le_max_left ..) (lower i))
  · have : Tendsto h U.f atTop :=
      tendsto_atTop_mono (fun _ => le_max_right ..) (tendsto_natCast_atTop_atTop.comp tg)
    exact this.congr' eq
  · intro n
    filter_upwards [pg,eq,tendsto_atTop.mp tg n] with i pi hi gi
    rw [← hi]
    exact pi.2 n (Finset.mem_Iic.mpr gi)

lemma Temperate.exists_high (e : Temperate U s) (z : Island l y) (c : I → Cabin)
    (v : d.Valid) (n : d.Nonempty) :
    ∃ H', (Base.ofIsland z c).High U d H' ∧ Gentle U s H' := by
  obtain ⟨_,h⟩ := Base.exists_high z c v n
  obtain ⟨H,k,g,_⟩ := e.exists_lower (b:=Base.ofIsland z c) v n
    (W:=(Cloud.normalize z.W).val) (fun _ => rfl) h.deep h.tall
  exact ⟨H,k,g⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
