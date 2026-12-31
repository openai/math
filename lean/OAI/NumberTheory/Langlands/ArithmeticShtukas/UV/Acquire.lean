module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.RubyChart
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Acquiring UV ruby charts through the appointment horizon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Emission Cuisine Tide Oasis Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {I : Type}

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {U : UFrame I}

variable {D : Daylight S} {G : Face} {σ : Bay G} {j : ℕ}


section
variable {p : Nat.Primes} {l : S.Scope p}
  {V : I → Venue l fun _ => a} {g : Oasis.Dial l a}

/-- Ruby invocation up to all roots whose horizon clears. -/
structure Ruby.Warm (D : Daylight S) (d : Ruby V j) (g : Dial l a) (U : UFrame I) : Prop where
  first : ∃ r : l.RootDay a, D.horizon r g.K g.σ ≤ g.hi ∧ d.f.FirstLight U r
  same : d.f.blot.w = g.w
  pos : 0 < d.q
  lt : d.q < g.j

lemma Ruby.Valid.warm {d : Ruby V j} (h : d.Valid g U) {t} (b : g.Open D t) :
    d.Warm D g U :=
  ⟨⟨_,b.horizon,h.first⟩,h.same,h.pos,h.lt⟩

end

lemma Ruby.Warm.morning
    {p : Nat.Primes} {l : S.Scope p} {g : Oasis.Dial l a}
    {T : I → Terrain l (fun _ => a)} {t : Terrain l (fun _ => a)}
    {d : Ruby (fun i => (T i).venue) j}
    (h : d.Warm D g U) (b : g.Approval D U T t) (u : Ruby.Lane g j σ) :
    ∃ q : ℚ, KH.Morning D U T G d.f q ∧ d.q / (q : ℝ) ≤ σ.bound := by
  obtain ⟨r₀,e,lit⟩ := h.first
  have hz : 0 < (g.j : ℝ) := by exact_mod_cast b.aperture
  have hw : 0 < σ.bound :=
    (mul_pos (lt_of_lt_of_le (D.horizon_pos _ _ b.pos) b.horizon) hz).trans_le u.bound
  have hd : 0 < (d.q : ℝ) := by exact_mod_cast h.pos
  have hd' : (d.q : ℝ) < g.j := by exact_mod_cast h.lt
  have hlt : d.q / σ.bound < D.rate l r₀ g.K * g.σ :=
    (div_lt_iff₀ hw).mpr ((hd'.trans (by linarith only [hz] :
      (g.j : ℝ) < 2 * g.j)).trans_le (Daylight.pays b.pos e hz.le u.bound))
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hlt
  have hq : 0 < (q : ℝ) := (div_pos hd hw).trans h₁
  have hq' : 0 < q := by exact_mod_cast hq
  have hn : S.clock.Native p (a.order false) d.f.blot.w := by
    rw [h.same]
    exact b.good.sane.native
  refine ⟨q, ⟨hq',u.slots,b.good.sane.ordinary,hn,
    _,_,_,lit,b.day,?_,b.pos,?_,h₂⟩,
    (div_le_iff₀' hq).mpr ((div_lt_iff₀ hw).mp h₁).le⟩
  · rw [Filter.eventually_all_finset]
    intro c hc
    exact (b.climate.colors c (u.sub hc)) (mem_interior_iff_mem_nhds.mp
      (b.colors (u.sub hc)))
  · rw [h.same]
    exact b.speed

lemma Ruby.Valid.morning
    {p : Nat.Primes} {l : S.Scope p} {g : Oasis.Dial l a}
    {T : I → Terrain l (fun _ => a)} {t : Terrain l (fun _ => a)}
    {d : Ruby (fun i => (T i).venue) j}
    (h : d.Valid g U) (b : g.Approval D U T t) (u : Ruby.Lane g j σ) :
    ∃ q : ℚ, KH.Morning D U T G d.f q ∧ d.q / (q : ℝ) ≤ σ.bound :=
  (h.warm b.toOpen).morning b u

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {B : Backdrop} {o : Outpost B}
    {l : S.Scope o.p} {P : Lander.Plate l E s} {tag : KH.Tag o P}
    {g : Oasis.Dial l a} {x : Well l a U s} {W : I → ℝ}

lemma Ruby.Warm.wins
    {d : Ruby (fun i => (x.T i).venue) j}
    (h : d.Warm D g U)
    (H : KH.PointLights D o P tag) (L : x.Licensed D P.ask g)
    (u : Ruby.Lane g j σ) (hw : ∀ᶠ i in U.f, 1 ≤ W i) :
    ∃ r : Radian (P.film.years W), Ruby.Wins tag x σ d r := by
  obtain ⟨q,m,b⟩ := h.morning L.pass.approval u
  obtain ⟨f,v,g₁,g₂⟩ := L.pass.under
  have c : x.d.Covers G := fun i hi => u.sub.trans (L.pass.covers i hi)
  obtain ⟨t,s⟩ := H.issue hw g₁ (g₂ _ (v.valid.first_mem v.nonempty)) v c L.ok (v.covered c) m
  have live {w} (hw : σ.Wide w) : XP.Live G q w d.q :=
    Radian.live_of_ratio u.sound m.1 h.pos.le b hw
  refine ⟨⟨t,q,d.q,d.rent⟩,
    { pos := h.pos
      rat := b
      lit := s.lit
      joins := s.joins
      fee := fun hw => s.rent (live hw)
      cents := rfl
      pre := fun hw => s.pre (live hw) h.pos }⟩

lemma Ruby.Valid.wins
    {d : Ruby (fun i => (x.T i).venue) j}
    (h : d.Valid g U)
    (H : KH.PointLights D o P tag) (L : x.Licensed D P.ask g)
    (u : Ruby.Lane g j σ) (hw : ∀ᶠ i in U.f, 1 ≤ W i) :
    ∃ r : Radian (P.film.years W), Ruby.Wins tag x σ d r :=
  (h.warm L.pass.approval.toOpen).wins H L u hw

theorem chart_valid
    (H : KH.PointLights D o P tag) (L : x.Licensed D P.ask g)
    (u : Ruby.Lane g j σ) (hw : ∀ᶠ i in U.f, 1 ≤ W i) :
    ∃ c : Chart P x W j, Chart.Valid tag g σ c := by
  have : Nonempty (Radian (P.film.years W)) :=
    ⟨⟨fun _ => ⟨fun _ _ _ _ => ⊤, fun _ _ _ _ => True⟩, 0, 0, 0⟩⟩
  choose! c e using fun d (h : Ruby.Valid d g U) => h.wins H L u hw
  exact ⟨c,e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
