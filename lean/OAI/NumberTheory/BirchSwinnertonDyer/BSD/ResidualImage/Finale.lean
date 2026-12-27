module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Chime.Pyre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Purity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Pairing

/-!
# A common scale from a fixed Frobenius, and the counts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function Polynomial
open scoped TensorProduct

open Common Faltings.Billow Chime Filter Topology

local notation "k(" p ")" => AlgebraicClosure (ZMod (p : ℕ))

section

variable {n : ℕ}
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite F] [FiniteDimensional F V]
variable {K : Type} [Field K] [Algebra F K] [IsAlgClosed K]

lemma Window.of_cover {Γ : Subgroup (GLV F V)} {B C : ℕ} (h : Window Γ B C)
    (hn : finrank F V = n) (S : Finset (Scale n))
    (hd : S.sup cost ≤ B) (hF : S.card * C^2 < Nat.card F)
    {m : GLV F V → F} (low : Low 2 m)
    (cover : ∀ g ∈ Γ, ∃ l ∈ S, heard K l m g) :
    ∃ l ∈ S, ∀ g ∈ Γ, heard K l m g := by
  classical
  have : Finite (GLV F V) := finite_GL
  by_contra! no
  choose l hl hg using (fun g : Γ => cover g g.property)
  let a (g : Γ) : S := ⟨l g, hl g⟩
  apply (Nat.mul_lt_mul_of_pos_right hF (Nat.card_pos (α := Γ))).not_ge
  rw [mul_assoc]
  conv_rhs => rw [show S.card * (C^2 * Nat.card Γ) = ∑ _ : S, C^2 * Nat.card Γ by simp]
  conv_lhs => rw [←Set.ncard_univ (α := Γ), sum_ncard_fiber _ a, Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨s, hs⟩ _
  obtain ⟨g, hg₀, hne⟩ := no s hs
  obtain ⟨f, hf, nz, hz⟩ := separating hn low hne
  refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_))
    (h.zeros (hf.mono ((Finset.le_sup hs).trans hd)) ⟨g, hg₀, nz⟩)
  rintro x ⟨-, hx⟩
  have e : l x = s := congrArg Subtype.val hx
  subst s
  exact hz _ (hg x)

end

variable (A : AV ℚ)

structure Pulse (p : Nat.Primes) where
  m : GLV (ZMod p) (A.Short p) → ZMod p
  low : Low 2 m
  wave (σ) (z) : m (scalar (ZMod p) _ z * A.ρₙ p σ) = z.val ^ 2 * (cycMod ℚ p σ).val

lemma pulse_exists (hd : 0 < A.dim) (p : Nat.Primes) : Nonempty (Pulse A p) := by
  obtain ⟨b, ⟨x, y, e⟩, -, hb⟩ := primitive_pair A.toGS hd p p 1 (pow_one _).symm
  refine ⟨⟨_, low_pair b x y, fun σ z => ?_⟩⟩
  simp [scalar_apply, hb, e, sq]
  ring

variable (U : Subgroup (GalAbs ℚ))

private def Clear : Prop :=
  U ≤ (A.ρₙ 3).ker ∧ U ≤ (A.ρₙ 5).ker

def OpenSea (v : Nat.Primes) : Prop :=
  A.GoodAt (ratPlace v) ∧ 5 < v.val ∧ (ratPlace v).arithFrob ∈ U

variable {A U}

private lemma unison (h : Clear A U) {v} (hv : OpenSea A U v) : Unison A v := by
  obtain ⟨-, v5, hv⟩ := hv
  rintro ⟨_, _⟩ (rfl|rfl)
  · exact ⟨mt (congrArg Subtype.val) (show 3 ≠ v.val by omega), h.1 hv⟩
  · exact ⟨mt (congrArg Subtype.val) v5.ne, h.2 hv⟩

namespace Pulse

variable {p : Nat.Primes} (P : Pulse A p)

lemma eval (σ) : P.m (A.ρₙ p σ) = (cycMod ℚ p σ).val := by
  simpa using P.wave σ 1

lemma at_frob {v : Nat.Primes} (ne : p ≠ v) :
    algebraMap (ZMod p) k(p) (P.m (A.ρₙ p (ratPlace v).arithFrob)) = v.val := by
  rw [P.eval, cycMod_arithFrob, map_natCast]
  · rfl
  exact mt (p.prop.dvd_iff_eq v.prop.ne_one).mp
    (fun h => ne (Subtype.ext h))

lemma cheb [hn : U.Normal] (ho : IsOpen (U : Set (GalAbs ℚ)))
    {g} (hg : g ∈ U.map (A.ρₙ p)) :
    ∃ v, OpenSea A U v ∧ ∃ c : Chime A v,
      ∀ l, c.Test l → heard k(p) l P.m g := by
  obtain ⟨σ, hσ, rfl⟩ := hg
  have hs := Modular.frequent_frob (show ∀ᶠ x in 𝓝 σ, x ∈ U ∧ A.ρₙ p x = A.ρₙ p σ from
    inter_mem (ho.mem_nhds hσ) ((A.lc_ρₙ p).eventually_eq σ))
  have good : ∀ᶠ v : Nat.Primes in cofinite, A.GoodAt (ratPlace v) := A.eventually_goodAt
  obtain ⟨v, ⟨u, hu, e⟩, hv, h5, ne⟩ :=
    (hs.and_eventually (good.and ((eventually_large 5).and (eventually_cofinite_ne p)))).exists
  obtain ⟨c⟩ := chime_exists A v hv
  refine ⟨v, ⟨hv, h5, ?_⟩, c, ?_⟩
  · have h := hn.conj_mem' _ hu u
    rw [←mul_assoc, ←mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at h
    exact h
  · intro l hl
    change A.ρₙ p (u * (ratPlace v).arithFrob * u⁻¹) = _ at e
    rw [←e, heard, P.eval, map_mul (cycMod ..), map_mul (cycMod ..), map_inv, mul_comm
        (cycMod ℚ p u), mul_inv_cancel_right, ←P.eval, P.at_frob ne.symm,
      map_mul, map_mul, map_inv]
    have h := c.specialize hl ne.symm
    rw [GS.shortPoly, ←(A.ρₙ p u).charpoly_conj] at h
    exact h

end Pulse

/-- A scale dominating all the (restricted) good Frobenii.
In particular this one has maximal free rank among them:
every other generated eigenvalue group receives a quotient map from it. -/
structure Lead (A : AV ℚ) (U : Subgroup (GalAbs ℚ)) where
  v : Nat.Primes
  c : Chime A v
  good : OpenSea A U v
  solo : Unison A v
  echoes {w} : OpenSea A U w → ∀ c' : Chime A w, c'.Test c.key

private lemma lead [U.Normal] (ho : IsOpen (U : Set (GalAbs ℚ)))
    (hd : 0 < A.dim) (clear : Clear A U) (grow : Growing A U) :
    Nonempty (Lead A U) := by
  let s := {l | ∃ v, OpenSea A U v ∧ ∃ c : Chime A v, c.key = l}
  have finite : s.Finite := by
    refine (finite_key A (by omega)).subset ?_
    rintro _ ⟨v, hv, h⟩
    exact ⟨v, unison clear hv, h⟩
  let S := finite.toFinset
  let P (p) := (pulse_exists A hd p).some
  obtain ⟨B, C, hB, hC⟩ := grow (S.sup cost)
  have all : ∀ᶠ p : Nat.Primes in cofinite, ∃ l : S,
      ∀ g ∈ U.map (A.ρₙ p), heard k(p) l.val (P p).m g := by
    filter_upwards [hC, eventually_large (S.card * C^2)] with p hp ge
    simp only [Subtype.exists, exists_prop]
    apply hp.of_cover (A.finrank_short p) S hB (by rwa [Nat.card_zmod]) (P p).low
    intro g hg
    obtain ⟨v, hv, c, h⟩ := (P p).cheb ho hg
    refine ⟨c.key, finite.mem_toFinset.mpr ⟨v, hv, c, rfl⟩, h _ ⟨.refl _, ?_⟩⟩
    simp [Chime.key]
  obtain ⟨⟨l, hl⟩, freq⟩ := frequently_exists.mp all.frequently
  obtain ⟨v, hv, c, rfl⟩ := finite.mem_toFinset.mp hl
  refine ⟨v, c, hv, unison clear hv, ?_⟩
  intro w hw b
  obtain ⟨p, h, ne, hb⟩ := (freq.and_eventually
    ((eventually_cofinite_ne w).and (b.generic c.key))).exists
  have hf := h _ ⟨_, hw.2.2, rfl⟩
  rw [heard, (P p).at_frob ne] at hf
  exact hb hf

namespace Lead

variable (L : Lead A U)

lemma radiant (K : Type) [Field K] : Radiant K L.c.key := by
  intro z
  refine ⟨⟨_, ?_, fun _ => pow_ne_zero _ z.ne_zero⟩, rfl⟩
  rintro ⟨x, y⟩ h
  change play _ x = play _ y
  rw [play_meter, play_meter, L.c.balanced _ _ h]

/-- Pair the weights, and test the ratio character on the distinguished point.
Nonidentity here uses the prohibition on square roots. -/
lemma partners {K : Type} [Field K] (q : Note K L.c.key)
    {d : ℕ} (hd : 1 ≤ d) (hs : Sharp L.c.key d q.t) :
    Partners K L.c.key := by
  intro i
  obtain ⟨j, h⟩ := L.c.partner i
  refine ⟨j, ⟨q, ?_⟩, ?_⟩
  · intro e
    have eq := hs.separates hd _ _ e
    have H : L.c.t (some i) = L.c.t (some j) := by simpa [key, scale] using eq
    exact L.c.unsquared L.solo i (by rw [sq, ←h, H])
  · intro t ht
    have x : (({some i} + {some j} : Bar (2 * A.dim)), {none}) ∈ L.c.key := by
      simpa [key, scale, play]
    simpa [scale, play] using ht x

theorem visible [U.Normal] (ho : IsOpen (U : Set (GalAbs ℚ))) (hd : 0 < A.dim)
    (grow : Growing A U) :
    ∃ B C, ∀ᶠ p : Nat.Primes in cofinite, ∀ P : Pulse A p,
      Nonempty (Bowl k(p) L.c.key (U.map (A.ρₙ p)) B C P.m) := by
  obtain ⟨B, C, hB, hC⟩ := grow (distance L.c.key)
  refine ⟨B, C, ?_⟩
  filter_upwards [hC, eventually_large (2 * A.dim), eventually_cofinite_ne L.v,
    L.c.sharp B] with p w ge ne sharp P
  let x := (ratPlace L.v).arithFrob
  let g := A.ρₙ p x
  obtain ⟨e⟩ := L.c.echo_exists ne
  have nz (i) : e.note i ≠ 0 := by
    cases i with
    | some i =>
      apply slot_ne _ (taller k(p) g)
      rw [taller_charpoly]
      exact e.shape.symm
    | none =>
      rw [e.depth, ←P.at_frob ne, P.eval]
      exact (_root_.map_ne_zero _).mpr (Units.ne_zero _)
  let q : Note k(p) L.c.key := ⟨e.note, e.on_key, nz⟩
  have hs : Sharp L.c.key B q.t := sharp e
  refine bowl (A.finrank_short p) (by omega) (by rw [Nat.card_zmod];exact ge.le)
    hB w P.low ?_ (L.radiant _) (L.partners q ((le_distance _).trans hB) hs)
    g ⟨x, L.good.2.2, rfl⟩ ?_ q hs e.shape.symm ((P.at_frob ne).trans e.depth.symm)
  · intro y hy
    obtain ⟨v, hv, c, h⟩ := P.cheb ho hy
    exact h _ (L.echoes hv c)
  · intro k
    unfold g
    rw [←map_pow, P.eval, P.eval, map_pow]
    rfl

end Lead

variable (A)

theorem wake (hd : 0 < A.dim) (U₀ : Subgroup (GalAbs ℚ))
    (ho : IsOpen (U₀ : Set (GalAbs ℚ))) :
    ∃ U : Subgroup (GalAbs ℚ), U ≤ U₀ ∧ IsOpen (U : Set (GalAbs ℚ)) ∧ U.Normal ∧
    ∃ (L : Lead A U) (B C : ℕ), ∀ᶠ p : Nat.Primes in cofinite, ∀ P : Pulse A p,
      Nonempty (Bowl k(p) L.c.key (U.map (A.ρₙ p)) B C P.m) := by
  let U' := U₀ ⊓ (A.ρₙ 3).ker ⊓ (A.ρₙ 5).ker
  have ho' : IsOpen (U' : Set (GalAbs ℚ)) := by
    apply Subgroup.isOpen_of_mem_nhds
    filter_upwards [ho.mem_nhds (U₀.one_mem), (A.lc_ρₙ 3).eventually_eq 1,
      (A.lc_ρₙ 5).eventually_eq 1] with g hg h e
    exact ⟨⟨hg, h.trans (map_one _)⟩, e.trans (map_one _)⟩
  obtain ⟨U, hu, ho, hn, grow⟩ := growth A U' ho'
  obtain ⟨L⟩ := lead ho hd ⟨fun _ h => (hu h).1.2, fun _ h => (hu h).2⟩ grow
  exact ⟨U, fun _ h => (hu h).1.1, ho, hn, L, L.visible ho hd grow⟩

lemma census (U₀ : Subgroup (GalAbs ℚ))
    (ho : IsOpen (U₀ : Set (GalAbs ℚ))) (hn : U₀.Normal) :
    ∃ U : Subgroup (GalAbs ℚ), U ≤ U₀ ∧ IsOpen (U : Set (GalAbs ℚ)) ∧ U.Normal ∧
    ∃ C : ℕ, ∀ᶠ p : Nat.Primes in cofinite,
      (scalars (U.map (A.ρₙ p))).index ≤ C ∧
      let J := (U ⊓ (cycMod ℚ p).ker).map (A.ρₙ p)
      p.val * {g : J | ¬ FreePart g.val}.ncard ≤ 2 * C ^ 3 * Nat.card J := by
  rcases Nat.eq_zero_or_pos A.dim with hd|hd
  · refine ⟨U₀, le_rfl, ho, hn, 1, .of_forall fun p => ?_⟩
    have : Subsingleton (A.Short p) := finrank_zero_iff.mp ((A.finrank_short p).trans (by omega))
    constructor
    · suffices scalars (U₀.map (A.ρₙ p)) = ⊤ by rw [this, Subgroup.index_top]
      refine top_unique (fun z _ => ?_)
      exact ⟨1, U₀.one_mem, LinearEquiv.ext fun _ => Subsingleton.elim ..⟩
    · intro J
      have : {g : J | ¬ FreePart g.val} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun g h ↦ h (fun x _ ↦ Subsingleton.elim ..))
      simp [this]
  obtain ⟨U, hu, ho, hn, L, B, C, hC⟩ := wake A hd U₀ ho
  refine ⟨U, hu, ho, hn, C, ?_⟩
  filter_upwards [hC] with p hp
  obtain ⟨P⟩ := pulse_exists A hd p
  obtain ⟨S⟩ := hp P
  exact ⟨S.bright.scalar_index, rare_bad _ _ _ _ S.bright P.wave⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
