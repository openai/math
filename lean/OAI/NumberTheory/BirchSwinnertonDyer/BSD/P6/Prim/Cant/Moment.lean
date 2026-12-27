module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Tally

/-!
# Limits of Kummer packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Filter Topology

variable {p : Primes} (i : ℤ_[p] →+* R) (o : Gauge)
variable {t : ℕ} {a b : Gauss ℤ} {T : Tint R}

private lemma eventual [NeZero t] (ha : Fits p a t) {n} (hn : 0 < n)
    (ht : Through T (height p t n)) (g : Γ) :
    ∀ᶠ m in atTop, packet i o T a (height p t m) g = packet i o T a (height p t n) g := by
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [show height p t (m+1) = p.val * height p t m by rw [height,height,pow_succ',mul_left_comm],
      packet_raise i o (ha.good m) (ht.more (height_mono p t hm)), ih]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (hn.trans_le hm).ne') _

variable [TopologicalSpace R]

/-- Kummer moment. Stabilizes at every precision. -/
def moment (T : Tint R) (a : Gauss ℤ) (t : ℕ) (g : Γ) : Gauss R :=
  lim ((Ultrafilter.of (atTop : Filter ℕ)).map
    (fun n => packet i o T a (height p t n) g) : Filter _)

variable [Tight R]

open IsLocalRing

private abbrev proj (R : Type) [CommRing R] [TopologicalSpace R] [Tight R] (k : ℕ) :=
  Ideal.Quotient.mk (maximalIdeal R ^ k)

omit [Palette] in
private lemma bdry₀ : IsClosedEmbedding (fun x k => proj R k x) := by
  have h := Tight.layer_embedding R R
  have e : Tight.layer R R = fun k => maximalIdeal R ^ k := funext (Tight.layer_self R)
  rw [e] at h
  exact h

private lemma pcont (k : ℕ) : Continuous (gMap (proj R k)) :=
  continuous_gMap (Submodule.continuous_mkQ _)

private lemma bdry : IsClosedEmbedding (fun x k => gMap (proj R k) x) := by
  have : ∀ k, DiscreteTopology (R ⧸ maximalIdeal R ^ k) := Tight.discrete_level R
  exact (continuous_pi pcont).isClosedEmbedding fun x y h => QuadraticAlgebra.ext
    (bdry₀.injective (funext fun k => congrArg QuadraticAlgebra.re (congrFun h k)))
    (bdry₀.injective (funext fun k => congrArg QuadraticAlgebra.im (congrFun h k)))

private lemma ultra (g : Γ) :
    Tendsto (fun n => packet i o T a (height p t n) g)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (moment i o T a t g)) :=
  (Ultrafilter.map _ _).le_nhds_lim

variable [NeZero t]

lemma map_moment [TopologicalSpace S] [Tight S] (f : R →+* S)
    {j : ℤ_[p] →+* S} (hi : ∀ x, f (i x) = j x) (g : Γ) :
    gMap f (moment i o T a t g) = moment j o (T.move f) a t g := by
  apply tendsto_nhds_unique _ (ultra j o g)
  apply (((continuous_gMap (Tight.continuous f)).tendsto (moment i o T a t g)).comp
    (ultra i o g)).congr'
  exact Eventually.of_forall fun n => by
    rw [Function.comp_apply, map_packet, show f.comp i = j from RingHom.ext hi]

lemma moment_eq (ha : Fits p a t) {n} (hn : 0 < n) (ht : Through T (height p t n)) (g : Γ) :
    moment i o T a t g = packet i o T a (height p t n) g :=
  tendsto_nhds_unique (ultra i o g)
    ((tendsto_nhds_of_eventually_eq (eventual i o ha hn ht g)).mono_left (Ultrafilter.of_le _))

variable (ht : Sight p T t) (ha : Fits p a t)
include ht

private lemma factors (k : ℕ) :
    ∀ᶠ n in atTop, Through (T.move (proj R k)) (height p t n) :=
  have := Tight.discrete_level R k
  (ht.move (pcont k)).eventually

include ha

private lemma stable (k : ℕ) :
    ∀ᶠ n in atTop, ∀ g, gMap (proj R k) (moment i o T a t g) =
      gMap (proj R k) (packet i o T a (height p t n) g) := by
  filter_upwards [eventually_gt_atTop 0, factors ht k] with n hn hf
  intro g
  have := Tight.discrete_level R k
  have pc : Continuous (gMap (proj R k)) := pcont k
  refine tendsto_nhds_unique ((pc.tendsto _).comp (ultra i o g))
    ((tendsto_nhds_of_eventually_eq (l := atTop) ?_).mono_left (Ultrafilter.of_le _))
  simp only [Function.comp_apply, map_packet]
  exact eventual _ o ha hn hf g

lemma uniform (U : Set (Gauss R)) (hU : U ∈ 𝓝 0) :
    ∀ᶠ n in atTop, ∀ g, packet i o T a (height p t n) g - moment i o T a t g ∈ U := by
  have e : Tendsto (fun x : ℕ × Γ => packet i o T a (height p t x.1) x.2 - moment i o T a t x.2)
      (atTop ×ˢ 𝓟 Set.univ) (𝓝 0) := by
    rw [bdry.tendsto_nhds_iff, tendsto_pi_nhds]
    intro k
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [tendsto_fst.eventually (stable i o ht ha k)] with x hx
    rw [Function.comp_apply, map_sub, map_zero, hx, sub_self]
  simpa only [eventually_prod_principal_iff, Set.mem_univ, forall_true_left] using
    e.eventually (eventually_mem_set.mpr hU)

lemma tendsto_moment (g : Γ) :
    Tendsto (fun n => packet i o T a (height p t n) g) atTop (𝓝 (moment i o T a t g)) := by
  rw [bdry.tendsto_nhds_iff, tendsto_pi_nhds]
  exact fun k => tendsto_nhds_of_eventually_eq
    ((stable i o ht ha k).mono fun _ h => (h g).symm)

lemma continuous_moment : Continuous (moment i o T a t) := by
  rw [bdry.continuous_iff, continuous_pi_iff]
  intro k
  obtain ⟨n,h⟩ := (stable i o ht ha k).exists
  simp only [Function.comp_apply, h]
  have pc : Continuous (gMap (proj R k)) := pcont k
  apply pc.comp
  change Continuous (fun g => packet i o T a (height p t n) g)
  simp only [pkt]
  refine continuous_finsetSum _ fun u _ => continuous_const.mul ?_
  have hi : Continuous (up i) := continuous_gauss (Tight.continuous i) continuous_const
  exact hi.comp (Gauge.k_continuous p (dark o (ha.good n) u))

lemma moment_mul {g : Γ} (hg : g ∈ gSub) (h : Γ) :
    moment i o T a t (g * h) =
      moment i o T a t g + up i (κ p g) * T.val g * moment i o T a t h := by
  refine bdry.injective (funext fun k => ?_)
  obtain ⟨n,hs,hf⟩ := ((stable i o ht ha k).and (factors ht k)).exists
  simp only [map_add, map_mul, hs, map_packet]
  rw [packet_mul _ o (ha.good n) hf hg, up, up,
    RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, gMap_algebraMap]
  rfl

lemma moment_vic (g : Γ) :
    moment i o T a t (c * g) = -star (moment i o T (star a) t g) := by
  refine bdry.injective (funext fun k => ?_)
  obtain ⟨n,hs,hs',hf⟩ := ((stable i o ht ha k).and
    ((stable i o ht ha.starred k).and (factors ht k))).exists
  simp only [map_neg, gMap_star, hs, hs', map_packet]
  exact packet_vic _ o (ha.good n) hf g

lemma moment_conj : moment i o T a t c = 0 :=
  tendsto_nhds_unique (tendsto_moment i o ht ha _) (tendsto_nhds_of_eventually_eq
    (Eventually.of_forall fun n => packet_conj _ _ (ha.good n)))

omit ht ha [NeZero t] [Palette] in
lemma not_height {q : Primes} (ne : q ≠ p) (nd : ¬ q.val ∣ t)
    (n : ℕ) : ¬ q.val ∣ height p t n := fun h =>
  ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
    (q.prop.dvd_of_dvd_pow ((q.prop.dvd_mul.mp h).resolve_left nd))))

lemma moment_quiet {q : Primes} (ne : q ≠ p) (nd : ¬ q.val ∣ t)
    {g : Γ} (hg : g ∈ (ratPlace q).inertia) : moment i o T a t g = 0 := by
  apply tendsto_nhds_unique (tendsto_moment i o ht ha g)
  exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n =>
    packet_quiet i o (ha.good n) ne (not_height ne nd n) hg)

lemma moment_smooth (hb : Fits p b t) (g : Γ) :
    toll T b * moment i o T a t g = toll T a * moment i o T b t g := by
  refine bdry.injective (funext fun k => ?_)
  obtain ⟨n,hs,hs',hf⟩ := ((stable i o ht ha k).and
    ((stable i o ht hb k).and (factors ht k))).exists
  simp only [map_mul, map_toll, hs, hs', map_packet]
  exact packet_smooth _ o (ha.good n) hf (hb.good n) g

omit ht [NeZero t] in
lemma Fits.mul {q : ℕ} (hc : (gNorm a).Coprime q) : Fits p a (q * t) :=
  ⟨ha.toCleans, ha.base.trans (dvd_mul_left ..), hc.mul_right ha.clean⟩

lemma moment_extra {q : Primes} (hc : (gNorm a).Coprime q.val)
    (ne : q ≠ p) (nd : ¬ q.val ∣ t) (g : Γ) :
    moment i o T a (q.val * t) g = fee T q * moment i o T a t g := by
  refine bdry.injective (funext fun k => ?_)
  obtain ⟨n,hs,hs',hf⟩ := ((stable i o (ht.mono (dvd_mul_left ..)) (ha.mul hc) k).and
    ((stable i o ht ha k).and (factors ht k))).exists
  simp only [map_mul, map_fee, hs, hs', map_packet]
  rw [show height p (q.val * t) n = q.val * height p t n from mul_assoc ..]
  exact packet_extra _ o (ha.good n) hf hc (not_height ne nd n) g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
