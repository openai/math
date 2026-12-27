module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Neighbors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Raw.Boundary

/-!
# Transfer between packet symbols and power classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {p q : Nat.Primes} {t : Packet p} {m : ℕ} {U V : Level}

lemma Power.prime (p : Nat.Primes) : Power p p.val := ⟨1, (pow_one _).symm⟩
lemma Power.pow (p : Nat.Primes) (n : ℕ) : Power p (p.val^n) := ⟨n,rfl⟩

lemma Power.primeTo (hm : Power p m) (hne : q ≠ p) : ¬ q.val ∣ m := by
  obtain ⟨n,rfl⟩ := hm
  intro h
  exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
    (q.prop.dvd_of_dvd_pow h)))

lemma corr_hecke (hU : U q = ⊤) : Corr U U (neighbor q) :=
  ⟨fun hg => neighbor_perm hU hg⟩

namespace Links

variable {a b : Raw (PMod p)} {y : Kummer m U}

lemma hecke (h : Links a y) (hU : U q = ⊤) :
    Links (hecke q a) (Kum.map (corr_hecke hU).prod y) := by
  rw [hecke_eq_sum]
  exact h.transfer _

private lemma loc_zero (h : Links a (0 : Kummer m U)) (hm : Power p m) (t : Packet p) :
    Raw.loc t a = 0 := by
  have hb : Raw.Boundary a :=
    ⟨U, fun g r hr c => h.boundary hm g c r (by rwa [← mul_assoc])⟩
  exact hb.loc_zero t

private lemma loc_eq (h : Links a y) (k : Links b y) (hm : Power p m) (t : Packet p) :
    Raw.loc t a = Raw.loc t b := by
  rw [← sub_eq_zero, ← map_sub]
  exact loc_zero (by simpa using h.sub k) hm t

private lemma project (h : Links a y) (hm : Power p m) (hy : y.Centered) (t : Packet p) :
    ∃ x : H t, Raw.loc t a = x.raw ∧ Fixed U x := by
  have hc : Central (Raw.loc t a) := by
    intro g hg
    rw [← Raw.loc_translate]
    have k := h.deck (Subgroup.center_le_normalizer _ hg)
    rw [hy g hg] at k
    exact k.loc_eq h hm t
  exact ⟨H.mk _ hc (Raw.localized_loc ..), rfl, H.fixed_raw.mp (Raw.fixed_loc t h.fixed)⟩

private lemma pair (σ : ℂ ≃+* ℂ) (h : Links a y) (k : Links b (σ • y)) (t : Packet p) :
    ∃ y' : Kummer m U, Links (Raw.loc t a) y' ∧ Links (Raw.loc t b) (σ • y') := by
  refine Raw.rel_loc_pair t
    (R := fun c d => ∃ z : Kummer m U, Links c z ∧ Links d (σ • z)) ?_ ?_ ⟨y, h, k⟩
  · rintro _ _ _ _ ⟨_,ha,hc⟩ ⟨_,hb,hd⟩
    exact ⟨_, ha.sub hb, by rw [smul_sub]; exact hc.sub hd⟩
  · apply U.full.mono
    rintro q hU _ _ ⟨_,ha,hc⟩
    exact ⟨_, ha.hecke hU, by rw [Kum.gal_prod]; exact hc.hecke hU⟩

end Links

/-- Dictionary relation for packet symbols. -/
def Matches (x : H t) (y : Kummer m U) : Prop := Links x.raw y

namespace Matches

variable {x x' : H t} {y y' : Kummer m U}

lemma links (h : Matches x y) : Links x.raw y := h

lemma fixed (h : Matches x y) : Fixed U x := H.fixed_raw.mp h.links.fixed

lemma killed (h : Matches x y) : m • x = 0 :=
  H.raw_injective (by rw [map_nsmul, map_zero]; exact h.links.killed)

lemma left (h : Matches x y) (k : Matches x' y) (hm : Power p m) : x = x' :=
  H.raw_injective (by simpa using h.links.loc_eq k.links hm t)

lemma right (h : Matches x y) (k : Matches x y') (hm : Power p m) : y = y' :=
  h.links.unique k.links hm.pos

lemma iff_eq (h : Matches x y) (k : Matches x' y') (hm : Power p m) : x = x' ↔ y = y' :=
  ⟨by rintro rfl; exact h.right k hm, by rintro rfl; exact h.left k hm⟩

lemma zero : Matches (0 : H t) (0 : Kummer m U) := by rw [Matches,map_zero]; exact .zero

lemma iff_zero (h : Matches x y) (hm : Power p m) : x = 0 ↔ y = 0 :=
  h.iff_eq .zero hm

lemma add (h : Matches x y) (k : Matches x' y') : Matches (x+x') (y+y') := by
  rw [Matches,map_add]; exact h.links.add k.links

lemma sub (h : Matches x y) (k : Matches x' y') : Matches (x-x') (y-y') := by
  rw [Matches,map_sub]; exact h.links.sub k.links

lemma neg (h : Matches x y) : Matches (-x) (-y) := by rw [Matches,map_neg]; exact h.links.neg

lemma zsmul (h : Matches x y) (n : ℤ) : Matches (n • x) (n • y) := by
  rw [Matches,map_zsmul]; exact h.links.zsmul n

lemma nsmul (h : Matches x y) (n : ℕ) : Matches (n • x) (n • y) := by simpa using h.zsmul n

lemma sum {ι : Type*} {x : ι → H t} {y : ι → Kummer m U} {s : Finset ι}
    (h : ∀ i ∈ s, Matches (x i) (y i)) :
    Matches (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (t := t) (m := m) (U := U)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma shift (h : Matches x y) (g : G) (hg : Shift U V g) :
    Matches (g • x) (Kum.map (shift g hg) y) := by
  rw [Matches,H.raw_translate]
  exact h.links.shift hg

lemma pull (h : Matches x y) (le : V ≤ U) :
    Matches x (Kum.map (pull le) y) := h.links.pull le

lemma deck (h : Matches x y) (g : G) (hg : g ∈ Subgroup.normalizer U.sub) :
    Matches (g • x) (Kum.map (deck g hg) y) := by
  rw [Matches,H.raw_translate]
  exact h.links.deck hg

lemma up {n : ℕ} (h : Matches x y) (e : m ∣ n) :
    Matches x (Kum.up e y) := h.links.up e

lemma transfer {ι : Type} [Fintype ι] {g : ι → G} (h : Matches x y) (c : Corr U V g) :
    Matches (∑ i, g i • x) (Kum.map c.prod y) := by
  simpa only [Matches,map_sum,H.raw_translate] using h.links.transfer c

lemma hecke (h : Matches x y) (hU : U q = ⊤) :
    Matches (hecke q x) (Kum.map (corr_hecke hU).prod y) := by
  rw [Matches,H.raw_hecke]; exact h.links.hecke hU

lemma centered (h : Matches x y) (hm : Power p m) : y.Centered := by
  intro g hg
  have k := h.deck g (Subgroup.center_le_normalizer _ hg)
  rw [x.central g hg] at k
  exact k.right h hm

/-- Lift Galois transforms to the packet if one can lift to raw symbols. -/
lemma lift_gal (h : Matches x y) (hm : Power p m) (σ : ℂ ≃+* ℂ)
    (lift : ∃ b : Raw (PMod p), Links b (σ • y)) :
    ∃ x' : H t, Matches x' (σ • y) := by
  obtain ⟨b,k⟩ := lift
  obtain ⟨x',hx',-⟩ := k.project hm ((h.centered hm).gal σ) t
  obtain ⟨z,hz,hz'⟩ := h.links.pair σ k t
  rw [Raw.loc_raw] at hz
  rw [hz.unique h.links hm.pos, hx'] at hz'
  exact ⟨x', hz'⟩

/-- Lift an old-class expression to the packet if one can lift both terms to
raw symbols, provided they’re separately centered. -/
lemma lift_old (h : Matches x y) (hm : Power p m)
    (le : U ≤ V) {g : G} (hg : g ∈ Subgroup.normalizer U.sub)
    {a b : Kummer m V} (ha : a.Centered) (hb : b.Centered)
    (eqn : Kum.map (E.pull le) a + Kum.map (E.deck g hg) (Kum.map (E.pull le) b) = y)
    (la : ∃ a' : Raw (PMod p), Links a' a)
    (lb : ∃ b' : Raw (PMod p), Links b' b) :
    ∃ c d, Fixed V c ∧ Fixed V d ∧ c + g • d = x := by
  obtain ⟨a',la⟩ := la
  obtain ⟨b',lb⟩ := lb
  obtain ⟨c,ec,hc⟩ := la.project hm ha t
  obtain ⟨d,ed,hd⟩ := lb.project hm hb t
  have k := (la.pull le).add ((lb.pull le).deck hg)
  rw [eqn] at k
  refine ⟨c,d,hc,hd,H.raw_injective ?_⟩
  simpa only [map_add,H.raw_translate,Raw.loc_translate,ec,ed,Raw.loc_raw] using k.loc_eq h.links hm t

/-- Compare any two realizations in one level and exponent. -/
lemma eq_gal (hm : Power p m) {n : ℕ} (hn : Power p n) (σ : ℂ ≃+* ℂ)
    {z : Kummer n V} {x'' : H t}
    (h : Matches x y) (k : Matches x' (σ • y))
    (h' : Matches x z) (k' : Matches x'' (σ • z)) :
    x' = x'' := by
  have hm' : m ∣ m*n := dvd_mul_right ..
  have hn' : n ∣ m*n := dvd_mul_left ..
  have hp : Power p (m*n) := by
    obtain ⟨a,rfl⟩ := hm
    obtain ⟨b,rfl⟩ := hn
    exact ⟨_, (pow_add _ a b).symm⟩
  have le : U ⊓ V ≤ U := inf_le_left
  have re : U ⊓ V ≤ V := inf_le_right
  have e := ((h.up hm').pull le).right ((h'.up hn').pull re) hp
  apply (((k.up hm').pull le).iff_eq ((k'.up hn').pull re) hp).mpr
  simpa only [Kum.gal_pull,Kum.gal_up] using congrArg (σ • ·) e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Matches
