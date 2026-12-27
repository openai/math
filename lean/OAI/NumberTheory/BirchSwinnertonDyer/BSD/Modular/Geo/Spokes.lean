module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Targets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameCyclo

/-!
# Inputs and consequences of the q-expansion angle calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {q : Nat.Primes}

namespace E

variable {U : Level}

lemma dvd_of_eval {f g : E U}
    (h : ∀ k, eval (includeG k) f = 0 → eval (includeG k) g = 0) : f ∣ g := by
  refine ⟨recip f * g, ext fun k => ?_⟩
  by_cases hf : eval (includeG k) f = 0
  · simp [hf,h k hf]
  · simp [← mul_assoc,hf]

lemma eval_zero_iff (f : E U) {k l : Khat} (he : k.det = l.det) :
    eval (includeG k) f = 0 ↔ eval (includeG l) f = 0 := by
  obtain ⟨N,hN,le⟩ := U.exists_principal_le
  have : NeZero N := ⟨hN⟩
  obtain ⟨γ,hγ⟩ := GF.exists_red (Khat.reduce N (k*l⁻¹)) (by rw [Khat.det_reduce]; simp [he])
  rw [eval_same_red le f (l := Khat.int γ * l) (by rw [map_mul, red_int,hγ]; simp),
      eval_int,map_eq_zero]

lemma sl_kernel (v : Widget q (E U)) {k : Khat} (hk : k.det = 1)
    (h : includeG k ∈ Subgroup.normalizer U.sub) :
    (v.comap (deck (includeG k) h).toAlgHom).ker = v.ker := by
  ext f
  let g := deck (includeG k) h f
  have he (l) : eval (includeG l) g = 0 ↔ eval (includeG l) f = 0 := by
    unfold g
    rw [eval_deck_int]
    exact eval_zero_iff f (by simp [hk])
  rw [Widget.mem_ker,Widget.mem_ker]
  change v g = 0 ↔ v f = 0
  constructor
  · obtain ⟨a,ha⟩ := dvd_of_eval (fun k => (he k).mp)
    intro hv
    exact (congrArg v ha).trans (by rw [map_mul,hv,zero_mul])
  · obtain ⟨a,ha⟩ := dvd_of_eval (fun k => (he k).mpr)
    intro hv
    rw [ha,map_mul,hv,zero_mul]

lemma pins_good (good : Bad.Good q (j U)) {k : Khat} (hk : k.det = 1)
    (h : includeG k ∈ Subgroup.normalizer U.sub) :
    Bad.Pins q (j U) (deck (includeG k) h) := by
  intro v hv
  exact DFunLike.congr_fun (good.unique
    (by rw [Widget.gauss_comap]; simpa) hv (sl_kernel v hk h))

end E

namespace Stage

/-- The angle assertions about Gauss reduction at cusp tags.
These do not yet use good reduction of the marked base itself. -/
structure Spokes (s : Stage q) : Prop where
  plus : Bad.Plus (j s.G) (j s.I) (E.pull s.IG) s.Plus
  signs {v : Widget q (E s.I)} (hv : v.Gauss (j s.I)) :
    s.Plus v ∨ s.Plus (v.comap s.w.toAlgHom)
  hush_W {m : ℕ} (hm : ¬ q.val ∣ m) (x : Kummer m s.G) :
    s.Hush (Fq q • s.W (s.pull x) - q.val • s.pull x)
  hush_Tr {m : ℕ} (hm : ¬ q.val ∣ m) (x : Kummer m s.I) :
    s.Hush (s.pull (s.Tr x) - (x + Fq q • s.W x))
  hush_inertia {m : ℕ} (hm : ¬ q.val ∣ m) (x : Kummer m s.I) {τ : Gq q} (hτ : τ ∈ Iq q) :
    s.Hush (τ • x - x)
  inertia : Bad.ProxInertia (j s.I) (localGal q s.I)
  outer {τ : Gq q} (hτ : τ ∈ Iq q) :
    Bad.ProxOuter s.deckF (j s.F) (localGal q s.F τ) (tameCyclo q τ)

variable (s : Stage q)

lemma away_commute {l : Nat.Primes} (hl : l ≠ q) (g : GL2 ℤ_[l]) :
    Commute (hereK l g) (weyl q) :=
  here_commute (by simp [hl])

lemma away_normal {l : Nat.Primes} (hl : l ≠ q) (g : GL2 ℤ_[l]) :
    hereK l g ∈ Subgroup.normalizer s.I.sub := by
  rw [← include_hereHat]
  exact s.normalI _ (by simp [hl.symm])

namespace Spokes

variable {s} (h : Spokes s) {m : ℕ}

include h

lemma all_silent {x : Kummer m s.I} (a : s.Hush x) (b : s.Hush (s.W x)) :
    ∀ v : Widget q (E s.I), v.Gauss (j s.I) → v.Silent x :=
  fun _ hv => a.silent b (h.signs hv)

lemma hush_detect (good : Bad.Good q (j s.G)) (hm : ¬ q.val ∣ m)
    {x : Kummer m s.G} (cx : x.Clean ℂ) (hx : s.Hush (s.pull x)) : x = 0 := by
  apply good.detect hm cx
  intro v hv
  obtain ⟨w,hw,rfl⟩ := (h.plus.unique _ hv).exists
  exact (Widget.silent_map_iff _ (fun _ => rfl) (h.plus.dense _ hw)).mp (hx _ hw)

lemma pins_sl (good : Bad.Good q (j s.G)) (k : Khat)
    (hd : k.det = 1) (hn : includeG k ∈ Subgroup.normalizer s.I.sub)
    (hc : Commute (includeG k) (weyl q)) :
    Bad.Pins q (j s.I) (deck (includeG k) hn) := by
  have main {v} (hv : s.Plus v) :
      ∀ f : E s.I, v (deck (includeG k) hn f) = v f := by
    refine DFunLike.congr_fun ((h.plus.unique _ (h.plus.image _ hv)).unique
      (y₁ := v.comap (deck (includeG k) hn).toAlgHom) ⟨?_,?_⟩ ⟨hv,rfl⟩)
    · exact (plus_equiv _ (deck_j _ _) (s.deck_w hn hc)).mpr hv
    · refine Widget.ext fun f => ?_
      change v (deck _ _ (E.pull s.IG f)) = _
      rw [← pull_deck _ _ _ (s.normalG k)]
      exact pins_good good hd _ _ (h.plus.image _ hv) f
  intro v hv f
  rcases h.signs hv with hv|hv
  · exact main hv f
  · obtain ⟨g,rfl⟩ := s.w.surjective f
    rw [s.deck_w hn hc]
    exact main hv g

lemma pins (good : Bad.Good q (j s.G)) {l : Nat.Primes} (hl : l ≠ q)
    (g : GL2 ℤ_[l]) (hg : g.det = 1) :
    Bad.Pins q (j s.I) (deck (hereK l g) (s.away_normal hl g)) := by
  have hd : (hereHat l g).det = 1 := by
    funext r
    rcases eq_or_ne r l with rfl|hr <;> simp [*]
  simpa only [include_hereHat] using h.pins_sl good _ hd
    (by rw [include_hereHat]; exact s.away_normal hl g)
    (by rw [include_hereHat]; exact away_commute hl g)

lemma unram (good : Bad.Good q (j s.G)) (hm : ¬ q.val ∣ m)
    {x : Kummer m s.G} (cx : x.Clean ℂ) {τ : Gq q} (hτ : τ ∈ Iq q) : τ • x = x := by
  apply sub_eq_zero.mp
  apply h.hush_detect good hm ((cx.galAt τ).sub cx)
  rw [map_sub, ← galAt_pull]
  exact h.hush_inertia hm _ hτ

lemma hush_W' (hm : ¬ q.val ∣ m) (x : Kummer m s.G) :
    s.Hush (s.W (s.pull x) - s.pull (q.val • (Fq q)⁻¹ • x)) := by
  simpa only [smul_sub,inv_smul_smul,smul_comm _ q.val, map_nsmul, galAt_pull]
    using (h.hush_W hm x).galAt (Fq q)⁻¹

lemma es (good : Bad.Good q (j s.G)) (hm : ¬ q.val ∣ m)
    {x : Kummer m s.G} (cx : x.Clean ℂ) (cen : x.Centered)
    (ct : (s.Tr (s.W (s.pull x))).Clean ℂ) :
    s.Tr (s.W (s.pull x)) = Fq q • x + q.val • (Fq q)⁻¹ • x := by
  apply sub_eq_zero.mp
  apply h.hush_detect good hm (ct.sub ((cx.galAt _).add ((cx.galAt _).nsmul _)))
  have a := h.hush_Tr hm (s.W (s.pull x))
  rw [cen.pullI.W_W, galAt_pull] at a
  rw [map_sub,map_add]
  convert a.add (h.hush_W' hm x) using 1
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage.Spokes
