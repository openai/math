module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Packet

/-!
# Transfer Artin–Schreier closure by counting bounded-break characters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

namespace Column
open IsUltrametricDist
variable {H K : Level p} {C : Column p} {σ : J p} {b : ℕ} {t x : C.F}
variable {ψ : J p → ZMod p} {y : C.F}
variable {f g : Packet p} {m : ℕ}

/-- Packet f corresponds to character ψ. -/
def Entry (C : Column p) (H : Level p) (t : C.F)
    (ψ : J p → ZMod p) (f : Packet p) : Prop :=
  Clean f ∧ ∃ y, C.Reads H ψ y ∧ C.wp y = C.evalAt t f

lemma Entry.clean (e : C.Entry H t ψ f) : Clean f := e.1

lemma Entry.psi (e : C.Entry H t ψ f) : Psi H ψ := by
  obtain ⟨_, h, _⟩ := e.2
  exact h.psi

lemma Entry.congr (e : C.Entry H t ψ f) {φ : J p → ZMod p} (h : ∀ σ ∈ H, ψ σ = φ σ) :
    C.Entry H t φ f := by
  obtain ⟨y, hy, he⟩ := e.2
  exact ⟨e.clean, y, hy.congr h, he⟩

lemma entry_exists (ht : t ∈ C.layer H) (hnt : ‖t‖ = ρ H) (h : Psi H ψ) :
    ∃ f, C.Entry H t ψ f := by
  obtain ⟨y, hy⟩ := C.exists_read h
  obtain ⟨f, hf, x, hx, he⟩ := decompose ht hnt hy.wp_mem
  exact ⟨f, hf, y - x, hy.sub hx, by rw [map_sub, ← he, add_sub_cancel_left]⟩

lemma entry_all (hc : C.Closed) (ht : t ∈ C.layer H) (hf : Clean f) :
    ∃ ψ, C.Entry H t ψ f := by
  obtain ⟨y, he : C.wp y = _⟩ := hc (C.evalAt t f)
  obtain ⟨ψ, h⟩ := exists_psi_read (he.symm ▸ evalAt_layer ht f)
  exact ⟨ψ, hf, y, h, he⟩

lemma Entry.unique (e : C.Entry H t ψ f) (e' : C.Entry H t ψ g)
    (hnt : ‖t‖ = ρ H) : f = g := by
  obtain ⟨x, hx, hx'⟩ := e.2
  obtain ⟨y, hy, hy'⟩ := e'.2
  exact sub_eq_zero.mp (packet_singular (e.clean.sub e'.clean) hnt
    (hx.sub_mem hy) (by rw [map_sub, map_sub, hx', hy']))

lemma Entry.injective (e : C.Entry H t ψ f) {φ : J p → ZMod p} (e' : C.Entry H t φ f) :
    ∀ σ ∈ H, ψ σ = φ σ := by
  obtain ⟨_, hx, hx'⟩ := e.2
  obtain ⟨_, hy, hy'⟩ := e'.2
  exact hx.unique hy (hx'.trans hy'.symm)

lemma Entry.surj_iff (e : C.Entry H t ψ f) (hnt : ‖t‖ = ρ H) :
    Surj H ψ ↔ f ≠ 0 := by
  obtain ⟨y, hy, he⟩ := e.2
  constructor
  · rintro ho rfl
    rw [map_zero, ← map_zero C.wp] at he
    obtain ⟨σ, hs, hn⟩ := ho.exists_ne
    exact hn (((hy.of_wp he.symm).fix hs).mp (smul_zero _))
  · intro hf
    exact hy.surj_pole (e.clean.degree hf) (by rw [he, norm_evalAt hnt hf])

lemma Entry.lower (e : C.Entry H t ψ f) (hnt : ‖t‖ = ρ H) (k : KernelOf H K ψ)
    (hσ : σ ∈ H) (hn : σ ∉ K) : C.Lower K σ f.natDegree := by
  have hf := (e.surj_iff hnt).mp (e.psi.surj hσ (k.ne hσ hn))
  obtain ⟨y, hy, he⟩ := e.2
  exact hy.lower_pole (e.clean.degree hf) (by rw [he, norm_evalAt hnt hf]) k hσ hn

private lemma reads_S (h : C.Reads H ψ y) (hσ : σ ∈ H) (m : ℕ) :
    adj (anchor p ^ m) σ • (C.S ^ m) y - (C.S ^ m) y = C.prime (ψ σ) := by
  rw [← S_pow_smul, ← map_sub, h σ hσ]
  have he : (C.S ^ m).toRingHom.comp C.prime = C.prime := Subsingleton.elim _ _
  exact DFunLike.congr_fun he _

lemma Entry.rational (e : C.Entry H t ψ f)
    (hs : Stable H (anchor p ^ m)) (ht : t ∈ C.fixed H m) (hnt : ‖t‖ = ρ H) :
    Rational m f ↔ ∀ σ ∈ H, ψ (adj (anchor p ^ m) σ) = ψ σ := by
  obtain ⟨y, hy, he⟩ := e.2
  constructor
  · intro hf σ hσ
    have hy' : C.Reads H ψ ((C.S ^ m) y) :=
      hy.of_wp (by rw [wp_S_pow, he, hf.fixed ht.2])
    exact C.prime.injective ((hy' _ (hs.mem.mpr hσ)).symm.trans (reads_S hy hσ m))
  · intro h
    have hy' : C.Reads H ψ ((C.S ^ m) y) := by
      intro τ hτ
      obtain ⟨σ, rfl⟩ := (adj (anchor p ^ m)).surjective τ
      rw [h σ (hs.mem.mp hτ)]
      exact reads_S hy (hs.mem.mp hτ) m
    exact rational_of_congr e.clean ht.2 hnt (hy'.sub_mem hy)
      (by rw [map_sub, wp_S_pow, he])

variable {D : Column p} {u : D.F}

lemma Entry.degree (e : C.Entry H t ψ f) (e' : D.Entry H u ψ g)
    (h : C.Match D) (hnt : ‖t‖ = ρ H) (hnu : ‖u‖ = ρ H) :
    f.natDegree = g.natDegree := by
  by_cases ho : Surj H ψ
  · obtain ⟨K, k⟩ := e.psi.exists_kernel
    obtain ⟨σ, hs, hn⟩ := ho.exists_ne
    exact ((h (e.psi.step k ho) hs (k.notMem hn)).mp (e.lower hnt k hs (k.notMem hn))).unique
      (e'.lower hnu k hs (k.notMem hn))
  · have hf : f = 0 := not_ne_iff.mp (mt (e.surj_iff hnt).mpr ho)
    have hg : g = 0 := not_ne_iff.mp (mt (e'.surj_iff hnu).mpr ho)
    rw [hf, hg]

private lemma surj_rel {A : Type} {V : Set A} (hv : V.Finite) (R : A → A → Prop)
    (tot : ∀ a ∈ V, ∃ b ∈ V, R a b) (inj : ∀ a a' b, R a b → R a' b → a = a') :
    ∀ b ∈ V, ∃ a ∈ V, R a b := by
  have : Finite V := hv
  have ex (a : V) : ∃ b : V, R a b := by simpa using tot a a.2
  choose f hf using ex
  have hi : Function.Injective f :=
    fun a b h => Subtype.ext (inj _ _ _ (hf a) (h.symm ▸ hf b))
  intro b hb
  obtain ⟨a, ha⟩ := (Finite.surjective_of_injective hi) ⟨b, hb⟩
  exact ⟨a, a.2, by simpa only [ha] using hf a⟩

/-- At given period: packets of bounded degree on the left give
characters of bounded break, giving packets of the same degree on
the right. This correspondence is injective, thus onto by finiteness. -/
private lemma all_right (h : C.Match D) (hc : C.Closed) (hm : 0 < m)
    (hs : Stable H (anchor p ^ m))
    (ht : t ∈ C.fixed H m) (hnt : ‖t‖ = ρ H)
    (hu : u ∈ D.fixed H m) (hnu : ‖u‖ = ρ H)
    (hg : Clean g) (hr : Rational m g) :
    ∃ ψ, D.Entry H u ψ g := by
  let R (f g : Packet p) := ∃ ψ, C.Entry H t ψ f ∧ D.Entry H u ψ g
  refine Exists.elim (surj_rel (finite_ball p hm g.natDegree) R ?_ ?_ g ⟨hg, le_rfl, hr⟩)
    (fun _ h => h.2.imp (fun _ e => e.2))
  · rintro a ⟨ha, hdeg, har⟩
    obtain ⟨ψ, ea⟩ := entry_all hc ht.1 ha
    obtain ⟨b, eb⟩ := entry_exists hu.1 hnu ea.psi
    exact ⟨b, ⟨eb.clean, (ea.degree eb h hnt hnu).symm.trans_le hdeg,
      (eb.rational hs hu hnu).mpr ((ea.rational hs ht hnt).mp har)⟩, ψ, ea, eb⟩
  · rintro a a' b ⟨_, ea, eb⟩ ⟨_, ea', eb'⟩
    exact (ea.congr (eb.injective eb')).unique ea' hnt

theorem closed_right (h : C.Match D) (hc : C.Closed) : D.Closed := by
  intro x
  obtain ⟨H, hx⟩ := D.smooth x
  obtain ⟨u, hu, hnu⟩ := D.parameter H
  obtain ⟨g, hg, y, -, he⟩ := decompose hu hnu hx
  obtain ⟨m, hm, hs, ⟨t, ht, hnt⟩, hu', he'⟩ :=
    (eventually_pos.and ((eventually_central H (anchor p)).and ((C.parameter_fixed H).and
      ((D.eventually_mem_fixed hu).and (D.eventually_S_pow_eq (D.evalAt u g)))))).exists
  have hr : Rational m g :=
    rational_of_congr hg hu'.2 hnu (zero_mem _) (by rw [map_zero, he', sub_self])
  obtain ⟨_, _, z, _, hz⟩ := all_right h hc hm hs.stable ht hnt hu' hnu hg hr
  exact ⟨y + z, show D.wp _ = _ by rw [map_add, hz, he]⟩

/-- A `σ`-fixed Artin–Schreier solution for every rational packet,
by trace and summation from solutions with higher Frobenius. -/
private lemma trace_packet (hf : Clean f) (hr : Rational m f)
    (h : ∀ n : ℕ, ¬ (p : ℕ) ∣ n → ∃ y, y ^ (p : ℕ) ^ m - y = t⁻¹ ^ n ∧ σ • y = y) :
    ∃ y, C.wp y = C.evalAt t f ∧ σ • y = y := by
  have one (n : ℕ) :
      ∃ y, C.wp y = C.κ (f.coeff n) * t⁻¹ ^ n ∧ σ • y = y := by
    by_cases hd : (p : ℕ) ∣ n
    · exact ⟨0, by simp [hf n hd]⟩
    obtain ⟨z, he, hz⟩ := h n hd
    refine ⟨_, (as_trace m (C.κ (f.coeff n) * z)).trans ?_, ?_⟩
    · rw [mul_pow, ← map_pow, mem_Fq.mp (hr n), ← mul_sub, he]
    · simp only [Finset.smul_sum, smul_pow', smul_mul', smul_κ, hz]
  choose y hy hy' using one
  exact ⟨∑ i ∈ Finset.range (f.natDegree + 1), y i, by simp [evalAt_eq, hy, hy', Finset.smul_sum]⟩

theorem vanish_trace
    (hs : Stable H (anchor p ^ m)) (ht : t ∈ C.fixed H m) (hnt : ‖t‖ = ρ H)
    (hσ : σ ∈ H)
    (h : ∀ n : ℕ, ¬ (p : ℕ) ∣ n → ∃ y, y ^ (p : ℕ) ^ m - y = t⁻¹ ^ n ∧ σ • y = y)
    (hψ : Psi H ψ) (hi : ∀ τ ∈ H, ψ (adj (anchor p ^ m) τ) = ψ τ) :
    ψ σ = 0 := by
  obtain ⟨f, e⟩ := entry_exists ht.1 hnt hψ
  obtain ⟨y, hy, hy'⟩ := trace_packet e.clean ((e.rational hs ht hnt).mpr hi) h
  obtain ⟨_, hr, he⟩ := e.2
  exact ((hr.of_wp (hy.trans he.symm)).fix hσ).mp hy'

end Column

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
