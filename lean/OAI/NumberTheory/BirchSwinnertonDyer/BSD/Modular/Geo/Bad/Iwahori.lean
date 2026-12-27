module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Targets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Patching

/-!
# Patch applications at good and Iwahori levels

[`Stage.good` and `Stage.geoI`](../Results.lean) apply these calculations
to clean Kummer classes at the spherical and Iwahori levels.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
variable {φ : L →ₐ[ℂ] ProbeField q} {i : Spot q} {t : L}

lemma Fits.accepts {D : SpotChart q} (h : Fits D.point φ) : D.Accepts φ := by
  intro g hg
  obtain ⟨Q,hQ⟩ := D.conjugate hg
  exact h g hg Q hQ

lemma hasChart {s : Shape q} {P : s.Point} (hf : Fits P φ)
    (hp : Param P (ProbeField.a q)) :
    ∃ D : SpotChart q, D.Accepts φ ∧ D.shape = s := by
  obtain ⟨f,hp,he⟩ := hp
  exact ⟨⟨s,f,hp,P,he⟩, Fits.accepts hf,rfl⟩

lemma DiskAt.chart (h : DiskAt t i) (ht : φ t = i.seed) :
    ∃ D : SpotChart q, D.Accepts φ ∧ D.shape = .disk := by
  obtain ⟨_,hf,hp⟩ := h φ (ht.symm ▸ Near.seed i)
  rw [ht,Spot.coord_seed] at hp
  exact hasChart hf hp

lemma good_of_disk (ht : Projects t) (hd : ∀ i : Spot q, DiskAt t i) : Good q t :=
  let h : Models.Disks q t := fun i _ e => (hd i).chart e
  ⟨Models.Disks.unique ht h, fun hm _ => Models.Disks.detect ht h hm⟩

/-! ## The line orbit computation -/

open Polynomial Sheet

variable {α : Sheet q →+* ProbeField q} {g : L ≃+* L}

private lemma line_orbit {D : SpotChart q} (h : Pointed α) (hw : α (w q) = ProbeField.a q)
    (o : LineForm q) (he : o.f.eval₂ α D.point.x = 0)
    (ht : D.shape.total D.f = q.val + 1)
    {y'} (hy : o.f.eval₂ α y' = 0) :
    y' ∈ D.orbit := by
  classical
  have mem (y) :
      y ∈ (↑(o.f.map α).roots.toFinset : Set (ProbeField q)) ↔ o.f.eval₂ α y = 0 := by
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (o.monic.map α).ne_zero,IsRoot.def,
      eval₂_eq_eval_map]
  have heq : D.orbit = (↑(o.f.map α).roots.toFinset : Set (ProbeField q)) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro y ⟨g,hg,rfl⟩
      have h0 := congrArg g.toRingHom he
      rw [hom_eval₂,h.probe_one hw hg,map_zero] at h0
      exact (mem _).mpr h0
    · rw [Set.ncard_coe_finset,D.orbit_size,ht,← o.degree,← o.monic.natDegree_map α]
      exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  exact heq.symm ▸ (mem y').mpr hy

private lemma line_lift {D : SpotChart q} (h : Pointed α)
    (hw : α (w q) = ProbeField.a q) (hg : Above (Fq q ^ 4) g)
    (l : LineKey g.toRingHom φ.toRingHom α)
    (he : D.point.x = l.y) (ht : D.shape.total D.f = q.val + 1) :
    ∃ j, ProbeCore (Fq q ^ 4) j ∧ ∀ a, j (φ a) = φ (g a) := by
  obtain ⟨j,hj⟩ := exists_probeCore (Fq q ^ 4)
  have ha : Agrees (j.toRingHom.comp φ.toRingHom) (φ.toRingHom.comp g.toRingHom) := by
    intro c
    change j (φ _) = φ (g _)
    rw [φ.commutes,hg _,hj.above _,φ.commutes]
  obtain ⟨y',hy,hkey⟩ := l.frob j (h.probe hw hj) ha
  obtain ⟨k,hk,he'⟩ := line_orbit h hw l.d (he.symm ▸ l.root) ht hy
  rw [he] at he'
  exact ⟨j * k, by simpa using hj.mul hk, DFunLike.congr_fun
    (hkey k.toRingHom (h.probe_one hw hk) (probe_agrees hk φ) he')⟩

lemma Line.chart {x} (hl : Line t x g.toRingHom) (hg : Above (Fq q ^ 4) g)
    (ht : φ t = Spot.seed (some x)) :
    ∃ D : SpotChart q, D.Accepts φ ∧ D.Thin ∧ D.Lock (Fq q ^ 4) g (some x) φ := by
  obtain ⟨α,h,hw⟩ := exists_sheet (q := q) _ (ProbeField.small q)
  obtain ⟨l⟩ := hl.key φ.toRingHom α (at_spot h (by rw [hw,ht,Spot.coord_seed]))
  obtain ⟨P,f,hx,hp,he,hinj,htot⟩ := LineForm.Near.ann (o := l.d) ⟨h,l.root⟩
  let D : SpotChart q := ⟨_,f,hp,P,he.trans hw⟩
  refine ⟨D,?_,.inr rfl,fun _ => ⟨?_,hinj,line_lift (D := D) h hw hg l hx htot⟩⟩
  · intro k hk
    rw [show D.point.x = l.y from hx]
    exact ((RingHom.ext_iff).symm.trans
      (l.control k.toRingHom (h.probe_one hw hk) (probe_agrees hk φ)))
  · rw [Spot.turn_some,hl.fixed]

@[expose] def LineCover (t : L) (g : L ≃+* L) (q : Nat.Primes) : Prop :=
  DiskAt (q := q) t none ∧ ∀ x : kq q, DiskAt t (some x) ∨ Line t x g.toRingHom

lemma LineCover.models (h : LineCover t g q) (hg : Above (Fq q ^ 4) g) :
    Models t (fun i φ D => D.Thin ∧ D.Lock (Fq q ^ 4) g i φ) := by
  intro i φ ht
  by_cases hd : DiskAt t i
  · obtain ⟨D,ha,hD⟩ := hd.chart ht
    exact ⟨D,ha,.inl hD,fun hn => (hn hD).elim⟩
  cases i with
  | none => exact (hd h.1).elim
  | some x => exact ((h.2 x).resolve_left hd).chart hg ht

/-! ## Conclusions -/

private lemma action_roots {m : ℕ} (hm : ¬ q.val ∣ m)
    (z : Cp q) (hz : z^m = 1) (n : ℕ) :
    Fq q ^ n • z = z ^ (q.val ^ n) := by
  have hm' : (m : kq q) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff _ q]
  have ht : IsTeich z := .inr ⟨m,hm',hz⟩
  have hr : ‖z‖ ≤ 1 := by
    by_contra! h
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm'
    exact (one_lt_pow₀ h hm0).ne (by rw [← norm_pow,hz,norm_one])
  have he : teich (red z) = z :=
    (teich_good _).unique ht (teich_red _) (red_self hr)
  have ha : Fq q • z = z ^ q.val := by
    rw [← he, ← teich_gq,kq.smul_Fq,map_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_smul,ih,smul_pow',ha,← pow_mul,pow_succ']

theorem iGeo
    {L₀ : Type} [CommRing L₀] [Algebra ℂ L₀] [IsArtinianRing L₀] {t₀ : L₀}
    {i : L₀ →ₐ[ℂ] L} {A : Type}
    {gal : Gq q →* (L ≃+* L)} {C : A → (L ≃ₐ[ℂ] L)}
    (h₀ : Projects t₀) (ht : Projects t) (he : i t₀ = t)
    (above : ∀ σ, Above σ (gal σ)) (fixed : ∀ σ, gal σ t = t)
    (prox : ProxInertia t gal) {z : A}
    (hg : g = gal (Fq q ^ 4) * (C z).toRingEquiv)
    (fix : g t = t) (h : LineCover t g q) :
    IGeo t₀ t i gal C := by
  have ha : Above (Fq q ^ 4) g := by
    intro c
    rw [hg]
    change gal _ (C z _) = _
    rw [(C z).commutes]; exact above _ c
  have models := h.models ha
  constructor
  · intro m hm x hx σ hσ τ hτ
    have hy := (hx.semilinear _ _ (above τ)).sub hx
    refine Models.Bare.inertia ht models.bare hm hσ (above σ) (fixed σ)
      (fun v hv => prox v hv σ hσ) hy (fun v hv => ?_)
    have hp := Widget.Prox.kum_eq (g := RingHom.id L) hm (hv.level ht)
      (prox v hv τ hτ) (above τ) x
    rw [Kum.map_id (RingHom.id L) (fun _ => rfl)] at hp
    rw [Widget.Silent,map_sub,hp,sub_self]
  · intro m hm x hx centered hush
    have locked : Models.Locked t (Fq q ^ 4) g := models.mono fun _ _ _ => And.right
    have e := Models.Locked.action ht locked hm ha fix (q.val ^ 4)
      (fun _ hz => action_roots hm _ hz 4) hx hush
    rw [← Kum.map_map (C z) (gal (Fq q ^ 4)) g (by rw [hg]; exact fun _ => rfl),
      centered] at e
    rw [fast_apply,e,sub_self]
  · intro P hP τ hτ a hp hc m hm x hx heq
    have thin : Models.Thin q t := models.mono fun _ _ _ => And.left
    exact Models.Thin.lift ht thin hm hτ (above τ) (fixed τ)
      (fun v hv => prox v hv τ hτ.mem) a hc hp hx heq h₀ i he P hP.gauss hP.unique hP.dense

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
