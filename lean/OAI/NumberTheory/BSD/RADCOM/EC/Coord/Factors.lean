module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.BandFrame
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Mechanism
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Canon

/-! # Bézout mechanism for constructing conditioned frames

A factor is a rational number d attainable in reconstruction,
for a varying line and specified dimension exponent g.
To get factor one, it suffices to get a positive integer factor
prime to p, for each good prime p. The argument takes place over
fixed axes and fixed width ratio, so all losses may depend on these.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Frame
open CategoryTheory AG AG.Space Filter

variable {X : Space KB} [X.Group] [X.GalStable]

/-- Local certificate at scale D. -/
def Cert (E : Curve) (L : Line X) (g : ℕ) (d : ℚ) (C : ℝ) (D : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : Frame X ι), F.Lax L iField d ∧
    (∀ ⦃r : RP⦄ (v : Abs r), F.Loss v L (E.clip r (Real.exp (C * D)))) ∧
    (Fintype.card ι : ℝ) ≤ C * D ^ (2*g)

/-- Reconstruction factor attainable eventually. -/
def Factor (E : Curve) (L : ℕ → Line X) (g : ℕ) (d : ℚ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D in divFilter, Cert E (L D) g d C D

variable {E : Curve} {L : ℕ → Line X} {g : ℕ} {d d' : ℚ}


lemma Cert.good {M : Line X} {C : ℝ} {D : ℕ} (h : Cert E M g 1 C D) :
    ∃ F : FinFrame X, F.Good E M g C D := by
  obtain ⟨ι,_,F,hF,hl,hn⟩ := h
  let e := Fintype.equivFin ι
  exact ⟨⟨_, F.reindex e⟩, (hF.reindex e).isFor, (hF.reindex e).over,
    fun v => (hl v).reindex e, hn⟩

lemma Factor.good (h : Factor E L g 1) :
    ∃ (F : ℕ → FinFrame X) (C : ℝ), 0 < C ∧
      ∀ᶠ D in divFilter, (F D).Good E (L D) g C D := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨fun D => Classical.epsilon (fun f => FinFrame.Good f E (L D) g C D),
    C,hC,h.mono (fun _ hx => Classical.epsilon_spec hx.good)⟩

lemma Factor.add (h : Factor E L g d) (h' : Factor E L g d') :
    Factor E L g (d+d') := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨C',hC',h'⟩ := h'
  refine ⟨C+C',add_pos hC hC',?_⟩
  filter_upwards [h,h'] with D h h'
  obtain ⟨ι,_,F,hF,hl,hn⟩ := h
  obtain ⟨κ,_,G,hG,hl',hn'⟩ := h'
  refine ⟨_,_,F.concat G,hF.concat hG,?_,?_⟩
  · intro r v
    refine ((hl v).mono (E.clip_mono _ (Real.exp_le_exp.mpr ?_))).concat
      ((hl' v).mono (E.clip_mono _ (Real.exp_le_exp.mpr ?_)))
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC'.le) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)
  · rw [Fintype.card_sum, Nat.cast_add, add_mul]
    exact add_le_add hn hn'

lemma clip_le_exp_clip (E : Curve) (r : RP) (N : ℕ) {D : ℕ} (hD : 0 < D) :
    E.clip r N ≤ E.clip r (Real.exp (N * D)) := by
  apply E.clip_mono
  calc
    _ ≤ (N : ℝ) * D := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hD)
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma Factor.scale (h : Factor E L g d) (q : ℚ)
    (hq : ∀ p, E.Good p → ∀ v : Abs (some p), v.abs (q : KB) ≤ 1) :
    Factor E L g (q*d) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN,hb⟩ := Abs.exists_le_kCost (q : KB)
  refine ⟨N+C, by positivity, ?_⟩
  filter_upwards [h, divFilter.eventually_pos] with D h hD
  obtain ⟨ι,_,F,hF,hl,hn⟩ := h
  refine ⟨ι,_,F.scale q,hF.scale q,?_,hn.trans ?_⟩
  · intro r v
    rw [add_mul, Real.exp_add, Curve.clip_mul]
    apply (hl v).scale _ (E.one_le_clip _ (Real.one_le_exp (by positivity)))
    refine le_trans ?_ (clip_le_exp_clip _ _ N hD)
    have le := (hb r v).trans (kCost_le ..)
    cases r with
    | none => exact le
    | some p =>
      by_cases hp : E.Good p
      · simpa only [E.clip_good hp] using hq p hp v
      · simpa only [E.clip_bad hp] using le
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

lemma Factor.mod {m n : ℕ} (hm : Factor E L g m) (hn : Factor E L g n) :
    Factor E L g (m % n : ℕ) := by
  have e : ((m % n : ℕ) : ℚ) = m + -((m/n : ℕ) : ℚ) * n := by
    rw [neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq, mul_comm]
    exact_mod_cast Nat.mod_add_div m n
  rw [e]
  exact hm.add (hn.scale _ fun _ _ v => by
    rw [Rat.cast_neg, Rat.cast_natCast, AbsoluteValue.map_neg]
    exact v.nat_le_one _)

lemma factor_one
    (h : ∀ p, E.Good p → ∃ m : ℕ, 0 < m ∧ ¬p.val ∣ m ∧ Factor E L g m) :
    Factor E L g 1 := by
  classical
  have ex : ∃ n : ℕ, 0 < n ∧ Factor E L g n := by
    obtain ⟨p,hp⟩ := E.eventually_good.exists
    obtain ⟨m,hm,-,hf⟩ := h p hp
    exact ⟨m,hm,hf⟩
  let n := Nat.find ex
  obtain ⟨hn,hf⟩ := Nat.find_spec ex
  change 0 < n at hn
  rw [← inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr hn.ne')]
  apply hf.scale
  intro p hp v
  obtain ⟨m,-,hpm,hfm⟩ := h p hp
  have dvd : n ∣ m := Nat.dvd_of_mod_eq_zero (by
    by_contra hne
    exact Nat.find_min ex (Nat.mod_lt m hn) ⟨Nat.pos_of_ne_zero hne, hfm.mod hf⟩)
  rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀,
    (v.nat_unit n).mpr (fun he => hpm (dvd_trans he dvd)), inv_one]

/-- Transfer through a rigidified isomorphism. -/
lemma Cert.iso [X.GalStableGroup] [X.ProperConnected] [X.ValProper]
    {L M : Line X} {C : ℝ} {D : ℕ} (h : Cert E L g 1 C D)
    (hL : L.Over iField) (hM : M.Over iField) (e : (L - M).Ready 0) :
    Cert E M g 1 C D := by
  obtain ⟨ι,_,F,hF,hl,hn⟩ := h
  let f := LinearMap.mulLeft KB ((L - M).canon 0)
  let p := LinearMap.mulLeft KB ((M - L).canon 0)
  have hf : ∀ s ∈ M.sects, f s ∈ L.sects := fun _ => e.canon_mul_mem_iff.mpr
  refine ⟨ι,_,F.via f p,hF.via hf (fun _ => e.symm.canon_mul_mem_iff.mpr) ?_ ?_ ?_,?_,hn⟩
  · exact fun _ _ => ((hL.sub hM).canon .zero).mul
  · exact fun _ _ => ((hM.sub hL).canon .zero).mul
  · intro s _
    change _ * (_ * s) = _
    rw [← mul_assoc, Line.canon_mul_symm, one_mul, Rat.cast_one, one_smul]
  · intro r v
    exact (hl v).via le_rfl hF.sec_mem hf
      (fun _ _ _ hb _ => (e.size_canon_mul ..).trans_le (hb _))
      (fun _ _ hb _ => (e.symm.size_canon_mul ..).trans_le (hb _))


/-- Transfer through a split projection. -/
lemma Cert.along [X.ProperConnected] [X.ValProper]
    {Y : Space KB} [Y.Group] [Y.GalStable] [Y.ProperConnected] [Y.ValProper]
    {L : Line X} {C : ℝ} {D : ℕ} (h : Cert E L g 1 C D)
    (hL : L.Canonical) {p : Y ⟶ X} {q : X ⟶ Y}
    (hadd : p.Additive) (hp : p.Over iField) (e : q ≫ p = 𝟙 _)
    (hid : ∀ s ∈ (L.pull p).sects, p.comap (q.comap s) = s) :
    Cert E (L.pull p) g 1 C D := by
  obtain ⟨ι,_,F,hF,hl,hn⟩ := h
  exact ⟨ι,_,F.along p q,(hF.isFor.along e hid).lax (hF.over.along hp e),
    fun _ v => (hl v).along e hadd hL,hn⟩

end OAI.NumberTheory.BSD.RADCOM.Frame

end

namespace OAI.NumberTheory.BSD.RADCOM.Frame
open CategoryTheory AG AG.Space UnaryAux

/-! ## Isogeny transfer

Let q be an isogeny on a product and suppose p a map with
p ≫ q = [m]. To transfer a frame from the pullback along q
to the original line, pull it further along p to [m] and take
trace on frame elements. This costs reconstruction factor m^(2g).
-/

section Trace
variable {X : Space KB} [X.Group]
variable {g m : ℕ}


noncomputable def tors (X : Space KB) [X.Group] (m : ℕ) : AddSubgroup (pt KB ⟶ X) where
  carrier := {t | m • t = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro a b (ha : m • a = 0) (hb : m • b = 0)
    exact show m • (a+b) = 0 by rw [smul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a (ha : m • a = 0)
    exact show m • -a = 0 by rw [smul_neg, ha, neg_zero]

local notation "K" => tors X m
local notation "f" => m • 𝟙 X

lemma card_tors (h : Fibers X g m) : Nat.card K = m ^ (2*g) := by
  let e : K ≃ {x : X (.self KB) // (m : ℤ) • x = 0} :=
    Equiv.subtypeEquiv (valueEquiv X).toEquiv fun t => by
      change m • t = 0 ↔ _ • value t = 0
      rw [← value_injective.eq_iff, value_nsmul, value_zero, natCast_zsmul]
  rw [Nat.card_congr e, pow_mul]
  exact_mod_cast h 0

variable [Fintype (tors X m)]

noncomputable def trace : X.Fn →ₗ[KB] X.Fn :=
  ∑ t : K, (translate t.val).comap.toLinearMap

lemma trace_apply (s : X.Fn) : trace (m := m) s =
    ∑ t : K, (translate t.val).comap s := by
  rw [trace, LinearMap.sum_apply]
  rfl


local notation "tr" => trace (X := X) (m := m)

lemma trace_mem {L : Line X} {s : X.Fn} (hs : s ∈ (L.pull f).sects) :
    tr s ∈ (L.pull f).sects := by
  rw [trace_apply]
  apply Submodule.sum_mem
  intro t _
  have h := (L.pull f).comap_mem (translate t.val) hs
  rwa [← Line.pull_comp, Line.translate_nsmul (show m • t.val = 0 from t.property)] at h

lemma trace_comap (s : X.Fn) :
    tr ((f).comap s) = Fintype.card K • (f).comap s := by
  rw [trace_apply, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← comp_comap, Line.translate_nsmul (show m • t.val = 0 from t.property)]

lemma trace_invariant (s : X.Fn) (x y : X (.self KB)) (h : (f) x = (f) y) :
    tr s x = tr s y := by
  change m • x = m • y at h
  let a : K := ⟨ofValue (x-y), show m • _ = 0 by
    rw [← ofValue_nsmul, smul_sub, h, sub_self, ofValue_zero]⟩
  rw [trace_apply, Fn.sum_apply, Fn.sum_apply]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun t => ?_
  change s (x + value t.val) = s (y + value (ofValue (x-y) + t.val))
  rw [value_add, value_ofValue, ← add_assoc, add_sub_cancel]


lemma trace_over [X.GalStable] [X.GalStableGroup] {s : X.Fn} {F : NF}
    (hs : s.Over F) : (tr s).Over F := by
  intro σ hσ
  have ht (τ : Gal(KB/ℚ)) (t : K) : m • t.val.twist τ = 0 := by
    rw [← Hom.twist_nsmul, show m • t.val = 0 from t.property, Hom.twist_zero]
  let e : Equiv.Perm K :=
    { toFun t := ⟨t.val.twist σ, ht _ _⟩
      invFun t := ⟨t.val.twist σ⁻¹, ht _ _⟩
      left_inv t := Subtype.ext (Hom.twist_inv_twist σ t.val)
      right_inv t := Subtype.ext (Hom.twist_twist_inv σ t.val) }
  rw [trace_apply, map_sum]
  refine Fintype.sum_equiv e _ _ fun t => ?_
  rw [twist_comap, Hom.twist_translate, hs σ hσ]
  rfl

lemma trace_size [X.ProperConnected] [X.ValProper] {L : Line X} (hL : L.Canonical)
    {r : RP} {v : Abs r} {B : ℝ} {s : X.Fn} (hB : 0 ≤ B)
    (hb : ∀ x, (L.pull f).size v s x ≤ B) (x) :
    (L.pull f).size v (tr s) x ≤ archLoss r (Fintype.card K) * B := by
  rw [trace_apply, ← Finset.card_univ]
  refine Line.size_sum_le _ hB fun t _ => ?_
  specialize hb (translate t.val x)
  rw [Line.size, hL.gauge_pull (Hom.Additive.id.nsmul m), ← comp_apply,
    Line.translate_nsmul (show m • t.val = 0 from t.property)] at hb
  rw [Line.size, hL.gauge_pull (Hom.Additive.id.nsmul m)]
  exact hb


/-- Trace viewed downstairs (extended linearly from sections to all
functions, with arbitrary values off the section space). -/
lemma exists_down (hm : 0 < m) (deck : DeckFacts X g) (L : Line X) :
    ∃ down : X.Fn →ₗ[KB] X.Fn, ∀ s ∈ (L.pull f).sects,
      down s ∈ L.sects ∧ (f).comap (down s) = tr s := by
  let incl := (L.sects.restrictScalars KB).subtype
  let em : _ →ₗ[KB] X.Fn := (f).comap.toLinearMap.comp incl
  have hcast : ((m : ℤ) : KB) ≠ 0 := by exact_mod_cast hm.ne'
  have e : 𝟙 X ≫ f = (m : ℤ) • 𝟙 X := by simp
  have e' : (f) ≫ 𝟙 X = (m : ℤ) • 𝟙 X := by simp
  have inj : Function.Injective em :=
    fun _ _ h => deck.injective hcast e L (Subtype.ext h)
  obtain ⟨k,hk⟩ := em.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨incl.comp (k.comp tr), fun s hs => ⟨(k (tr s)).property, ?_⟩⟩
  obtain ⟨u,hu,he⟩ := deck.invariant hcast e e' (trace_mem hs) (trace_invariant s)
  change em (k (tr s)) = _
  change em ⟨u,hu⟩ = _ at he
  rw [← he, ← LinearMap.comp_apply k em, hk, LinearMap.id_apply]

end Trace

variable {X : Space KB} [X.Group] [X.ProperConnected] [X.ValProper]
variable [X.GalStable] [X.GalStableGroup]
variable {E : Curve} {L : Line X} {C : ℝ} {g m D : ℕ}

local notation "K" => tors X m
local notation "f" => m • 𝟙 X
local notation "N" => (m ^ (2*g) : ℕ)
local notation "tr" => trace (X := X) (m := m)

public lemma Cert.isogeny
    (hm : 0 < m) (hfib : Fibers X g m) (deck : DeckFacts X g)
    {p q : X ⟶ X} (ha : p.Additive) (hb : q.Additive)
    (he : p ≫ q = m • 𝟙 X) (hp : p.Over iField) (hq : q.Over iField)
    (hL : L.Over iField) (hc : L.Canonical) (hD : 0 < D)
    (h : Cert E (L.pull q) g 1 C D) :
    Cert E L g N (N + C) D := by
  have hcast : ((m : ℤ) : KB) ≠ 0 := by exact_mod_cast hm.ne'
  have e : 𝟙 X ≫ f = (m : ℤ) • 𝟙 X := by simp
  have hcard : 0 < N := pow_pos hm _
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [card_tors hfib]; exact hcard.ne')
  let := Fintype.ofFinite K
  have hcount : Fintype.card K = N := by
    rw [← Nat.card_eq_fintype_card, card_tors hfib]
  obtain ⟨down,hd⟩ := exists_down hm deck L
  let back := down.comp p.comap.toLinearMap
  have ep : (L.pull q).pull p = L.pull f := by rw [← Line.pull_comp, he]
  have bd : ∀ s ∈ (L.pull q).sects,
      back s ∈ L.sects ∧ (f).comap (back s) = tr (p.comap s) :=
    fun _ hs => hd _ (ep ▸ (L.pull q).comap_mem p hs)
  have uq (s t) (hs : s ∈ L.sects) (ht : t ∈ L.sects)
      (eq : (f).comap s = (f).comap t) : s = t :=
    congrArg Subtype.val (show (⟨s,hs⟩ : L.sects) = ⟨t,ht⟩ from
      deck.injective hcast e L (Subtype.ext eq))
  obtain ⟨ι,_,F,hF,hl,hn⟩ := h
  have hmemb : ∀ s ∈ L.sects, q.comap.toLinearMap s ∈ (L.pull q).sects :=
    fun _ => L.comap_mem q
  refine ⟨ι,_,F.via q.comap.toLinearMap back,
    hF.via hmemb (fun _ hs => (bd _ hs).1)
      (fun _ _ hs => hs.comap hq) ?_ ?_,
    ?_,hn.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))⟩
  · intro s hs hsK σ hσ
    obtain ⟨hm', he'⟩ := bd _ hs
    apply uq _ _ (by simpa only [hL _ hσ] using L.twist_mem σ hm') hm'
    have hh := twist_comap σ (f) (back s)
    rw [he', trace_over (hsK.comap hp) σ hσ,
      Hom.twist_nsmul, Hom.twist_id] at hh
    exact hh.symm.trans he'.symm
  · intro s hs
    change back (q.comap s) = _
    obtain ⟨hm',he'⟩ := bd (q.comap s) (hmemb _ hs)
    apply uq _ _ hm' (L.sects.smul_of_tower_mem _ hs)
    rw [he', ← comp_comap, he, trace_comap, map_smul, hcount, Rat.cast_natCast,
      Nat.cast_smul_eq_nsmul]
  · intro r v
    apply (hl v).via _ hF.sec_mem hmemb
      (fun _ _ _ hx _ => (hc.size_pull hb ..).trans_le (hx _))
    · intro s hs hx y
      obtain ⟨x,hex⟩ := hfib.surjective hcast y
      simp only [natCast_zsmul] at hex
      change (f) x = y at hex
      rw [← hex, ← hc.size_pull (Hom.Additive.id.nsmul m), (bd _ hs).2,
        add_mul, Real.exp_add, Curve.clip_mul]
      refine (trace_size hc (hl v).nonneg ?_ _).trans ?_
      · intro z
        rw [← ep, (hc.pull hb).size_pull ha]
        exact hx _
      · rw [hcount]
        exact mul_le_mul_of_nonneg_right
          ((E.archLoss_le_clip _ (by exact_mod_cast hcard)).trans
            (clip_le_exp_clip _ _ _ hD)) (hl v).nonneg
    · exact E.clip_mono _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)))

end OAI.NumberTheory.BSD.RADCOM.Frame
