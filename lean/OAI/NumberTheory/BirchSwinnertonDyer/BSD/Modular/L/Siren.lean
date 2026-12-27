module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Vectors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Packets

/-!
# Clear tones

Finite-group computation applied to eigenpacket spaces in the
characteristic-zero spectrum at full level q.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Auto
open Nat (Primes)
open Auto.LocalLevel (ball)

variable {p q : Primes} {X : Start p} {ρ : GRep Gℚ (Cp p)}

lemma lift_unram (h : X.Lift ρ) (hu : ρ.UnramAt q) : X.r.UnramAt q := by
  intro g hg
  ext i j
  have a := (h.loc q).red g i j
  rw [hu g hg] at a
  refine a.unique ?_
  simp only [Matrix.one_apply]
  split
  · exact .one
  · exact .zero

abbrev Bay (X : Start p) := ↥(bays X)

lemma Bay.clear (q : Bay X) : Clear X q.val := in_bay.mp q.prop

/-- Spectroscopic guarantee from the geometric input. -/
def Tuned (q : Bay X) (F : Fork q.val) : Prop :=
  ∀ {ρ}, X.Mild → X.Lift ρ → ∀ {S}, S ≤ X.eigenspace ρ →
    ∀ c : Current q.val S, ∃ z, voice z = hue X q.val ρ ∧ Tone c.flowAct F z

lemma tuned_exists (q : Bay X) : ∃ F, Tuned q F := by
  have ht := gen X q.val
  have hn := q.clear.ne
  obtain ⟨n,hs,he⟩ := X.singer hn ht
  refine ⟨⟨_,n,ht.tameCyclo_gen,hs⟩,?_⟩
  intro ρ hm h S hS c
  obtain ⟨z,hz⟩ := exists_voice (hue X q.val ρ)
  have eig (x : S) : X.Eigen ρ x.val := hS x.prop
  have ne (x : S) (hx : x ≠ 0) : x.val ≠ 0 := fun e => hx (Subtype.ext e)
  refine ⟨z,hz, hz.symm ▸ q.clear.up_mild hm h,fun b => ?_,?_,?_,?_⟩
  · exact LinearMap.ext fun x =>
      Subtype.ext ((c.fixed x).hereF_scalar x.val.central b)
  · intro x hx
    by_contra hy
    exact q.clear.ram (lift_unram h ((eig x).spherical h (ne x hy) hn (c.spherical hx)))
  · intro x w hx hu ed
    exact ((eig x).diagonal_eigen (ne x hx) hn ht (c.proIw hu)
      (w := w) (congrArg Subtype.val ed)).symm.trans hz.symm
  · intro x w hx hu ed
    have hsu := c.super hu
    have nr := (eig x).nonsplit h (ne x hx) hn ht hsu hz
    refine ⟨(q.clear.power h hz).resolve_left nr,nr,?_,?_⟩
    · rintro rfl
      exact he _ _ (eig x) h (ne x hx) hsu _ hz (congrArg Subtype.val ed)
    · rintro rfl
      exact he _ _ (eig x) h (ne x hx) hsu _ ((voice_inv z).trans hz) (congrArg Subtype.val ed)

def tune (q : Bay X) : Fork q.val := (tuned_exists q).choose

lemma tuned (q : Bay X) : Tuned q (tune q) := (tuned_exists q).choose_spec

/-- No flat vectors at full level, even in torsion. -/
lemma quiet (q : Bay X) (hm : X.Mild) (h3 : q.val ≠ prime3) :
    ∀ x : X.H, FixedAt q.val (lull q.val) x → x = 0 := by
  apply X.packets_at h3 _ (· = 0) rfl (fun _ _ ha hb => by rw [ha,hb,add_zero])
  intro ρ h x hx he hf
  let S := X.eigenspace ρ ⊓ fixedAtSpace X.V (Cp p) q.val (ball q.val 1)
  have c : Current q.val S := ⟨fun y => y.prop.2, fun y g =>
    ⟨Start.Eigen.translate y.prop.1 _, FixedAt.hereF_translate y.prop.2 g⟩⟩
  obtain ⟨z,-,ht⟩ := tuned q hm h inf_le_left c
  let y : S := ⟨x,he,hf.mono ball_le_lull⟩
  exact (hx (congrArg Subtype.val (ht.ufix_zero y ((c.lull_iff _).mp hf)))).elim

/-- Packet occurrence at a fixed full level. -/
def Surf (X : Start p) (K : Level) (ρ : GRep Gℚ (Cp p)) : Prop :=
  X.Lift ρ ∧ ∃ x, x ≠ 0 ∧ X.Eigen ρ x ∧ Fixed K x

variable {K : Level} (hm : X.Mild) (h : Hull K)
  (hp : ∀ q : Bay X, Pier K q.val)

/-- The corresponding eigenspace. -/
def wave (X : Start p) (K : Level) (ρ : GRep Gℚ (Cp p)) :=
  X.eigenspace ρ ⊓ fixedSpace X.V (Cp p) K

lemma Surf.swell (hs : Surf X K ρ) : ∃ y : wave X K ρ, y ≠ 0 := by
  obtain ⟨x,hx,he,hf⟩ := hs.2
  exact ⟨⟨x,he,hf⟩,fun e => hx (congrArg Subtype.val e)⟩

include h hp

lemma wave_current (q : Bay X) : Current q.val (wave X K ρ) :=
  let c := h.current (V:=X.V) (R:=Cp p) (hp q)
  ⟨fun x => c.fixed ⟨x.val,x.prop.2⟩,fun x g =>
    ⟨Start.Eigen.translate x.prop.1 _,c.flow ⟨x.val,x.prop.2⟩ g⟩⟩

include hm

lemma wave_audible (hs : Surf X K ρ) (q : Bay X) :
    (tune q).Audible (hue X q.val ρ) := by
  obtain ⟨y,hy⟩ := hs.swell
  obtain ⟨z,hz,ht⟩ := tuned q hm hs.1 (show wave X K ρ ≤ _ from inf_le_left)
    (wave_current h hp q)
  rw [← hz]
  exact ht.audible hy

lemma wave_listen (hl : X.Lift ρ) {x} (hx : x ≠ 0) (he : X.Eigen ρ x) (hf : Fixed K x)
    (q : Bay X) {f} (hf' : Sea q.val f x) :
    (tune q).listen f = hue X q.val ρ := by
  obtain ⟨z,hz,ht⟩ := tuned q hm hl (show wave X K ρ ≤ _ from inf_le_left)
    (wave_current h hp q)
  let y : wave X K ρ := ⟨x,he,hf⟩
  rw [← hz]
  exact ht.listen (fun e => hx (congrArg Subtype.val e)) (((wave_current h hp q).sea y f).mp hf')

lemma wave_peaks (hs : Surf X K ρ) :
    ∃ x, x ≠ 0 ∧ X.Eigen ρ x ∧ Fixed K x ∧
      ∀ q : Bay X, Sea q.val ((tune q).score (hue X q.val ρ)) x := by
  obtain ⟨x,hx⟩ := hs.swell
  have c (q : Bay X) := wave_current (ρ:=ρ) h hp q
  obtain ⟨y,hy,hyr⟩ := impose (fun q => (c q).flowAct)
    (fun q => peakSpace (c q).flowAct ((tune q).score (hue X q.val ρ)))
    (fun q x hx => by
      obtain ⟨z,hz,ht⟩ := tuned q hm hs.1 (show wave X K ρ ≤ _ from inf_le_left) (c q)
      rw [← hz]
      exact ht.peak hx)
    (fun i j hne _ hx g => Peak.map hx _ (fun _ =>
      (c j).commute (c i) (fun e => hne (Subtype.ext e)) _ g))
    hx
  exact ⟨y.val,fun e => hy (Subtype.ext e),y.prop.1,y.prop.2,fun q => ((c q).sea y _).mpr (hyr q)⟩

lemma wave_iw (hs : Surf X K ρ) :
    ∃ x, x ≠ 0 ∧ X.Eigen ρ x ∧ Fixed K x ∧
      ∀ q : Bay X, hue X q.val ρ = 2 → FixedAt q.val (iw q.val) x := by
  obtain ⟨x,hx⟩ := hs.swell
  have c (q : Bay X) := wave_current (ρ:=ρ) h hp q
  obtain ⟨y,hy,hyr⟩ := impose (ι:={q : Bay X // hue X q.val ρ = 2}) (fun q => (c q.val).flowAct)
    (fun q => borelSpace (c q.val).flowAct)
    (fun q x hx => by
      obtain ⟨z,hz,ht⟩ := tuned q.val hm hs.1 (show wave X K ρ ≤ _ from inf_le_left) (c q.val)
      exact ht.borel hx (hz.trans q.prop))
    (fun i j hne _ hx g => Bfix.map hx _ (fun _ =>
      (c j.val).commute (c i.val) (fun e => hne (Subtype.ext (Subtype.ext e))) _ g))
    hx
  exact ⟨y.val,fun e => hy (Subtype.ext e),y.prop.1,y.prop.2,fun q he => (c q).iw (hyr ⟨q,he⟩)⟩

omit hm h hp

/-! ## Bands: integral palettes with audible scores -/

def band (X : Start p) (η : GRep Gℚ ℤ_[p]) (q : Bay X) :=
  (tune q).score (hue X q.val η)

def Rings (X : Start p) (η : GRep Gℚ ℤ_[p]) : Prop :=
  ∀ q : Bay X, (tune q).Audible (algebraMap ℤ_[p] (Cp p) (hue X q.val η))

variable {η μ : GRep Gℚ ℤ_[p]}

include hm h hp in
lemma rings (hs : Surf X K ρ) (hc : palette X η ρ) : Rings X η := by
  intro q
  rw [← hc q.val q.clear.toPort]
  exact wave_audible hm h hp hs q

/-- Compatibility of two rational palettes. -/
def Shift (X : Start p) (η μ : GRep Gℚ ℤ_[p]) : Prop :=
  ∀ q : Bay X, hue X q.val μ = hue X q.val η ∨ hue X q.val μ = 2

lemma Rings.shift (hr : Rings X η) (hs : Shift X η μ) : Rings X μ := by
  intro q
  rcases hs q with e|e
  · rw [e]; exact hr q
  · rw [e,map_ofNat]; exact (tune q).audible_two

lemma Rings.song (hr : Rings X η) (q : Bay X) : Song (band X η q) := by
  apply Song.pull _ (zcp_injective p)
  simpa only [band, (tune q).map_score _ _ (.inl (zcp_injective p))] using (hr q).song

lemma band_sea (q : Bay X) (x : X.V) :
    (∀ u, Sea q.val (band X η q) (x u)) ↔
      Sea q.val ((tune q).score (algebraMap ℤ_[p] (Cp p) (hue X q.val η))) x := by
  unfold Sea
  simp only [← (tune q).map_score _ _ (.inl (zcp_injective p)),algebraMap_smul]
  refine ⟨fun h g => Spectral.ext fun u => ?_,fun h u g => ?_⟩
  · change Spectral.apply u (spindrift q.val g x) = Spectral.apply u (band X η q g • x)
    rw [spindrift_map _ (fun _ _ => rfl),map_smul]
    exact h u g
  · have a := congrArg (Spectral.apply u) (h g)
    rw [spindrift_map _ (fun _ _ => rfl),map_smul] at a
    exact a

def bank (h : Hull K) (hp : ∀ q : Bay X, Pier K q.val)
    (η : GRep Gℚ ℤ_[p]) : AddSubgroup X.H :=
  reef (Q:=↑(bays X)) h hp (band X η)

include h hp

lemma bank_mem {x} :
    x ∈ bank h hp η ↔ Fixed K x ∧ ∀ q : Bay X, Sea q.val (band X η q) x :=
  reef_iff

lemma bank_fixed : ∀ x ∈ bank h hp η, Fixed K x := fun _ hx => ((bank_mem ..).mp hx).1

include hm in
lemma bank_occurs (hs : Surf X K ρ) (hc : palette X η ρ) :
    X.Occurs (bank h hp η) ρ := by
  obtain ⟨x,hx,he,hf,hq⟩ := wave_peaks hm h hp hs
  refine ⟨hs.1,x,hx,he,fun u => (bank_mem ..).mpr ⟨x.fixed_iff.mp hf u,fun q => ?_⟩⟩
  have e := hq q
  rw [hc q.val q.clear.toPort] at e
  exact (band_sea q x).mpr e u

include hm in
lemma bank_sound (hr : Rings X η) (ho : X.Occurs (bank h hp η) ρ) :
    Surf X K ρ ∧ ∀ q, Clear X q → hue X q ρ = algebraMap ℤ_[p] (Cp p) (hue X q η) := by
  obtain ⟨hl,x,hx,he,hu⟩ := ho
  have hf := x.fixed_iff.mpr (fun u => bank_fixed h hp _ (hu u))
  refine ⟨⟨hl,x,hx,he,hf⟩,fun q hq => ?_⟩
  let i : Bay X := ⟨q,hq.mem⟩
  have a := (band_sea (η:=η) i x).mp (fun u => ((bank_mem ..).mp (hu u)).2 i)
  exact (wave_listen hm h hp hl hx he hf i a).symm.trans (hr i).listen

lemma bank_common (ha : X.Restore η) (hb : X.Restore μ) (hs : Shift X η μ)
    (x : X.H) (hx : p.val • x = 0) : x ∈ bank h hp η ↔ x ∈ bank h hp μ := by
  rw [bank_mem,bank_mem]
  refine and_congr .rfl (forall_congr' fun q => forall_congr' fun g => ?_)
  suffices band X η q g • x = band X μ q g • x from by rw [this]
  unfold band
  rcases hs q with e|e
  · rw [e]
  apply sub_eq_zero.mp
  rw [← sub_smul]
  have a := hue_red ha q.val
  have b := hue_red hb q.val
  have b' : hue X q.val X.r = 2 := by rw [← b,e,map_ofNat]
  rw [b'] at a b
  have d : (p.val : ℤ_[p]) ∣ band X η q g - band X μ q g := by
    rw [← PadicInt.norm_lt_one_iff_dvd,← red_eq_zero,map_sub,band,band,
      (tune q).map_score _ _ (.inr a),(tune q).map_score _ _ (.inr b),a,b,sub_self]
  obtain ⟨c,hc⟩ := d
  unfold band at hc
  rw [hc,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul,hx,smul_zero]

lemma bank_gal : ∀ g : Gℚ, ∀ x ∈ bank h hp η, g • x ∈ bank h hp η :=
  fun g => reef_map (DistribSMul.toLinearMap ℤ_[p] X.H g) (fun _ _ => smul_comm ..)

/-- The two input requirements from cofreeness, only at hulls. -/
structure Afloat (X : Start p) : Prop where
  div {K : Level} : Hull K → ∀ x : X.H, Fixed K x → ∃ y, Fixed K y ∧ p.val • y = x
  sail {K : Level} (h : Hull K) : Sail (h.turn (V:=X.H) (R:=ℤ_[p])) (keel K)

include hm in
lemma bank_div (ha : Afloat X) (hr : Rings X η) :
    ∀ x ∈ bank h hp η, ∃ y ∈ bank h hp η, p.val • y = x := by
  refine reef_div (ha.sail h) ?_ (fun q => quiet q hm (hp q).marker)
    hr.song _ (ha.div h)
  intro (q : Bay X)
  have u : IsUnit (q.val.val : ℤ_[p]) := by
    rw [← not_not (a:=IsUnit _), PadicInt.not_isUnit_iff,← red_eq_zero,map_natCast,
      ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq p.prop q.val.prop]
    exact fun e => q.clear.ne (Subtype.ext e.symm)
  intro x y e
  exact u.smul_left_cancel.mp (by rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]; exact e)

open B
include hm

lemma bank_support (ha : Afloat X) (hr : Rings X η) (F : Expr p Gℚ)
    (hz : ∀ ρ, X.Occurs (bank h hp η) ρ → F.eval ρ.tr = 0) :
    ∀ x ∈ bank h hp η, F.op X.t x = 0 := by
  obtain ⟨_,hs,hs'⟩ := X.support _ _ (bank_fixed h hp)
    (bank_div hm h hp ha hr) (X.t_mem _ (bank_gal h hp))
  exact hs' F (fun ρ hρ => hz _ (hs _ hρ))

/-- Typhoon. A wave with the initial palette [η], which at clear
tones may change to the St value in the shifted palette [μ],
yields a wave with the shifted palette. -/
lemma typhoon (h3 : p.val = 3) (ha : Afloat X)
    (hη : X.Restore η) (hμ : X.Restore μ) (hs : Shift X η μ)
    (hw : Surf X K ρ) (hc : palette X η ρ) :
    ∃ ρ', Surf X K ρ' ∧ palette X μ ρ' := by
  have rη := rings hm h hp hw hc
  have rμ := rη.shift hs
  obtain ⟨F,hF⟩ := gale_expr h3 hm
  have hz := (((hF ρ hw.1).2 _ hη).mp hc).1
  by_contra! hn
  let s := F.op X.t
  have sq : ∀ x ∈ bank h hp μ, s (s x) = p.val • x := by
    intro x hx
    have e := bank_support hm h hp ha rμ (F*F - Expr.C p.val)
      (fun τ ho => by
        obtain ⟨w,c⟩ := bank_sound hm h hp rμ ho
        have ne : F.eval τ.tr ≠ 0 := fun e => hn _ w (((hF τ w.1).2 _ hμ).mpr ⟨e,c⟩)
        rw [Expr.eval_sub,Expr.eval_mul,Expr.eval_C,map_natCast,← pow_two,
          (hF τ w.1).1.resolve_left ne]
        norm_num [h3]) x hx
    rw [Expr.op_sub,Expr.op_mul] at e
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact sub_eq_zero.mp e
  have cub : ∀ x ∈ bank h hp η, s (s (s x)) = p.val • s x := by
    intro x hx
    have e := bank_support hm h hp ha rη ((F*F - Expr.C p.val)*F)
      (fun τ ho => by
        rw [Expr.eval_mul,Expr.eval_sub,Expr.eval_mul,Expr.eval_C,map_natCast,← pow_two]
        rcases (hF τ ho.1).1 with e|e
        · rw [e,mul_zero]
        · rw [e]
          norm_num [h3]) x hx
    rw [Expr.op_mul,Expr.op_sub,Expr.op_mul,end_mul_apply] at e
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact sub_eq_zero.mp e
  obtain ⟨_,x,hx,he,hu⟩ := bank_occurs hm h hp hw hc
  have kill : (p.val : Cp p) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    apply Spectral.ext
    intro u
    have sx : s (x u) = 0 := by unfold s; rw [he.op_test,hz,zero_smul]; rfl
    have e := krill p.val X.primary s _ _ (bank_common h hp hη hμ hs)
      (bank_div hm h hp ha rη) (bank_div hm h hp ha rμ)
      (X.op_mem F _ (bank_gal h hp)) (X.op_mem F _ (bank_gal h hp))
      cub sq (hu u) sx
    exact e
  exact smul_ne_zero (Nat.cast_ne_zero.mpr p.prop.ne_zero) hx kill

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
