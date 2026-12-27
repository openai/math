module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SpecTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc

/-!
# First jets along multiplication towers

We work with families parameterized by sequences converging to first
order (cf. the [velocity calculus](../Velocity.lean)), to transfer across charts, fields, etc.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open scoped Analytic
open Filter Topology CategoryTheory
open Jets

variable {F L : Type} [NontriviallyNormedField F] [NontriviallyNormedField L]
  {p : Nat.Primes}

section Clip
variable (F p)

private def modify {m : ℕ → ℕ} (h : m =ᶠ[atTop] id) : jet F p →+* jet F p :=
  ((RingHom.pi fun n => ev F p (m n)).prod (D F p)).codRestrict _ (fun x => by
    refine ⟨x.prop.1.congr' (h.mono fun n e => ?_), x.prop.2.congr' (h.mono fun n e => ?_)⟩
    · change _ = ev F p (m n) x
      rw [e]; rfl
    · change _ = scale F p n * (ev F p (m n) x - d F p x)
      rw [e]; rfl)

private theorem jet_unit (x : jet F p) (hD : d F p x ≠ 0) (he : ∀ n, ev F p n x ≠ 0) : IsUnit x := by
  let a := d F p x
  let b := (D F p x).snd
  let f := fun n => ev F p n x
  have h : Tendsto f atTop (𝓝 a) := x.prop.1
  have hr : Tendsto (fun n => scale F p n * (f n - a)) atTop (𝓝 b) := x.prop.2
  change a ≠ 0 at hD
  change ∀ n, f n ≠ 0 at he
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(fun n => (f n)⁻¹, ⟨a⁻¹, -b * a⁻¹ * a⁻¹⟩), h.inv₀ hD, ?_⟩, ?_⟩
  · refine ((hr.neg.mul_const a⁻¹).mul (h.inv₀ hD)).congr fun n => ?_
    change -(scale F p n * (f n - a)) * a⁻¹ * (f n)⁻¹ = scale F p n * ((f n)⁻¹ - a⁻¹)
    field_simp [he]
    ring
  · exact Subtype.ext (Prod.ext (funext fun n => mul_inv_cancel₀ (he n))
      (TrivSqZeroExt.ext (mul_inv_cancel₀ hD) (by
        change a * (-b * a⁻¹ * a⁻¹) + b * a⁻¹ = 0
        field_simp; ring)))

variable {F p}

/-- After clipping the sequence to a tail, represent the jet **inside** a given chart. -/
private lemma clip {R : Type} [CommRing R] {G : GS R} {f : R →+* F}
    {x : G.pt f} {v : (G.bc f).Lie} (hx : (G.bc f).HasJet p x v)
    (c : G.space.AffChart) (h : c.contains (0 : G.pt f)) :
    ∃ (w : G.pt ((inc F p).comp f)), c.contains w ∧
      G.space.map (g:=f) (d F p) rfl w = (0 : G.pt f) ∧
      G.space.map (g:=(algebraMap F (DualNumber F)).comp f) (D F p) rfl w = v.val ∧
      ∃ N, ∀ n, G.space.map (g:=f) (ev F p n) rfl w = p.val ^ max N n • x := by
  obtain ⟨w,hw,hD⟩ := hx
  have hd : G.map (g:=f) (f:=(inc F p).comp f) (d F p) rfl w = 0 := by
    have := v.reduce_eq_zero
    rw [← hD, GS.map_map] at this
    exact this
  obtain ⟨a,ha,hunit⟩ := c.hom.exists_unit (f:=f) w (d F p) rfl
    ((c.contains_iff_range _).mp ((congrArg c.contains hd).mpr h))
  have ht : Tendsto (fun n => ev F p n a) atTop (𝓝 (d F p a)) := a.prop.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ht.eventually_ne ha.ne_zero).and hw)
  have hm : max N =ᶠ[atTop] id :=
    (eventually_ge_atTop N).mono fun _ => max_eq_right
  refine ⟨G.map (modify F p hm) rfl w,
    (c.contains_iff_range _).mpr (hunit (modify F p hm) rfl
      (jet_unit F p _ ha.ne_zero (fun n => (hN _ (le_max_left ..)).1))),
    (G.map_map_eq rfl w).trans hd, (G.map_map_eq rfl w).trans hD, N,
    fun n => (G.map_map_eq rfl w).trans (hN _ (le_max_left ..)).2⟩

end Clip

variable {G : GS F} {x y : G.pts F} {v v' : G.Lie}

public lemma HasJet.coord (hx : G.HasJet p x v)
    (c : G.space.AffChart) (h : c.contains (0 : G.pt (.id F))) (s : c.S) :
    Tendsto (fun n : ℕ => ((p.val:F)^n)⁻¹ *
      (c.coord s (p.val^n • x) - c.coord s (0 : G.pt (.id F)))) atTop
      (𝓝 (c.dlie h s v)) := by
  obtain ⟨w,hw,hd,hD,N,he⟩ := clip (f:=.id F) hx c h
  let a := c.coord s w
  rw [c.dlie_apply, ← hD, c.coord_map hw, ← hd, c.coord_map hw]
  have ht : Tendsto (fun n => scale F p n * (ev F p n a - d F p a))
      atTop (𝓝 (D F p a).snd) := a.prop.2
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have e := he n
  rw [max_eq_right hn] at e
  rw [← e, c.coord_map hw]
  rfl

public lemma HasJet.tendsto (hx : G.HasJet p x v) :
    Tendsto (fun n : ℕ => p.val^n • x) atTop (𝓝 0) := by
  obtain ⟨w,he,hD⟩ := hx
  have hd : G.map (g:=.id F) (d F p) rfl w = 0 := by
    have := v.reduce_eq_zero
    rw [← hD, GS.map_map] at this
    exact this
  rw [← hd]
  exact (Sch.tendsto_family (X:=G.space) w (ev F p) (fun _ => rfl) (d F p) rfl
    (fun x => x.prop.1)).congr' he

public lemma HasJet.unique [Module.Finite F G.Lie] (hx : G.HasJet p x v)
    (hy : G.HasJet p x v') : v = v' := by
  obtain ⟨c,h⟩ := G.space.exists_affChart_contains (0 : G.pt (.id F))
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro L
  obtain ⟨s,-,e⟩ := c.exists_dlie h L
  rw [map_sub, sub_eq_zero, ← e]
  exact tendsto_nhds_unique (hx.coord c h s) (hy.coord c h s)

public lemma HasJet.zero : G.HasJet p 0 0 :=
  ⟨0, Eventually.of_forall fun _ => by simp, map_zero _⟩

public lemma HasJet.add (hx : G.HasJet p x v)
    (hy : G.HasJet p y v') : G.HasJet p (x+y) (v+v') := by
  obtain ⟨a,h,h2⟩ := hx
  obtain ⟨b,k,k2⟩ := hy
  refine ⟨a+b, ?_, by rw [map_add,h2,k2]; rfl⟩
  filter_upwards [h,k] with n e e'
  rw [map_add,e,e',smul_add]

public lemma HasJet.nsmul (hx : G.HasJet p x v) (m : ℕ) :
    G.HasJet p (m • x) (m • v) := by
  induction m with
  | zero => simpa using (zero (G:=G) (p:=p))
  | succ m ih => simpa only [succ_nsmul] using ih.add hx

public lemma HasJet.app {H : GS F} (hx : G.HasJet p x v) (u : G ⟶ H) :
    H.HasJet p (u.app (.id F) x) (u.lie v) := by
  obtain ⟨a,h,h2⟩ := hx
  refine ⟨u.app _ a, ?_, by rw [← u.naturality,h2]; rfl⟩
  filter_upwards [h] with n e
  rw [← u.naturality,e,map_nsmul]

variable (f : F →+* L)

private lemma slope_eq (p : Nat.Primes) (a : ℕ → F) (b : F) :
    (fun n => scale L p n * (f (a n) - f b)) =
    f ∘ (fun n => scale F p n * (a n - b)) := by
  ext; simp [scale]

private def transfer (p : Nat.Primes) (hf : Continuous f) :
    jet F p →+* jet L p :=
  ((RingHom.pi fun n => f.comp (ev F p n)).prod
    ((DualNum.map f).comp (D F p))).codRestrict _
      (fun a => ⟨(hf.tendsto _).comp a.prop.1, by
        change Tendsto (fun n => scale L p n * (f (a.val.1 n) - f _)) _ _
        rw [slope_eq]
        exact (hf.tendsto _).comp a.prop.2⟩)

private lemma transfer_inc (p : Nat.Primes) (hf : Continuous f) :
    (transfer f p hf).comp (inc F p) = (inc L p).comp f := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact TrivSqZeroExt.ext rfl (map_zero f)

public lemma HasJet.baseChange (hf : Continuous f) (hx : G.HasJet p x v) :
    (G.bc f).HasJet p (G.map (g:=f) f rfl x) (G.lieBaseChange f v) := by
  obtain ⟨a,h,h2⟩ := hx
  refine ⟨G.map _ (transfer_inc f p hf) a, ?_, ?_⟩
  · filter_upwards [h] with n e
    erw [← map_nsmul, ← e, G.map_map (ev F p n)]
    exact G.map_map_eq rfl a
  · change _ = G.map _ (lieMap_triangle (f:=.id F) f rfl) v.val
    erw [← h2, G.map_map (D F p)]
    exact G.map_map_eq rfl a

private lemma inj_transfer (p : Nat.Primes) (hf : Continuous f) :
    Function.Injective (transfer f p hf) := by
  intro x y e
  exact Subtype.ext (Prod.ext (funext fun n => f.injective (congrArg (ev L p n) e))
    (TrivSqZeroExt.ext (f.injective (congrArg (d L p) e))
      (f.injective (congrArg (fun a => (D L p a).snd) e))))

private lemma range_transfer (hf : IsClosedEmbedding f)
    (x : jet L p) (hx : ∀ n, ev L p n x ∈ Set.range f) :
    x ∈ (transfer f p hf.continuous).range := by
  obtain ⟨⟨x,⟨b,b'⟩⟩,ht,ht'⟩ := x
  change Tendsto x atTop (𝓝 b) at ht
  change Tendsto (fun n => scale L p n * (x n - b)) atTop (𝓝 b') at ht'
  obtain ⟨a,rfl⟩ := hf.isClosed_range.mem_of_tendsto ht (Eventually.of_forall hx)
  choose y hy using hx
  obtain rfl : f ∘ y = x := funext hy
  change Tendsto (fun n => scale L p n * (f (y n) - f a)) _ _ at ht'
  rw [slope_eq] at ht'
  obtain ⟨a',rfl⟩ := hf.isClosed_range.mem_of_tendsto ht' (Eventually.of_forall fun n => ⟨_,rfl⟩)
  exact ⟨⟨(y,⟨a,a'⟩),hf.tendsto_nhds_iff.mpr ht, hf.tendsto_nhds_iff.mpr ht'⟩,rfl⟩

private lemma lift_hom {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (i : S →+* T) (hi : Function.Injective i)
    (h : R →+* T) (hh : ∀ x, h x ∈ i.range) :
    ∃ g, i.comp g = h := by
  obtain ⟨_,hk⟩ := hi.hasLeftInverse
  let e := RingEquiv.ofLeftInverse hk
  exact ⟨e.symm.toRingHom.comp (h.codRestrict _ hh),
    RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (h.codRestrict _ hh x))⟩

public lemma hasJet_descend (hf : IsClosedEmbedding f)
    {w : (G.bc f).Lie} (h : (G.bc f).HasJet p (G.map (g:=f) f rfl x) w) :
    ∃ v, G.HasJet p x v := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id F))
  have h0 : c.contains (0 : G.pt f) :=
    map_zero (G.map (f:=.id F) (g:=f) f rfl) ▸ c.contains_map hc f rfl
  obtain ⟨a,ha,hd,-,N,he⟩ := clip h c h0
  let t := transfer f p hf.continuous
  have hr (z) : c.lift ha z ∈ t.range := by
    apply range_transfer f hf
    intro n
    let y := p.val ^ max N n • x
    have e : G.space.map (g:=f) f rfl y = G.space.map (g:=f) (ev L p n) rfl a := by
      rw [he, ← map_nsmul]; rfl
    have hcy : c.contains y := by
      apply (c.contains_map_local_iff y (g:=f) f rfl).mp
      rw [e]
      exact c.contains_map ha _ _
    have hc := congrArg (c.coord z) e
    rw [c.coord_map hcy,c.coord_map ha,c.coord_of_contains ha] at hc
    exact ⟨_,hc⟩
  have hinj := inj_transfer f p hf.continuous
  have ht := transfer_inc f p hf.continuous
  obtain ⟨g,hg⟩ := lift_hom t hinj (c.lift ha) hr
  have hgc : g.comp c.a = inc F p :=
    RingHom.ext fun x => hinj (by
      change (t.comp g) (c.a x) = (t.comp (inc F p)) x
      change t.comp _ = _ at ht
      rw [hg, ht]
      exact RingHom.congr_fun (c.lift_a ha) x)
  let b := G.space.map g hgc c.pt
  have e : G.space.map t ht b = a :=
    (G.space.map_map_eq hg _).trans (c.map_lift ha)
  have hi : Function.Injective (G.map (f:=.id F) (g:=f) f rfl) := by
    apply G.map_injective_ff
    let := f.toAlgebra
    change Module.FaithfullyFlat F L
    infer_instance
  rw [← e, Sch.map_map] at hd
  let v := G.map (g:=algebraMap F (DualNumber F)) (D F p) rfl b
  refine ⟨⟨v,?_⟩,b,?_,rfl⟩
  · apply hi
    rw [map_zero]
    unfold v
    rw [map_map, map_map]
    exact hd
  · filter_upwards [eventually_ge_atTop N] with n hn
    apply hi
    rw [map_map, map_nsmul]
    have en := he n
    rw [max_eq_right hn, ← e, Sch.map_map] at en
    exact en

section
variable [IsUltrametricDist F]

private lemma formal_contact {G : GS (LocalInt F)} (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1)
    (n m : ℕ) (hm : m ≤ 2*n) (hpos : m ≠ 0) (z : G.Lie) (x : G.pts (LocalInt F))
    (hx : G.reducePow p m x = G.contact p n m hm z)
    (c : G.space.AffChart) (h : c.contains z.val) :
    ∃ e : c.contains x, ∀ s, (p.val : LocalInt F)^m ∣
      (c.lift e s - (c.lift h s).fst - (p.val : LocalInt F)^n * (c.lift h s).snd) := by
  let f := algebraMap (LocalInt F) (GS.TruncRing p m (LocalInt F))
  let g := GS.evalPow (R:=LocalInt F) p n m hm
  change G.space.map f (g:=f) rfl x = G.space.map _ g.comp_algebraMap z.val at hx
  have hc : c.contains (G.space.map f (g:=f) rfl x) := hx.symm ▸ c.contains_map h _ g.comp_algebraMap
  let r := IsLocalRing.residue (LocalInt F)
  have hr : Ideal.span {(p.val : LocalInt F)^m} ≤ RingHom.ker r := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
    have : r (p.val : LocalInt F) = 0 := LocalInt.residue_eq_zero.mpr (by simpa using hp)
    rw [this, zero_pow hpos]
  let t := Ideal.Quotient.lift _ r hr
  have ht : t.comp f = r := rfl
  have hex : c.contains x := by
    apply (c.contains_map_local_iff x r rfl).mp
    exact (G.space.map_map_eq ht x) ▸ c.contains_map hc t ht
  refine ⟨hex, fun s => ?_⟩
  have e := congrArg (c.coord s) hx
  rw [c.coord_map hex, c.coord_map h, c.coord_of_contains h, c.coord_of_contains hex] at e
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change f _ = 0
  rw [map_sub, map_sub, e]
  simp [g, GS.evalPow, DualNumber.lift_apply_apply, f, mul_comm]

variable [CharZero F]

private lemma mem_jet (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1)
    (z : DualNumber (LocalInt F)) (x : ℕ → LocalInt F)
    (h : ∀ᶠ n in atTop, (p.val : LocalInt F)^(2*n-1) ∣
      (x n - z.fst - (p.val : LocalInt F)^n * z.snd)) :
    ((fun n => (x n : F)), DualNum.map (algebraMap (LocalInt F) F) z) ∈ jet F p := by
  have hp0 : (p.val : F) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hr := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  have herr : Tendsto (fun n =>
      ((p.val:F)^n)⁻¹ * ((x n : F) - z.fst) - (z.snd : F)) atTop (𝓝 0) := by
    have ht := (hr.comp (tendsto_sub_atTop_nat 1)).norm
    rw [norm_zero] at ht
    apply squeeze_zero_norm' _ ht
    filter_upwards [h,eventually_ge_atTop 1] with n hn hn'
    obtain ⟨y,e⟩ := hn
    have e' : ((p.val:F)^n)⁻¹ * ((x n : F) - z.fst) - (z.snd : F) =
        ((p.val:F)^(n-1)) * (y : F) := by
      have h1 := congrArg (algebraMap (LocalInt F) F) e
      simp at h1
      rw [show 2*n-1 = n+(n-1) by omega, pow_add] at h1
      rw [sub_eq_iff_eq_add, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hp0)]
      linear_combination h1
    rw [e', norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) y.prop
  have ha := herr.add_const (z.snd : F)
  simp only [sub_add_cancel, zero_add] at ha
  refine ⟨?_,ha⟩
  have hb := (hr.mul ha).add_const (z.fst:F)
  rw [zero_mul, zero_add] at hb
  refine hb.congr fun n => ?_
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hp0), sub_add_cancel]

public lemma hasJet_formal (M : GroupModel (LocalInt F) G)
    (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1) {k : ℕ} (hk : 2 ≤ k)
    (z : M.scheme.Lie) (y : M.scheme.pts (LocalInt F)) (h : M.scheme.IsFormalLog p k y z) :
    G.HasJet p (M.points y) (p.val^k • M.lie z) := by
  obtain ⟨c,h0⟩ := M.scheme.space.exists_affChart_contains (0 : M.scheme.pts (LocalInt F))
  have hc : c.contains z.val := by
    rw [← M.scheme.lieTangent_val]
    exact c.contains_split h0 _
  choose e he using fun n => formal_contact p hp _ _ _ (by omega) z _ (h n) c hc
  let b := algebraMap (LocalInt F) F
  let i : c.S →+* jet F p :=
    ((RingHom.pi fun n => b.comp (c.lift (e (n-k)))).prod ((DualNum.map b).comp (c.lift hc))).codRestrict _
      (fun s => mem_jet p hp _ _ (by
        filter_upwards [eventually_ge_atTop k] with n hn
        simpa only [Nat.add_sub_of_le hn] using he (n-k) s))
  have hi : i.comp c.a = (inc F p).comp b := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun n => congrArg b (RingHom.congr_fun (c.lift_a (e (n-k))) x)
    · have h1 := RingHom.congr_fun (c.lift_a hc) x
      exact congrArg (DualNum.map b) h1
  let w : G.pt (inc F p) := M.generic.app _ (M.scheme.map i hi c.pt)
  have hev (n) : G.map (g:=.id F) (ev F p n) rfl w =
      p.val^(n-k) • M.points y := by
    unfold w
    rw [← M.generic.naturality, ← map_nsmul]
    have eq :
        M.scheme.space.map (g:=b) (ev F p n) rfl (M.scheme.space.map i hi c.pt) =
          M.scheme.space.map (g:=b) b rfl (p.val^(n-k) • y) := by
      rw [← c.map_lift (e (n-k)), Sch.map_map, Sch.map_map]; rfl
    exact congrArg (M.generic.app (.id F)) eq
  have hD : G.map (g:=algebraMap F (DualNumber F)) (D F p) rfl w = (M.lie z).val := by
    unfold w
    rw [← M.generic.naturality]
    let d := algebraMap F (DualNumber F)
    have eq :
        M.scheme.space.map (g:=d.comp b) (D F p) rfl (M.scheme.space.map i hi c.pt) =
          M.scheme.space.map (g:=d.comp b) (DualNum.map b)
            (GS.lieMap_triangle (f:=.id _) b rfl) z.val := by
      rw [← c.map_lift hc, Sch.map_map, Sch.map_map]; rfl
    exact congrArg (M.generic.app d) eq
  refine ⟨p.val^k • w, ?_, by rw [map_nsmul,hD]; exact (map_nsmul (Lie.valHom G) _ (M.lie z)).symm⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [map_nsmul, hev, ← mul_smul, ← pow_add, Nat.add_sub_of_le hn]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
