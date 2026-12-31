module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFogForce

/-!
# Fog improvement along a chord

One of our sharper estimates in the modulation solve is on changes
of stationary orbitals. We need control of the first `n` Taylor
coefficients of these changes along parameter arcs. One might expect
to require `n+1` on inputs, to differentiate along the chord. We
show how to avoid it by substituting the square of the parameter:
this roughly doubles the number of controlled coefficients and leaves
room for differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open ZoomCalc.Cart
open scoped ZoomCalc.KGrow

section
variable [Zoom] [ArcTheory] [IntegrationTheory] [GenericTheory]

set_option linter.unusedSectionVars false

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {b : Budget} [Wispy b] {n : ℕ} {f : K → A} {M : K}

theorem double_in : Set.MapsTo (fun t => t*t) delta delta := by
  intro _ ht
  rw [mem_delta]
  simpa using (mem_delta.mp ht).mul ht

theorem double_fog : Fog b n 1 (fun t => t*t) := by
  simpa only [mul_one] using (Fog.id (b := b) (n := n)).mul Fog.id

private theorem undo (cen : size (f 0) ≲ₖ[b] M) (s : Fog b n M (fun t => f t - f 0)) :
    Fog b n M f :=
  (s.add (.const cen)).congr (fun _ _ => sub_add_cancel ..)

private theorem double_shift (f : K → A) (t) :
    t • t • shiftZ f (t*t) = f (t*t) - f (0*0) := by rw [← mul_smul,smul_shiftZ,mul_zero]

theorem double_up (h : Fog b n M f) :
    Fog b (2*n+1) M (fun t => f (t*t)) := by
  induction n generalizing f with
  | zero =>
    apply undo (by simpa using h.center)
    have s := (h.thin_all 1).shift.comp double_fog double_in
    have d := s.unshift.of_zero (b := b) zero_mem_delta (zero_smul ..)
    exact d.unshift.congr fun t _ => double_shift f t
  | succ n ih =>
    apply undo (by simpa using h.center)
    rw [Nat.mul_succ]
    exact (ih h.shift).unshift.unshift.congr fun t _ => double_shift f t

theorem double_down (h : Fog thin 0 M f)
    (g : Fog b (2*n) M (fun t => f (t*t))) : Fog b n M f := by
  induction n generalizing f with
  | zero =>
    apply undo (by simpa using g.center)
    exact (h.sub (.const h.center)).of_zero zero_mem_delta (sub_self _)
  | succ n ih =>
    apply undo (by simpa using g.center)
    rw [Nat.mul_succ] at g
    have s := (h.thin_all 1).shift
    have d := s.comp double_fog double_in
    have k : Fog b (2*n+2) M (fun t => t • t • shiftZ f (t*t)) :=
      (g.sub (.const g.center)).congr fun t _ => (double_shift f t).symm
    have c := k.shift.shift
    rw [Fog.shift_smul d.unshift.arc,Fog.shift_smul d.arc] at c
    exact (ih s c).unshift.congr fun t _ => smul_shiftZ f t

/-- Differentiate in the vertical variable. -/
theorem double_partial {f : K → K → A} (h : Ray.Base M f)
    (r : ∀ a : ℝ, Fog b (2*n+1) M (fun t => f (t*t) (K.real a * t))) :
    Fog b n M (fun t => difZ (f t) 0 1) := by
  have root : Fog thin 0 M (fun t => difZ (f t) 0 1) :=
    fog_partial h (fun a => (Ray.raw h a).thin_all _)
  have doubled : Ray.Base M (fun t => f (t*t)) :=
    ⟨fun ht => h.vert (double_in ht),fun hu =>
      (h.horiz hu).comp (Arc.id.mul Arc.id) double_in⟩
  exact double_down root (fog_partial doubled r)

end

open Pack

variable [KIPTheory] [SobTheory] [FogTrapTheory] [QuadTheory] [ElemTheory]

private theorem lift_slope {P R : Type} [Reps P R] {S : Set P} {f : P → K → KC}
    (a : ∀ x ∈ S, Fog thin 0 1 (f x)) (l : ∀ t ∈ delta, LiftsOn (fun x => f x t) S) :
    LiftsOn (fun x => difZ (f x) 0 1) S := by
  refine .limit fun p => ?_
  obtain ⟨q,pq,qp⟩ : ∃ q : ℝ, p ≤ q ∧ 0 < q :=
    ⟨max p 1,le_max_left ..,zero_lt_one.trans_le (le_max_right ..)⟩
  have d : mon q ∈ delta := (Price.mon q).high qp
  have s : LiftsOn (fun x => shiftZ (f x) (mon q)) S :=
    ((LiftsOn.const (mon q)⁻¹).smul ((l _ d).sub (l _ zero_mem_delta))).congr
      (fun _ _ => by dsimp only; rw [← smul_shiftZ,inv_smul_smul₀ (mon_pos _).ne'])
  refine ⟨_,s,fun x h => ?_⟩
  have eq : difZ (f x) 0 1 = shiftZ (f x) 0 := by rw [shiftZ,slopeZ_zero]
  rw [eq,← smul_shiftZ]
  have m := ((a x h).thin_all 2).shift.shift.price Price.one d
  exact ((Price.mon q).smul m).mono (by simpa)

/-- A strip on a chord of signed length `d`: parameter `t`,
point `r` of the unit interval, and increment `u`. The vertical variable
measures displacement along the chord itself. -/
theorem chord_fog {n : ℕ} {d : K} {F : K → K → K → Orbital}
    (line : ∀ t r h, F t r (h*d) = F t (r+h) 0)
    (vert : ∀ r ∈ Set.Icc 0 1, ∀ t ∈ delta, FogCap haze 0 1 (F t r))
    (horiz : ∀ r ∈ Set.Icc 0 1, ∀ u ∈ delta, FogCap haze 0 1 (fun t => F t r u))
    (joint : ∀ t ∈ delta, ∀ u ∈ delta, ClearOn 0 (fun r => F t r u) (Set.Icc 0 1))
    (ray : ∀ r ∈ Set.Icc 0 1, ∀ a : ℝ,
      FogCap haze (2*n+1) 1 (fun t => F (t*t) r (K.real a * t))) :
    FogCap haze n d (fun t => F t 1 0 - F t 0 0) := by
  let g t r := difZ (F t r) 0 1
  have hg (r) (hr : r ∈ Set.Icc 0 1) : FogCap haze n 1 (fun t => g t r) := by
    refine Murk.of_get (fun t ht => Murk.band_dif (vert r hr t ht) zero_mem_delta)
      fun c => ?_
    have base : Ray.Base 1 (fun t u => c.get (F t r u)) :=
      ⟨fun ht => (Murk.get (vert r hr _ ht) c).thin_all _,
        fun hu => (Murk.get (horiz r hr _ hu) c).arc⟩
    exact (double_partial base (fun a => Murk.get (ray r hr a) c)).congr
      fun t ht => Murk.get_dif (vert r hr t ht) zero_mem_delta c
  let s : Spot Unit :=
    { b := haze, hb := le_rfl, n := n, cost := 1, small := .rfl,
      see := fun _ _ => (), tilt := fun _ _ => 0 }
  apply Track.pristine (s := s) (k := 0)
  apply Track.ftc (f := fun t r => F t r 0) (g := fun t r => d • g t r)
  · intro r hr
    exact ((Track.of_fog (hg r hr)).smul (Fog.constK (.refl d))).mono
      (by rw [mul_one])
  · intro t ht
    have c : ClearOn 0 (g t) (Set.Icc 0 1) := by
      refine ⟨?_, fun r hr => (hg r hr).cap ht |>.band⟩
      apply (lift_slope (f := fun z u => F t z.1 u z.2)
        (fun _ hz => ((vert _ hz.1 t ht).eval _).thin_all _) (fun u hu => (joint t ht u hu).lifts)).congr
      exact fun z hz => congrFun ((Murk.hasDifZ (vert z.1 hz.1 t ht) zero_mem_delta).difZ.symm) z.2
    refine ⟨joint t ht _ zero_mem_delta,c.smul (.const d), fun r hr y => ?_⟩
    have m := vert r hr t ht
    change HasDifZ _ _ _ (d • (difZ (F t r) 0 1 y))
    rw [(Murk.hasDifZ m zero_mem_delta).difZ]
    apply (((m.eval y).arc.hasDifZ zero_mem_delta 1).dir_smul d).congr_line
    exact Filter.Eventually.of_forall fun _ => by simp only [smul_eq_mul,mul_one,zero_add,line]

end

/-! ## Modulations and allowed pairings

In this file only, a slightly larger domain than that of the solve
lets us take chords and differentiate in the data without boundary worries.
-/

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Hart.Selection] [GalTheory]

open Hart Pack

variable [IntegrationTheory] [GenericTheory] [ArcTheory]

abbrev activeOrd (i) := i ∈ active false

theorem activeOrd_iff (i) : activeOrd i ↔ i ≠ .sat := by simp [activeOrd,active]

abbrev Song := Form (I := Species) id

variable {x : Modulation}

theorem Song.mass (s : Song x) (i) : Slow (fun ψ => (x i ψ).1) :=
  ⟨(s.lifts i).fst,(s.per i).post Prod.fst,fun _ => congrArg Prod.fst (s.twist i _),
    let ⟨_,g⟩ := s.lip i; ⟨_,fun a b => ((pair_size _).mp (g a b)).1⟩⟩

theorem Song.freq (s : Song x) (i) : Slow (fun ψ => (x i ψ).2) :=
  ⟨(s.lifts i).snd,(s.per i).post Prod.snd,fun _ => congrArg Prod.snd (s.twist i _),
    let ⟨_,g⟩ := s.lip i; ⟨_,fun a b => ((pair_size _).mp (g a b)).2⟩⟩

theorem sang (h : x.Valid) : Song x where
  lifts i := (h.mass i).lifts.pair (h.freq i).lifts
  per i := (h.mass i).periodic.pair (h.freq i).periodic
  lip i := by
    obtain ⟨a,f⟩ := (h.mass i).lip
    obtain ⟨b,g⟩ := (h.freq i).lip
    exact ⟨max a b,fun t u => (pair_size _).mpr
      ⟨(f t u).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)),
       (g t u).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))⟩⟩
  twist i t := Prod.ext ((h.mass i).half _) ((h.freq i).half _)
  mean := h.mean

theorem valid_of_song (s : Song x) (g : ∀ i ψ, size (x i ψ) ≤ tol^2) : x.Valid :=
  ⟨s.mass, s.freq, g, s.mean⟩

theorem shift_valid (h : x.Valid) (a : K) : (x.shift a).Valid :=
  valid_of_song ((sang h).shift a) (fun i _ => h.size i _)

theorem zero_valid : (0 : Modulation).Valid :=
  valid_of_song Form.zero (fun _ _ => show size (0 : K × K) ≤ _ by rw [size_zero]; positivity)

private theorem imprint_slow {f} (h : Slow f) (a : K) :
    Slow (fun t => a*(1+f t)) where
  lifts := .mul (.const _) (.add (.const _) h.lifts)
  periodic := h.periodic.post (fun x => a*(1+x))
  half _ := by rw [h.half]
  lip := by
    obtain ⟨L,k⟩ := h.lip
    exact ⟨|a| * L,fun t u => by
      rw [←mul_sub,add_sub_add_left_eq_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (k t u) (abs_nonneg _)⟩

variable {p : Reel}
open Reel (target_price rounded rounded_price)

theorem tol_exact : ExactPrice 0 tol := by kgrow [tol_pow]

theorem ghost_price (h : p.Reach) : Price satGap p.ghost ∧ Low a₁ p.ghost := by
  obtain ⟨_,_,g⟩ := h.widths
  have le : satGap ≤ a₁ := by unfold satGap; price []
  by_cases e : p.ts = 0
  · rw [Reel.ghost,ite_eq_left e]; exact ⟨(Price.mon _).mono le,(ExactPrice.mon _).low⟩
  · rw [Reel.ghost,ite_eq_right e]
    have z : Price (-a₁) p.ts⁻¹ := g.ts_inv
    exact ⟨g.ts_price, by kgrow [z,e]⟩

theorem sat_cost (h : p.Reach) :
    K.logSize^100 ≺ₖ p.freq .sat ∧ p.freq .sat ≺ₖ mon (-1/10) := by
  rw [Reel.freq, ite_eq_left rfl]
  have lo : 0 < satGap := by unfold satGap; price []
  have hi : a₁ < 1/20 := by price []
  constructor <;> kgrow [ghost_price h,rounded_price .sat,lo,hi]

theorem tuned_mod (h : p.Reach) {v : Species → K}
    (s : ∀ i, v i ≲ₖ[haze] tol^2) :
    Selection.kit.Tuned (fun i => p.freq i * (1 + v i)) where
  freq i hi := by
    rw [Reel.freq,ite_eq_right ((activeOrd_iff _).mp hi)]
    let b := Selection.freq 1 i
    have c : ExactPrice 0 b := target_price i
    have d : Price 1 (rounded i - b) := Reel.rounded_sub i
    change |_ / b - 1| ≤ _
    rw [div_sub_one (show b ≠ 0 by kgrow [c]),mul_add,mul_one,add_sub_right_comm]
    have t : rounded i - b ≺ₖ tol*b := by kgrow [c,d,tol_exact]
    kgrow [s i,t,tol_pos,tol_haze]
  sat_lo := by kgrow [sat_cost h,h.freq_pos .sat,s .sat,tol_haze]
  sat_hi := by kgrow [sat_cost h,s .sat,tol_haze]

theorem tuned (h : p.Reach) : Selection.kit.Tuned p.freq := by
  simpa only [add_zero,mul_one] using tuned_mod h (v := fun _ => 0) (fun _ => .zero)

private theorem frac_affine (i) :
    ∃ a b : K, a ≲ₖ 1 ∧ b ≲ₖ 1 ∧ ∀ z, Selection.frac z i = a + b*z := by
  have w (o) : ∃ b : K, b ≲ₖ 1 ∧ ∀ z, Selection.kit.weight z o =
      Selection.kit.b o + b*z := by
    by_cases e : o = tunedOuter
    · exact ⟨1,.rfl,fun z => by rw [Kit.weight,ite_eq_left e,one_mul]⟩
    exact ⟨0,.zero,fun z => by rw [Kit.weight,ite_eq_right e,zero_mul]⟩
  have m (s) : ∃ a b : K, a ≲ₖ 1 ∧ b ≲ₖ 1 ∧
      ∀ z, Selection.kit.mainFrac z s = a + b*z := by
    obtain ⟨b,c,e⟩ := w (s,false)
    obtain ⟨d,k,f⟩ := w (s,true)
    exact ⟨1-mu*(Selection.kit.b (s,false)+Selection.kit.b (s,true)), -(mu*(b+d)),
      by kgrow [mu_tiny,Selection.plain.weight (s,false),Selection.plain.weight (s,true)],
      by kgrow [mu_tiny,c,k], fun z => by rw [Kit.mainFrac,e,f]; ring⟩
  cases i with
  | narrow => exact m _
  | broad => exact m _
  | sat => exact ⟨0,0,.zero,.zero,fun _ => by rw [zero_mul,add_zero];rfl⟩
  | outer o =>
    obtain ⟨b,c,e⟩ := w o
    exact ⟨mu*Selection.kit.b o, mu*b, by kgrow [mu_tiny,Selection.plain.weight o],
      by kgrow [mu_tiny,c],fun z => by rw [Selection.frac,Kit.frac,e,mul_add,←mul_assoc]⟩

variable {P R : Type} [Reps P R]

theorem Gem.frac {s : Spot P} {z} (h : Gem s 1 z) (i) :
    Gem s 1 (fun p t => Selection.frac (z p t) i) := by
  obtain ⟨_,_,a,b,e⟩ := frac_affine i
  simp_rw [e]
  exact (Gem.constK a.up).add (((Gem.constK b.up).mul h).mono (by rw [one_mul]))

private theorem fog_frac {n : ℕ} {z} (h : Fog haze n 1 z) (i) :
    Fog haze n 1 (fun t => Selection.frac (z t) i) := by
  obtain ⟨_,_,a,b,e⟩ := frac_affine i
  simp_rw [e]
  exact (Fog.constK a.up).add (((Fog.constK b.up).mul h).mono (by rw [one_mul]))

theorem lift_frac (i) : Lifts (fun z => Selection.frac z i) := by
  obtain ⟨_,_,_,_,e⟩ := frac_affine i
  rw [funext e]
  exact .add (.const _) (.mul (.const _) .id)

/-! ## Buffered inputs -/

abbrev Verse := K × Modulation

def play (p : Reel) (v : Verse) : Pairing where
  R := 1
  m i ψ := Selection.frac v.1 i * (1 + (v.2 i ψ).1)
  f i ψ := p.freq i * (1 + (v.2 i ψ).2)

structure SoftVerse (v : Verse) : Prop where
  z : ∃ a, |a| ≤ Selection.margin ∧ v.1 - a ≲ₖ[haze] tol^2
  song : Song v.2
  soft : Peek haze (tol^2) v.2

theorem softVerse (h : p.Reach) (s : x.Valid) : SoftVerse (p.z,x) :=
  ⟨⟨_,h.tune,by simp only [sub_self]; exact .zero⟩, sang s,
    fun i t => .of_le (size_nonneg _) (s.size i t)⟩

variable {v : Verse}

theorem SoftVerse.low (s : SoftVerse v) : v.1 ≲ₖ[haze] 1 := by
  obtain ⟨_,a,c⟩ := s.z
  kgrow [a,c,tol_haze,Selection.small]

private theorem mean_play (s : SoftVerse v) (i) :
    integralZ circleZ ((play p v).m i) = Selection.frac v.1 i := by
  simp only [play]
  rw [integralZ_const_mul,integralZ_add,integralZ_const,circleZ_mass,one_smul,
    ← fst_integralZ,s.song.mean]
  simp

theorem SoftVerse.distant (s : SoftVerse v) (h : p.Reach) :
    Selection.params.Distant (play p v) where
  radius := rfl
  freq i := imprint_slow (s.song.freq i) (p.freq i)
  tuned t := tuned_mod h (fun i => (pair_cost.mp (s.soft i t)).2)
  mass i _ := imprint_slow (s.song.mass i) (Selection.frac v.1 i)
  total b := by
    simp_rw [mean_play s]
    exact Selection.kit.total _ _
  close := by
    obtain ⟨z,a,c⟩ := s.z
    refine ⟨_,a,fun i _ t => ?_⟩
    change |Selection.frac _ i * _ - Selection.frac z i| ≤ _
    obtain ⟨_,_,pa,pb,e⟩ := frac_affine i
    rw [mul_add,mul_one,add_sub_right_comm,e,e,add_sub_add_left_eq_sub,←mul_sub]
    kgrow [pa,pb,c,s.low,(pair_cost.mp (s.soft i t)).1,tol_pos,tol_haze]

theorem distant (h : p.Reach) (s : x.Valid) : Selection.params.Distant (p.pair x) :=
  (softVerse h s).distant h

variable [Limit] [Hart.Theory] [KIPTheory] [SobTheory] [FogTrapTheory] [QuadTheory] [ElemTheory]

theorem joint_U {S : Set P} {p : P → Reel} {v : P → Verse}
    (f : ∀ i, LiftsOn (fun z => (p z).freq i) S)
    (a : LiftsOn (fun z => (v z).1) S)
    (x : ∀ i, LiftsOn (fun z : P × K => (v z.1).2 i z.2) (S ×ˢ Set.univ))
    (h : ∀ z ∈ S, Selection.params.Distant (play (p z) (v z))) (i) :
    LiftsOn (fun z : P × K × Y => Theory.branch false (play (p z.1) (v z.1)) i z.2.1 z.2.2)
      (S ×ˢ Set.univ) := by
  have j : Pairing.Joint (fun z => play (p z) (v z)) S false := {
    radius := .const _
    freq := fun i _ => ((f i).comp (.fst .id) (fun _ hz => hz.1)).mul
      (.add (.const _) (x i).snd)
    mass := fun i _ => ((a.comp (.fst .id) (fun _ hz => hz.1)).post (lift_frac i)).mul
      (.add (.const _) (x i).fst) }
  exact (Theory.laws.joint j h).branch i (present_false _)

/-! ## Buffered chords -/

private structure Sing (n : ℕ) (v : K → Verse) : Prop where
  z : Fog haze n 1 (fun t => (v t).1)
  mod (i ψ) : Fog haze n 1 (fun t => (v t).2 i ψ)

private theorem sing_branch (h : p.Reach) {n v} (s : Sing n v)
    (a : ∀ t ∈ delta, SoftVerse (v t)) (i ψ) :
    FogCap haze n 1 (fun t => Theory.branch false (play p (v t)) i ψ) := by
  refine Theory.laws.fog ⟨fun j t => ?_,fun j _ t => ?_⟩
    (fun x hx => (a x hx).distant h) i ψ
  · refine ((Fog.constK (.refl (p.freq j))).mul
      (Fog.one.add ((s.mod j t).coord (.inr ())))).mono ?_
    change _ ≲ₖ[haze] p.freq j * _
    rw [mul_one]
    kgrow [(pair_cost.mp ((a 0 zero_mem_delta).soft j t)).2,tol_haze]
  · exact ((fog_frac s.z j).mul (Fog.one.add ((s.mod j t).coord (.inl ())))).mono
      (by rw [one_mul])

private def stroke (v w : Verse) (r : K) := v + r • w

private theorem Sing.stroke {n v w r} (s : Sing n v) (k : Sing n w) (g : Fog haze n 1 r) :
    Sing n (fun t => stroke (v t) (w t) (r t)) where
  z := s.z.add ((g.mul k.z).mono (by rw [one_mul]))
  mod i ψ := (s.mod i ψ).add ((g.smul (k.mod i ψ)).mono (by rw [one_mul]))

private theorem Sing.atCenter {n v} (s : Sing n v) {t} (ht : t ∈ delta) :
    Sing 0 (fun _ => v t) :=
  ⟨.const (s.z.bound ht),fun _ _ => .const ((s.mod _ _).bound ht)⟩

private theorem Sing.double {n v} (s : Sing n v) : Sing (2*n+1) (fun t => v (t*t)) :=
  ⟨double_up s.z,fun _ _ => double_up (s.mod _ _)⟩

private theorem weight {r : K} (hr : r ∈ Set.Icc 0 1) : r ≲ₖ[haze] 1 := .of_le hr.1 hr.2

private theorem stroke_soft {r d u : K} (hr : r ∈ Set.Icc 0 1) (hu : u ∈ delta)
    {v w : Verse} (a : SoftVerse v) (b : SoftVerse (stroke v w d))
    (s : Song w.2) (z : w.1 ≲ₖ[haze] 1) (g : Peek haze 1 w.2) :
    SoftVerse (stroke v w (d*r + u)) := by
  have t : u ≲ₖ[haze] tol^2 := by kgrow [hu,tol_exact]
  let y := stroke v w d
  have e : stroke v w (d*r + u) = (1-r) • v + r • y + u • w := by
    unfold y stroke
    rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul,add_smul,
      ←mul_smul,mul_comm r d,add_assoc]
  rw [e]
  refine ⟨?_, ((a.song.smul _).add (b.song.smul _)).add (s.smul _), fun i ψ => ?_⟩
  · obtain ⟨x,hx,dx⟩ := a.z
    obtain ⟨j,hj,dj⟩ := b.z
    refine ⟨(1-r)*x+r*j,?_,?_⟩
    · refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg hr.1]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2))
        (mul_le_mul_of_nonneg_left hj hr.1)).trans (by rw [←add_mul,sub_add_cancel,one_mul])
    · change (1-r)*v.1+r*(stroke v w d).1+u*w.1- _ ≲ₖ[haze] _
      rw [add_sub_right_comm,add_sub_add_comm,←mul_sub,←mul_sub]
      kgrow [weight hr,dx,dj,t,z]
  · rw [fog_size_iff]
    intro l
    change coord ((1-r) • v.2 i ψ + r • (stroke v w d).2 i ψ + u • w.2 i ψ) l ≲ₖ[haze] _
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    kgrow [weight hr,fog_size_iff.mp (a.soft i ψ) l,fog_size_iff.mp (b.soft i ψ) l,
      fog_size_iff.mp (g i ψ) l,t]

private theorem stroke_U (h : p.Reach) {d : K} (hd : d ≲ₖ[haze] 1)
    {n v w} (s : Sing n v) (k : Sing n w)
    (a : ∀ t ∈ delta, SoftVerse (v t)) (b : ∀ t ∈ delta, SoftVerse (stroke (v t) (w t) d))
    (z : ∀ t ∈ delta, Song (w t).2) (i ψ) :
    FogCap haze n d (fun t =>
      Theory.branch false (play p (stroke (v t) (w t) d)) i ψ -
      Theory.branch false (play p (v t)) i ψ) := by
  let V t r u := stroke (v t) (w t) (d*r+u)
  let F t r u := Theory.branch false (play p (V t r u)) i ψ
  have A r (hr : r ∈ Set.Icc 0 1) t (ht : t ∈ delta) u (hu : u ∈ delta) :
      SoftVerse (V t r u) :=
    stroke_soft hr hu (a t ht) (b t ht) (z t ht) (k.z.val ht)
      (fun j x => (k.mod j x).bound ht)
  have C r (hr : r ∈ Set.Icc 0 1) : d*r ≲ₖ[haze] 1 := by kgrow [weight hr,hd]
  have vert r (hr : r ∈ Set.Icc 0 1) t (ht : t ∈ delta) : FogCap haze 0 1 (F t r) :=
    sing_branch h ((s.atCenter ht).stroke (k.atCenter ht)
      ((Fog.constK (C r hr)).add Fog.id)) (A r hr t ht) i ψ
  suffices FogCap haze n d (fun t => F t 1 0 - F t 0 0) by
    simpa only [F,V,mul_one,mul_zero,add_zero,stroke,zero_smul] using this
  refine chord_fog (fun _ _ x => by unfold F V; rw [mul_add,add_zero,mul_comm d x])
    vert ?_ ?_ ?_
  · intro r hr u hu
    exact (sing_branch h (s.stroke k (.constK (by kgrow [C r hr,hu])))
      (fun t ht => A r hr t ht u hu) i ψ).down (Nat.zero_le _)
  · intro t ht u hu
    refine ⟨?_,fun r hr => ((vert r hr t ht).cap hu).band⟩
    have j := joint_U (v := fun r => V t r u) (p := fun _ => p)
      (fun _ => .const _)
      (.add (.const (v t).1) (.mul (.add (.mul (.const d) .id) (.const u)) (.const (w t).1)))
      (fun j => .add (LiftsOn.id.snd.post ((a t ht).song.lifts j))
        (.smul (.add (.mul (.const d) (.fst .id)) (.const u)) (LiftsOn.id.snd.post ((z t ht).lifts j))))
      (fun r hr => (A r hr t ht u hu).distant h) i
    exact j.comp (f:=fun q : K × Y => (q.1,ψ,q.2))
      (.pair (.fst .id) (.pair (.const ψ) (.snd .id))) (fun _ h => ⟨h.1,trivial⟩)
  · intro r hr a
    exact sing_branch h (s.double.stroke k.double
      ((Fog.constK (C r hr)).add (((Fog.constK (.real a)).mul Fog.id).mono (by rw [one_mul]))))
      (fun _ ht => A _ hr _ (double_in ht) _ (Ray.rm _ ht)) i ψ

private theorem fog_pull {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} {d n} (h : Fog haze n (d*1) f) :
    Fog haze n 1 (fun t => d⁻¹ • f t) ∧ ∀ t ∈ delta, d • d⁻¹ • f t = f t := by
  rw [mul_one] at h
  by_cases e : d = 0
  · subst d
    refine ⟨(h.const_smul _).mono (by rw [mul_zero]; exact .zero),fun t ht => ?_⟩
    rw [zero_smul]
    exact (size_eq_zero.mp (kbound_zero_iff.mp (h.bound ht))).symm
  exact ⟨(h.const_smul _).mono (by rw [inv_mul_cancel₀ e]),fun _ _ => smul_inv_smul₀ e _⟩

/-! ## Spot estimate -/

variable {s : Spot P}

private theorem curl_branch (hb : s.b = haze) (h : p.Reach)
    {v : Bool → K → Verse}
    (z : Streak s 1 (fun i t => (v i t).1))
    (x : ∀ j ψ, Streak s 1 (fun i t => (v i t).2 j ψ))
    (a : ∀ i t, t ∈ delta → SoftVerse (v i t)) (j ψ) :
    Curl s 0 1 (fun i t => Theory.branch false (play p (v i t)) j ψ) := by
  have sv i : Sing s.n (v i) := ⟨hb ▸ z.fog i, fun _ _ => hb ▸ (x _ _).fog i⟩
  refine ⟨fun i => .of_fog (by rw [hb]; exact sing_branch h (sv i) (a i) j ψ),.of_fog ?_⟩
  have hz := z.diff
  have hx := fun i t => (x i t).diff
  rw [hb] at hz hx
  let w t := s.cost⁻¹ • (v true t - v false t)
  have eq (t) (ht : t ∈ delta) : stroke (v false t) (w t) s.cost = v true t := by
    have e : s.cost • w t = v true t - v false t :=
      Prod.ext ((fog_pull hz).2 t ht) (funext fun _ => funext fun _ => (fog_pull (hx _ _)).2 t ht)
    rw [stroke,e, add_sub_cancel]
  rw [hb,mul_one]
  refine (stroke_U h (w := w) (d := s.cost) (hb ▸ s.small) (sv false)
    ⟨(fog_pull hz).1,fun _ _ => (fog_pull (hx _ _)).1⟩ (a false)
    (fun t ht => by rw [eq _ ht]; exact a true t ht)
    (fun t ht => ((a true t ht).song.sub (a false t ht).song).smul _) j ψ).congr ?_
  exact fun t ht => by rw [eq t ht]

theorem U_shift (h : p.Reach) (s : x.Valid) (t i ψ) :
    p.U (x.shift t) i ψ = p.U x i (ψ+t) :=
  Theory.laws.shift t (distant h s) i ψ

theorem branch (h : p.Reach) (s : x.Valid) : BranchOK false (p.pair x) (p.U x) :=
  (Theory.laws.regular (primary := false) (distant h s)).branch

def Spot.eye (s : Spot P) := s.see false 0

structure Film (s : Spot P) (p : P → Reel) : Prop where
  hazy : s.b = haze
  reach (v : P) : (p v).Reach
  freq (i) : Lifts (fun v => (p v).freq i)
  same (i t) : (p (s.see i t)).freq = (p s.eye).freq
  z : Token s 1 (fun v => (p v).z)
  j : Token s 1 (fun v => (p v).j)

structure Frame (s : Spot P) (p : P → Reel) (x : P → Modulation) : Prop extends Film s p where
  valid (v : P) : (x v).Valid
  shimmering : Shimmer s 1 x

theorem Frame.U {p x} (h : Frame s p x) (j) : Orb s 0 1 (fun v => (p v).U (x v) j) where
  per v := (branch (h.reach _) (h.valid _)).periodic _ (present_false j)
  clear := by
    refine ⟨?_,fun ⟨v,t⟩ _ =>
      ((branch (h.reach _) (h.valid _)).tame _ (present_false j) t).band⟩
    have q := joint_U (v := fun v => ((p v).z,x v)) h.freq
      ((LiftsOn.id.pair (.const 0)).post h.z.lifts)
      (fun i => (h.shimmering i).lifts.restrict _) (fun _ _ => distant (h.reach _) (h.valid _)) j
    rw [Set.univ_prod_univ] at q ⊢
    exact q.comp (f := fun z : (P × K) × Y => (z.1.1,z.1.2,z.2))
      (LiftsOn.id.fst.fst.pair (.pair (.snd (.fst .id)) (.snd .id))) (fun _ _ => trivial)
  curl ψ := by
    let v i t : Verse :=
      ((p (s.see i t)).z,(x (s.see i t)).shift (s.tilt i t))
    have c := curl_branch (v := v) h.hazy (h.reach s.eye) (h.z.streak 0)
      (fun i t => (h.shimmering i).streak t)
      (fun _ _ _ => softVerse (h.reach _) (shift_valid (h.valid _) _)) j ψ
    have e : (fun i t => Theory.branch false (play (p s.eye) (v i t)) j ψ)
        = s.view (fun a => (p a).U (x a) j) ψ := by
      funext i t
      have q : play (p s.eye) (v i t) =
          (p (s.see i t)).pair ((x (s.see i t)).shift (s.tilt i t)) := by
        unfold play; rw [←h.same i t]; rfl
      rw [q]
      exact U_shift (h.reach _) (h.valid _) _ _ _
    rwa [←e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
