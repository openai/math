module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Tone

/-!
# Forecast

From the path wavelet, budgets for the transfer argument,
uniform in spectral parameter.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log Panel Filter Real

variable {I J : Type} {C : Context} {Y : Primary} {d : I → Port}
  {A : Type} [Fintype A] {m : A → Shades Y}
  {n a b : I → ℝ} {c : ℝ} {z : I → ℂ}
  {x y : I → Braid C}
  {p : ∀ i, Prism Y m (d i) (x i) (y i)}


abbrev altitude (z : I → ℂ) := fun i => slopeHeight (z i)

/-- Fine budget. (The stretch is one.) -/
abbrev fine (T : I → ℝ) (ab : a ≤ b) (c : ℝ) : I → Label :=
  CruiseG.envelope T ab (g := fun _ => 1) (fun _ => le_rfl) c

/-- Loose budget: fine times height. -/
abbrev loose (T : I → ℝ) (ab : a ≤ b) (c : ℝ) (z : I → ℂ) : I → Label :=
  CruiseG.envelope T ab (g := altitude z) (fun _ => one_le_slopeHeight _) c

lemma fine_budget (T : I → ℝ) (ab : a ≤ b) (c : ℝ) :
    ExpLin T (fun i => (fine T ab c i).K) :=
  (ExpLin.const _ 1).mul ((((Lin.const _ 1).add (Lin.refl T).abs).const_mul c).exp)

section
variable {T : I → ℝ}
variable {D : Type*} [Category* D] [Preadditive D] [CostCat D]
  [Linear ℂ D] [CostLinear ℂ D]
  {X Y : I → EntCat D} {F : ∀ i, X i ⟶ Y i}

/-- Evaluate and normalize. -/
abbrev liftVal {X Y : EntCat D} (a b : ℝ) (z : ℂ) (f : X ⟶ Y) :=
  boost a b z • (EntCat.eval z).map f

structure Forecast (T : I → ℝ) (ab : a ≤ b) (c : ℝ) (z : I → ℂ)
    (F : ∀ i, X i ⟶ Y i) : Prop where
  fine : PWt T (fine T ab c) (altitude z) (fun i => (liftVal (a i) (b i) (z i) (F i)).mat)
  loose : PWt T (loose T ab c z) 0 (fun i => (liftVal (a i) (b i) (z i) (F i)).mat)

variable [Linear ℝ D] [CostLinear ℝ D]
  (h : Wavelet T T a b 1 (fun i => (F i).mat))

include h

private lemma viewed {u g} (v : WaveView T T u g z) :
    ∀ᶠ c in atTop,
      PWt u (CruiseG.envelope T h.ticks.ab v.one c) (fun i => altitude z i / g i)
        (fun i => (liftVal (a i) (b i) (z i) (F i)).mat) := by
  obtain ⟨l,r,p⟩ := h.price v
  obtain ⟨d,_,e⟩ := r.le_envelope
  filter_upwards [eventually_ge_atTop d] with c hc
  have regular := CruiseG.envelope_regular (h.ticks.poly_a.mono v.size)
    (h.ticks.poly_b.mono v.size) v.size v.gain h.ticks.ab v.one c
  have le i : l i ≤ CruiseG.envelope T h.ticks.ab v.one c i :=
    (e i).trans ⟨le_rfl,le_rfl,by
      dsimp only [CruiseG.envelope]
      have : 0 ≤ g i := zero_le_one.trans (v.one i)
      gcongr⟩
  have q := (p.weaken regular le).pmhead.smul (fun i => (norm_boost (a i) (b i) (z i)).le)
  refine (q.of_le (fun i => by simp [altitude,wavePrice])).congr fun i => ?_
  rw [Mat.center_head]
  rfl

theorem forecast :
    ∀ᶠ c in atTop, ∀ {J : Type} (e : J → I) {z},
      ExpLin (T ∘ e) (altitude z) →
      Forecast (T ∘ e) (fun i => h.ticks.ab (e i)) c z (fun i => F (e i)) := by
  let r := @Prod.fst I ℂ
  let z := @Prod.snd I ℂ
  let u i := |T (r i)| + ell (altitude z i)
  have p : Poly u (T ∘ r) :=
    (Poly.refl u).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))
  have m : Moderate u (altitude z) :=
    (Poly.refl u).of_le' fun i => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
  filter_upwards [viewed (h.reindex r) (z:=z) (g:=fun _ => 1) ⟨p,p,fun _ => le_rfl,.const ..,m⟩,
    viewed (h.reindex r) (z:=z) ⟨p,p,fun _ => one_le_slopeHeight _,m,m⟩] with c f l
  intro J e w hw
  let g i := (e i, w i)
  have k : Poly (T ∘ e) (u ∘ g) :=
    (Poly.refl _).abs.add hw.moderate
  exact ⟨((f.reindex g).mono k).of_le (fun _ => (div_one _).le),
    ((l.reindex g).mono k).of_le_add (.const _ 1) (fun _ => by
      rw [div_self (slopeHeight_pos _).ne', Pi.zero_apply, zero_add])⟩

end


/-! ### Forecasting port and open operators on the supported category -/

lemma Braid.sel (x : Braid C) (v : Place ℚ) :
    selvage C (x.pool.LA v) :=
  selvage_LA C _ x.over_frame v

namespace Tinge
variable {d : Port} {x y : Braid C} {f : Linker d x.pool y.pool}
  (h : Tinge f)

@[reducible] def inland :
    InkCat.slot (x.sel_port d) ⟶ InkCat.slot (y.sel_port d) :=
  h.port.lift _ _

@[reducible] def out (v : places d) :
    InkCat.slot (x.sel v) ⟶ InkCat.slot (y.sel v) :=
  (h.spot v).lift _ _

end Tinge

variable {f : ∀ i, Linker (d i) (x i).pool (y i).pool}

structure Cloud (ab : a ≤ b) (c : ℝ) (z : I → ℂ) (t : ∀ i, Tinge (f i)) : Prop where
  port : Forecast (reach d) ab c z (fun i => (t i).inland)
  spots : Forecast (scopes d) (fun i => ab i.1) c (z ∘ Sigma.fst) (fun i => (t i.1).out i.2)

lemma Lustre.cloud (ab : a ≤ b) (h : Lustre a b 1 f) (t : ∀ i, Tinge (f i)) :
    ∀ᶠ c in atTop, ∀ {J : Type} (e : J → I) {z}, Sky (d ∘ e) z →
      Cloud (fun i => ab (e i)) c z (fun i => t (e i)) := by
  filter_upwards [forecast (InkCat.wavelet_U (fun i => (t i).inland) h.port),
    forecast (InkCat.wavelet_U (fun i : stations d => (t i.1).out i.2) h.spot)] with c f l
  intro J e z hz
  exact ⟨f e hz, l (z:=z ∘ Sigma.fst) (fun i : stations (d ∘ e) => ⟨e i.1,i.2⟩) (hz.comp Sigma.fst)⟩

/-- Giant fees paid with one common budget. -/
def Breakers (ab : a ≤ b) (c : ℝ) (z : I → ℂ)
    (f : ∀ i, Linker (d i) (x i).pool (y i).pool) : Prop :=
  ∀ {s t : Strip d},
    Room a b (fun i => (fine (reach d) ab c i).K) s t →
    Money z (fun i => boost (a i) (b i) (z i)) s t (fun i => (f i).spot (base _))

lemma breakers (ab : a ≤ b) (g : Silver n a b (fun i => (f i).spot (base _))) :
    ∀ᶠ c in atTop, ∀ {J : Type} (e : J → I), Lin (reach (d ∘ e)) (n ∘ e) →
      ∀ {z}, Sky (d ∘ e) z →
        Breakers (fun i => ab (e i)) c z (fun i => f (e i)) := by
  obtain ⟨u,k,t⟩ := g.fee
  obtain ⟨c,_,l⟩ := k.bound
  filter_upwards [eventually_ge_atTop c] with c' hc
  have le i : u i ≤ (fine (reach d) ab c' i).K := by
    simp only [fine,CruiseG.envelope,one_mul]
    exact (le_abs_self _).trans ((l i).trans (by gcongr))
  intro J e hn z hz s q room
  apply t e hn hz
  intro i x hx
  exact ⟨(add_le_add le_rfl (le _)).trans (room i x hx).1,
    (add_le_add le_rfl (le _)).trans (room i x hx).2⟩

/-- Package for launch, on approved tests (working size
is horizon itself here). -/
structure Barometer (a b : I → ℝ) (c : ℝ) (z : I → ℂ)
    (p : ∀ i, Prism Y m (d i) (x i) (y i)) : Prop where
  ab : a ≤ b
  delay : ∀ i, log 2 ≤ a i
  bound : ExpLin (reach d) (fun i => exp (b i))
  sky : Sky d z
  coeff : Cloud ab c z (fun i => (p i).tint)
  scalar (t) : Cloud ab c z (fun i => (p i).pale t)
  giant (t) : Breakers ab c z (fun i => (p i).scalar t)

/-- Preparation. One uniform budget function-of-horizon for
all words in the family and all estimates (times height,
for loose propagation), independent of spectral parameter. -/
theorem Tone.prepare (h : Tone n a b 1 p)
    (lower : ∀ i, 0.08 * reach d i ≤ a i)
    (upper : ∀ i, b i ≤ 2 * reach d i) :
    ∀ᶠ c in atTop, ∀ {J : Type} (e : J → I), Lin (reach (d ∘ e)) (n ∘ e) →
      ∀ {z}, Sky (d ∘ e) z →
        Barometer (a ∘ e) (b ∘ e) c z (fun i => p (e i)) := by
  have l i : log 2 ≤ a i :=
    le_trans (by
      have : 1000000 ≤ reach d i := (d i).large
      linarith [Real.log_le_sub_one_of_pos zero_lt_two]) (lower i)
  have B : ExpLin (reach d) (fun i => exp (b i)) :=
    ((Lin.refl (reach d)).const_mul 2).exp.of_le' (fun i => by simp [upper])
  filter_upwards [h.coeff.cloud h.le (fun i => (p i).tint),
    eventually_all.mpr (fun t => (h.scalar t).cloud h.le (fun i => (p i).pale t)),
    eventually_all.mpr (fun t => breakers (f:=fun i => (p i).scalar t) h.le (h.silver t))]
    with c u v w
  intro J e hn z hz
  exact ⟨fun _ => h.le _,fun _ => l _,B.comp e,hz,u e hz,
    fun t => v t e hz,fun t => w t e hn hz⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
