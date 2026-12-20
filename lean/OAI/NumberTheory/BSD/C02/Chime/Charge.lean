module

public import OAI.NumberTheory.BSD.C02.Chime.Tolls
import OAI.NumberTheory.BSD.C02.Chime.Chord

/-!
# The pressure estimate in Bell

Here we remove the distinct-intercept restriction from Chord via a downward
perturbation and lower semicontinuity. Then transfer from fixed-temperature
assets to Bell. The mask estimate follows readily by going upstairs.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero OAI.NumberTheory.ExtendedRiemannHypothesis Filter Chip Momentum MeasureTheory
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace OAI.NumberTheory.BSD.C02.Chime.Tone

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {D : Frame E K}

structure Hum (D : Frame E K) (x : D.R.Item A) (y : A) (f : E → ℝ) : Prop where
  stock : Stock x
  approx {w : D.R.Item A} (hw : Stock w) (h : x ≤ w) {S : Tile E} (hc : Clear S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T n g, S ⊆ T ∧ Clear T ∧ Chord ⟨_,w,hw⟩ T ∅ n y g ∧ ∀ q, f q ≤ g q + ε

namespace Hum

variable {x z : D.R.Item A} {y v : A} {f g : E → ℝ}


lemma start (D : Frame E K) (a : Pair E) (y : A) :
    Hum D (port D.R.P (D.play a) y) y (line a) := by
  refine ⟨stock_port .., ?_⟩
  intro w hw h S hc ε he
  obtain ⟨b,⟨bl,bh⟩,bn⟩ := (Set.Ioo_infinite (sub_lt_self a.score he)).exists_notMem_finset
    (S.image Pair.score)
  let u : Pair E := ⟨a.site,b⟩
  refine ⟨S ∪ {u},1,note ∅ u,Finset.subset_union_left,hc.union (by simp [Clear]) ?_,
    .leaf (by simp) ?_,?_⟩
  · intro c hc d hd
    obtain rfl := Finset.mem_singleton.mp hd
    exact fun e => bn (Finset.mem_image.mpr ⟨c,hc,e⟩)
  · rw [Stage.Hear,Finset.insert_empty,D.ask_singleton]
    exact (port_fit _ (u:=D.play u) (v':=D.play a) ⟨rfl,div_le_div_of_nonneg_right bh.le D.pos.le⟩ _).trans h
  · intro q
    simp only [note,Finset.insert_empty,roof_singleton,line,u]; cash

lemma mono (i : Hum D x y f) (h : g ≤ f) : Hum D x y g := by
  refine ⟨i.stock,?_⟩
  intro w hw m S hc ε he
  obtain ⟨_,_,_,s,c,k,l⟩ := i.approx hw m hc he
  exact ⟨_,_,_,s,c,k,fun _ => (h _).trans (l _)⟩


lemma add (i : Hum D x y f) (j : Hum D z v g) :
    Hum D (x+z) (y+v) (f ⊓ g) := by
  refine ⟨i.stock.add j.stock,?_⟩
  intro w hw m S hc ε he
  obtain ⟨_,_,_,s,c,k,l⟩ := i.approx hw ((le_add_of_nonneg_right j.stock.pos).trans m) hc he
  obtain ⟨_,_,_,t,d,a,b⟩ := j.approx hw ((le_add_of_nonneg_left i.stock.pos).trans m) c he
  refine ⟨_,_,_,s.trans t,d,(k.push (.id ..) (fun h => h) t).add a,fun q => ?_⟩
  simp only [Pi.inf_apply]
  specialize l q; specialize b q
  cash

lemma join (i : Hum D x y f) (j : Hum D z y g) :
    Hum D (x+z) y (f ⊔ g) := by
  refine ⟨i.stock.add j.stock,?_⟩
  intro w hw m S hc ε he
  obtain ⟨_,_,_,s,c,k,l⟩ := i.approx hw ((le_add_of_nonneg_right j.stock.pos).trans m) hc he
  obtain ⟨_,_,_,t,d,a,b⟩ := j.approx hw ((le_add_of_nonneg_left i.stock.pos).trans m) c he
  refine ⟨_,_,_,s.trans t,d,(k.push (.id ..) (fun h => h) t).join a,fun q => ?_⟩
  simp only [Pi.sup_apply]
  specialize l q; specialize b q
  cash

open Transcendence.Tensor ScoreSector
open scoped Topology

lemma sector_limit (R : Counter K) {X : Type} {L : Layout Site X} {w : ℝ → X → ℝ}
    (hs : ∀ c, L.IsScore (w c)) (hc : ∀ i, Continuous fun c => w c i)
    {T r} (h : ∀ c : ℝ, 0 < c → R.P.sector L (w c) T ≤ r) :
    R.P.sector L (w 0) T ≤ r := by
  refine R.P.sector_le_of_hist fun t ht a ha => ?_
  have p : Continuous (fun c => (↑(t.payoff R.P (w c) T a) : EReal)) := by
    simp only [Trial.payoff,Trial.score]
    apply EReal.continuous_coe_iff.mpr
    apply Continuous.div_const
    fun_prop

  apply le_of_tendsto ((p.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))

  filter_upwards [self_mem_nhdsWithin] with c hc'
  exact (R.P.payoff_le_sector (ht.flat (hs c)) ha).trans (h c hc')

omit [InnerProductSpace ℝ E] in
lemma port_limit (a : Pair E)
    (h : ∀ ε : ℝ, 0 < ε → port D.R.P (D.play ⟨a.site,a.score-ε⟩) y ≤ x) :
    port D.R.P (D.play a) y ≤ x := by
  apply asset_le
  intro r
  let dev (ε) := Device.read r (Device.tap (D.site a.site) ((a.score-ε)/D.t) y)
  rw [show a = ⟨a.site, a.score - 0⟩ from by rw [sub_zero]]
  rw [port,run_mint]
  refine sector_limit D.R (L := (dev 0).loc) (w := fun ε => (dev ε).w)
    (T := (dev 0).val) (fun c => (dev c).isScore) ?_ ?_
  · rintro ⟨i,n⟩
    change Continuous (fun c => r.w i + (a.score-c)/D.t * (n:ℝ))
    fun_prop
  · intro c hc
    have p := run_le_run r (h c hc)
    rw [port,run_mint] at p
    exact p


theorem toll [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (i : Hum D x y f) (a : Pair E)
    {H : E → ℝ} (hi : Integrable H D.μ)
    (hl : ∀ᵐ q ∂D.μ, max (line a q - f q) 0 ≤ H q) :
    port D.R.P (D.play a) y ≤ x + coin (∫ q, H q ∂D.μ) := by
  refine port_limit a fun ε he => ?_
  let b : Pair E := ⟨a.site,a.score-ε⟩
  obtain ⟨T,n,g,s,c,k,m⟩ := i.approx i.stock le_rfl (show Clear {b} by simp [Clear]) he
  have l : ∀ᵐ q ∂D.μ, shortfall (line b) g q ≤ H q := by
    filter_upwards [hl] with q h
    refine le_trans ?_ h
    simp only [shortfall,line,b]; specialize m q; cash
  have hg : Integrable (shortfall (line b) g) D.μ := hi.mono'
    (((line_continuous _).sub k.continuous).max continuous_const).aestronglyMeasurable
    (l.mono fun _ h => (Real.norm_of_nonneg (le_max_right ..)).le.trans h)
  rw [← D.ask_singleton]
  exact (k.toll (by simpa) (Finset.singleton_subset_iff.mp s) hg).trans
    (add_le_add le_rfl (coin_mono (integral_mono_ae hg hi l)))

end Hum

end OAI.NumberTheory.BSD.C02.Chime.Tone


namespace OAI.NumberTheory.BSD.C02.Bell

open Chime.Tone

section

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
variable {s : Bell p A} {r : E → Site}
variable (hr : ∀ x y, rho (r x) (r y) = dist x y) {y : ℕ+ → A} {g : ℕ+ → E → ℝ}

abbrev Rate.frame (hr : ∀ x y, rho (r x) (r y) = dist x y)
    {t} (P : Rate p t) : Frame E (Cp p) := ⟨P.counter,r,hr,t,by positivity⟩

lemma bare_hum (h : Bare s r y g) :
    ∃ x f, s.Absorbs x ∧ Mints x f ∧ ∀ᶠ t in divF,
      ∀ P : Rate p t, Hum (P.frame hr) (f t P) (y t) (g t) := by
  induction h with
  | @leaf y u b h =>
    exact ⟨_,_,h,Mints.taps ..,Eventually.of_forall fun t P =>
      Hum.start _ ⟨u t,b t⟩ _⟩
  | add _ _ i j =>
    obtain ⟨_,_,h,k,l⟩ := i
    obtain ⟨_,_,a,b,c⟩ := j
    exact ⟨_,_,h.mul a,k.mul b,(l.and c).mono fun _ m P => (m.1 P).add (m.2 P)⟩
  | max _ _ i j =>
    obtain ⟨_,_,h,k,l⟩ := i
    obtain ⟨_,_,a,b,c⟩ := j
    exact ⟨_,_,h.mul a,k.mul b,(l.and c).mono fun _ m P => (m.1 P).join (m.2 P)⟩
  | mono _ p i =>
    obtain ⟨_,_,h,k,l⟩ := i
    exact ⟨_,_,h,k,(l.and p).mono fun _ m P => (m.1 P).mono m.2⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

include hr in
lemma tap_toll (h : Bare s r y g) {H u b} (hc : Cover H (curve u b) g) :
    s * taps p y (fun t => r (u t)) b ≤ s * cashes (fun t => ∫ q, H t q ∂ν E t) := by
  obtain ⟨x,f,a,k,l⟩ := bare_hum hr h
  refine le_trans ?_ (mul_le_mul_left a.le _)
  rw [mul_assoc]
  refine mul_le_mul_right ((Mints.taps ..).le (k.mul (Mints.cashes _)) ?_) _
  filter_upwards [l,hc] with t i j P
  exact (i P).toll ⟨u t,b t⟩ j.1 j.2

open Polynomial

include hr in
lemma mask_toll (h : Bare s r y g) {H u b d a}
    (hab : ∀ᶠ t in divF, a t < b t)
    (hc : Cover H (fun t q => min (curve u b t q) (curve d a t q)) g) :
    s * masks p y (place r u b) (place r d a) ≤ s * cashes (fun t => ∫ q, H t q ∂ν E t) := by

  let U := place r u b
  let V := place r d a
  let z := taps p (fun _ => (X : A[X])) (fun t => r (u t)) b
  have leaf : Bare (send CAlgHom s * z) r (fun _ => X) (curve u b) :=
    .leaf ((stock_taps ..).absorbs.mul_left _)

  let J (t : ℕ+) (q : E) := max 0 (⟪d t - u t, q⟫ - (b t - a t))
  let cost t := ∫ q, H t q + J t q ∂ν E (t : ℕ+)
  have w : send CAlgHom s * splits p y U V ≤ send CAlgHom s * z * cashes cost := by
    rw [splits, ← mul_assoc]
    refine tap_toll hr ?_ (g:= fun t q => min (g t q) (curve u b t q))
      (H:=fun t q => H t q + J t q) (u:=d) (b:=a) ?_
    · simp only [sub_eq_add_neg]
      exact ((h.send CAlgHom).mul_right z).add leaf.neg
    · filter_upwards [hc,hab] with t k l
      refine ⟨k.1.add (integrable_hinge_ν _ (sub_pos.mpr l) (by positivity)),
        k.2.mono fun q m => ?_⟩
      simp only [J,inner_sub_left,curve] at *
      cash

  have v : roots p U z = 1 := roots_taps U
  have send_cost : send CAlgHom (cashes cost : Bell p A) = cashes cost := sends_cashes ..
  rw [mul_right_comm, ← send_cost, ← map_mul] at w
  have wr := (roots p U).monotone w

  rw [roots_mul,roots_mul,v,mul_one] at wr
  rw [masks,binds_eq,mul_one, ← mul_assoc]
  refine (mul_le_mul_left wr _).trans ?_
  rw [mul_assoc, ← cashes_add]
  refine mul_le_mul_right (cashes_le ?_) _
  filter_upwards [hc,hab] with t k l
  have hl := sub_pos.mpr l
  have ht : 0 < (t:ℝ) := by positivity
  unfold cost J; rw [integral_add k.1 (integrable_hinge_ν _ hl ht),integral_hinge_ν _ hl ht]
  have dd (x y z : ℝ) : x / y / z = x / (y*z) := by ring
  simp [fee,hingeCost,hr,dist_eq_norm_sub, ← sub_div,neg_div,dd,add_assoc]

end

public theorem charges : Charges where
  taps_le hr _ _ h := tap_toll hr h
  masks_le hr _ _ h := mask_toll hr h
  stock_masks := stock_masks
  decode_bit := decode_bit

end OAI.NumberTheory.BSD.C02.Bell
