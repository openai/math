module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Activation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LagAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Track
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cofinal
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LinkRise
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Mask
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice

/-!
# From short netting to a bracket for the dial
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A B M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

variable {p : Nat.Primes} {N : ℝ → Fr p.val ι}
  {G : Geo finiteKit} {P : PhysicalModel p G} {e f : Env p ι} {w s t R : ℝ}
  [PlayedAPI] (hp : Player P w)
include hp

lemma retreat (hs : 0 ≤ s) (hle : s ≤ t) (ht : 0 < t)
    (b : Fr.Bounds e.g e.b N t) :
    interp 0 (e.point P N t) (s/t) = e.point P N s := by
  have play := hp.play ι
  have z := (play.caps e le_rfl (b.mono ht.le)).eq_anchor.trans (anchor_zero ..)
  rw [← z]
  have h : 0 ≤ s/t := by positivity
  have h' : s/t ≤ 1 := (div_le_one ht).mpr hle
  symm
  apply eq_interp h h' <;> rw [← sq_le_sq₀ dist_nonneg
    (mul_nonneg (by linarith) dist_nonneg),mul_pow,
      dist_comm (e.point P N 0),play.dist_sq e le_rfl ht.le b]
  · rw [play.dist_sq e le_rfl hs (b.mono hle)]
    apply le_of_eq
    field_simp
    ring
  · rw [dist_comm,play.dist_sq e hs hle b]
    apply le_of_eq
    field_simp
    ring

lemma dawn (hs : 0 < s) (hle : s ≤ t)
    (b : Fr.Bounds e.g e.b N t) (coarse : Fr.Bounds f.g f.b N s)
    (fine : e.Finer f) (net : (f.Λ.atP f.b).Net R) :
    (wheel N P e t).Dawn R := by
  have play := hp.play ι
  have ht := hs.trans_le hle
  refine ⟨s/t,by positivity,(div_le_one ht).mpr hle,_,_,f.point P N s,play.valid f,?_⟩
  simp only [wheel]
  rw [div_mul_cancel₀ _ ht.ne',retreat hp hs.le hle ht b]
  refine ⟨play.caps _ hs.le coarse,play.refine_point fine hs.le (b.mono hle) coarse,fun z => ?_⟩
  rw [Env.dest,Period.mark_J0 _ coarse.le]
  obtain ⟨_,y,k⟩ := net z
  exact ⟨(_,()),(Period.mem_ml_phys _).mpr y,k⟩

omit hp in
lemma Arena.onRails {D : Arena E} [D.Good] {j : Post E} {Q : Track Λ j}
    {b} (hs : 0 < s) (h : Q.through b s) (net : (Λ.atP b).Net R)
    (long : ∀ t : ℝ, ∃ c, Q.through c t ∧ Period.lat c ≤ Period.lat b) :
    D.Rails Q R := by
  filter_upwards [eventually_ge_atTop s] with t le
  obtain ⟨c,hc,k⟩ := long t
  exact ⟨_,hc,dawn (Good.player j) hs le (f := Q.env b) hc h ⟨rfl,le_rfl,k⟩ net⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Activation short-to-long, fiberwise
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A B M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

variable {p : Nat.Primes} {N : ℝ → Fr p.val ι}
  {G : Geo finiteKit} {P : PhysicalModel p G} {e f : Env p ι} {w t T δ R ε H : ℝ}

open Period

lemma finer_triple (e f g : Env p ι) (he : e.Λ = Λ) (hf : f.Λ = Λ) (hg : g.Λ = Λ) :
    ∃ d : Env p ι, d.Finer e ∧ d.Finer f ∧ d.Finer g := by
  let a n := uniform p.val ι ^ n
  let d n : Env p ι := ⟨Λ,(a n)⁻¹,a n⟩
  have k (e : Env p ι) (he : e.Λ = Λ) : ∀ᶠ n : ℕ in atTop, (d n).Finer e := by
    filter_upwards [eventually_lat_uniform_pow 1 e.b,eventually_lat_uniform_pow e.g 1]
      with n b g
    refine ⟨he.symm,(lat_mul_le_mul (d := a n)).mp ?_,by simpa using b⟩
    simpa [d] using g
  obtain ⟨_,h⟩ := ((k e he).and ((k f hf).and (k g hg))).exists
  exact ⟨_,h⟩

abbrev video (N : ℝ → Fr p.val ι) (P : PhysicalModel p G) (m : Msg ι Unit M) (e : Env p ι) (t : ℝ) :=
  compress m e.dest t (e.point P N t)

abbrev bill (N : ℝ → Fr p.val ι) (P : PhysicalModel p G) (m : Msg ι Unit M) (e : Env p ι) (t : ℝ) :=
  cost m e.dest t (e.point P N t)

variable [PlayedAPI] (hp : Player P w) (hm : m.Valid)
include hp hm

lemma played_video (ht : 0 ≤ t) (b : Fr.Bounds e.g e.b N t) (he : e.Λ = Λ) :
    played P m Λ N t = video N P m e t :=
  he ▸ (hp.play ι).played_eq e hm ht b

lemma video_zero [RayAPI] (b : Fr.Bounds e.g e.b N 0) :
    video N P m e 0 = 0 :=
  (((hp.play ι).ok e hm le_rfl b).calib.zero rfl).2.1

lemma video_finer [StructuralAPI] (ht : 0 ≤ t) (b : Fr.Bounds f.g f.b N t)
    (fine : e.Finer f) :
    video N P m e t = video N P m f t ∧ bill N P m e t = bill N P m f t :=
  let k := hp.play ι
  ((k.ok f hm ht b).structural.precision (k.valid e)
    (k.refine_point fine ht (b.widen fine.top fine.bot) b)).2

lemma live_finer [BraidAPI] [RealAPI] (a : Bow ι) (ht : 0 ≤ t)
    (b : Fr.Bounds f.g f.b N t) (fine : e.Finer f) :
    a.live (wheel N P e t) m = a.live (wheel N P f t) m :=
  let k := hp.play ι
  ((wheel_good N hp ht f b).localLaw (a.valid hm)).precision (k.valid e)
    (k.refine_point fine ht (b.widen fine.top fine.bot) b)

lemma video_pair [RayAPI] (ht : 0 < t) (le : t ≤ T) (b : Fr.Bounds e.g e.b N T)
    (hd : 0 ≤ δ) (c : bill N P m e t ≤ δ * t * w) :
    bill N P m e T ≤ δ * T * w ∧
      dist (video N P m e t) (interp 0 (video N P m e T) (t/T)) ≤ pairC * √δ * t * √w := by
  have hT := ht.trans_le le
  have h : 0 < t/T := by positivity
  have h' : t/T ≤ 1 := (div_le_one hT).mpr le
  have k := hp.play ι
  have z := k.ok e hm le_rfl (b.mono hT.le)
  obtain ⟨x,y,g⟩ := z.calib.zero rfl
  have p := z.pairs (k.ok e hm hT.le b)
  constructor
  · have l := p.concave h.le h'
    rw [g,mul_zero,zero_add,zero_add,div_mul_cancel₀ _ hT.ne',x,retreat hp ht.le le hT b] at l
    apply le_of_mul_le_mul_left _ h
    exact l.trans (c.trans_eq (by field_simp))
  · have l := p.chord h.le h'
    dsimp only at l
    rw [y,mul_zero,zero_add,div_mul_cancel₀ _ hT.ne',x,retreat hp ht.le le hT b] at l
    have pc := one_le_pairC
    apply l.trans
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left c ht.le)).trans_eq
    rw [show t * (δ * t * w) = δ * (t^2 * w) by ring,Real.sqrt_mul hd,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

variable [RayAPI] [StructuralAPI] [BraidAPI] [RealAPI]

/-- The shorter video may be compared to clipping *any* candidate x;
the price is missing the local long output. -/
lemma touch (ht : 0 < t) (b : Fr.Bounds e.g e.b N t) (he : e.Λ = Λ)
    {g : Env p ι} {s : ℝ} (hs : 0 < s) (coarse : Fr.Bounds g.g g.b N s) (hg : g.Λ = Λ)
    (net : (g.Λ.atP g.b).Net R) (pe : m.Peels R ε H) (ep : 0 ≤ ε)
    (le : t ≤ T) (le' : s ≤ T) (long : Fr.Bounds f.g f.b N T) (hf : f.Λ = Λ)
    (a : Bow ι) (x : State G M) (hd : 0 ≤ δ) (c : bill N P m e t ≤ δ * t * w) :
    dist (interp 0 x (t/T)) (video N P m e t) ≤
      leeway ι M ε δ * t * √w + t/T * dist x (a.live (wheel N P f T) m) := by
  obtain ⟨d,r,l,k⟩ := finer_triple e f g he hf hg
  have hT := ht.trans_le le
  have hb := long.widen l.top l.bot
  obtain ⟨v,j⟩ := video_finer hp hm ht.le b r
  obtain ⟨price,h⟩ := video_pair hp hm ht le hb hd (j.trans_le c)
  have dn := dawn hp hs le' hb coarse k net
  have near : dist (a.live (wheel N P d T) m) (video N P m d T) ≤ _ :=
    a.activated (wheel_good N hp hT.le d hb) hm dn ep pe hd price
  rw [← v,← live_finer hp hm a hT.le long l]
  have lip := dist_interp_interp_le 0 x 0 (video N P m d T) (by positivity)
    ((div_le_one hT).mpr le)
  rw [dist_self,mul_zero,zero_add] at lip
  apply (dist_triangle_right _ _ _).trans
  apply (add_le_add lip h).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left ((dist_triangle ..).trans
    (add_le_add le_rfl near)) (by positivity)) le_rfl).trans_eq ?_
  simp only [Dial.scale,wheel,leeway,tug]
  field_simp
  ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Lag API via the mask echo estimate
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

open Real (exp)

variable {F : Set (Scene ι E κ)}
  {R C K δ d t η : ℝ} {s : Scene ι E κ} {a : Bow ι} {j : Post E}

namespace Arena
variable (D : Arena E)

structure Wrapped (hor : D.Zone) (F : Set (Scene ι E κ)) (m : Msg ι Unit M)
    (R C : ℝ) (x : Scene ι E κ → State D.gen M) : Prop where
  valid : m.Valid
  kit : ∀ s ∈ F, D.Kit s R C
  horizontal : ∀ s ∈ F, hor _ (x s)
  height : ∀ η > (0 : ℝ), ∃ K : ℝ, ∀ s ∈ F, ∀ t : ℝ, s.Before t →
    ∃ y, hor _ y ∧ dist y (x s) ≤ η ∧ D.W.height y ≤ (K * exp t : ℝ)
  screen : ∀ η > (0 : ℝ), ∃ (a : Bow ι) (K δ d : ℝ), 0 ≤ K ∧ 0 < δ ∧ 0 < d ∧
    ∀ s ∈ F, ∀ t, s.Before t → Almost (K * exp t) (D.Screened s m (x s) a R δ d η)

variable {D} {hor : D.Zone} {y : State D.gen M}

lemma Screened.atSelf (h : D.Screened s m y a R δ d η j t)
    (hR : 1 ≤ R) (hp : 0 < δ) (g : s.Good j.2) (mask : D.Mask s j t R d)
    {b} (hb : (D.track s j).through b t) :
    D.NearLive (D.track s j) m y a t b η :=
  h s.S (.refl _ hp.le) g (mask.mono (by linarith)) b hb

lemma Kit.tuned (k : D.Kit s R C) (ac : D.Acoustic) (g : s.Good j.2)
    (hp : 0 < δ) (hd : 0 < d) (al : Almost K (D.Screened s m y a R δ d η)) :
    D.Tuned (D.track s j) m y a η := by
  filter_upwards [al.eventually j,k.eventually_mask ac hd g] with t h m b hb
  exact h.atSelf k.one hp g m hb

variable [D.Good] [Studio]

lemma center_kit (hh : D.Stable hor) (ac : D.Acoustic) (sh : D.Shows hor R C κ m)
    (k : D.Kit s R C) {v} (cz : Bow.Cozy m R v) :
    ∃ x, hor _ x ∧ ∀ η > 0, ∀ {y u δ d K}, 0 < δ → 0 < d →
      Almost K (D.Screened s m y ⟨u,v η⟩ R δ d η) → dist x y ≤ η * (1+√D.w) := by
  obtain ⟨j,g,b,sc,n⟩ := k.portal
  obtain ⟨_,pos,bd⟩ := sc.exists_bounds D.P g
  have rails : D.Rails (D.track s j) R :=
    onRails pos bd n fun t => ((g.fine D.P t).and (fine_le b)).exists
  obtain ⟨_,a,h⟩ := center rails cz hh (by
    intro η he
    obtain ⟨_,_,_,_,_,hp,hd,sh⟩ := sh η he (v η)
    obtain ⟨_,bf⟩ := before s
    obtain ⟨_,b,_,al⟩ := sh s k _ bf
    exact ⟨_,b,_,k.tuned ac g hp hd al⟩)
  exact ⟨_,a,fun _ he _ _ _ _ _ hp hd al => h _ he (k.tuned ac g hp hd al)⟩

lemma wrapped [BraidAPI] [RealAPI] (hh : D.Stable hor) (ac : D.Acoustic) (sh : D.Shows hor R C κ m)
    (kit : ∀ s ∈ F, D.Kit s R C) (hm : m.Valid) (W : Width ι) :
    ∃ x, D.Wrapped hor F m R C x := by
  obtain ⟨v,cz⟩ := Bow.exists_cozy W hm R
  choose! x a h using fun s hs => center_kit hh ac sh (kit s hs) cz
  have small (η) (he : 0 < η) : ∃ ξ > 0, ξ * (1+√D.w) + ξ ≤ η :=
    ⟨η / ((1+√D.w)+1),by positivity,le_of_eq (by field_simp)⟩
  refine ⟨_,hm,kit,a,?_,?_⟩
  · intro η he
    obtain ⟨ξ,pos,le⟩ := small η he
    obtain ⟨_,K,_,_,_,hp,hd,sh⟩ := sh ξ pos (v ξ)
    refine ⟨K,fun s hs t bf => ?_⟩
    obtain ⟨_,b,c,al⟩ := sh s (kit s hs) t bf
    exact ⟨_,b,(dist_comm ..).le.trans ((h s hs ξ pos hp hd al).trans (by linarith)),c⟩
  · intro η he
    obtain ⟨ξ,pos,le⟩ := small η he
    obtain ⟨u,K,_,_,nz,hp,hd,sh⟩ := sh ξ pos (v ξ)
    refine ⟨⟨u,v ξ⟩,K,_,_,nz,hp,hd,fun s hs t bf => ?_⟩
    obtain ⟨_,_,_,al⟩ := sh s (kit s hs) t bf
    exact al.mp fun _ _ ht p Z n g m b hb =>
      (p Z n g m b hb).pays ht.le ((add_le_add (h s hs ξ pos hp hd al) le_rfl).trans le)

namespace Wrapped

variable {x : Scene ι E κ → State D.gen M}
  (w : D.Wrapped hor F m R C x) (ac : D.Acoustic)

include w ac

omit [D.Good] in
lemma tracks (hs : s ∈ F) (g : s.Good j.2) :
    D.Tracks (D.track s j) m (x s) := by
  intro η he T
  obtain ⟨_,_,_,_,_,hp,hd,sc⟩ := w.screen η he
  obtain ⟨_,bf⟩ := before s
  obtain ⟨t,le,h⟩ := ((eventually_ge_atTop T).and ((w.kit s hs).tuned ac g hp hd
    (sc s hs _ bf))).exists
  obtain ⟨_,b⟩ := (g.fine D.P t).exists
  exact ⟨_,_,_,le,b,h _ b⟩

variable [BraidAPI] [RealAPI]

lemma bounded : ∃ b ≥ 0, ∀ s ∈ F, dist (x s) 0 ≤ b := by
  refine ⟨max 0 (1 + (realC + tug ι (Bow.bulk m)) * √D.w), le_max_left .., fun s hs => ?_⟩
  obtain ⟨_,g,_⟩ := (w.kit s hs).portal
  exact ((w.tracks ac hs g).bound w.valid).trans (le_max_right ..)

end Wrapped

omit [Studio] in
lemma almost_poly {I α : Type} {L : Set I} (fin : L.Finite) {Q : I → ℝ → α → ℝ → Prop}
    (h : ∀ i ∈ L, ∃ B, ∀ t, Almost (B * (t^2 + 1)) (Q i t)) :
    ∀ᶠ t in atTop, Almost (exp t) (fun j u => ∀ i ∈ L, Q i t j u) := by
  choose! B h using h
  have k := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).add
    Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (∑ i ∈ fin.toFinset, B i)
  filter_upwards [k.eventually (ge_mem_nhds (a := 1) (by simp))] with t le
  have p := Almost.all_finset fin.toFinset fun i hi => h i (fin.mem_toFinset.mp hi) t
  simp only [fin.mem_toFinset,← Finset.sum_mul] at p
  refine p.mono ((div_le_one (Real.exp_pos _)).mp ?_)
  simpa [div_eq_mul_inv, Real.exp_neg,mul_assoc,add_mul] using le

variable [GaugeRefineAPI] [BraidAPI] [RealAPI]

lemma link_gap (a : Bow ι) (hm : m.Valid) (hp : 0 < δ) (he : 0 < η) :
    ∃ ρ > 0, ∀ {l h : Scene ι E κ}, D.Kit l R C →
      ∀ {j : Post E} {x y : State D.gen M} {t : ℝ}, 0 ≤ t → l.Link h j.2 t ρ →
      D.Screened l m x a R δ d η j t →
      D.Screened h m y a R δ d η j t →
      (l.Good j.2 → D.Mask l j t R d) →
      dist (D.send j t x) (D.send j t y) ≤ 3 * η * t := by
  have hw := Good.pos (D := D)
  obtain ⟨r,hr,gap⟩ := Dial.dist_transport (b := a.braid M) (a.valid hm)
    (by positivity : 0 < η / √D.w)
  let ρ := min (min r δ) 1
  refine ⟨ρ,by unfold ρ; positivity,?_⟩
  intro l h k j x y t ht link sx sy mask
  obtain ⟨Z,L,n,v,u⟩ := link_rise D link ht
  have v' r' (le : ρ ≤ r') z := (v z).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  have low := mask u.1
  have high := u.mask ht k.net (fun z => by
    linarith [v' 1 (min_le_right ..) z, norm_sub_norm_le (L z) z]) low
  obtain ⟨gl,gh,b,c,hb,hc,refi⟩ := u
  have l1 := sx.atSelf k.one hp gl low hb
  have l2 := sy Z (n.mono ((min_le_left ..).trans (min_le_right ..))) gh high c hc
  have db := dial_good (D := D) (P := D.track l j) ht hb
  have dc := dial_good (D := D) (P := D.track (h.change Z) j) ht hc
  have mid := gap _ (v' r ((min_le_left ..).trans (min_le_left ..))) db dc.valid refi
  exact (dist_triangle4 ..).trans ((add_le_add (add_le_add l1 mid)
    ((dist_comm ..).le.trans l2)).trans_eq (by
      rw [show ((D.track l j).dial D b t).scale D.w = t * √D.w from rfl]
      field_simp
      ring))

lemma Wrapped.budget {x : Scene ι E κ → State D.gen M}
    (w : D.Wrapped hor F m R C x) (ac : D.Acoustic) (he : 0 < η) :
    ∃ δ > 0, ∃ K, ∀ (L : Set (Scene ι E κ)), L.Finite → L ⊆ F →
      ∀ᶠ t in atTop, ∀ h ∈ F, h.Before t →
      Almost (K * exp t) fun j u => ∀ l ∈ L, Digit.logP j.1.val ≤ t^2 →
        l.Link h j.2 u δ → dist (D.send j u (x l)) (D.send j u (x h)) ≤ η * u := by
  have e : 0 < η/3 := by positivity
  obtain ⟨a,K,δ,d,nz,hp,hd,sc⟩ := w.screen _ e
  obtain ⟨_,r,k⟩ := link_gap (D := D) (κ := κ) (R := R) (C := C) (d := d) a w.valid hp e
  refine ⟨_,r,1+K,fun L fin sub => ?_⟩
  let Q l t (j : Post E) u := D.Screened l m (x l) a R δ d (η/3) j u ∧
    (l.Good j.2 → Digit.logP j.1.val ≤ t^2 → D.Mask l j u R d)
  have low := almost_poly (Q := Q) fin fun l hl => by
    obtain ⟨b,bf⟩ := before l
    obtain ⟨A,_,pay⟩ := (w.kit l (sub hl)).masks ac hd
    refine ⟨K * exp b + A,fun t =>
      ((sc l (sub hl) b bf).and (pay _ (sq_nonneg t))).mono ?_⟩
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))) le_rfl
  filter_upwards [low] with t p h hh bf
  rw [add_mul,one_mul]
  apply (p.and (sc h hh t bf)).mp
  rintro j u hu ⟨ql,qh⟩ l hl log link
  exact (k (w.kit l (sub hl)) hu.le link (ql l hl).1 qh (fun g => (ql l hl).2 g log)).trans_eq
    (by ring)

end Arena

variable {B : Base} {N : Sky finiteKit B.R} {H : House B N E} {hor : Region N}
  [H.D.Good] [Studio] [GaugeRefineAPI] [BraidAPI] [RealAPI]

lemma response {x} (w : H.D.Wrapped hor F m R C x)
    (ac : H.D.Acoustic) (act : Activation H) :
    Response N E H.P H.meter hor H.w F m x := by
  obtain ⟨b,nz,bd⟩ := w.bounded ac
  refine ⟨w.horizontal,⟨_,bd⟩,w.height,?_,?_⟩
  · intro _ hs p v g
    exact act.bound w.valid (w.tracks (j := ⟨p,v⟩) ac hs g)
  intro η he
  obtain ⟨_,hd,K,k⟩ := w.budget ac he
  refine ⟨_,hd,K*(2*b)^2,fun L fin sub => ?_⟩
  filter_upwards [k L fin sub] with t q h hh bf I W l p v T inj hl
  let j (i : I) : Post E := ⟨p i,v i⟩
  have inj' : Set.InjOn j W := fun _ a _ b e => inj a b (congrArg Sigma.fst e)
  rw [mul_right_comm K]
  apply (q h hh bf).sum_via W j inj' T (fun i hi => (hl i hi).2.2.1) _ (sq_nonneg _)
  · intro i hi
    obtain ⟨mem,_,ht,_⟩ := hl i hi
    gcongr
    refine max_le (by positivity) ((sub_le_self _ he.le).trans ((div_le_iff₀ ht).mpr ?_))
    refine (Arena.send_lip (D := H.D) (j := j i) ht.le ..).trans
      (mul_le_mul_of_nonneg_right ?_ ht.le)
    rw [two_mul]
    exact (dist_triangle_right ..).trans (add_le_add (bd _ (sub mem)) (bd _ hh))
  · intro i hi gap
    obtain ⟨mem,log,ht,link⟩ := hl i hi
    have : lagGap B N (v i) (T i) (x (l i)) (x h) ≤ η :=
      (div_le_iff₀ ht).mpr (gap _ mem log link)
    rw [max_eq_left (sub_nonpos.mpr this)]
    simp

theorem lag (act : Activation H) (lev : H.D.Stable hor) (ac : H.D.Acoustic)
    (ins : H.D.Installed) (wide : ∀ (ι : Type) [Fintype ι], Nonempty (Width ι))
    (shows : ∀ {ι : Type} (κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
      {M : Lab finiteKit} {m : Msg ι Unit M} (_ : Width ι)
      {C R : ℝ}, 1 ≤ C → 1 ≤ R → m.Valid → H.D.Shows hor R C κ m) :
    LagAPI B N E H.P H.meter hor H.w := by
  constructor
  intro ι κ _ _ _ _ _ hf _ hm
  obtain ⟨W⟩ := wide ι
  obtain ⟨_,r,_,c,k⟩ := Arena.kits ins hf
  obtain ⟨_,w⟩ := Arena.wrapped lev ac (shows κ W c r hm) k hm W
  exact ⟨_,response w ac act⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
