module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Time
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc RankCalc Topology
local notation "τ" => Phase.period p

abbrev box (p : Nat.Primes) (x y : I) (a b : NNReal) : List (Cut (Twist I (RefinedPole p) Seam)) :=
  [window p x a, window p y b]

include L in
lemma box_regular (a b) : QSlot.Regular X (box p x y a b) := by
  simpa [Ne.symm L.ne] using L.measured.regular_window_list [x,y] (by simp [L.ne])
    (fun i => if i = x then a else b)

omit [Finite I] [LinearOrder I] in
lemma box_live (a b) : QSlot.Live X (pins p x y) (box p x y a b) :=
  live_windows (QSlot.killed _ List.mem_cons_self) (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self))

abbrev room (a b : NNReal) (t : T) := L.S.read _ (L.box_regular a b) t
abbrev onRoom (a b : NNReal) (t : T) :=
  L.S.listen _ (L.box_regular a b) t _ (box_live a b)

variable (xy : Twins x y)

include xy

private lemma room_length (a b) (t : T) :
    len (L.room a b t) = c * (a * τ) * (b * τ) := by
  have := L.setting.left
  have := L.setting.right
  let d := (window p x a : Cut T)
  let r := (atlas (RefinedPole p)).rays I Seam
  let wy := [(window p y b : Cut T)]
  have rw : QSlot.Regular X wy := L.S.regular _
  have cost (t) (hc : Concentrated (QSlot X wy) t) :
      len (L.S.read _ rw t) = c * (b * τ) * t.width x :=
    L.S.cost_window p xy.symm b _ hc
  have hc := L.S.concentrated_high rw
  have shift : Tendsto (· - d.val) r.high r.high := by
    simp only [sub_eq_add_neg]; exact r.high_shift _
  obtain ⟨u,⟨ct,cs⟩,unit⟩ := L.S.reach p t (hc.and (shift.eventually hc))
  have hu := unit (box p x y a b) (by
    intro i
    obtain ⟨w,m⟩ : ∃ w, window p i w ∈ (box p x y a b : List (Cut T)) := by
      rcases xy.cases i with h|h
      · rw [h]; exact ⟨_,List.mem_cons_self⟩
      · rw [h]; exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self⟩
    obtain ⟨k,hk⟩ := exists_nat_gt w
    refine ⟨k,(QSlot.killed X m).mono ?_⟩
    rw [← map_nsmul, nsmul_eq_mul,mul_one]
    exact OrderHomClass.monotone _ hk.le)
  let rbox := L.box_regular a b
  let inc := L.S.send rbox rbox (.inc (le_add_of_nonneg_right u.2) (x := t))
  have : IsIso inc := L.S.send_unit _ _ rfl hu
  refine (len_iso (asIso inc)).trans ?_
  have stripe : QSlot.Stripe (t + u.val - d) (t + u.val) wy wy (box p x y a b) :=
    .cut (sub_add_cancel ..)
  have wd : d.val.width x = a * τ := by
    simp [d,window_eq_unary,Sounder.windowPole_pinCut,Phase.period]
  have h := L.S.stripe_length stripe rw rw rbox cs
  rw [cost _ ct, cost _ cs, Twist.width_sub, Pi.sub_apply, wd] at h
  linear_combination -h

include L in
lemma c_nonneg : 0 ≤ c := by
  have h := len_nonneg (L.room 1 1 0)
  rw [L.room_length xy,NNReal.coe_one,one_mul,mul_assoc] at h
  exact nonneg_of_mul_nonneg_left h (mul_pos (Phase.period_pos p) (Phase.period_pos p))

include L in
private lemma room_conc (a b t) : Concentrated (QSlot X (box p x y a b)) t :=
  L.S.deck.concentrated (.pair xy.ne xy.cases (Grid.mark_window ..) (Grid.mark_window ..)) t

set_option backward.isDefEq.respectTransparency false in
private lemma room_proj (a b t) {s} (m : MeasurableSet s) :
    rk (L.onRoom a b t (L.proj s)).coeHom = c * (a * τ) * (b * τ) * volume.real s := by
  have full : PhaseEvents.FullBox (box p x y a b) := by
    refine ⟨[x,y],by simp [L.ne],by simpa using xy.cases,fun i => if i = x then a else b,?_⟩
    simp [Ne.symm L.ne]
  rw [← L.room_length xy a b t, LengthInf.rk_fin, onRoom, Sounder.hom_listen, proj,
    L.measured.pair_rank L.ne _ full (box_live a b) t m, ENNReal.toReal_mul]
  rfl

omit xy in
set_option backward.isDefEq.respectTransparency false in
private lemma listen_factor {qs} (rq : QSlot.Regular X qs) {l : QSlot.Live X (pins p x y) qs}
    {b : Ops X x y} {d : Cut T} (h : Reads (TowerEnd.slot _ l b) d)
    {s t : T} (le : s ≤ t - d) (k : QSlot.Step X s qs t qs) :
    ∃ f, f ≫ (L.S.listen _ rq t _ l b).coeHom = L.S.send rq rq k := by
  obtain ⟨e,h⟩ := h.factor t
  refine ⟨(L.S.gauge _ rq s).map _ ((sections ..).map
    ((QSlot X qs).map (homOfLE le) ≫ e.inv)),?_⟩
  rw [Sounder.listen_coeHom,Gauge.map_comp_map,Sounder.send]
  change _ = (L.S.gauge _ rq s).map _ ((sections ..).map k.hom)
  congr 1
  change _ ≫ (sections ..).map ((TowerEnd.slot _ l b).coeHom.app t) = _
  rw [h, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
    QSlot.inc, ← Functor.map_comp, k.hom_eq_map]
  rfl

omit [Finite I] [LinearOrder I] xy in
private lemma stripe_y (a b u v : NNReal) (e : u+v=b) (t : T) :
    QSlot.Stripe (t - (window p y v : Cut T)) t
      (box p x y a u) (box p x y a b) (box p x y a v) :=
  .perm (.tail (sub_add_cancel ..)
    (show window p y u + window p y v = (window p y b : Cut T) by rw [← map_add,e]))
    (.swap ..) (.swap ..) (.swap ..)

/-- Rank lost (kernel on the projected part). -/
def loss (s : Set (Pair p)) (a b) (t) (f : Bi p) :=
  rk (L.onRoom a b t (L.proj s)).coeHom -
  rk (L.onRoom a b t (L.crop s f)).coeHom

variable {s : Set (Pair p)} (m : MeasurableSet s)
include m

private lemma loss_y (a b t) {v : TiltInt p} {r : ℝ} (e : Cyc.v v = ↑r)
    (w : NNReal) (h : ∀ᵐ z, z ∈ s → r * z.2.delta ≤ w * τ) :
    L.loss s a b t ((amb p).y (AInf.teich v)) ≤ c * (a * τ) * (w * τ) * volume.real s := by
  have := L.setting.left
  have := L.setting.right
  rw [loss,L.room_proj xy a b t m]
  rcases le_total b w with k|k
  · have := L.c_nonneg xy
    have := Phase.period_pos p
    exact (sub_le_self _ (rk_nonneg _)).trans (by gcongr)
  let u := b-w
  have add : u + w = b := tsub_add_cancel_of_le k
  let R := L.box_regular a
  let t' := t - (window p y w : Cut T)
  let r₁ := stripe_y (x := x) (y := y) a b w u (by rwa [add_comm]) t'
  let r₂ := stripe_y (x := x) (y := y) a b u w add t
  have := (L.S.stripe_ses r₁ (R w) (R b) (R u) (L.room_conc xy ..)).epi
  have := L.S.stripe_mono r₂ (R u) (R b) (R w)
  rw [sub_le_comm]
  refine le_trans (b := rk (L.onRoom a u t' (L.proj s)).coeHom) ?_ ?_
  · rw [L.room_proj xy _ _ _ m, ← add, NNReal.coe_add]
    exact le_of_eq (by ring)
  obtain ⟨d,g,le,read,rg⟩ := L.spend_le (box_live a b) m .snd e w h
  obtain ⟨f,hf⟩ := L.listen_factor (R b) read (show t' ≤ t - d from sub_le_sub_left (Subtype.coe_le_coe.mpr le) _)
    (r₁.snd.step.trans r₂.fst.step)
  rw [crop_eq, ← (L.proj_bi ..).eq, bi_y, rg, map_mul, End.coeHom_mul]
  refine le_trans ?_ (rk_comp_le_right f _)
  unfold onRoom
  rw [← Category.assoc,hf, ← L.S.send_trans (R b) (R u) (R b) r₁.snd.step r₂.fst.step,Category.assoc,
    L.S.send_listen _ _ _ _ (box_live a u),rk_epi_comp,rk_comp_mono]

omit m in
private lemma loss_add (a d b t f) :
    L.loss s (a+d) b t f ≤
      L.loss s a b (t - (window p x d : Cut T)) f + L.loss s d b t f := by
  have := L.setting.left
  have := L.setting.right
  have g : QSlot.Stripe (t - (window p x d : Cut T)) t
      (box p x y a b) (box p x y (a+d) b) (box p x y d b) :=
    .tail (sub_add_cancel ..) (_root_.map_add _ _ _).symm
  unfold loss onRoom
  rw [L.S.stripe_rank g (L.box_regular a b) _ (L.box_regular d b) (L.room_conc xy ..) _
    (L.proj.mul_self s) (box_live _ _) _ (box_live _ _), sub_add_sub_comm]
  apply sub_le_sub_left
  have ses := L.S.stripe_ses g (L.box_regular _ _) (L.box_regular _ _) (L.box_regular _ _) (L.room_conc xy ..)
  have := ses.epi
  have := ses.mono
  exact rk_filtration _ _ _ _ _ _ _ ses.zero (L.S.send_listen ..) (L.S.send_listen ..)

omit [Finite I] [LinearOrder I] xy m in
private lemma widen {P : NNReal → Prop} {r : ℝ} (hr : 0 < r) (base : ∀ a : NNReal, ↑a ≤ r → P a)
    (step : ∀ a d, P a → P d → P (a+d)) (a) : P a := by
  let d : NNReal := ⟨r,hr.le⟩
  obtain ⟨n,h⟩ := exists_nat_gt (a / d)
  replace h := ((div_lt_iff₀ (show 0 < d from hr)).mp h).le
  induction n generalizing a with
  | zero => apply base; exact (show a ≤ d from le_trans h (by simp))
  | succ n ih =>
    rcases le_total a d with k|k
    · exact base _ k
    rw [← tsub_add_cancel_of_le k]
    rw [Nat.cast_succ,add_mul,one_mul,← tsub_le_iff_right] at h
    exact step _ _ (ih _ h) (base _ le_rfl)

variable {R : ℝ} (hr : 0 ≤ R) (hd : ∀ᵐ z, z ∈ s → z.2.delta ≤ R)
include hr hd

private lemma loss_diff {u v : TiltInt p} {j k : ℝ} (jp : 0 < j) (kp : 0 ≤ k)
    (eu : Cyc.v u = ↑j) (ev : Cyc.v v = ↑k)
    (a b t) :
    L.loss s a b t ((amb p).y (AInf.teich v) - (amb p).x (AInf.teich u)) ≤
      c * (a * τ) * (R * k) * volume.real s := by
  have pos := Phase.period_pos p
  have pp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  revert t
  induction a using widen (div_pos jp pp) with
  | base a ha =>
    intro t
    have z : L.onRoom a b t (L.crop s ((amb p).x (AInf.teich u))) = 0 := by
      apply (L.hear ..).mp _ t
      apply L.spends _ m .fst a (QSlot.killed _ List.mem_cons_self)
      refine .of_forall (fun z _ => ?_)
      rw [eu,WithTop.coe_le_coe,div_le_iff₀ (Side.fst.proj z).delta_pos]
      calc
        _ ≤ j / p * τ := by gcongr
        _ = j * (τ / p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Phase.lt_delta _).le jp.le
    rw [loss,map_sub,map_sub,z,sub_zero]
    let w : NNReal := ⟨R*k/τ, by positivity⟩
    have ew : w * τ = R*k := div_mul_cancel₀ _ pos.ne'
    rw [← ew]
    apply L.loss_y xy m _ _ _ ev w
    filter_upwards [hd] with z hz hs
    rw [ew,mul_comm]
    exact mul_le_mul_of_nonneg_right (hz hs) kp
  | step a d ha hd =>
    intro t
    refine (L.loss_add xy ..).trans ((add_le_add (ha _) (hd _)).trans ?_)
    rw [NNReal.coe_add]
    exact le_of_eq (by ring)

omit m hr hd xy in
private lemma loss_mul (a b t f g) :
    L.loss s a b t (f*g) ≤ L.loss s a b t f + L.loss s a b t g := by
  have h := rk_frobenius (L.onRoom a b t (L.bi g)).coeHom (L.onRoom a b t (L.proj s)).coeHom
    (L.onRoom a b t (L.bi f)).coeHom
  simp only [← End.coeHom_mul, ← map_mul] at h
  unfold loss
  rw [crop_eq,crop_eq,crop_eq,map_mul L.bi,mul_assoc, ← (L.proj_bi s g).eq, ← mul_assoc]
  linear_combination h

theorem loss_product (A : Cyc.Chart p) (u : Sample p) (a b t) :
    L.loss s a b t (A.product (amb p) false u) ≤
      c * (a * τ) * (R * A.emp u (fun _ => 1)) * volume.real s := by
  unfold Chart.emp Chart.product
  induction u.labels using Multiset.induction_on with
  | empty =>
    rw [mp_zero,ms_zero,loss,crop_eq,map_one,one_mul,sub_self,mul_zero,mul_zero,mul_zero,zero_mul]
  | @cons g us ih =>
    rw [mp_cons,ms_cons]
    have pos := A.beta_pos u.n
    have h : L.loss s a b t (A.factor (amb p) false u.n g) ≤ _ :=
      L.loss_diff xy m hr hd (mul_pos pos (scale_pos _)) pos.le (A.v_hat_root ..) (A.v_root _) ..
    exact (L.loss_mul ..).trans ((add_le_add h ih).trans_eq (by ring))

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
