module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Event
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Leak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl

/-!
# Contact with a pin; moving colors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory MonoidalCategory H Realm
open Filter Topology Real

universe u

variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F E : Level} {w : ℝ}

open Tape Rx

/-- Horizontal single pin. -/
def pin (v : Place F) (s : ℝ) : Rx :=
  ofX (s • (P2.Cell.place F v).pole)

variable {s t : ℝ} {p q d : Profile}

lemma pin_reg (v : Place F) (hs : 0 ≤ s) : (pin v s).Reg F :=
  .ofX (smul_nonneg hs (Cell.pole_nonneg _)) ((Cell.isPin_place _ _).smul _)
    ((Cell.place F v).atLevel.smul _)

lemma pin_mu (v : Place F) (s : ℝ) : (pin v s).mu = s * F.mass v := by simp [pin]

lemma smul_pin (v : Place F) (a s : ℝ) : a • pin v s = pin v (a*s) := by
  apply Rx.ext <;> simp [pin,mul_smul]

lemma seam_pin (hp : 0 ≤ p) (v : Place F) (hs : 0 ≤ s) :
    ofSeam p ⊓ pin v s = 0 := by
  have h := (pin_reg v hs).x
  apply Rx.ext <;> simp [pin, hp]
  exact h

namespace Realm

variable {X : A.C} {x y z : Realm X}
omit [Shifts A] [H.Good A]

lemma GLE.clip (h : GLE x y s) (k : x ≤ z) : GLE x (y ⊓ z) s := by
  simpa only [inf_eq_left.mpr k] using h.inf_right z

lemma GLE.close (h : GLE x y s) (k : z ≤ y) : GLE (x ⊔ z) y s := by
  simpa only [sup_eq_left.mpr k] using h.sup_right z

variable [Bundle X] {u : Ray A}

lemma Closed.clip_band (hx : Closed x) (yx : y ≤ x) (zx : z ≤ x)
    (h : GLE z (y ⊔ slide u ⊤) s) : GLE z (y ⊔ slide u x) s := by
  have k := h.clip zx
  rw [sup_inf_assoc_of_le _ yx,inf_comm,hx.inf_slide_of_le _ le_top] at k; exact k

end Realm

/-- Thin access to one-depth leakage. -/
def Access (v : Place F) (s ε δ : ℝ) : Prop :=
  ∀ ⦃w d p⦄ (x : F.Time), Profile.Regular F d → Thin p x δ → (d+p).mu < w →
    GLE (L T w (ofSeam d + pin v s))
      (K T w (d+p) ⊔ slide ((x.R*s) • coin A F (x.g⁻¹ • v)) (K T w d))
      (ε*x.R*p.mu)

variable [T.Detection]

lemma access (v : Place F) {ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, Access T v s ε δ := by
  obtain ⟨δ,pos,leak⟩ := T.pin_leak F v hs he
  filter_upwards [small.eventually (ge_mem_nhds pos)] with a ha w d p x hd th hw
  have hp := th.cap.reg
  have reg y (hy : p y ≠ 0) := (tube_iff_mem x (F.resTime y) a).mp
    (th.region (by rwa [hp.atLevel.down_resTime]))
  have gx : F.res (F.liftTime x).g = x.g := congrArg (·.g) (F.resTime_liftTime x)
  have tw : p.Within F (F.liftTime x) a :=
    ⟨th.cap.bound',fun y hy => (reg y hy).1,fun y hy => (reg y hy).2.trans gx.symm⟩
  apply (closed_K T _ _).clip_band (K_drop T hd hp)
    (L_drop T _ (.ofSeam hd) (pin_reg v hs))
  rw [← orig_top, coin_slide _ (mul_nonneg x.R_pos.le hs), K_kernel, L, ← orig_sup,
    gle_orig, Depth.onSub_top]
  have h := leak w (F.liftTime x) hd (hd.add hp) (le_add_of_nonneg_right hp.nonneg) hw
  rw [add_sub_cancel_left,gx] at h
  simpa [pin,Tape.lat,Tape.latCut] using h (tw.mono ha)

lemma pin_sub {Q : Rx} (hq : Q.Reg F) (v : Place F) : pin v (Q.x.down F v) ≤ Q := by
  refine ⟨hq.nonneg.1,?_,hq.nonneg.2.2⟩
  change (pin _ _).x ≤ Q.x
  rintro (x|z)
  · simp only [pin,x_ofX,Pole.smul_apply,Cell.place_pole_inl]
    split
    · rename_i h
      rw [mul_one,← h,hq.level.x.down_res]
    · rw [mul_zero]
      exact hq.nonneg.2.1 _
  · simp [pin]
    exact hq.nonneg.2.1 (.inr z)

variable {Q : Rx} {x : F.Time}

lemma pin_floor (hq : Q.Reg F) (x : F.Time) (v : Place F) {c : ℝ}
    (hc : c < F.mass v * x.R * Q.x.down F (x.g • v)) :
    ∀ᶠ δ in 𝓝[>] 0, (eventCharge T F w Q (coin_nonneg A F v)).Floor δ x c := by
  let u := x.g • v
  let s := Q.x.down F u
  have hs : 0 ≤ s := Pole.down_nonneg hq.nonneg.2.1 u
  have ts := mul_nonneg x.R_pos.le hs
  have nn := smul_nonneg ts (coin_nonneg A F v)
  filter_upwards [access T u hs (div_pos (sub_pos.mpr hc) x.R_pos)] with δ leak d p h th
  rw [eventCharge]
  dsimp
  rw [event_coin T h]
  have l := leak x h.prior.reg th (w:=w) (by
    rw [← mu_ofSeam,ofSeam_add]; exact h.wide_left)
  rw [show x.g⁻¹ • u = v from inv_smul_smul _ _,div_mul_cancel₀ _ x.R_pos.ne'] at l
  simp only [seam_ofSeam,K,ofSeam_add] at l
  have l' : GLE (orig (T.sumKernel w (ofSeam d) (ofSeam p) Q))
      (L T w (ofSeam d + ofSeam p) ⊔ slide ((x.R*s) • coin A F v) (L T w (ofSeam d)))
      ((F.mass v*x.R*s - c)*p.mu) := by
    rw [sumKernel,orig_sup,sup_comm]
    refine (l.mono (L_anti T w (h.prior.add (pin_reg u hs)) (h.prior.add hq)
      (add_le_add le_rfl (pin_sub hq u))) le_rfl).close ?_
    exact le_sup_left
  have k := duty_lip ((x.R*s) • coin A F v) (L T w (ofSeam d)) l'
  rw [(mark T h).duty_band nn nn,inf_idem,map_smul,cost_coin,smul_eq_mul,
    mu_ofSeam,L,duty_coin _ ts] at k
  refine le_trans ?_ (Shift.redGap_le_localGap _ (h.full T) (x.R*s))
  linarith only [k]

open _root_.MeasureTheory MeasureTheory

lemma pin_length {V : Pole} (h : Square F w (ofSeam d) (ofSeam p) (ofX V)) (v : Place F) :
    T.placeLen w (ofSeam d) (ofSeam p) (ofX V) v = (ofSeam p).localContact (ofX V) v := by
  have lo (u : Place F) : (ofSeam p).localContact (ofX V) u ≤
      T.placeLen w (ofSeam d) (ofSeam p) (ofX V) u := by
    rw [localContact, ← integral_const_mul, ← event_coin T h]
    have i := (Rx.integrable_integrand h.left h.right h.apart u).const_mul (F.mass u)
    let a (x : F.Time) := F.mass u * x.R * V.down F (x.g • u)
    have eq (x : F.Time) :
        F.mass u * (ofSeam p).integrand (ofX V) u x = p.down F x * a x := by
      simp [a, integrand, seamTerm, pinTerm]; ring
    simp only [eq] at i ⊢
    exact (eventCharge T F w (ofX V) (coin_nonneg A F u)).lower h i (.of_forall fun x _ c hc =>
      pin_floor T h.right x u hc)
  exact (lo v).antisymm' <| not_lt.mp (not_lt.mpr (h.len_tsum_le T) ∘ fun lt =>
    hasSum_lt lo lt (hasSum_localContact h.left h.right h.apart) (h.len_summable T).hasSum)

/-! ## Colors moving a place -/

lemma moved_slot (v : Place F) (hq : q.Regular F)
    (hm : On q {x : F.Time | x.g • v ≠ v}) (hw : (ofSeam q + pin v 1).mu < w) :
    duty (coin A F v) ⊤ (K T w q ⊔ L T w (pin v 1)) ≤ 0 := by
  have sq : Square F w (ofSeam 0) (ofSeam q) (pin v 1) :=
    ⟨.ofSeam .zero,.ofSeam hq,pin_reg _ zero_le_one,seam_pin hq.nonneg _ zero_le_one,by simpa using hw⟩
  have l : event T (coin A F v) w (ofSeam 0) (ofSeam q) (pin v 1) = 0 := by
    rw [event_coin T sq,pin,pin_length T sq,localContact_pin]
    rw [integral_eq_zero_of_ae, mul_zero]
    refine .of_forall fun x => ?_
    by_cases e : q.down F x = 0
    · simp [e]
    · have mv : x.g • v ≠ v := hm e
      simp [Pole.down_place,mv]
  have d := duty_len _ (mark T sq).accounts 1 |>.trans_eq l
  simpa [sumKernel,K,L] using d

lemma Test.moving (q : Test F) (v : Place F) (hm : On q.p {x : F.Time | x.g • v ≠ v}) :
    depth T q.f ⊓ coin A F v = 0 := by
  have dn := depth_nn T q.high
  have cn := coin_nonneg A F v
  by_contra h
  have c := cost_strictMono ((le_inf dn cn).lt_of_ne (Ne.symm h))
  rw [map_zero] at c
  let ε := cost (depth T q.f ⊓ coin A F v) / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,po,sep,sh,leak⟩ := (eventually_pos.and (q.center.sep.and
    ((shrink T q.center he).and (access T v zero_le_one he)))).exists
  let p := pip F δ
  obtain ⟨w,hw⟩ := exists_gt (max (0+p+q.p).mu (ofSeam q.p + pin v 1).mu)
  obtain ⟨w₁,w₂⟩ := max_lt_iff.mp hw
  have wp := (Profile.mu_mono (le_add_of_nonneg_right q.reg.nonneg)).trans_lt w₁
  have th : Thin p (1 : F.Time) δ := pip_thin po
  have mark := seam_mark T .zero th.cap.reg q.reg (sep p th) w₁
  have cut := (sh p th .zero w₁).1
  have pin := leak _ .zero th wp
  simp at pin
  simp only [zero_add,K_zero,view_one] at mark cut
  have h₁ := duty_lip (coin A F v) ⊤ (pin.sup_left (K T w q.p))
  replace h₁ := h₁.trans (add_le_add (moved_slot T v q.reg hm w₂) le_rfl)
  rw [← sup_assoc,sup_comm (K T w q.p), duty, sup_assoc,sup_idem] at h₁
  have h₂ := duty_lip (coin A F v) ⊤ cut
  have h₃ := (mark.duty_band dn cn).symm.trans_le (h₂.trans (add_le_add h₁ le_rfl))
  have pp : 0 < p.mu := pip_pos po
  unfold ε at h₃
  linarith only [h₃, mul_pos pp c]

lemma xi_moving (v : Place F) {J : Set F.Time} (h : Good J)
    (mv : ∀ x ∈ J, x.g • v ≠ v) :
    xi T J ⊓ coin A F v = 0 := by
  obtain ⟨r,pr,ok⟩ := (eventually_pos.and h.tube_eventually).exists
  obtain ⟨p,hp,sup,fl,cp⟩ := plateau_cont h.1 pr zero_le_one
  have quiet : p.down F =ᶠ[𝓝 1] 0 := by
    filter_upwards [ok.1.isClosed.isOpen_compl.mem_nhds ok.2] with x hx
    exact not_ne_iff.mp (fun ne => hx (sup ne))
  let q : Test F := ⟨p,hp.reg,cp,quiet⟩
  have hm : On q.p {x : F.Time | x.g • v ≠ v} := sup.mono (by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change (x.g * y.g) • v ≠ v
    rw [hx.2,one_mul]
    exact mv y hy)
  refine le_antisymm ((inf_le_inf ?_ le_rfl).trans_eq (q.moving T v hm))
    (le_inf (xi_nn T h) (coin_nonneg ..))
  apply depth_mono T (h.high zero_le_one) q.high
  intro x
  by_cases hx : x ∈ J
  · rw [Set.indicator_of_mem hx]
    exact fl hx
  · rw [Set.indicator_of_notMem hx]
    exact hp.down_nn _

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
