module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Transformations of profiles

* Note, label and frequency shift arithmetic.
* Temporal frequency modulation.
* Reversal and Penrose dilation of profiles and pairings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section
noncomputable section

section
open ZoomCalc

variable [Zoom]

namespace Label

theorem ext {l l' : Label} (hb : l.b = l'.b) (hq : l.q = l'.q) (he : l.ell = l'.ell) :
    l = l' := Prod.ext (Prod.ext hb hq) he

theorem valid_iff {l : Label} {i : Voice} :
    i.Valid l ↔ (l.note i).Valid ∧ (l.note i).lab.Syn l :=
  ⟨fun h => ⟨⟨h.spin, h.int, h.nonneg⟩, rfl, h.twist⟩,
   fun ⟨h,_,e⟩ => ⟨h.spin,h.int,h.nonneg,e⟩⟩

end Label

namespace Voice

theorem ext {i j : Voice} (hs : i.spin = j.spin)
    (hl : i.level = j.level) (hk : i.key = j.key) : i = j :=
  Prod.ext hs (Prod.ext hl hk)

theorem opp_opp (i : Voice) : i.opp.opp = i :=
  ext (neg_neg _) rfl (neg_neg _)

namespace Valid
variable {l l' : Label} {i : Voice}

theorem syn (hi : i.Valid l) (h : l.Syn l') : i.Valid l' :=
  ⟨hi.spin, hi.int, hi.nonneg, (sub_add_sub_cancel i.key l.2 l'.2 ▸ hi.twist.add h.2)⟩

theorem note (hi : i.Valid l) : (l.note i).Valid := (Label.valid_iff.mp hi).1

theorem lab (hi : i.Valid l) : (l.note i).lab.Syn l := (Label.valid_iff.mp hi).2

theorem opp (hi : i.Valid l) : i.opp.Valid (-l) where
  spin := by
    change -i.spin = 1 ∨ -i.spin = -1
    rcases hi.spin with e|e
    · right; rw [e]
    · left; rw [e, neg_neg]
  int := hi.int
  nonneg := hi.nonneg
  twist := by
    change IntK (-i.key - -l.2)
    rw [← neg_sub']
    exact hi.twist.neg

end Valid
end Voice

namespace Reed

theorem ext {r r' : Reed} (hb : r.B = r'.B) (hq : r.q = r'.q)
    (hs : r.spin = r'.spin) (hl : r.level = r'.level) : r = r' :=
  Prod.ext (Prod.ext hb hq) (Prod.ext hs hl)

theorem opp_opp (r : Reed) : r.opp.opp = r :=
  ext (neg_neg _) (neg_neg _) (neg_neg _) rfl

theorem Valid.opp {r : Reed} (h : r.Valid) : r.opp.Valid where
  spin := by
    change -r.spin = 1 ∨ -r.spin = -1
    rcases h.spin with e|e
    · right; rw [e]
    · left; rw [e, neg_neg]
  int := h.int
  nonneg := h.nonneg

end Reed

namespace Note

theorem ext {n n' : Note} (hb : n.b = n'.b) (hq : n.q = n'.q)
    (hs : n.spin = n'.spin) (hl : n.level = n'.level) (hk : n.key = n'.key) :
    n = n' := Prod.ext (Prod.ext hb hq) (Voice.ext hs hl hk)

theorem opp_opp (n : Note) : n.opp.opp = n :=
  Prod.ext (neg_neg _) (Voice.opp_opp _)

theorem lab_opp (n : Note) : n.opp.lab = -n.lab := rfl

theorem flat_opp (n : Note) : n.opp.flat = n.flat.opp := rfl

theorem pitch_opp (n : Note) : n.opp.pitch = n.pitch :=
  neg_div_neg_eq ..

theorem Valid.opp {n : Note} (h : n.Valid) : n.opp.Valid :=
  Reed.Valid.opp h

theorem Valid.voice {n : Note} (h : n.Valid) : n.2.Valid n.lab :=
  Label.valid_iff.mpr ⟨h,.refl _⟩

end Note

namespace Frame
variable (f : Frame) (r : Reed) (n : Note)

theorem reed_opp : f.reed n.opp = (f.reed n).opp := by
  refine Reed.ext ?_ rfl rfl rfl
  change -n.b - _ * (-n.key) = -(n.b - _ * n.key)
  rw [mul_neg, neg_sub']

theorem play_opp (k) : f.play r.opp (-k) = (f.play r k).opp := by
  refine Note.ext ?_ rfl rfl rfl rfl
  change -r.B + _ * (-k) = -(r.B + _ * k)
  rw [mul_neg, neg_add]

theorem reed_play (k) : f.reed (f.play r k) = r :=
  Reed.ext (add_sub_cancel_right ..) rfl rfl rfl

theorem play_reed : f.play (f.reed n) n.key = n :=
  Note.ext (sub_add_cancel ..) rfl rfl rfl rfl

theorem reed_valid_iff : (f.reed n).Valid ↔ n.Valid :=
  ⟨fun h => ⟨h.spin,h.int,h.nonneg⟩, fun h => ⟨h.spin,h.int,h.nonneg⟩⟩

theorem play_valid_iff (k) : (f.play r k).Valid ↔ r.Valid := by
  rw [← reed_valid_iff f, reed_play]

theorem slide_valid_iff (δ) : (f.slide δ n).Valid ↔ n.Valid :=
  ⟨fun h => ⟨h.spin,h.int,h.nonneg⟩, fun h => ⟨h.spin,h.int,h.nonneg⟩⟩

theorem slide_zero : f.slide 0 n = n := by
  unfold slide
  rw [mul_zero, mul_zero, add_zero, add_zero]

theorem slide_add (a b) : f.slide (a+b) n = f.slide a (f.slide b n) := by
  unfold slide
  rw [add_comm a b, mul_add, mul_add f.τ, ← add_assoc, ← add_assoc n.key]

theorem slide_opp (δ) : f.slide (-δ) n.opp = (f.slide δ n).opp := by
  refine Note.ext ?_ rfl rfl rfl ?_
  · change -n.b + _ * (-δ) = -(n.b + _ * δ)
    rw [mul_neg, neg_add]
  · change -n.key + _ * (-δ) = -(n.key + _ * δ)
    rw [mul_neg, neg_add]

theorem slide_play (hτ : f.τ ≠ 0) (k δ) : f.slide δ (f.play r k) = f.play r (k+f.τ*δ) := by
  refine Note.ext ?_ rfl rfl rfl rfl
  change r.B + _ * k + _ * δ = r.B + _ * (k + _)
  rw [mul_add, ← add_assoc, ← mul_assoc (_ / _) _ δ, div_mul_cancel₀ _ hτ]

theorem slide_eq_play (hτ : f.τ ≠ 0) (δ) :
    f.slide δ n = f.play (f.reed n) (n.key+f.τ*δ) := by
  rw [← slide_play _ _ hτ, play_reed]

theorem reed_slide (hτ : f.τ ≠ 0) (δ) : f.reed (f.slide δ n) = f.reed n := by
  rw [slide_eq_play _ _ hτ, reed_play]

end Frame

namespace Plane
variable (p : Plane) (r : Reed) (n : Note)

theorem baseKey_opp : p.baseKey r.opp = -p.baseKey r := by
  change -(_ * (-r.B)^2 / (-r.q) + (-r.spin)*_ + |-r.q|/(-r.q)*_ * _) = - -(_ + _ + _)
  rw [neg_sq, abs_neg, div_neg, div_neg, neg_mul, neg_mul, neg_mul,
    ← neg_add, ← neg_add]
  rfl

theorem baseNote_opp : p.baseNote r.opp = (p.baseNote r).opp :=
  Note.ext rfl rfl rfl rfl (baseKey_opp ..)

theorem Λ_opp : p.Λ n.opp = -p.Λ n := by
  rw [Λ, Λ, Note.flat_opp, baseKey_opp, neg_sub']
  rfl

theorem Λ_baseNote : p.Λ (p.baseNote r) = 0 := sub_self _

end Plane

namespace Keyboard
variable (t : Keyboard) (r : Reed) (n : Note)

theorem reed_center : t.reed (t.center r) = r := t.reed_play ..

theorem bias_center : t.bias (t.center r) = 0 := by
  rw [bias, reed_center]
  rw [show (t.center r).key = t.root r from rfl, sub_self, zero_div]

theorem slide_center (hτ : t.τ ≠ 0) :
    t.slide (t.bias n) (t.center (t.reed n)) = n := by
  rw [center, t.slide_play _ hτ, bias, mul_div_cancel₀ _ hτ, add_sub_cancel, t.play_reed]

theorem bias_slide (hτ : t.τ ≠ 0) (δ) :
    t.bias (t.slide δ n) = t.bias n + δ := by
  rw [bias, t.reed_slide _ hτ, bias]
  change (n.key + _ - _)/_ = _
  rw [add_sub_right_comm, add_div, mul_div_cancel_left₀ _ hτ]

theorem rawPin_slide (hτ : t.τ ≠ 0) (δ) :
    t.rawPin (t.slide δ n) = t.modulate δ (t.rawPin n) := by
  funext X
  rw [rawPin, Frame.modulate, rawPin, t.reed_slide _ hτ, ← mul_smul, ← KC.phase_add]
  beta_reduce
  congr 2
  change (n.b+t.α*t.ct*δ-_)*_ + (n.key+t.τ*δ-_)*_ = _
  rw [Frame.t]
  ring

theorem pin_slide (hτ : t.τ ≠ 0) (δ) :
    t.pin (t.slide δ n) = t.modulate δ (t.pin n) := by
  rw [pin, pin, rawPin_slide _ _ hτ, t.reed_slide _ hτ]
  funext X
  rw [Pi.smul_apply, Frame.modulate, Frame.modulate, Pi.smul_apply, smul_comm]

end Keyboard

end

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom] {l : Label}

/-! ## Modulation -/

namespace Frame
variable (f : Frame)

theorem t_add (X T : K4) : f.t (X+T) = f.t X + f.t T := by
  simp only [t, Pi.add_apply, mul_add]
  exact add_add_add_comm ..

@[expose] def tLin : K4 →ₗ[K] K where
  toFun := f.t
  map_add' := f.t_add
  map_smul' := by
    intro c X
    simp only [t, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem reg_t : Reg f.t := Reg.id.linear f.tLin

theorem lab_add (p q) : f.lab (p+q) = f.lab p + f.lab q := by
  simp only [lab, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mul_add]
  ext <;> ring

theorem lab_neg (p) : f.lab (-p) = -f.lab p := by
  simp only [lab, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, mul_neg, ← neg_add]

theorem lab_slide (n : Note) (δ) :
    (f.slide δ n).lab = f.lab (δ,0) + n.lab := by
  rw [add_comm]
  rcases n with ⟨⟨_,_⟩,_⟩
  simp only [Note.lab, lab, slide, mul_zero, add_zero, Prod.mk_add_mk, ← mul_assoc]

theorem flo_phase (δ) : Flo (f.lab (δ,0)) (fun X => KC.phase (δ * f.t X)) := by
  intro X y u k _
  beta_reduce
  rw [f.t_add, smul_eq_mul, ph, ← KC.phase_add]
  congr 1
  simp only [Label.b, Label.q, Label.ell, lab]
  change δ*(f.t X + (f.α*f.ct*y + f.τ*(2*K.pi*k))) = _
  ring

theorem reg_phase [ElemTheory] (δ : K) : Reg (fun X => KC.phase (δ * f.t X)) :=
  Reg.phase.pre_linear (δ • f.tLin)

theorem modulate_add (δ) (u v : MF) :
    f.modulate δ (u+v) = f.modulate δ u + f.modulate δ v :=
  funext (fun _ => smul_add ..)

theorem modulate_smul (δ) (c : KC) (u : MF) :
    f.modulate δ (c • u) = c • f.modulate δ u :=
  funext (fun X => smul_comm (KC.phase (δ*f.t X)) c (u X))

@[expose] def modulateLin (f : Frame) (δ : K) : MF →ₗ[KC] MF where
  toFun := f.modulate δ
  map_add' := f.modulate_add δ
  map_smul' := f.modulate_smul δ

theorem modulate_zero (δ) : f.modulate δ 0 = 0 := map_zero (f.modulateLin δ)

theorem modulate_sub (δ) (u v : MF) :
    f.modulate δ (u-v) = f.modulate δ u - f.modulate δ v :=
  map_sub (f.modulateLin δ) u v

theorem zero_modulate (u : MF) : f.modulate 0 u = u := by
  ext X : 1
  rw [modulate, zero_mul, KC.phase_zero, one_smul]

theorem modulate_modulate (δ ε) (u : MF) :
    f.modulate δ (f.modulate ε u) = f.modulate (δ+ε) u := by
  funext X
  rw [modulate, modulate, modulate, add_mul, KC.phase_add, mul_smul]

theorem bar_modulate (δ) (u : MF) :
    bar (f.modulate δ u) = f.modulate (-δ) (bar u) := by
  ext X i j : 2
  simp only [bar_apply, modulate, Matrix.smul_apply, smul_eq_mul, map_mul, KC.conj_phase, neg_mul]

theorem modulate_keepOff (δ) (a) (u : MF) :
    f.modulate δ (keepOff a u) = keepOff a (f.modulate δ u) := by
  ext X i j : 2
  rw [modulate, Matrix.smul_apply, keepOff_apply, keepOff_apply]
  split
  · rw [smul_zero]
  · rfl

theorem couple_modulate_swap (δ) (u v : MF) :
    couple (f.modulate δ u) v = couple u (f.modulate δ v) := by
  simp only [couple, modulate, EE.smul_pair, EE.pair_smul]

theorem listen_modulate_swap (δ) (u v : MF) :
    listen (f.modulate δ u) v = listen u (f.modulate (-δ) v) := by
  rw [listen, listen, bar_modulate, couple_modulate_swap]

theorem listen_modulate (δ) (u v : MF) :
    listen (f.modulate δ u) (f.modulate δ v) = listen u v := by
  rw [listen_modulate_swap, modulate_modulate, neg_add_cancel, zero_modulate]

theorem price_modulate {p : ℝ} (δ) {u : MF} (hu : Price p u) : Price p (f.modulate δ u) :=
  price_pi_iff.mpr fun X => by
    rw [modulate, ← zero_add p]
    exact (Price.phase _).smul (hu.apply X)

theorem price_modulate_iff {p : ℝ} (δ) (u : MF) :
    Price p (f.modulate δ u) ↔ Price p u := by
  refine ⟨fun h => ?_, f.price_modulate _⟩
  have h := f.price_modulate (-δ) h
  rwa [modulate_modulate, neg_add_cancel, zero_modulate] at h

end Frame

section
variable (f : Frame) (δ : K) {u : MF}

theorem Reg.modulate [ElemTheory] (h : Reg u) : Reg (f.modulate δ u) :=
  (f.reg_phase δ).smul h

theorem Short.modulate (h : Short u) : Short (f.modulate δ u) :=
  h.smul_right _

theorem Flo.modulate (h : Flo l u) : Flo (f.lab (δ,0) + l) (f.modulate δ u) :=
  (f.flo_phase δ).smul h

theorem Profile.modulate [ElemTheory] (h : Profile l u) :
    Profile (f.lab (δ,0) + l) (f.modulate δ u) :=
  h.flo_smul (f.flo_phase δ) (f.reg_phase δ)

theorem SymF.modulate (h : SymF u) : SymF (f.modulate δ u) := h.smul _

theorem Pinned.modulate {a} (h : Pinned a u) : Pinned a (f.modulate δ u) := h.smul _

end

/-! ## Linear parts of reversal and dilation -/

theorem rev_apply (X i) : rev X i = revWeight i * X i := by
  fin_cases i <;> simp [rev, revWeight]

theorem revWeight_self (i) : revWeight i * revWeight i = 1 := by
  fin_cases i <;> simp [revWeight]

theorem price_revWeight (i) : Price 0 (revWeight i) := by
  fin_cases i
  · exact Price.one.neg
  · exact Price.one.neg
  · exact Price.one
  · exact Price.one.neg

theorem rev_rev (X) : rev (rev X) = X := by
  ext i
  rw [rev_apply, rev_apply, ← mul_assoc, revWeight_self, one_mul]

theorem rev_add (X T) : rev (X+T) = rev X + rev T := by
  ext i
  simp only [rev_apply, Pi.add_apply, mul_add]

@[expose] def revLin : K4 →ₗ[K] K4 where
  toFun := rev
  map_add' := rev_add
  map_smul' := by
    intro c X
    ext i
    simp only [rev_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact mul_left_comm ..

theorem rev_shift4 (y u k) :
    rev (shift4 y u k) = shift4 (-y) (-u) (-k) := by
  ext i; fin_cases i <;> simp [rev, shift4]

theorem Frame.t_rev (f : Frame) (X) : f.t (rev X) = -f.t X := by
  simp only [t, rev, Matrix.cons_val_zero, Matrix.cons_val, mul_neg, neg_add]

theorem dilWeight_ne_zero {a : K} (ha : a ≠ 0) (i) : dilWeight a i ≠ 0 := by
  fin_cases i <;> simp [dilWeight, ha]

theorem dilWeight_one (i) : dilWeight 1 i = 1 := by
  fin_cases i <;> simp [dilWeight]

theorem dilWeight_mul (a b i) :
    dilWeight (a*b) i = dilWeight a i * dilWeight b i := by
  fin_cases i <;> simp [dilWeight, mul_pow]

theorem dil_mul (a b X) : dil (a*b) X = dil a (dil b X) := by
  ext i
  rw [dil, dilWeight_mul, mul_assoc]; rfl

theorem dil_one (X) : dil 1 X = X := by
  ext i; rw [dil, dilWeight_one, one_mul]

theorem dil_add (a X T) : dil a (X+T) = dil a X + dil a T := by
  ext i; exact mul_add ..

@[expose] def dilLin (a : K) : K4 →ₗ[K] K4 where
  toFun := dil a
  map_add' := dil_add a
  map_smul' := fun c X => funext (fun i => mul_left_comm _ c (X i))

theorem dil_shift4 (a y u k) :
    dil a (shift4 y u k) = shift4 (a*y) (a^2*u) k := by
  ext i; fin_cases i <;> simp [dil, dilWeight, shift4]

theorem rev_dil (a X) : rev (dil a X) = dil a (rev X) := by
  ext i; rw [rev_apply, dil, dil, rev_apply, mul_left_comm]

/-! ## Precomposition -/

variable {A S : Type}

section
variable {f : K4 → A}

theorem Reg.pre_rev [Arcs A] [Reps A S] (hf : Reg f) :
    Reg (fun X => f (rev X)) := hf.pre_linear revLin

theorem Still.pre_rev (hf : Still f) : Still (fun X => f (rev X)) := by
  intro X y u k hk
  beta_reduce
  rw [rev_add, rev_shift4, hf _ _ _ _ hk.neg]

theorem Flo.pre_rev [SMul KC A] (hf : Flo l f) : Flo (-l) (fun X => f (rev X)) := by
  intro X y u k hk
  beta_reduce
  rw [rev_add, rev_shift4, hf _ _ _ _ hk.neg]
  simp only [ph, Label.b, Label.q, Label.ell, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg]

theorem Short.pre_rev [Zero A] (hf : Short f) : Short (fun X => f (rev X)) :=
  let ⟨p,h⟩ := hf
  ⟨p, fun X => h (rev X)⟩

theorem Profile.pre_rev [Arcs A] [Reps A S] [Zero A] [SMul KC A]
    (hf : Profile l f) : Profile (-l) (fun X => f (rev X)) :=
  ⟨hf.reg.pre_rev, hf.short.pre_rev, hf.flo.pre_rev⟩

theorem Reg.pre_dil [Arcs A] [Reps A S] (hf : Reg f) (a) :
    Reg (fun X => f (dil a X)) := hf.pre_linear (dilLin a)

theorem Still.pre_dil (hf : Still f) (a) : Still (fun X => f (dil a X)) := by
  intro X y u k hk
  beta_reduce
  rw [dil_add, dil_shift4, hf _ _ _ _ hk]

theorem Flo.pre_dil [SMul KC A] (hf : Flo l f) (a) :
    Flo (l.pen a) (fun X => f (dil a X)) := by
  intro X y u k hk
  beta_reduce
  rw [dil_add, dil_shift4, hf _ _ _ _ hk, ph, ph]
  congr 2
  change _ = (a*l.b)*y + (a^2*l.q)*u + _*(l.ell*k)
  ring

theorem Short.pre_dil [Zero A] (hf : Short f) {a} (ha : a ≠ 0) :
    Short (fun X => f (dil a X)) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨q,hq⟩ := exists_price a⁻¹
  refine ⟨q+p, fun X e => ?_⟩
  rw [← inv_mul_cancel_left₀ ha (X 2)]
  exact hq.mul (h _ e)

theorem Profile.pre_dil [Arcs A] [Reps A S] [Zero A] [SMul KC A]
    (hf : Profile l f) {a} (ha : a ≠ 0) :
    Profile (l.pen a) (fun X => f (dil a X)) :=
  ⟨hf.reg.pre_dil a, hf.short.pre_dil ha, hf.flo.pre_dil a⟩

end

/-! ## `revF` -/

section
variable [AddCommGroup A] [Module K A]
         {f g : K4 → Matrix (Fin 4) (Fin 4) A}

theorem revF_apply (f : K4 → Matrix (Fin 4) (Fin 4) A) (X i j) :
    revF f X i j = (revWeight i * revWeight j) • f (rev X) i j :=
  rfl

theorem revF_add (f g : K4 → Matrix (Fin 4) (Fin 4) A) :
    revF (f+g) = revF f + revF g :=
  funext fun _ => Matrix.ext fun _ _ => smul_add ..

theorem revF_smul {R : Type*} [SMul R A] [SMulCommClass K R A]
    (c : R) (f : K4 → Matrix (Fin 4) (Fin 4) A) :
    revF (c • f) = c • revF f := by
  ext X i j
  simp only [revF_apply, Pi.smul_apply, Matrix.smul_apply]
  exact smul_comm ..

theorem revF_zero : revF (0 : K4 → Matrix (Fin 4) (Fin 4) A) = 0 :=
  funext fun _ => Matrix.ext fun _ _ => smul_zero _

theorem revF_sub (f g : K4 → Matrix (Fin 4) (Fin 4) A) :
    revF (f-g) = revF f - revF g :=
  funext fun _ => Matrix.ext fun _ _ => smul_sub ..

theorem revF_neg (f : K4 → Matrix (Fin 4) (Fin 4) A) :
    revF (-f) = -revF f :=
  funext fun _ => Matrix.ext fun _ _ => smul_neg ..

theorem SymF.revF (hf : SymF f) : SymF (revF f) :=
  iff.mpr fun X i j => by
    rw [revF_apply, revF_apply, hf.apply _ i j, mul_comm]

theorem Pinned.revF {a} (hf : Pinned a f) : Pinned a (revF f) :=
  ⟨hf.sym.revF, fun _ _ => by rw [revF_apply, hf.row, smul_zero]⟩

theorem Still.revF (hf : Still f) : Still (revF f) :=
  .matrix fun i j => ((hf.pre_rev).entry i j).post ((_ : K) • ·)

theorem Short.revF (hf : Short f) : Short (revF f) :=
  .matrix fun i j => ((hf.pre_rev).entry i j).smul_right _

theorem Flo.revF [SMul KC A] [SMulCommClass KC K A] (hf : Flo l f) :
    Flo (-l) (revF f) :=
  .matrix fun i j => ((hf.pre_rev).entry i j).const_smul (_ : K)

variable [Prices A] [Arcs A] [Cart A] [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem Reg.revF (hf : Reg f) : Reg (revF f) :=
  .matrix fun i j => ((hf.pre_rev).entry i j).const_smul (_ : K)

theorem Profile.revF [SMul KC A] [SMulCommClass KC K A]
    (hf : Profile l f) : Profile (-l) (revF f) :=
  ⟨hf.reg.revF, hf.short.revF, hf.flo.revF⟩

end

theorem bar_revF (f : MF) : bar (revF f) = revF (bar f) := by
  ext X i j : 2
  rw [bar_apply, revF_apply, revF_apply, bar_apply,
    KC.smul_def, KC.smul_def, map_mul, KC.conj_ofK]

theorem revF_keepOff (a) (f : MF) :
    revF (keepOff a f) = keepOff a (revF f) := by
  ext X i j : 2
  rw [revF_apply, keepOff_apply, keepOff_apply]
  split
  · rw [smul_zero]
  · rfl

/-! ## `penF` -/

section
variable [AddCommGroup A] [Module K A]
         (d : K) {f g : K4 → Matrix (Fin 4) (Fin 4) A}

theorem penF_apply (f : K4 → Matrix (Fin 4) (Fin 4) A) (X i j) :
    penF d f X i j = (dilWeight d i * dilWeight d j / d^2) • f (dil d X) i j :=
  rfl

theorem penF_add (f g : K4 → Matrix (Fin 4) (Fin 4) A) :
    penF d (f+g) = penF d f + penF d g :=
  funext fun _ => Matrix.ext fun _ _ => smul_add ..

theorem penF_smul {R : Type*} [SMul R A] [SMulCommClass K R A]
    (c : R) (f : K4 → Matrix (Fin 4) (Fin 4) A) :
    penF d (c • f) = c • penF d f := by
  ext X i j
  simp only [penF_apply, Pi.smul_apply, Matrix.smul_apply]
  exact smul_comm ..

theorem penF_zero : penF d (0 : K4 → Matrix (Fin 4) (Fin 4) A) = 0 :=
  funext fun _ => Matrix.ext fun _ _ => smul_zero _

theorem penF_sub (f g : K4 → Matrix (Fin 4) (Fin 4) A) :
    penF d (f-g) = penF d f - penF d g :=
  funext fun _ => Matrix.ext fun _ _ => smul_sub ..

theorem penF_neg (f : K4 → Matrix (Fin 4) (Fin 4) A) :
    penF d (-f) = -penF d f :=
  funext fun _ => Matrix.ext fun _ _ => smul_neg ..

theorem SymF.penF (hf : SymF f) : SymF (penF d f) :=
  iff.mpr fun X i j => by
    rw [penF_apply, penF_apply, hf.apply _ i j, mul_comm]

theorem Pinned.penF {a} (hf : Pinned a f) : Pinned a (penF d f) :=
  ⟨hf.sym.penF d, fun _ _ => by rw [penF_apply, hf.row, smul_zero]⟩

theorem Still.penF (hf : Still f) : Still (penF d f) :=
  .matrix fun i j => ((hf.pre_dil d).entry i j).post ((_ : K) • ·)

theorem Short.penF {d : K} (hd : d ≠ 0) (hf : Short f) : Short (penF d f) :=
  .matrix fun i j => ((hf.pre_dil hd).entry i j).smul_right _

theorem Flo.penF [SMul KC A] [SMulCommClass KC K A] (hf : Flo l f) :
    Flo (l.pen d) (penF d f) :=
  .matrix fun i j => ((hf.pre_dil d).entry i j).const_smul (_ : K)

variable [Prices A] [Arcs A] [Cart A] [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem Reg.penF (hf : Reg f) : Reg (penF d f) :=
  .matrix fun i j => ((hf.pre_dil d).entry i j).const_smul (_ : K)

theorem Profile.penF [SMul KC A] [SMulCommClass KC K A]
    {d : K} (hd : d ≠ 0) (hf : Profile l f) : Profile (l.pen d) (penF d f) :=
  ⟨hf.reg.penF d, hf.short.penF hd, hf.flo.penF d⟩

end

theorem bar_penF (d) (f : MF) : bar (penF d f) = penF d (bar f) := by
  ext X i j : 2
  rw [bar_apply, penF_apply, penF_apply, bar_apply,
    KC.smul_def, KC.smul_def, map_mul, KC.conj_ofK]

theorem penF_keepOff (d) (a) (f : MF) :
    penF d (keepOff a f) = keepOff a (penF d f) := by
  ext X i j : 2
  rw [penF_apply, keepOff_apply, keepOff_apply]
  split
  · rw [smul_zero]
  · rfl

/-! ## `penDen` -/

section
variable [AddCommGroup A] [Module K A]
         (d : K) {f g : K4 → Matrix (Fin 4) (Fin 4) A}

theorem penDen_apply (f : K4 → Matrix (Fin 4) (Fin 4) A) (X i j) :
    penDen d f X i j = (d^4 / (dilWeight d i * dilWeight d j)) • f (dil d X) i j :=
  rfl

theorem penDen_add (f g : K4 → Matrix (Fin 4) (Fin 4) A) :
    penDen d (f+g) = penDen d f + penDen d g :=
  funext fun _ => Matrix.ext fun _ _ => smul_add ..

theorem penDen_smul {R : Type*} [SMul R A] [SMulCommClass K R A]
    (c : R) (f : K4 → Matrix (Fin 4) (Fin 4) A) :
    penDen d (c • f) = c • penDen d f := by
  ext X i j
  simp only [penDen_apply, Pi.smul_apply, Matrix.smul_apply]
  exact smul_comm ..

theorem penDen_zero : penDen d (0 : K4 → Matrix (Fin 4) (Fin 4) A) = 0 :=
  funext fun _ => Matrix.ext fun _ _ => smul_zero _

theorem penDen_sub (f g : K4 → Matrix (Fin 4) (Fin 4) A) :
    penDen d (f-g) = penDen d f - penDen d g :=
  funext fun _ => Matrix.ext fun _ _ => smul_sub ..

theorem penDen_neg (f : K4 → Matrix (Fin 4) (Fin 4) A) :
    penDen d (-f) = -penDen d f :=
  funext fun _ => Matrix.ext fun _ _ => smul_neg ..

theorem SymF.penDen (hf : SymF f) : SymF (penDen d f) :=
  iff.mpr fun X i j => by
    rw [penDen_apply, penDen_apply, hf.apply _ i j, mul_comm]

theorem Pinned.penDen {a} (hf : Pinned a f) : Pinned a (penDen d f) :=
  ⟨hf.sym.penDen d, fun _ _ => by rw [penDen_apply, hf.row, smul_zero]⟩

theorem Still.penDen (hf : Still f) : Still (penDen d f) :=
  .matrix fun i j => ((hf.pre_dil d).entry i j).post ((_ : K) • ·)

theorem Short.penDen {d : K} (hd : d ≠ 0) (hf : Short f) : Short (penDen d f) :=
  .matrix fun i j => ((hf.pre_dil hd).entry i j).smul_right _

theorem Flo.penDen [SMul KC A] [SMulCommClass KC K A] (hf : Flo l f) :
    Flo (l.pen d) (penDen d f) :=
  .matrix fun i j => ((hf.pre_dil d).entry i j).const_smul (_ : K)

variable [Prices A] [Arcs A] [Cart A] [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem Reg.penDen (hf : Reg f) : Reg (penDen d f) :=
  .matrix fun i j => ((hf.pre_dil d).entry i j).const_smul (_ : K)

theorem Profile.penDen [SMul KC A] [SMulCommClass KC K A]
    {d : K} (hd : d ≠ 0) (hf : Profile l f) : Profile (l.pen d) (penDen d f) :=
  ⟨hf.reg.penDen d, hf.short.penDen hd, hf.flo.penDen d⟩

end

theorem bar_penDen (d) (f : MF) : bar (penDen d f) = penDen d (bar f) := by
  ext X i j : 2
  rw [bar_apply, penDen_apply, penDen_apply, bar_apply,
    KC.smul_def, KC.smul_def, map_mul, KC.conj_ofK]

theorem penDen_keepOff (d) (a) (f : MF) :
    penDen d (keepOff a f) = keepOff a (penDen d f) := by
  ext X i j : 2
  rw [penDen_apply, keepOff_apply, keepOff_apply]
  split
  · rw [smul_zero]
  · rfl

/-! ## Composition -/

section
variable [AddCommGroup A] [Module K A] (f : K4 → Matrix (Fin 4) (Fin 4) A)

private theorem rev_weight_prod (i j) :
    (revWeight i * revWeight j) * (revWeight i * revWeight j) = 1 := by
  rw [mul_mul_mul_comm, revWeight_self, revWeight_self, mul_one]

theorem revF_revF : revF (revF f) = f := by
  ext X i j
  rw [revF_apply, revF_apply, rev_rev, smul_smul, rev_weight_prod, one_smul]

theorem revF_penF (d) : revF (penF d f) = penF d (revF f) := by
  ext X i j
  rw [revF_apply, penF_apply, penF_apply, revF_apply, rev_dil, smul_comm]

theorem revF_penDen (d) : revF (penDen d f) = penDen d (revF f) := by
  ext X i j
  rw [revF_apply, penDen_apply, penDen_apply, revF_apply, rev_dil, smul_comm]

theorem penF_one : penF 1 f = f := by
  ext X i j
  simp only [penF_apply, dil_one, dilWeight_one, mul_one, one_pow, div_one, one_smul]

theorem penF_mul (a b) : penF (a*b) f = penF b (penF a f) := by
  ext X i j
  rw [penF_apply, penF_apply, penF_apply, dil_mul, dilWeight_mul, dilWeight_mul, smul_smul]
  congr 1
  rw [mul_pow, mul_mul_mul_comm (dilWeight a i), mul_comm (_ / _), div_mul_div_comm]

theorem penDen_one : penDen 1 f = f := by
  ext X i j
  simp only [penDen_apply, dil_one, dilWeight_one, mul_one, one_pow, div_one, one_smul]

theorem penDen_mul (a b) : penDen (a*b) f = penDen b (penDen a f) := by
  ext X i j
  rw [penDen_apply, penDen_apply, penDen_apply, dil_mul, dilWeight_mul, dilWeight_mul, smul_smul]
  congr 1
  rw [mul_pow, mul_mul_mul_comm (dilWeight a i), mul_comm (_ / _), div_mul_div_comm]

variable [Prices A] [PriceSMul K A]

theorem price_revF {p} (hf : Price p f) : Price p (revF f) := by
  refine price_pi_iff.mpr fun X => price_matrix_iff.mpr fun i j => ?_
  rw [revF_apply, ← zero_add p, ← zero_add (0:ℝ)]
  exact ((price_revWeight i).mul (price_revWeight j)).smul ((hf.apply _).entry i j)

theorem price_revF_iff {p} : Price p (revF f) ↔ Price p f :=
  ⟨fun h => revF_revF f ▸ price_revF _ h, price_revF f⟩

end

theorem Frame.revF_modulate (f : Frame) (δ) (u : MF) :
    revF (f.modulate δ u) = f.modulate (-δ) (revF u) := by
  ext X i j : 2
  rw [revF_apply, modulate, modulate, t_rev, neg_mul, mul_neg, Matrix.smul_apply,
    Matrix.smul_apply, revF_apply, smul_comm]

theorem Rest.pen_g (G : Rest) (d) : (G.pen d).g = penF d G.g := rfl

theorem Rest.pen_one (G : Rest) : G.pen 1 = G :=
  Rest.ext (by simp [pen]) (penF_one _)

theorem Rest.pen_mul (G : Rest) (a b) : G.pen (a*b) = (G.pen a).pen b :=
  Rest.ext (by simp only [pen]; ring) (penF_mul ..)

theorem Rest.Reversible.pen {G : Rest} (h : G.Reversible) (d) : (G.pen d).Reversible := by
  rw [Reversible, pen_g, revF_penF, h]

/-! ## Pairing laws -/

theorem pair_revF (f g : MF) (X) :
    EE.pair (revF f X) (revF g X) = EE.pair (f (rev X)) (g (rev X)) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [revF_apply, revF_apply, smul_mul_smul_comm, rev_weight_prod, one_smul]

theorem pair_pen (f g : MF) {d} (hd : d ≠ 0) (X) :
    EE.pair (penDen d f X) (penF d g X) = d^2 • EE.pair (f (dil d X)) (g (dil d X)) := by
  simp only [EE.pair, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [penDen_apply, penF_apply, smul_mul_smul_comm]
  congr 1
  rw [div_mul_div_cancel₀ (mul_ne_zero (dilWeight_ne_zero hd i) (dilWeight_ne_zero hd j))]
  rw [div_eq_iff (pow_ne_zero _ hd), ← pow_add]

variable [IntegrationTheory]
variable {f g : MF}

section
variable [GenericTheory]

theorem couple_revF (h : Profile 0 (fun X => EE.pair (f X) (g X))) :
    couple (revF f) (revF g) = couple f g := by
  simp only [couple, pair_revF]
  exact pave_rev (f := fun X => EE.pair (f X) (g X)) h.reg.lifts h.short h.flo.still

theorem listen_revF (hf : Profile l f) (hg : Profile l g) :
    listen (revF f) (revF g) = listen f g := by
  rw [listen, listen, bar_revF]
  exact couple_revF (neg_add_cancel l ▸ hf.bar.eePair hg)

end

theorem couple_pen {d} (hd : d ≠ 0)
    (hl : Lifts (fun X => EE.pair (f X) (g X)))
    (hs : Short (fun X => EE.pair (f X) (g X))) :
    couple (penDen d f) (penF d g) = |d| • couple f g := by
  simp only [couple, pair_pen _ _ hd, pave_smul]
  rw [← sq_abs d, sq, mul_smul, pave_dil hl hs hd]

theorem listen_pen {d} (hd : d ≠ 0) (hf : Profile l f) (hg : Profile l g) :
    listen (penDen d f) (penF d g) = |d| • listen f g := by
  rw [listen, listen, bar_penDen]
  have h := hf.bar.eePair hg
  exact couple_pen hd h.reg.lifts h.short

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
