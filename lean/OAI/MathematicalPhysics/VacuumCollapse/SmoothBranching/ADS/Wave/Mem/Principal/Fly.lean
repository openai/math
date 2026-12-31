module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Cue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Pair

/-!
# Chamber operator algebra

* Reversals of angular profiles; receiving across a ruling.
* Pairing identities for `massOp`, camp base wall equations.

Reflecting proof (ADS §hcell).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]

variable [ModeTheory] [LinChangeTheory] [FourierTheory]
variable {T : Troupe}

variable {k : Fin 2} {s : K} {u v u' v' : Orbital}

/-- Reversal in one transverse direction with sign `s`. -/
def Wing (k : Fin 2) (s : K) (u v : Orbital) := v = s • mirror k u

namespace Wing

theorem eq (h : Wing k s u v) : v = s • mirror k u := h

theorem iff_mirror : Wing k s u v ↔ mirror k v = s • u := by
  constructor
  · rintro rfl; rw [mirror_smul,mirror_mirror]
  · intro h; unfold Wing; rw [←mirror_smul,←h,mirror_mirror]

theorem symm (h : Wing k s u v) (e : s^2 = 1) : Wing k s v u := by
  rw [Wing,iff_mirror.mp h,smul_smul,←sq,e,one_smul]

theorem zero : Wing k s 0 0 := by simp [Wing]

theorem add (h : Wing k s u v) (h' : Wing k s u' v') :
    Wing k s (u+u') (v+v') := by rw [Wing,h.eq,h'.eq,mirror_add,smul_add]

theorem sub (h : Wing k s u v) (h' : Wing k s u' v') :
    Wing k s (u-u') (v-v') := by rw [Wing,h.eq,h'.eq,mirror_sub,smul_sub]

theorem smul (h : Wing k s u v) (c : K) : Wing k s (c • u) (c • v) := by
  rw [Wing,h.eq,mirror_smul,smul_comm]

theorem csmul (h : Wing k s u v) (c : KC) : Wing k s (c • u) (c • v) := by
  rw [Wing,h.eq,mirror_csmul,smul_comm]

theorem sum {I : Type} {S : Finset I} {f g : I → Orbital}
    (h : ∀ i ∈ S, Wing k s (f i) (g i)) :
    Wing k s (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  rw [Wing, mirror_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl h

theorem kip (h : Wing k s u v) (h' : Wing k s u' v') (e : s^2 = 1)
    (hu : SoftZ u) (hu' : SoftZ u') :
    kip2 v v' = kip2 u u' := by
  rw [h.eq,h'.eq,kip2_real_left,kip2_real_right,smul_smul,←sq,e,one_smul,kip2_mirror _ hu hu']

theorem alongside (h : Wing k s u v) (h' : Wing k s u' v') (e : s^2 = 1)
    (hu : SoftZ u) (hu' : SoftZ u') :
    Wing k s (alongside u u') (alongside v v') := by
  rw [Mem.alongside, Mem.alongside,h.kip h' e hu hu']
  exact h.csmul _

theorem across (h : Wing k s u v) (h' : Wing k s u' v') (e : s^2 = 1)
    (hu : SoftZ u) (hu' : SoftZ u') :
    Wing k s (across u u') (across v v') := h'.sub (h.alongside h' e hu hu')

theorem dial (h : Wing 1 s u v) (hu : SoftZ u) (T : Troupe) (i d ψ j) :
    Wing 1 s (T.dial i d ψ j u) (T.dial i d (ψ+K.pi) j v) := by
  unfold Wing Troupe.dial
  rw [h.eq,pinLead_smul _ _ _ _ _ (soft_mirror _ hu),pinLead_half _ _ _ _ _ hu]

theorem press (h : Wing 1 s u v) (hu : SoftZ u) (T : Troupe) (i d ψ g) :
    Wing 1 s (T.press i d ψ g u) (T.press i d (ψ+K.pi) g v) :=
  sum fun _ _ => (h.dial hu T ..).smul _

theorem centered {i : Species} (k) (h : Centered i u) : Wing k (i.axisParity k) u u :=
  iff_mirror.mpr (h.mirror_eq k)

theorem flip_iff : Wing 1 s u v ↔ ∀ y, v (yflip y) = s • u y := by
  rw [iff_mirror,funext_iff]
  simp only [mirror_apply,axis1,yflip,Pi.smul_apply]

theorem soft (h : Wing k s u v) (hu : SoftZ u) : SoftZ v := by
  rw [h.eq]; exact (soft_mirror _ hu).const_smul s

end Wing

theorem mirror_send (k) (d σ) {a} {b : K → K} (m) {w z : K → Orbital} (ψ)
    (ha : a ≠ 0) (hb : ∀ φ, b φ ≠ 0) (hw : ∀ φ, SoftZ (w φ))
    (hz : ∀ φ, SoftZ (z φ)) (hu : SoftZ u) :
    send d σ a b m (fun φ => mirror k (w φ)) (fun φ => mirror k (z φ)) ψ (mirror k u) =
      mirror k (send d σ a b m w z ψ u) := by
  funext y
  rw [mirror_apply]
  refine integralZ_congr fun t _ => ?_
  simp only [chip,Pi.smul_apply]
  exact congrArg (_ • ·) (congrFun (logTrapβ_orth (hw _) (hz _) hu ha (hb _)
    (orth_axis k) d _) y)

/-- Shifted sending with mirrored sources. -/
theorem Wing.send (h : Wing k s u v)
    (d σ) {a} {b b' m m' : K → K} {w w' z z' : K → Orbital} (ψ) {x t : K}
    (ha : a ≠ 0) (hb : ∀ φ, b φ ≠ 0) (hw : ∀ φ, SoftZ (w φ))
    (hz : ∀ φ, SoftZ (z φ)) (hu : SoftZ u)
    (fb : ∀ φ, b' (φ+x) = b φ)
    (fm : ∀ φ, m' (φ+x) = m φ)
    (fw : ∀ φ, Wing k t (w φ) (w' (φ+x)))
    (fz : ∀ φ, Wing k t (z φ) (z' (φ+x))) (ht : t^2 = 1) :
    Wing k s (send d σ a b m w z ψ u) (send d σ a b' m' w' z' (ψ+x) v) := by
  rw [Wing,←send_shift,h.eq,send_uscale,
    ←mirror_send k d σ m ψ ha hb hw hz hu,funext fb,funext fm]
  rw [show (fun φ => w' (φ+x)) = t • (fun φ => mirror k (w φ)) from funext fw,
    show (fun φ => z' (φ+x)) = t • (fun φ => mirror k (z φ)) from funext fz,
    send_wscale,send_vscale,smul_smul t,←sq,ht,one_smul]

def Returns (m : Chirps) := ∀ j : Fin 2, ∀ ψ, m j.rev (ψ+K.pi) = m j ψ
def Wings (s : K) (w : Sheets) :=
  ∀ j : Fin 2, ∀ ψ, Wing 1 s (w j ψ) (w j.rev (ψ+K.pi))

theorem wings_of_reg {p e} {w : Sheets} (h : Sheets.Reg p e s w) : Wings s w :=
  fun j ψ => Wing.flip_iff.mpr (h.flip j ψ)

theorem Troupe.parity (T : Troupe) (i) : (T.role i).parity^2 = 1 := by
  rw [sq]; exact (T.role i).axisParity_mul 1

theorem Wing.mass (h : Wing k s u v)
    {S : Finset Clr} (d) {b b' m m' : Chorus} {w w' z z' : Swarm} (l : T.Line) {a} (ψ)
    {x : K} (e : Fin 2 ≃ Fin 2)
    (ha : a ≠ 0) (hu : SoftZ u)
    (src : ∀ i ∈ S, ∀ j φ, b i j φ ≠ 0 ∧ SoftZ (w i j φ) ∧ SoftZ (z i j φ) ∧
      b' i (e j) (φ+x) = b i j φ ∧ m' i (e j) (φ+x) = m i j φ ∧
      Wing k ((T.role i).axisParity k) (w i j φ) (w' i (e j) (φ+x)) ∧
      Wing k ((T.role i).axisParity k) (z i j φ) (z' i (e j) (φ+x))) :
    Wing k s (T.massOp S d b m w z l a ψ u)
      (T.massOp S d b' m' w' z' l a (ψ+x) v) := by
  refine .sum fun i hi => ?_
  nth_rw 2 [←Equiv.sum_comp e]
  refine .sum fun j _ => ?_
  have g := src i (Finset.mem_filter.mp hi).1 j
  exact h.send d _ ψ ha (fun _ => (g _).1) (fun _ => (g _).2.1) (fun _ => (g _).2.2.1) hu
    (fun _ => (g _).2.2.2.1) (fun _ => (g _).2.2.2.2.1)
    (fun _ => (g _).2.2.2.2.2.1) (fun _ => (g _).2.2.2.2.2.2)
    (by rw [sq,Species.axisParity_mul])

theorem Wing.mass_half (h : Wing 1 s u v)
    {S : Finset Clr} (d) {b m : Chorus} {w z : Swarm} (l : T.Line) {a} (ψ)
    (ha : a ≠ 0) (hu : SoftZ u)
    (src : ∀ i ∈ S, Returns (b i) ∧ Returns (m i) ∧
      Wings (T.role i).parity (w i) ∧ Wings (T.role i).parity (z i) ∧
      ∀ j φ, b i j φ ≠ 0 ∧ SoftZ (w i j φ) ∧ SoftZ (z i j φ)) :
    Wing 1 s (T.massOp S d b m w z l a ψ u)
      (T.massOp S d b m w z l a (ψ+K.pi) v) := by
  refine h.mass d l ψ Fin.revPerm ha hu fun i hi j φ => ?_
  obtain ⟨h1,h2,h3,h4,h5⟩ := src i hi
  obtain ⟨g,r,t⟩ := h5 j φ
  exact ⟨g,r,t,h1 j φ,h2 j φ,h3 j φ,h4 j φ⟩

namespace Returns
variable {m n : Chirps}

theorem zero : Returns 0 := fun _ _ => rfl

theorem map (h : Returns m) (F : K → K) : Returns (fun j φ => F (m j φ)) :=
  fun j φ => congrArg F (h j φ)

theorem bin (h : Returns m) (g : Returns n) (F : K → K → K) :
    Returns (fun j φ => F (m j φ) (n j φ)) :=
  fun j φ => by beta_reduce; rw [h j φ,g j φ]

theorem add (h : Returns m) (g : Returns n) : Returns (m+n) := h.bin g (·+·)
theorem sub (h : Returns m) (g : Returns n) : Returns (m-n) := h.bin g (·-·)

theorem total (h : Returns m) (φ) : (∑ j, m j (φ+K.pi)) = ∑ j, m j φ := by
  rw [←Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun j _ => h j φ

theorem pair (h : Returns m) (φ) :
    halfPair (fun j => m j (φ+K.pi)) = halfPair (fun j => m j φ) := by
  have g := h.total φ
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at g
  rw [halfPair_k,halfPair_k,g]

theorem mean (h : Returns m) (hp : PeriodicAngle (m 1)) (hl : Lifts (m 1)) :
    integralZ circleZ (m 0) = integralZ circleZ (m 1) := by
  rw [←circleZ_translate K.pi hp hl]
  exact integralZ_congr fun φ _ => (h 0 φ).symm

theorem nc (h : Returns m) (hp : ∀ j, PeriodicAngle (m j)) (hl : ∀ j, Lifts (m j)) :
    Returns (fun j => nc (m j)) := by
  intro j φ
  refine (congrFun (nc_shift (hp j.rev) (hl _) K.pi).symm φ).trans ?_
  rw [funext (h j)]

theorem classic (h : Returns m) (hp : ∀ j, PeriodicAngle (m j)) (hl : ∀ j, Lifts (m j))
    (p : Camp T) (l r) : Returns (fun j => p.classic l r (m j)) := by
  intro j φ
  refine (congrFun (p.classic_shift _ _ (hp j.rev) (hl _) K.pi).symm φ).trans ?_
  rw [funext (h j)]

end Returns

theorem Camp.chorus_half (p : Camp T) {S} {m}
    (h : ∀ i ∈ S, Returns (m i) ∧ (∀ j, PeriodicAngle (m i j)) ∧ ∀ j, Lifts (m i j))
    (l ψ) : p.chorus S m l (ψ+K.pi) = p.chorus S m l ψ := by
  refine Finset.sum_congr rfl fun i hi => ?_
  exact ((h i hi).1.classic (h i hi).2.1 (h i hi).2.2 p _ _).total ψ

theorem Troupe.blend_half {m : Chorus} (h : ∀ i, T.Play i → Returns (m i)) (w ψ) :
    T.blend w m (ψ+K.pi) = T.blend w m ψ := by
  exact Finset.sum_congr rfl fun i hi => by rw [(h i ((T.mem_plays i).mp hi)).pair]

namespace Wings
variable {f g : Sheets} {s : K}

theorem zero : Wings s 0 := fun _ _ => .zero

theorem add (h : Wings s f) (h' : Wings s g) : Wings s (f+g) :=
  fun _ _ => (h _ _).add (h' _ _)

theorem sub (h : Wings s f) (h' : Wings s g) : Wings s (f-g) :=
  fun _ _ => (h _ _).sub (h' _ _)

theorem smul (h : Wings s f) {m} (hm : Returns m) :
    Wings s (fun j ψ => m j ψ • f j ψ) := by
  intro j ψ; beta_reduce
  rw [hm]; exact (h _ _).smul _

end Wings

/-! ## Operator algebra -/

namespace Troupe
variable (T)
section
variable (S : Finset Clr) (d : List TrapD) (b m m' : Chorus) (w w' v v' : Swarm)
  (l : T.Line) (a ψ : K) (u u' : Orbital)

theorem mass_add_m :
    T.massOp S d b (m+m') w v l a ψ u =
      T.massOp S d b m w v l a ψ u + T.massOp S d b m' w v l a ψ u := by
  simp only [massOp,Pi.add_apply,send_madd,Finset.sum_add_distrib]

theorem mass_smul_m (c : K) :
    T.massOp S d b (c • m) w v l a ψ u = c • T.massOp S d b m w v l a ψ u := by
  simp only [massOp,Pi.smul_apply,send_mscale,Finset.smul_sum]

theorem mass_sub_m :
    T.massOp S d b (m-m') w v l a ψ u =
      T.massOp S d b m w v l a ψ u - T.massOp S d b m' w v l a ψ u :=
  eq_sub_iff_add_eq.mpr (by rw [←mass_add_m,sub_add_cancel])

theorem mass_zero_m : T.massOp S d b 0 w v l a ψ u = 0 := by
  nth_rw 1 [←sub_self (0 : Chorus)]
  rw [mass_sub_m,sub_self]

theorem mass_add_w :
    T.massOp S d b m (w+w') v l a ψ u =
      T.massOp S d b m w v l a ψ u + T.massOp S d b m w' v l a ψ u := by
  simp only [massOp,Pi.add_apply,send_wadd,Finset.sum_add_distrib]

theorem mass_smul_w (c : K) :
    T.massOp S d b m (c • w) v l a ψ u = c • T.massOp S d b m w v l a ψ u := by
  simp only [massOp,Pi.smul_apply,send_wscale,Finset.smul_sum]

theorem mass_sub_w :
    T.massOp S d b m (w-w') v l a ψ u =
      T.massOp S d b m w v l a ψ u - T.massOp S d b m w' v l a ψ u :=
  eq_sub_iff_add_eq.mpr (by rw [←mass_add_w,sub_add_cancel])

theorem mass_zero_w : T.massOp S d b m 0 v l a ψ u = 0 := by
  nth_rw 1 [←sub_self (0 : Swarm)]
  rw [mass_sub_w,sub_self]

theorem mass_add_v :
    T.massOp S d b m w (v+v') l a ψ u =
      T.massOp S d b m w v l a ψ u + T.massOp S d b m w v' l a ψ u := by
  simp only [massOp,Pi.add_apply,send_vadd,Finset.sum_add_distrib]

theorem mass_smul_v (c : K) :
    T.massOp S d b m w (c • v) l a ψ u = c • T.massOp S d b m w v l a ψ u := by
  simp only [massOp,Pi.smul_apply,send_vscale,Finset.smul_sum]

theorem mass_sub_v :
    T.massOp S d b m w (v-v') l a ψ u =
      T.massOp S d b m w v l a ψ u - T.massOp S d b m w v' l a ψ u :=
  eq_sub_iff_add_eq.mpr (by rw [←mass_add_v,sub_add_cancel])

theorem mass_zero_v : T.massOp S d b m w 0 l a ψ u = 0 := by
  nth_rw 1 [←sub_self (0 : Swarm)]
  rw [mass_sub_v,sub_self]

theorem mass_add_u :
    T.massOp S d b m w v l a ψ (u+u') =
      T.massOp S d b m w v l a ψ u + T.massOp S d b m w v l a ψ u' := by
  simp only [massOp,send_uadd,Finset.sum_add_distrib]

theorem mass_smul_u (c : K) :
    T.massOp S d b m w v l a ψ (c • u) = c • T.massOp S d b m w v l a ψ u := by
  simp only [massOp,send_uscale,Finset.smul_sum]

theorem mass_sub_u :
    T.massOp S d b m w v l a ψ (u-u') =
      T.massOp S d b m w v l a ψ u - T.massOp S d b m w v l a ψ u' :=
  eq_sub_iff_add_eq.mpr (by rw [←mass_add_u,sub_add_cancel])

theorem mass_zero_u : T.massOp S d b m w v l a ψ 0 = 0 := by
  nth_rw 1 [←sub_self (0 : Orbital)]
  rw [mass_sub_u,sub_self]

theorem mass_congr {b b' m m' : Chorus} {w w' v v' : Swarm}
    (h : ∀ i ∈ S, T.line i = T.opp l →
      b i = b' i ∧ m i = m' i ∧ w i = w' i ∧ v i = v' i) :
    T.massOp S d b m w v l a ψ u = T.massOp S d b' m' w' v' l a ψ u := by
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨yi,e⟩ := Finset.mem_filter.mp hi
  obtain ⟨r1,r2,r3,r4⟩ := h i yi e
  rw [r1,r2,r3,r4]

theorem mass_shift (x) :
    T.massOp S d
      (fun i j φ => b i j (φ+x))
      (fun i j φ => m i j (φ+x))
      (fun i j φ => w i j (φ+x))
      (fun i j φ => v i j (φ+x)) l a ψ u =
    T.massOp S d b m w v l a (ψ+x) u := by
  simp only [massOp,send_shift]

theorem mass_hel (e : Fin 2 ≃ Fin 2) :
    T.massOp S d (fun i j => b i (e j)) (fun i j => m i (e j))
      (fun i j => w i (e j)) (fun i j => v i (e j)) l a ψ u =
    T.massOp S d b m w v l a ψ u :=
  Finset.sum_congr rfl fun _ _ => by nth_rw 2 [←Equiv.sum_comp e]

end

theorem press_zero (i d ψ) (v) : T.press i d ψ 0 v = 0 := by simp [press]

theorem press_add (i d ψ g g' v) :
    T.press i d ψ (g+g') v = T.press i d ψ g v + T.press i d ψ g' v := by
  simp [press,add_smul,Finset.sum_add_distrib]

theorem press_smul (i d ψ g v) (c : K) :
    T.press i d ψ (c • g) v = c • T.press i d ψ g v := by
  simp [press,mul_smul,Finset.smul_sum]

theorem opposite_sign (l) : T.sign (T.opp l) = -T.sign l := by
  rcases l with ⟨_,_ | _⟩
  · rfl
  · exact (neg_neg _).symm

theorem side_opp (l : T.Line) {x : Species} (h : x.side ≠ l.2) :
    (l.1,x.side) = T.opp l := by
  rw [show x.side = !l.2 by revert h; cases x.side <;> cases l.2 <;> simp]; rfl

theorem sum_opp (l : T.Line) {A : Type} [AddCommMonoid A] (f : Clr → A) :
    (∑ i ∈ T.live with T.line i = T.opp l, f i) =
      ∑ x ∈ active T.primary with x.side ≠ l.2, f (T.cast l.1 x) := by
  rw [T.sum_line]
  have hz : ∀ x : Species, (x.side = (T.opp l).2) = (x.side ≠ l.2) := by
    intro x
    change (_ = !l.2) = _
    cases x.side <;> cases l.2 <;> simp
  simp only [hz]; rfl

def actors (c : T.C) (w : Swarm) (j : Fin 2) : States :=
  fun x => w (T.cast c x) j

end Troupe

namespace Camp.Standard
variable {p : Camp T} (a : p.Standard)
include a

theorem send_opp (l : T.Line) {x : Species} (hx : x ∈ active T.primary) (e : x.side ≠ l.2)
    (d w v ψ u) :
    send [] (T.sign l) d (p.width (T.cast l.1 x)) (p.m (T.cast l.1 x)) w v ψ u =
      (p.share (T.opp l)/2) • (p.pair l.1).fromOne x w v d ψ u := by
  have g : T.sign l = -x.σ := by
    rw [←T.sign_eq l.1,T.side_opp l e,T.opposite_sign,neg_neg]
  have z : p.m (T.cast l.1 x) = (p.share (T.opp l)/2) • (p.pair l.1).m x := by
    funext φ; rw [a.m_cast _ hx,T.side_opp l e]; rfl
  rw [a.width_cast _ (T.lo hx),z,g,send_mscale]
  rfl

theorem mass_potential (w v : Swarm) (l : T.Line) (d ψ u) :
    T.massOp T.live [] p.ww p.mm w v l d ψ u =
      (p.share (T.opp l)/2) • ∑ j,
        (p.pair l.1).potential T.primary (T.actors l.1 w j) (T.actors l.1 v j) l.2 d ψ u := by
  rw [Troupe.massOp,T.sum_opp,Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pairing.potential,Finset.smul_sum]
  exact Finset.sum_congr rfl fun x hx =>
    a.send_opp l (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 ..

theorem field (l : T.Line) (d ψ u) :
    p.field [] l d ψ u =
      p.share (T.opp l) •
        (p.pair l.1).potential T.primary (p.states l.1) (p.states l.1) l.2 d ψ u := by
  rw [Camp.field,a.mass_potential]
  have e (j) (x) (hx : x ∈ active T.primary) :
      T.actors l.1 p.uu j x = p.states l.1 x := p.u_cast _ (T.lo hx)
  rw [Fin.sum_univ_two,
      Pairing.potential_congr _ _ _ _ _ (e 0) (e 0),
      Pairing.potential_congr _ _ _ _ _ (e 1) (e 1),
      smul_add,←add_smul,add_halves]

theorem wall (i ψ u) :
    p.wall [] i ψ u =
      p.hop i • (p.pair (T.room i)).op T.primary (p.states (T.room i)) (T.role i) ψ u := by
  change p.field [] (T.line i) (p.width i ψ) ψ u = _
  rw [a.field,a.width_pair]; rfl

theorem cost (i ψ) :
    p.cost i ψ =
      p.hop i * (p.pair (T.room i)).cost T.primary (p.states (T.room i)) (T.role i) ψ := by
  rw [Camp.cost,Camp.expect,a.wall,kip2_real_right,KC.smul_re]; rfl

theorem diagonal (i ψ v) :
    p.diagonal i ψ v =
      p.hop i • (p.pair (T.room i)).diagonal
        T.primary (p.states (T.room i)) (T.role i) ψ v := by
  rw [Camp.diagonal,a.wall,a.cost,Pairing.diagonal,smul_sub,smul_smul]

variable {i : Clr}

theorem eigen (hi : T.Play i) (ψ) :
    p.wall [] i ψ (p.u i ψ) = p.cost i ψ • p.u i ψ := by
  rw [a.wall,a.cost,Camp.u,
    ((a.branch _).station _ hi.pres ψ).2,smul_smul]

theorem diagonal_zero (hi : T.Play i) (ψ) : p.diagonal i ψ (p.u i ψ) = 0 := by
  rw [Camp.diagonal,a.eigen hi,sub_self]

theorem clear (hi : T.Play i) : Clear 0 (p.u i) where
  lifts := ((a.branch (T.room i)).lifts _ hi.pres).mono (Set.subset_univ _)
  band _ _ := ((a.branch _).tame _ hi.pres _).band

theorem band (hi : T.Play i) (ψ) : Band 0 (p.u i ψ) :=
  (a.clear hi).band ψ trivial

theorem soft (hi : T.Play i) (ψ) : SoftZ (p.u i ψ) :=
  (a.band hi ψ).softZ

theorem wpos (hi : T.Play i) (ψ) : 0 < p.width i ψ :=
  div_pos (a.Rpos _) (a.Dpos hi ψ)

theorem width_lifts (hi : T.Play i) : Lifts (p.width i) :=
  (LiftsOn.const _).div (((LiftsOn.const _).mul (a.f_slow hi).lifts).sqrt)
    (fun ψ _ => (a.Dpos hi ψ).ne')

theorem pairing {q} (hq : 0 ≤ q) (hi : T.Play i) {k} (hk : T.Live k) (ψ) :
    Match 0 q (p.width i ψ) (p.width k) where
  hp := le_rfl
  hq := hq
  target := (a.wpos hi ψ).ne'
  source φ := (a.wpos hk.play φ).ne'
  width := a.width_lifts hk.play
  ratio φ := by
    kgrow [hq,a.width hi ψ,a.width hk.play φ,a.F_lo hi,a.F_live hk,
      a.Fpos hi,a.Fpos hk.play]

theorem wall_adj {q} (hq : 0 ≤ q) (hi : T.Play i)
    (hu : Band q u) (hv : Band q v) (d ψ) :
    kip2 v (p.wall d i ψ u) = kip2 (p.wall d i ψ v) u := by
  simp only [Camp.wall,onSlot,Troupe.massOp,kip2_sum_left,kip2_sum_right]
  refine Finset.sum_congr rfl fun k h => Finset.sum_congr rfl fun _ _ => ?_
  have hk := (T.mem_live _).mp (Finset.mem_filter.mp h).1
  exact (a.pairing hq hi hk ψ).adj (a.m_slow hk.play).lifts (a.clear hk.play)
    (a.clear hk.play) hu hv ψ

theorem diagonal_orth {q} (hq : 0 ≤ q) (hi : T.Play i)
    (hu : Band q u) (ψ) :
    kip2 (p.u i ψ) (p.diagonal i ψ u) = 0 := by
  rw [Camp.diagonal,kip2_sub_right,a.wall_adj hq hi hu ((a.band hi ψ).mono hq hq),a.eigen hi,
    kip2_real_left,kip2_real_right,sub_self]

theorem dial_ground (hi : T.Play i) (ψ d φ k) :
    kip2 (p.u i ψ) (T.dial i d φ k (p.u i ψ)) = 0 := by
  unfold Troupe.dial
  have hu := a.soft hi ψ
  apply (a.centered hi ψ).kip_zero hu (soft_pinLead _ _ _ _ _ hu) (j := pinAxis k)
  rw [mirror_pinLead _ _ _ _ _ _ hu,(a.centered hi ψ).mirror_eq,
    pinLead_smul _ _ _ _ _ hu]
  simp [axisSign]

theorem press_ground (hi : T.Play i) (ψ d φ g) :
    kip2 (p.u i ψ) (T.press i d φ g (p.u i ψ)) = 0 := by
  simp [Troupe.press,kip2_sum_right,kip2_real_right,a.dial_ground hi]

theorem glance_ground (hi : T.Play i) (ψ k) :
    kip2 (p.u i ψ) (p.pole i ψ k (p.u i ψ)) = 0 := a.dial_ground hi ..

theorem pole_pair (c ψ) : p.pole (T.pin c) ψ = (p.pair c).pin ψ := by
  have g := T.lo (narrow_active _)
  rw [Camp.pole,Troupe.dial,Camp.D,Troupe.pin,p.f_cast _ g,T.line_cast _ g,
    T.σ_role,T.room_cast _ g,T.role_cast _ g]
  simp only [Pairing.pin,Pairing.D,Troupe.scaleF,a.radius]; rfl

theorem wings (hi : T.Play i) : Wings (T.role i).parity (p.uu i) := by
  intro j ψ
  rw [uu,a.u_half hi]
  exact Wing.centered 1 (a.centered hi ψ)

end Camp.Standard

/-! ## Base asserts staticity or half-return -/

def Troupe.Free (T : Troupe) (x : K) := x = K.pi ∨ T.primary = true

theorem Troupe.pi (T : Troupe) : T.Free K.pi := .inl rfl

namespace Camp.Standard
variable {p : Camp T} (a : p.Standard) {x : K} (hx : T.Free x)
include a hx
variable {i : Clr}

theorem m_free (hi : T.Play i) (ψ) : p.m i (ψ+x) = p.m i ψ := by
  rcases hx with rfl|g
  · exact (a.m_slow hi).half ψ
  · rw [a.static_m g hi (ψ+x),a.static_m g hi ψ]

theorem f_free (hi : T.Play i) (ψ) : p.f i (ψ+x) = p.f i ψ := by
  rcases hx with rfl|g
  · exact (a.f_slow hi).half ψ
  · rw [a.static_f g hi (ψ+x),a.static_f g hi ψ]

theorem u_free (hi : T.Play i) (ψ) : p.u i (ψ+x) = p.u i ψ := by
  rcases hx with rfl|g
  · exact a.u_half hi ψ
  · rw [a.static_u g hi (ψ+x),a.static_u g hi ψ]

theorem rest_free (hi : T.Play i) (ψ) : p.rest i (ψ+x) = p.rest i ψ := by
  rcases hx with rfl|g
  · exact (a.rest_slow hi).half ψ
  · rw [a.static g hi (ψ+x),a.static g hi ψ]

theorem D_free (hi : T.Play i) (ψ) : p.D i (ψ+x) = p.D i ψ := by
  unfold Camp.D; rw [a.f_free hx hi]

theorem width_free (hi : T.Play i) (ψ) : p.width i (ψ+x) = p.width i ψ := by
  unfold Camp.width; rw [a.f_free hx hi]

theorem h_free (hi : T.Play i) (ψ) : p.h i (ψ+x) = p.h i ψ := by
  unfold Camp.h; rw [a.rest_free hx hi]

theorem relative_free (hi : T.Play i) (ψ) : p.relative i (ψ+x) = p.relative i ψ := by
  unfold Camp.relative; rw [a.rest_free hx hi]

theorem field_free (d l b ψ u) :
    p.field d l b (ψ+x) u = p.field d l b ψ u := by
  rw [Camp.field,←T.mass_shift]
  refine T.mass_congr _ _ _ _ _ _ fun k hk _ => ?_
  have g := ((T.mem_live _).mp hk).play
  exact ⟨funext fun _ => funext (a.width_free hx g),funext fun _ => funext (a.m_free hx g),
    funext fun _ => funext (a.u_free hx g),funext fun _ => funext (a.u_free hx g)⟩

theorem wall_free (hi : T.Play i) (d ψ) :
    p.wall d i (ψ+x) = p.wall d i ψ := by
  funext u
  change p.field _ _ (p.width i (ψ+x)) (ψ+x) u = _
  rw [a.field_free hx,a.width_free hx hi]; rfl

theorem expect_free (hi : T.Play i) (d ψ) :
    p.expect d i (ψ+x) = p.expect d i ψ := by
  unfold Camp.expect
  rw [a.wall_free hx hi,a.u_free hx hi]

theorem cost_free (hi : T.Play i) (ψ) : p.cost i (ψ+x) = p.cost i ψ := by
  unfold Camp.cost; rw [a.expect_free hx hi]

theorem bump_free (hi : T.Play i) (ψ) : p.bump i (ψ+x) = p.bump i ψ := by
  unfold Camp.bump; rw [a.expect_free hx hi]

theorem raised_free (hi : T.Play i) (ψ) : p.raised i (ψ+x) = p.raised i ψ := by
  unfold Camp.raised; rw [a.h_free hx hi,a.bump_free hx hi]

omit hx in
theorem mm_ret (hi : T.Play i) : Returns (p.mm i) := fun _ => a.m_free T.pi hi

omit hx in
theorem ff_ret (hi : T.Play i) : Returns (p.ff i) := fun _ => a.f_free T.pi hi

omit hx in
theorem ww_ret (hi : T.Play i) : Returns (p.ww i) := fun _ => a.width_free T.pi hi

omit hx in
theorem tone_half (w ψ) : p.tone w (ψ+K.pi) = p.tone w ψ :=
  Troupe.blend_half (fun _ hi => a.ff_ret hi) ..

end Camp.Standard

/-! ## Base estimates -/

omit [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
    [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
    [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
    [ModeTheory] [LinChangeTheory] [FourierTheory] in
section

theorem Short.nil : Short [] := ⟨by simp,by simp⟩
theorem Short.s1 : Short [.s] := ⟨by simp,by simp⟩
theorem Short.t1 : Short [.t] := ⟨by simp,by simp⟩
theorem Short.ss : Short [.s,.s] := ⟨by simp,by simp⟩
theorem Short.ts : Short [.t,.s] := ⟨by simp,by simp⟩

end

section
variable {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}
variable {A B : K} {q : ℝ} {u v : P → K → Orbital}

theorem Orb.alongside (hu : Orb s q 1 u) (hv : Orb s q B v) :
    Orb s q B (fun x ψ => alongside (u x ψ) (v x ψ)) :=
  (hu.csmul (hu.ip hv)).mono (by rw [one_mul,mul_one])

theorem Orb.across (hu : Orb s q 1 u) (hv : Orb s q B v) :
    Orb s q B (fun x ψ => across (u x ψ) (v x ψ)) :=
  hv.sub (hu.alongside hv)

theorem Orb.mass {d : List TrapD} {t : ℝ} {E M W : K}
    {S : Finset Clr} {D : P → K → K} {l : T.Line}
    {b m : P → Chorus} {z w : P → Swarm}
    (hu : Orb s q B u) (hd : Short d)
    (src : ∀ i ∈ S, T.line i = T.opp l → ∀ j,
      Gate s t q E D (fun x => b x i j) ∧ Gem s M (fun x => m x i j) ∧
      Orb s t W (fun x => w x i j) ∧ Orb s t A (fun x => z x i j)) :
    Orb s q (M * (W*A*B*E^12))
      (fun x ψ => T.massOp S d (b x) (m x) (w x) (z x) l (D x ψ) ψ (u x ψ)) := by
  refine .sum fun i hi => .sum fun j _ => ?_
  obtain ⟨g,m1,w1,z1⟩ := src i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 j
  exact g.cross m1 w1 z1 hu hd _

namespace Shade
variable (a : Shade s p)
include a

theorem dial {f} (i) (hq : 0 ≤ q) (hf : Rich s A f)
    (hu : Orb s q B u) (j) :
    Orb s q (A⁻¹ * (B * tix q ^ 6))
      (fun x ψ => T.dial i (f x ψ) ψ j (u x ψ)) := by
  have y k := (Arrow.y k).orb hq hu
  have w k := (Arrow.momentum k).orb hq hu
  have hs : Gem s 1 (fun _ _ => T.σ i) := .constK (by kgrow [T.σ_sq i])
  unfold Troupe.dial pinLead
  refine Orb.smul ?_ hf.inv.toGem
  fin_cases j
  · exact (y _).smulL ((a.radius _).toGem.neg)
  · exact (w _).neg
  · exact ((y _).smulL a.sin).add ((w _).smulL (hs.mulL a.cos))
  · exact ((y _).smulL a.cos.neg).add ((w _).smulL (hs.mulL a.sin))

theorem press {C f} (i) (hq : 0 ≤ q) (hf : Rich s A f)
    (hu : Orb s q B u) {g : P → Hart.Pin}
    (hg : ∀ j, Token s C (fun x => g x j)) :
    Orb s q (C * (A⁻¹ * (B * tix q ^ 6)))
      (fun x ψ => T.press i (f x ψ) ψ (g x) (u x ψ)) :=
  .sum fun _ _ => (a.dial i hq hf hu _).smul (hg _)

variable {i : Clr}

theorem pinned (hi : T.Play i) (j) :
    Orb s 0 1 (fun x ψ => (p x).pole i ψ j ((p x).u i ψ)) :=
  (a.dial i le_rfl (a.D hi) (a.u hi) j).mono (by unfold tix; kgrow [a.eye.F_lo hi,s.hb])

theorem field {d E} (hd : Short d)
    (l) {f} (gate : ∀ j, T.Live j → Gate s 0 q E f (fun x => (p x).width j))
    (hu : Orb s q B u) :
    Orb s q (T.scale (T.opp l) * (B * E ^ 12))
      (fun x ψ => (p x).field d l (f x ψ) ψ (u x ψ)) := by
  rw [←one_mul B,←one_mul (1:K)]
  refine hu.mass (t := 0) hd fun j hj e _ => ?_
  have k := (T.mem_live _).mp hj
  exact ⟨gate j k, by rw [←e]; exact a.m_gem k.play,a.u k.play,a.u k.play⟩

theorem placed (hi : T.Play i) {d} (hd : Short d) :
    Orb s 0 (T.pit i) (fun x ψ => (p x).wall d i ψ ((p x).u i ψ)) :=
  (a.field hd (T.line i) (fun _ => a.gate hi) (a.u hi)).mono (by
    rw [one_pow,mul_one,mul_one]; exact .rfl)

theorem expect (hi : T.Play i) {d} (hd : Short d) :
    Gem s (T.pit i) (fun x => (p x).expect d i) :=
  ((a.u hi).ip (a.placed hi hd)).re.mono (by rw [one_mul])

theorem cost (hi : T.Play i) : Gem s (T.pit i) (fun x => (p x).cost i) :=
  a.expect hi .nil

theorem bump (hi : T.Play i) : Gem s (T.pit i) (fun x => (p x).bump i) :=
  (a.expect hi .s1).half

end Shade
namespace Scene
variable (a : Scene s p) {i : Clr}
include a

theorem raised_gem (hi : T.Play i) :
    Gem s ((p s.eye).gap i) (fun x => (p x).raised i) :=
  (a.h hi).toGem.add ((a.bump hi).mono (by kgrow [T.pit_small i,a.eye.gap i,s.hb]))

theorem chorus {m : P → Chorus} {S : Finset Clr}
    (hm : ∀ i ∈ S, ∀ j, Gem s B (fun x => m x i j)) (l) :
    Gem s (K.logSize * B) (fun x => (p x).chorus S (m x) l) :=
  .sum fun _ hi => .sum fun _ _ => a.classic _ _ (hm _ hi _)

end Scene

end

def stillSkid : Skid K := ⟨haze,le_rfl,0,⟨0,0,.zero⟩⟩

theorem still_gem {M} {f : K → K} (l : Lifts f) (hp : PeriodicAngle f)
    (h : ∀ ψ, f ψ ≲ₖ[haze] M) :
    Gem stillSkid.spot M (fun _ => f) :=
  skid_gem _ (LiftsOn.id.snd.post l) (fun _ => hp) h
    (fun _ => by rw [show stillSkid.run.a = 0 from rfl,add_zero,sub_self]; exact .zero)

theorem still_bound {M} {f : K → K}
    (h : Gem stillSkid.spot M (fun _ => f)) (ψ) : f ψ ≲ₖ[haze] M := by
  have e := h.start ψ
  rw [Cart.size_k] at e
  change |f ψ| ≲ₖ[haze] M at e
  kgrow [e]

namespace Camp.Standard
variable {p : Camp T} (a : p.Standard) {i : Clr}
include a

theorem shade : Shade stillSkid.spot (fun _ => p) where
  std _ := a
  sin := still_gem LiftsOn.id.sin .sin fun ψ => by kgrow [K.abs_sin_le_one ψ]
  cos := still_gem LiftsOn.id.cos .cos fun ψ => by kgrow [K.abs_cos_le_one ψ]
  mean_eq _ _ _ _ := rfl
  m_gem hi := still_gem (a.m_slow hi).lifts (a.m_slow hi).periodic
    fun _ => (a.mass_local hi _).1
  f_gem hi := still_gem (a.f_slow hi).lifts (a.f_slow hi).periodic fun _ => (a.freq hi _).1
  u hi := skid_orb _ (fun _ => rfl) ((joint_const _ _ a).clear hi)
    (fun _ => (a.branch _).periodic _ hi.pres)
    (fun _ _ _ => ((schwartzCap_iff_sob.mp ((a.branch _).tame _ hi.pres _)).2 _).up)
    (fun _ _ _ => by rw [show stillSkid.run.a = 0 from rfl,add_zero,sub_self,sob_null]; exact .zero)

theorem bump (hi : T.Play i) (ψ) : p.bump i ψ ≲ₖ[haze] T.pit i :=
  still_bound (a.shade.bump hi) ψ

theorem raised (hi : T.Play i) (ψ) : p.raised i ψ ≐ₖ[haze] p.gap i := by
  have e : p.raised i ψ - p.h i ψ = p.bump i ψ := add_sub_cancel_left ..
  have g : T.pit i ≺ₖ[haze] p.gap i := by
    unfold Camp.gap; kgrow [T.pit_pos i,a.eps,a.eps_ne]
  kgrow [e,g,a.toll hi ψ,a.bump hi ψ]

theorem fare (hi : T.Play i) : p.fare i ≲ₖ[haze] 1 := by
  have e : p.hop i * p.fare i ≲ₖ[haze] T.pit i := by
    rw [Camp.fare,←a.cost]
    exact still_bound (a.shade.cost hi) _
  kgrow [e,a.hop i,T.pit_pos i]

end Camp.Standard

theorem Scene.raised {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}
    (a : Scene s p) {i} (hi : T.Play i) :
    Rich s ((p s.eye).gap i) (fun x => (p x).raised i) where
  toGem := a.raised_gem hi
  nz x ψ := by kgrow [(a.std x).raised hi ψ,(a.std x).gap i]
  cover b ψ := (a.gap b i).2.trans (((a.std _).raised hi ψ).2.mono s.hb)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
