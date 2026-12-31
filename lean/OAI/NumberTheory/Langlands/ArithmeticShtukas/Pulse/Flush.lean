module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Track
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Reset
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Mask
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.FinLaw.Entropy
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps

/-!
# Paying the mask
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A B M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

variable {t η : ℝ}

variable {H : Geo finiteKit} {C : ALab finiteKit} {Q : Lab finiteKit}

lemma miss_cold (e : Gate M (B.prod A)) (z : A → C) (t : ℝ)
    (x : State H C.lab) (y : State H A) :
    miss C (fun i => z (e i).2) t x (push e.symm (0 ⊗ₑ y)) = miss C z t x y := by
  have h := tap_catch (0 : State H B) z (.refl _) (push_refl _) x t y
  rw [zero_tens_zero,show (Gate.refl (B.prod A)).symm = .refl _ from rfl,push_refl] at h
  exact (miss_push (w := fun i => z (e i).2) (z := fun i : B.prod A => z i.2) e.symm (by simp) ..).trans h

def stacked (e : Gate (A.prod B) (A.prod B)) (x : State H A) := push e.symm (x ⊗ₑ 0)

lemma Heard.cold {z : A → C} {x : State H C.lab} {y : State H A}
    (h : Heard C z t x y) (e : Gate (A.prod B) (A.prod B)) :
    Heard C (fun i => z (e i).1) t x (stacked e y) := by
  have k := miss_cold (e.trans (.swap ..)) z t x y
  rw [show (e.trans (.swap ..)).symm = (Gate.swap B A).trans e.symm from rfl,
    push_trans,push_swap] at k
  exact heard_iff.mpr (k.trans (heard_iff.mp h))

lemma miss_stack (e : Gate (A.prod B) (A.prod B)) (z : A.prod Q → C) (t : ℝ)
    (x : State H C.lab) (y : State H A) (r : State H Q) :
    miss C (fun i : (A.prod B).prod Q => z ((e i.1).1,i.2)) t x (stacked e y ⊗ₑ r) =
      miss C z t x (y ⊗ₑ r) := by
  let g := ((e.trans (.swap ..)).prod (.refl Q)).trans (.assoc ..)
  have h : push g (stacked e y ⊗ₑ r) = 0 ⊗ₑ y ⊗ₑ r := by
    simp [g,push_trans,push_prod,stacked,push_swap,push_assoc]
  rw [(push_eq_iff ..).mp h]
  exact miss_cold g ..

open FinLaw
variable [ReadingComparisonResults]

/-- Wrap error both before and after the amplification. -/
def Fee (z : Watch Λ A) (w : Watch Λ B) (e : Gate (A.prod B) (A.prod B)) (η : ℝ) :=
  4 * √((unif (A.prod B)).entropy
    (fun i => (z.join w).read i - z.read (e i).1)) ≤ η

lemma Fee.cost {z : Watch Λ A} {w : Watch Λ B} {e : Gate (A.prod B) (A.prod B)}
    (fee : Fee z w e η)
    (p : Piece M (A.prod B)) (y y' : M → C) (f : Λ.rat →+ C)
    (h : ∀ i, y i - y' i = f ((z.join w).read (p i)) - f (z.read (e (p i)).1))
    {r : ℝ} (g : Good H r) {x : State H C.lab} (cap : Caps C x 0 t) :
    dist (listen C y x) (listen C y' x) ≤ η * √r * t := by
  refine (dist_listen_le g cap _ _).trans ?_
  rw [mul_right_comm]
  have := cap.le
  gcongr
  apply le_trans _ fee
  gcongr
  rw [← entropy_piece_comp p]
  apply ent_le
  intro i j h'
  rw [Pi.sub_apply,Pi.sub_apply,h,h,← map_sub,← map_sub]
  exact congrArg _ h'

lemma Fee.stack {z : Watch Λ A} {w : Watch Λ B} {e : Gate (A.prod B) (A.prod B)}
    (fee : Fee z w e η) (f : Λ.rat →+ C) {r : ℝ}
    {x : State H C.lab} {y y'}
    (g : Good H r) (cap : Caps C x 0 t)
    {sig : A.prod B → C} {sig' : A → C}
    (h : Heard C sig t x y) (l : Heard C sig' t x y')
    (law : ∀ i, sig i - sig' (e i).1 = f ((z.join w).read i) - f (z.read (e i).1)) :
    dist y (stacked e y') ≤ t * (η * √r) :=
  (h.dist_le (l.cold e)).trans ((fee.cost (.all _) _ _ f law
    g cap).trans_eq (mul_comm ..))

namespace Arena
variable [Studio] {D : Arena E} [D.Good] {j : Post E} {s : Scene ι E κ} {z : Watch s.Λ A}

omit [ReadingComparisonResults] [Studio] in
lemma send_stack (e : Gate (A.prod B) (A.prod B)) (x : State D.gen A) (t : ℝ) :
    D.send j t (stacked e x) = stacked e (D.send j t x) := by
  rw [stacked, D.send_push,D.send_tens]; simp [stacked,send]

lemma stack_dist (k : D.Seats s) (hz : s.Fed z)
    {w : Watch s.Λ B} {e : Gate (A.prod B) (A.prod B)}
    (fee : Fee z w e η) :
    dist (D.sit s (z.join w)) (stacked e (D.sit s z)) ≤ η * √D.w := by
  have hg := z.grows_join w
  obtain ⟨j,g,m⟩ := hz.post
  apply Good.recognize j
  intro t ht
  have a := D.booth j g
  obtain ⟨b,hb⟩ := (a.often t).exists
  have h := a.through_heard ht.le hb (D.seated k (hz.mono hg) j g (m.mono hg) t ht)
  have l := a.through_heard ht.le hb (D.seated k hz j g m t ht)
  change dist (D.send j t _) (D.send j t _) ≤ _
  rw [send_stack]
  exact fee.stack (Watch.localDigit _ b) a.player.good (a.caps ht.le hb) h l (fun _ => rfl)

lemma Mask.flush (k : D.Seats s) (hz : s.Fed z) {d R}
    (g : s.Good j.2) {b} (ht : 0 < t) (hb : (D.track s j).through b t)
    (mask : D.Mask s j t R d) (wrap : z.Wrap R η) :
    Flush ((D.track s j).dial D b t) z (D.send j t (D.sit s z))
      ((2 * √(2*d) + 2 * (η * √D.w)) * t) := by
  intro C x cap f Q r law
  have a := D.booth j g
  obtain ⟨B,w,bw,tok⟩ := mask
  obtain ⟨e,fee⟩ := wrap w bw
  change Fee z w e η at fee
  let sig (i : A.prod Q) := f (z.read i.1) + r i.2
  let sig' (i : (A.prod B).prod Q) := f ((z.join w).read i.1) + r i.2
  let sig'' (i : (A.prod B).prod Q) := sig ((e i.1).1,i.2)
  let y := D.sit s z
  let u := D.sit s (z.join w)
  let hot := anchor (D.loc j) Q t
  have spend : miss C sig' t x (D.send j t u ⊗ₑ hot) ≤ 2 * (√(2*d) * t) := by
    have fed := hz.mono (z.grows_join w)
    apply (D.seated k fed).spend fed k g ht (tok.join' a z ht.le) cap.lowAll
    intro A z y h
    apply law
    have h := a.through_heard ht.le hb h
    rw [Scene.plays,Watch.view_eq] at h
    exact h
  have screen : dist (tap (listen C sig'' x) t) (tap (listen C sig' x) t) ≤ η * √D.w * t := by
    rw [dist_comm]
    exact (dist_heat_le ..).trans (fee.cost (.fst ..) _ _ f
      (fun _ => add_sub_add_right_eq_sub ..) a.player.good cap)
  have a' : dist (D.send j t u) (stacked e (D.send j t y)) ≤ η * √D.w * t := by
    rw [← send_stack]
    exact (send_lip ht.le ..).trans (mul_le_mul_of_nonneg_right (stack_dist k hz fee) ht.le)
  change miss C sig t x (D.send j t y ⊗ₑ hot) ≤ _
  rw [← miss_stack e]
  refine (dist_triangle4 ..).trans ((add_le_add (add_le_add screen spend)
    (show _ ≤ η * √D.w * t from ?_)).trans_eq (by ring))
  rwa [dist_tens_tens_right,dist_tens_tens_right]

end Arena

def delay (κ : Type) [Fintype κ] (w e : ℝ) :=
  e + (e + edge κ w e) + (e * √w + (2 * √(2*e) + 2 * (e * √w)))

open Topology in
omit [ReadingComparisonResults] in
lemma delay_small (κ : Type) [Fintype κ] (w : ℝ) (he : 0 < η) :
    ∃ e > 0, e ≤ 1/2 ∧ delay κ w e ≤ η := by
  have h : Continuous (delay κ w) := by unfold delay edge; fun_prop
  exact Eventually.exists (f := 𝓝[>] 0) (Eventually.and self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).and
      (h.continuousAt.eventually (ge_mem_nhds (by simpa [delay,edge] using he))))))

namespace Arena
variable [Panel] {D : Arena E} [D.Good] {j : Post E} {s : Scene ι E κ} {z : Watch s.Λ A}
variable {e R : ℝ}

lemma Installed.shown (i : D.Installed) (f : D.Fuse)
    (hd : delay κ D.w e ≤ η) (he : e ≤ 1/2) (ht : 0 < t)
    {a : Bow ι} {r : Recipe ι M A} (enc : Encoded m a z r e)
    (fed : s.FedAt z 1) (wrap : z.Wrap (4*R) e)
    {x} (near : dist x (D.sit s z) ≤ e) (sparks : D.Sparks r x e j t) :
    D.Screened s m (r.output 1 x) a R e e η j t := by
  intro Z h g mask b hb
  have len (l) : Z.len l ≤ s.S.len l + 1 := by
    unfold Sheet.len
    rw [← max_add_add_right]
    apply max_le_max
    · linarith [(abs_le.mp (h.2.1 l)).2,(abs_le.mp (h.2.2 l)).1]
    · norm_num
  have fed' : (s.change Z).Fed z :=
    fed.adjust h.1 (fun _ => by rw [add_zero]; apply len)
  have d := Ticket.dist h fed zero_le_one len (D.seated (i.seats _) (fed.lower zero_le_one))
    (D.seated (i.seats _) fed')
  have enc' := enc _ _ (dial_good ht.le hb) ((s.change Z).env_J _) _ _
    (mask.flush (i.seats _) fed' g ht hb wrap)
  apply le_trans _ (mul_le_mul_of_nonneg_right hd ht.le)
  unfold delay
  rw [add_mul,add_mul]
  refine (dist_triangle4 ..).trans (add_le_add (add_le_add sparks ?_) ((dist_comm ..).le.trans
    (enc'.trans_eq ?_)))
  · exact (f.contract ..).trans ((send_lip ht.le ..).trans
      (mul_le_mul_of_nonneg_right ((dist_triangle ..).trans (add_le_add near d)) ht.le))
  · rw [show ((D.track (s.change Z) j).dial D b t).scale D.w = t * √D.w from rfl]
    ring

theorem Installed.shows [EncoderAPI] (i : D.Installed) (f : D.Fuse)
    {hor : D.Zone} (lev : D.Level hor) (W : Width ι)
    {C : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hm : m.Valid) :
    D.Shows hor R C κ m := by
  intro η he v
  obtain ⟨ε,hε,half,delay⟩ := delay_small κ D.w he
  have R0 := zero_lt_one.trans_le hR
  obtain ⟨u,S,build⟩ := EncoderAPI.build W hm v (by positivity : 0 ≤ 4 * R) hε
  obtain ⟨K,hK,pay⟩ := f.budget hε
  obtain ⟨J,hJ,h⟩ := rehearsal κ D hε 0
  let T := |S|
  let L := J * C * (R+T)
  have : 0 < C := zero_lt_one.trans_le hC
  have : 0 < J := zero_lt_one.trans_le hJ
  have : 0 ≤ L := by unfold L T; positivity
  refine ⟨u,max L (K*L), ε, ε, by positivity, hε,hε, ?_⟩
  intro s k t ht
  obtain ⟨_,g,w,b⟩ := k.feeder
  have ml : IsML s.Λ.ml := by
    obtain ⟨j,_,b,_⟩ := k.portal
    rw [← s.env_J b]
    exact ((Good.player (D := D) j).play ι |>.valid _).lattice
  have R4 : R ≤ 4*R := by linarith
  obtain ⟨_,z,r,bz,gr,wrap,enc⟩ := build ml
    (fun x => (k.net x).imp (fun _ y => ⟨y.1,y.2.trans R4⟩)) g (b.mono R4)
  have wf := w.mono gr
  have wide := wf.lower zero_le_one
  obtain ⟨d,dy,hy⟩ := h hC k.crew wide.fed ht (k.size z T (abs_nonneg _)
    (bz.mono ((le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))))
  rw [row_zero] at dy
  obtain ⟨hi,p⟩ := pay r hy
  have hw : (s.cube Finset.univ d).Wide z := fun _ => (wide _).translate _
  refine ⟨_, f.preserves lev.toStable r (lev.wide hw),
    hi.trans (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)),
    (p.mp fun _ _ ht => i.shown f delay half ht enc wf.fed wrap dy).mono ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
