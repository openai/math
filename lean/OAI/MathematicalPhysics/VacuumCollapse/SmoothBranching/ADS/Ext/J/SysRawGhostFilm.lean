module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawGhostCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawGhostCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Film processing

For the extra multiset grading needed at the silent junction studio.
Here we make calls on serialized inputs, and retrieve the multisets
through the indicated cap exactly.

* The encoding rides on auxiliary passive variables, giving
  each multiset an atom.
* We use studio recording, with tape that is a **hull of encoded
  atoms**. Thus we deal with products at an elementary level:
  product of two atoms. Both reconstruction and the transfer of
  multiset tests then use hull closure: crucially, the reconstruction
  operation (read by character, then reassemble) is normal.
* Applying a multiplicative filter on multisets commutes
  with these nonlinear operations. This too follows by
  recording, running two calls in tandem.
* Using filters to prune and price an input justifies the
  per-multiset estimates with no counting loss on either
  the input or output side. Also, filters let us adjust
  the spectral parameterization when conjugating.
* `lawful`: the full law of the decoded operation. `Album.joint`:
  variation with a tabular index is liftable, via slices
  of one larger call.
* `makeGhostTheory`: put it together.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc D D.Studio
open scoped Classical ComplexConjugate ZoomCalc.Tablet

namespace Ghost
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable [Zoom]
variable {A R : Type} [Reps A R] [Tabular A]
variable {s : Studio} {l : Ink A → K}

/-! ## Elementary -/

theorem mild_pick {β ρ : Type} [Finite ρ] (k : Fin 3 → ρ) :
    Mild (fun z : Seat β ρ => still (fun i => z.2 (k i))) := by
  intro b i
  by_cases hi : i = 2
  · exact ⟨0,0,Price.zero, by simp [still, hi]⟩
  · refine ⟨0, fun j => if j = k i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only; split
      · exact Price.one
      · exact Price.zero
    simp [still, hi, mul_ite, MI.mem_letters]

theorem mild_lens : Mild lens := mild_pick id
theorem mild_view : Mild view := mild_pick Sum.inl

theorem lifts_sky : Lifts sky := .pi fun _ => LiftsOn.id.apply _

theorem lifts_dial : Lifts (fun z : Sky × K × K => dial z.1 z.2.1 z.2.2) := by
  refine .pi ?_
  rintro (i|j)
  · exact (.apply (.fst .id) i)
  fin_cases j
  · exact .fst (.snd .id)
  · exact .snd (.snd .id)

theorem price_twist (s : Studio) (l : Ink A → K) (m) (y) : Price 0 (twist s l m y) := by
  rw [← zero_add (0:ℝ)]
  exact (price_ph ..).mul (.phase _)

namespace Spin

variable (hl : Spin s l)
include hl

theorem origin : l 0 = 0 := by
  simpa using hl.add 0 0

theorem twist_zero (y) : twist s l 0 y = 1 := by
  simp [twist, hl.origin]

theorem twist_add (m n y) : twist s l (m+n) y = twist s l m y * twist s l n y := by
  rw [twist, ph_add, hl.add, mul_add, KC.phase_add, mul_mul_mul_comm]
  rfl

theorem lifts_twist :
    Lifts (fun z : Ink A × (Axis → K) => twist s l z.1 z.2) :=
  (lifts_ph _ (.fst .id) (.apply (.snd .id) key)).mul
    (.phase (.mul (.apply (.snd .id) phi) (.post (.fst .id) hl.lifts)))

theorem atom_zero (f) : atom s l 0 f = fun b z => f b (sky z.1,z.2) := by
  funext b z
  rw [atom, hl.twist_zero, one_mul]

theorem atom_add (m n f g) :
    atom s l (m+n) (f*g) = atom s l m f * atom s l n g := by
  funext b z
  rw [atom, hl.twist_add, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm]
  rfl

theorem good_atom (m) {f} (hf : Hull.Good f) : Hull.Good (atom s l m f) := by
  intro b; unfold atom; zmove [hl.lifts_twist, hf b, lifts_sky] <;> zside

end Spin

theorem twist_dial (s : Studio) (l : Ink A → K) (m a t) :
    twist s l m (dial a 0 t) = ph s.cap m t := by
  simp [twist]

theorem atom_shift (s : Studio) (l : Ink A → K) (m f h) :
    atom s l m ((KC.phase (h * l m)) • f) =
      fun b z => atom s l m f b ((Ward.shift phi (b,z.1) h).2,z.2) := by
  funext b z
  obtain ⟨y,x⟩ := z
  rw [← dial_sky y]
  simp [-dial_sky, atom, twist, shift_phi_dial, add_mul, KC.phase_add, mul_assoc]

/-! ## Deck -/

/-- Transmission commutes with scaling an input at any fixed seat.
This is the only linearity needed for charging the profile by multiset. -/
theorem Well.scale_echo (ws : Well s) {E} (he : E ∈ s.air.move)
    {f : Strip Bool (Fin 3)} (hf : Hull.Good f)
    (c : KC) (a b x) :
    E (still a) (fun y => c * f b (a,y)) x =
      c * E (still a) (fun y => f b (a,y)) x :=
  congrFun (congrFun ((ws.clear mild_lens).2 E he |>.map_smul c hf
    (fun b => (.mul (.const _) (hf b)))) b) (a,x)

theorem Well.echo_atom (ws : Well s) {E} (he : E ∈ s.air.move)
    (l : Ink A → K) (m) {f} (hf : Hull.Good f) :
    Track.echo view E (atom s l m f) = atom s l m (Track.echo lens E f) := by
  funext b z
  exact ws.scale_echo he hf (twist s l m z.1) (sky z.1) b z.2

variable {σ : Type} [Finite σ] {P : Test s σ A}

namespace Proper

variable (hp : Proper s P) (hl : Spin s l)
include hp hl

theorem film_atom {d m} (hd : d.size ≤ s.cap) (hm : m.card ≤ d.size)
    {f} (hf : P d m f) : film s l P d (atom s l m f) :=
  Hull.mem ⟨m,f,hm,hf,rfl⟩ (hl.good_atom m ((hp.stable hd hm).good hf))

variable [HullTheory]

theorem sound (ws : Well s) : s.air.Sound view (s.domain σ) (film s l P) where
  down := s.down_domain
  stable _ := Hull.stable
  one := by
    simpa only [hl.atom_zero] using! hp.film_atom hl s.down_domain.zero (by simp) hp.one
  mul {d e _ _} h uf ug := by
    apply Hull.mul uf ug
    rintro _ _ ⟨m,f,hm,hf,rfl⟩ ⟨n,g,hn,hg,rfl⟩ _ _
    rw [← hl.atom_add]
    exact hp.film_atom hl h (by simpa using Nat.add_le_add hm hn)
      (hp.mul h hm hn hf hg)
  signal h := by
    simpa only [hl.atom_zero] using! hp.film_atom hl s.down_domain.zero (by simp) (hp.signal h)
  echo he hd u := by
    refine Hull.map u ((ws.clear mild_view).2 _ he) ?_
    rintro _ ⟨m,f,hm,hf,rfl⟩ _
    rw [ws.echo_atom he l m ((hp.stable hd hm).good hf)]
    exact hp.film_atom hl hd hm (hp.echo he hd hm hf)
  translate := by
    obtain ⟨w,hh⟩ := hp.translate
    refine ⟨w, fun hd u h ph => Hull.map u
      (Hull.normal_pull id (fun _ => .pair (.fst .id) (.add (.snd .id) (.const _)))) ?_⟩
    rintro _ ⟨m,f,hm,hf,rfl⟩ _
    exact hp.film_atom hl hd hm (hh hd hm hf h ph)

theorem deck (ws : Well s) : s.Deck view (film s l P) where
  mild := mild_view
  sound := hp.sound hl ws
  wave hi := by
    simpa only [hl.atom_zero] using! hp.film_atom hl (by simp; exact ws.works.cap_pos)
      (by simp) (hp.wave hi)

theorem shift {d} (hd : d.size ≤ s.cap) {f} (hf : film s l P d f) (h : K) :
    film s l P d (fun b z => f b ((Ward.shift phi (b,z.1) h).2,z.2)) := by
  refine Hull.map hf (Hull.normal_pull id
    (fun _ => .pair (.add (.fst .id) (.const _)) (.snd .id))) ?_
  rintro _ ⟨m,g,hm,hg,rfl⟩ _
  exact atom_shift s l m g h ▸
    hp.film_atom hl hd hm ((hp.stable hd hm).smul (KC.phase (h * l m)) hg)

end Proper

/-! ## Reading back a film -/

abbrev Strip0 := Strip Bool (Fin 3)
abbrev Screen := Strip Bool Axis

def extract (s : Studio) (m : Ink A) (f : Screen) : Strip0 :=
  fun b z => rd s.cap (fun t => f b (dial z.1 0 t, z.2)) m

def replay (s : Studio) (l : Ink A → K) (f : Screen) : Screen :=
  fun b z => ∫ᶻ m, atom s l m (extract s m f) b z ∂Ink.countZ A s.cap

theorem extract_atom [IntegrationTheory] {n : Ink A} (hn : n.card ≤ s.cap)
    (m) (f) : extract s m (atom s l n f) = if m = n then f else 0 := by
  funext b z
  simp only [extract, atom, twist_dial, sky_dial, rd_atom hn]
  split <;> rfl

section

variable [GenericTheory] [IntegrationTheory] [HullTheory]

omit [GenericTheory] in
theorem extract_normal {m : Ink A} (hm : m.card ≤ s.cap) :
    Hull.IsNormal (extract s m) := by
  unfold extract rd
  simp only [hm, ite_true]
  apply Hull.normal_kernel _ id
  · exact fun _ => lifts_ph _ (.const _) (.neg (.mul (.const _) (.snd .id)))
  · zmove [lifts_dial]; zside

omit [HullTheory] in
theorem replay_atom {n : Ink A} (hn : n.card ≤ s.cap) (f) :
    replay s l (atom s l n f) = atom s l n f := by
  funext b z
  rw [replay, Ink.countZ_single hn, extract_atom hn, ite_eq_left rfl]
  intro m _ ne
  rw [extract_atom hn, ite_eq_right ne, atom]
  exact mul_zero _

theorem Spin.replay_normal (hl : Spin s l) : Hull.IsNormal (replay s l) := by
  let μ := Ink.countZ A s.cap
  let k (z : Perch Axis) (t : K) (m : Ink A) :=
    twist s l m z.1 * ph s.cap m (-(span A s.cap * t))
  let x (z : Perch Axis) (t : K) := (dial (sky z.1) 0 (span A s.cap * t), z.2)
  have nk : Hull.IsNormal (fun (f : Screen) b z =>
      ∫ᶻ t, (∫ᶻ m, k z t m ∂μ) * f b (x z t) ∂unitZ) := by
    refine Hull.normal_kernel _ id ?_ ?_
    · intro b; unfold k
      apply LiftsOn.integralZ_finite
      zmove [hl.lifts_twist, @lifts_ph]; zside
    · unfold x; zmove [lifts_dial, lifts_sky] <;> zside
  refine nk.congr fun f hf => ?_
  funext b z
  simp only [← integralZ_mul_const_c]
  rw [integralZ_swap_finite]
  · refine integralZ_congr fun m hm => ?_
    simp only [k, x, mul_assoc, atom, extract, rd, ite_eq_left (show m.card ≤ s.cap from hm),
      integralZ_const_mul_c]
  · unfold k x
    zmove [hl.lifts_twist, @lifts_ph, lifts_dial, hf b] <;> zside

theorem replay_film (hl : Spin s l) {d} (hd : d.size ≤ s.cap) {f}
    (hf : film s l P d f) : replay s l f = f :=
  (Hull.elim hf (Hull.stable_good.comap_eq hl.replay_normal Hull.isNormal_id)
    (by rintro _ ⟨m,g,hm,_,rfl⟩ h; exact ⟨h,replay_atom (hm.trans hd) g⟩)).2

omit [GenericTheory] in
theorem extract_film_out {d} {m : Ink A} (hd : d.size ≤ s.cap) (hm : d.size < m.card)
    {f} (hf : film s l P d f) : extract s m f = 0 := by
  by_cases hc : m.card ≤ s.cap
  · refine Hull.mapElim hf Hull.stable_eq_zero (extract_normal hc) ?_
    rintro _ ⟨n,g,hn,_,rfl⟩ _
    rw [extract_atom (hn.trans hd), ite_eq_right (ne_of_apply_ne _ (hn.trans_lt hm).ne')]
  · funext b z
    exact ite_eq_right hc

omit [GenericTheory] in
theorem Proper.extract_film (hp : Proper s P) {d} (hd : d.size ≤ s.cap)
    {f} (hf : film s l P d f) (m) : P d m (extract s m f) := by
  rcases le_or_gt m.card d.size with hm|hm
  · refine Hull.mapElim hf (hp.stable hd hm) (extract_normal (hm.trans hd)) ?_
    rintro _ ⟨n,g,hn,hg,rfl⟩ _
    rw [extract_atom (hn.trans hd)]
    split
    · subst n; exact hg
    · exact hp.zero hd m
  · rw [extract_film_out hd hm hf]
    exact hp.zero hd m

end

/-! ## Making the call -/

theorem uniform_integral [GenericTheory] [IntegrationTheory]
    {X T : Type} [Sub X] [Prices X] [Arcs X] [Reps X T]
    {V S : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    [Reps V S] [AddCommGroup S] [Module ℝ S] [RepsCart V S]
    {I J : Type} [Reps I J] {μ : MeasureZ I} [μ.Finite]
    {f : X → I → V} {w}
    (h : Lifts (Function.uncurry f)) (hu : ∀ i, UniformZ w (fun x => f x i)) :
    UniformZ w (fun x => integralZ μ (f x)) where
  lifts := LiftsOn.integralZ_finite (h.restrict _)
  hol x _ he hm := arc_integralZ_finite (fun i _ => (hu i).hol x he hm)
    (fun _ _ => h.comp (.pair (.const _) .id) (Set.mapsTo_univ ..))

theorem Spin.uniform_twist [ElemTheory] (hl : Spin s l) (hw : 0 ≤ s.room) (m) :
    UniformZ s.room (fun z : Perch Axis => twist s l m z.1) where
  lifts := by zmove [hl.lifts_twist]; zside
  hol x f hf hm := by
    have p t (ht : t ∈ delta) : Price s.room (f t - f 0) := by
      rw [← sub_sub_sub_cancel_right (f t) (f 0) x]
      exact (High.price (hm ht)).sub (High.price (hm zero_mem_delta))
    refine Arc.mul (.wave (.mul (.const _) (hf.fst.apply key)) ?_)
      (.phase (.mul (hf.fst.apply phi) (.const _)) ?_)
    · intro t ht
      rw [← mul_sub, ← zero_add (0:ℝ)]
      exact (tick_price ..).mul (((p t ht).1 key).mono hw)
    · intro t ht
      rw [← sub_mul, ← add_neg_cancel s.room]
      exact ((p t ht).1 phi).mul (hl.price m)

theorem encode_entry (s : Studio) (l : Ink A → K)
    (f : Ink A → Bool → Sky → K4 → KM) (j x i k) :
    encode s l f j x i k =
      ∫ᶻ m, twist s l m j.2 * f m j.1 (sky j.2) x i k ∂Ink.countZ A s.cap :=
  map_integralZ_c _ _ (Matrix.entryLinearMap KC KC i k)

theorem encode_apply (s : Studio) (l : Ink A → K)
    (f : Ink A → Bool → Sky → K4 → Ward.Vec) (j x i) :
    encode s l f j x i =
      ∫ᶻ m, twist s l m j.2 * f m j.1 (sky j.2) x i ∂Ink.countZ A s.cap :=
  integralZ_apply _ _ i

theorem shift_fine {β ρ : Type} [Finite ρ] {r : s.Scene σ β ρ}
    (h : r.Fine) (i u) : (Ward.shifted r i u).Fine := by
  let T (z : Perch ρ) := (z.1 + Pi.single i u,z.2)
  have ht : UniformZ s.room T := .pair (.add' (.fst .id) (.const _)) (.snd .id)
  have hm x : Set.MapsTo T (disc s.room x) (disc s.room (T x)) := by
    rintro y ⟨p,hp,hy⟩
    exact ⟨p,hp,by simpa [T] using hy.1,hy.2⟩
  exact {
    head := fun j => h.head (Ward.shift i j u)
    f_uniform := fun k b => (h.f_uniform k b).comp ht hm
    f_bounded := fun k => (h.f_bounded k).imp fun _ t j => t (Ward.shift i j u)
    g_bounded := fun hd => (h.g_bounded hd).imp fun _ t j => t (Ward.shift i j u)
    g_uniform := fun hd b => (h.g_uniform hd b).comp ht hm
  }

namespace Draw

variable {r : Draw s σ A}

theorem scene_g_le (r : Draw s σ A) (l) {d} (hd : d.size ≤ s.cap) (j) :
    (r.scene l j).g d = encode s l (r.g d) j := ite_eq_left hd

theorem scene_dial (r : Draw s σ A) (l) (b a t) :
    r.scene l (b,dial a 0 t) = r.scene 0 (b,dial a 0 t) := by
  unfold scene encode
  simp [twist_dial]

theorem scene_sym (hr : r.Fine) (l j) : s.Symm (r.scene l j).g := by
  intro d hd x
  rw [scene_g_le _ _ hd]
  apply Matrix.ext; intro i k
  rw [Matrix.transpose_apply, encode_entry, encode_entry]
  exact integralZ_congr fun m _ =>
    congrArg (twist s l m j.2 * ·) ((hr.sym hd m ..).apply _ _)

variable [GenericTheory]

attribute [local zmove] LiftsOn.csmul

theorem scene_single (r : Draw s σ A) (hl : Spin s l)
    {d} (hd : d.size ≤ s.cap) {j}
    (h : ∀ m, m ≠ 0 → r.g d m j.1 (sky j.2) = 0) :
    (r.scene l j).g d = r.g d 0 j.1 (sky j.2) := by
  rw [scene_g_le _ _ hd]
  funext x
  rw [encode, Ink.countZ_single (m := 0) (by simp), hl.twist_zero, one_smul]
  intro m _ ne
  rw [h m ne]
  exact smul_zero _

theorem scene_head (hr : r.Fine) (hl : Spin s l) (j) :
    (r.scene l j).g 0 = s.venue (view j) := by
  rw [scene_single _ hl s.down_domain.zero]
  · exact hr.head ..
  · intro m ne
    rw [hr.supp s.down_domain.zero (by simpa using Multiset.card_pos.mpr ne)]
    rfl

theorem scene_bound (hr : r.Fine) (hl : Spin s l)
    {d} (hd : d.size ≤ s.cap) {p q} (hp : Price p (Ink.countZ A s.cap).mass)
    (hq : Price q (r.g d)) (j) :
    Price (p + q) ((r.scene l j).g d) := by
  rw [scene_g_le _ _ hd]
  intro x
  refine price_integralZ_finite hp ?_ ?_
  · zmove [hl.lifts_twist, hr.lifts hd] <;> zside
  · intro m _
    rw [← zero_add q]
    exact (price_twist ..).smul (hq m _ _ _)

variable [IntegrationTheory] [ElemTheory]

theorem valid (ws : Well s) (hr : r.Fine) (hl : Spin s l) :
    Ward.Valid (r.scene l) where
  works := ws.works
  mild := mild_view
  fine := {
    head := scene_head hr hl
    f_uniform := fun i => (ws.silent.false i).elim
    f_bounded := fun i => (ws.silent.false i).elim
    g_bounded := fun hd => by
      obtain ⟨_,hp⟩ := exists_price (Ink.countZ A s.cap).mass
      obtain ⟨_,hq⟩ := hr.bounded hd
      exact ⟨_, scene_bound hr hl hd hp hq⟩
    g_uniform := fun hd b => by
      simp only [scene_g_le _ _ hd, encode]
      apply uniform_integral
      · zmove [hl.lifts_twist, hr.lifts hd, lifts_sky] <;> zside
      · intro m
        refine (hl.uniform_twist ws.works.room_nonneg m).smul
          ((hr.uniform hd m b).comp
            (.pair (.pi (fun _ => .apply (.fst .id) _)) (.snd .id)) ?_)
        rintro x y ⟨p,h,hy⟩
        exact ⟨p,h,fun _ => hy.1 _,hy.2⟩
  }

theorem vary (hr : r.Fine) (hl : Spin s l) {d} (hd : d.size ≤ s.cap) (j x) :
    Ward.dot phi j (fun k => (r.scene l k).g d x) =
      encode s l (fun m => (KC.I * (l m : KC)) • r.g d m) j x := by
  obtain ⟨b,y⟩ := j
  rw [← dial_sky y]
  generalize sky y = a, y phi = p, y key = t
  let e u m := twist s l m (dial a (p+u) t)
  have he : Lifts (Function.uncurry e) := by
    unfold e; zmove [hl.lifts_twist, lifts_dial] <;> zside
  have de (u m) : HasDifZ (fun v => e v m) u 1 (e u m * (KC.I * (l m : KC))) := by
    simp only [e, twist, dial_key, dial_phi]
    simpa only [zero_mul, zero_add, one_mul, mul_zero, add_zero, mul_assoc] using
      (HasDifZ.const (ph s.cap m t)).mul
        (((HasDifZ.const p).add (HasDifZ.id (x := u) (v := 1))).mul
          (HasDifZ.const (l m))).phase
  let f m := r.g d m b a x
  have hf : Lifts f := by unfold f; zmove [hr.lifts hd]; zside
  let μ := Ink.countZ A s.cap
  have h : HasDifZ (fun u => ∫ᶻ m, e u m • f m ∂μ) 0 1
      (∫ᶻ m, (e 0 m * (KC.I * (l m : KC))) • f m ∂μ) := by
    apply hasDifZ_integralZ (g := fun u m => (e u m * (KC.I * (l m : KC))) • f m) .univ
    · exact (he.restrict _).csmul (.post (.snd .id) hf)
    · exact ((he.restrict _).mul (.mul (.const _) (.ofK (.post (.snd .id) hl.lifts)))).csmul
        (.post (.snd .id) hf)
    · intro u _ m _
      exact (de u m).linear ((LinearMap.toSpanSingleton KC _ (f m)).restrictScalars K)
  simpa only [Ward.dot, shift_phi_dial, scene_g_le _ _ hd, encode, sky_dial, f, e, add_zero,
    Pi.smul_apply, smul_smul, μ] using h.difZ

/-! ## Tape and exact reconstruction -/

variable (ws : Well s) (hr : r.Fine) (hl : Spin s l)
  (hp : Proper s P) (test : Tested s P r.g)
include ws hr hl hp test

theorem script : (r.scene l).Script view (film s l P) where
  fine := (valid ws hr hl).fine
  sky _ := rfl
  f i := (ws.silent.false i).elim
  g {d} hd i k := by
    simp only [scene_g_le _ _ hd, encode_entry]
    let f (m : Ink A) : Strip0 := fun b z => r.g d m b z.1 z.2 i k
    refine Hull.integral (F := fun m => atom s l m (f m)) ?_ ?_
    · intro b; unfold atom f; zmove [hl.lifts_twist, hr.lifts hd, lifts_sky] <;> zside
    · intro m _
      rcases le_or_gt m.card d.size with hm|hm
      · exact hp.film_atom hl hd hm (test hd m i k)
      unfold f atom
      rw [hr.supp hd hm]
      simpa only [Pi.zero_apply, Matrix.zero_apply, mul_zero] using!  Hull.zero

variable [HullTheory]

theorem script_shifted (u) :
    (Ward.shifted (r.scene l) phi u).Script view (film s l P) := by
  have h := script ws hr hl hp test
  exact {
    sky := by
      rintro ⟨b,y⟩; rw [← dial_sky y, Ward.shifted_apply, h.sky, shift_phi_dial]
      rfl
    g := fun hd i k => hp.shift hl hd (h.g hd i k) u
    f := fun i => (ws.silent.false i).elim
    fine := shift_fine h.fine phi u
  }

omit ws hr hl hp test
def frames (r : Draw s σ A) (l : Ink A → K) (d : MI (s.Tag σ)) (i k : Fin 4) : Screen :=
  fun b z => (r.scene l (b,z.1)).corr d z.2 i k

def framesB (r : Draw s σ A) (l : Ink A → K) (d : MI (s.Tag σ)) (i : Fin 4) : Screen :=
  fun b z => Ward.bonus (r.scene l) phi (b,z.1) d z.2 i

omit [GenericTheory] [IntegrationTheory] [ElemTheory] [HullTheory] in
theorem extract_frames (r : Draw s σ A) (l) (d i k m) :
    extract s m (r.frames l d i k) = fun b z => r.corr d m b z.1 z.2 i k := by
  unfold extract frames
  funext b z
  simp_rw [r.scene_dial l]
  rfl

omit [GenericTheory] [IntegrationTheory] [ElemTheory] [HullTheory] in
theorem extract_framesB (r : Draw s σ A) (l) (d i m) :
    extract s m (r.framesB l d i) = fun b z => r.fee l d m b z.1 z.2 i := by rfl

include ws hr hl hp test

theorem film_frames {d} (hd : d.size ≤ s.cap) (i k) :
    film s l P d (r.frames l d i k) :=
  ws.recordable.corr (hp.deck hl ws) (script ws hr hl hp test) ws.works.toSpecs
    ⟨hd, ws.silent.keep _⟩ i k

variable [WardTool]

theorem film_framesB {d} (hd : d.size ≤ s.cap) (i) :
    film s l P d (r.framesB l d i) :=
  ((valid ws hr hl).law.tape ws.recordable (hp.deck hl ws)
    (script_shifted ws hr hl hp test) ⟨hd,ws.silent.keep _⟩).bonus i

theorem archive : r.Archive l P where
  deck := hp.deck hl ws
  script := script ws hr hl hp test
  corr := by
    intro d hd m i k
    rw [← extract_frames r l d i k m]
    exact hp.extract_film hd (film_frames ws hr hl hp test hd i k) m
  fee hd m i := hp.extract_film hd (film_framesB ws hr hl hp test hd i) m

end Draw

def plain (s : Studio) : Test s σ A := fun _ _ => Hull.Good

theorem proper_plain [HullTheory] (ws : Well s) :
    Proper (σ := σ) (A := A) s (plain s) where
  stable _ _ := Hull.stable_good
  one _ := .const _
  zero _ _ _ := .const _
  mul _ _ _ h k b := (h b).mul (k b)
  signal := (ws.clear mild_lens).1 _
  echo h _ _ := ((ws.clear mild_lens).2 _ h).good
  translate := ⟨0, fun _ _ h x _ b =>
    .post (.pair (.fst .id) (.add (.snd .id) (.const x))) (h b)⟩
  wave _ _ := .const _

namespace Draw

variable {r : Draw s σ A}

theorem tested_plain (hr : r.Fine) : Tested s (plain s) r.g :=
  fun _ hd m i k b => ((hr.uniform hd m b).entry i k).lifts

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [HullTheory]
variable (ws : Well s) (hr : r.Fine) (hl : Spin s l)

section
variable {d : MI (s.Tag σ)} (hd : d.size ≤ s.cap)
include ws hr hl hd

theorem encode_corr (j) :
    (r.scene l j).corr d = encode s l (r.corr d) j := by
  funext x; apply Matrix.ext; intro i k
  rw [encode_entry]
  have H := replay_film hl hd
    (film_frames ws hr hl (proper_plain ws) (tested_plain hr) hd i k)
  unfold replay at H; simp_rw [extract_frames] at H
  exact (congrFun (congrFun H j.1) (j.2,x)).symm

omit hl in
theorem corr_supp {m} (hm : d.size < m.card) : r.corr d m = 0 := by
  funext b a x; apply Matrix.ext; intro i k
  have H := extract_film_out hd hm
    (film_frames ws hr (Spin.zero s) (proper_plain ws) (tested_plain hr) hd i k)
  rw [extract_frames] at H
  exact congrFun (congrFun H b) (a,x)

variable [WardTool]

theorem encode_fee (j) :
    Ward.bonus (r.scene l) phi j d = encode s l (r.fee l d) j := by
  funext x i
  rw [encode_apply]
  have H := replay_film hl hd
    (film_framesB ws hr hl (proper_plain ws) (tested_plain hr) hd i)
  exact (congrFun (congrFun H j.1) (j.2,x)).symm

theorem fee_supp {m} (hm : d.size < m.card) : r.fee l d m = 0 := by
  funext b a x i
  exact congrFun (congrFun (extract_film_out hd hm
    (film_framesB ws hr hl (proper_plain ws) (tested_plain hr) hd i)) b) (a,x)

end
end Draw

/-! ## Filters

We can run the two versions (unfiltered / filtered) in parallel,
using the Boolean slot. Then "one is the filter of the other" is
a tape constraint.
-/

def linked (s : Studio) (c : Ink A → KC) : Test s σ A :=
  fun _ m f => Hull.Good f ∧ ∀ z, f true z = c m * f false z

theorem FilterMask.proper [HullTheory] {c : Ink A → KC} (hc : FilterMask c)
    (ws : Well s) : Proper (σ := σ) s (linked s c) where
  stable {d m} _ _ := by
    let L (b : Bool) (f : Strip0) : Strip0 := fun _ => f b
    have hn b : Hull.IsNormal (L b) := Hull.normal_pull (fun _ => b) (fun _ => .id)
    have hu : Hull.IsNormal (fun f => (fun _ _ => c m) * L false f) :=
      (hn false).then (Hull.normal_mul (fun _ => .const _))
    refine (Hull.stable_good.comap_eq (hn true) hu).congr ?_
    exact fun f => ⟨fun h => ⟨h.1, fun z => congrFun (congrFun h.2 true) z⟩,
      fun h => ⟨h.1, funext fun _ => funext h.2⟩⟩
  one := ⟨fun _ => .const _, by simp [hc.zero]⟩
  zero _ _ := ⟨fun _ => .const _, by simp⟩
  mul _ _ _ hf hg := ⟨fun b => (hf.1 b).mul (hg.1 b),
    fun z => by simp only [Pi.mul_apply, hf.2, hg.2, hc.add]; exact mul_mul_mul_comm ..⟩
  signal h := ⟨(ws.clear mild_lens).1 _ h, fun _ => by rw [hc.zero, one_mul]; rfl⟩
  echo he _ _ hf := by
    refine ⟨((ws.clear mild_lens).2 _ he).good hf.1, fun z => ?_⟩
    simp only [Track.echo, lens, hf.2]
    exact ws.scale_echo he hf.1 _ _ false _
  translate := ⟨0, fun _ _ hf x _ => ⟨fun b =>
    .post (.pair (.fst .id) (.add (.snd .id) (.const x))) (hf.1 b), fun _ => hf.2 _⟩⟩
  wave _ := ⟨fun _ => .const _, by simp [hc.zero]⟩

namespace Draw

variable {r r' : Draw s σ A}

/-- Parallel draw. -/
def splice (r r' : Draw s σ A) (b : Bool) : Draw s σ A :=
  ⟨fun d m k => if k then r'.g d m b else r.g d m b⟩

theorem Fine.splice (hr : r.Fine) (hr' : r'.Fine) (b) :
    (r.splice r' b).Fine where
  supp hd hm := by
    funext k; cases k <;> simp [Draw.splice, hr.supp hd hm, hr'.supp hd hm]
  uniform hd m k := by
    cases k
    · exact hr.uniform hd m b
    · exact hr'.uniform hd m b
  bounded hd := by
    obtain ⟨q,hq⟩ := hr.bounded hd
    obtain ⟨q',hq'⟩ := hr'.bounded hd
    exact ⟨min q q', fun m k => by
      cases k
      · exact (hq m b).mono (min_le_left ..)
      · exact (hq' m b).mono (min_le_right ..)⟩
  lifts hd k := by cases k; exact hr.lifts hd b; exact hr'.lifts hd b
  head k := by cases k; exact hr.head b; exact hr'.head b
  sym := by intro d hd m k; cases k; exact hr.sym hd m b; exact hr'.sym hd m b

private theorem corr_eq {b b' : Bool} (h : ∀ y, r.scene 0 (b,y) = r'.scene 0 (b',y)) (d m) :
    r.corr d m b = r'.corr d m b' := by
  funext a x
  simp only [corr, decode, h]

private theorem fee_eq {b b' : Bool} (h : ∀ y, r.scene l (b,y) = r'.scene l (b',y)) (d m) :
    r.fee l d m b = r'.fee l d m b' := by
  have eq y : Ward.bonus (r.scene l) phi (b,y) = Ward.bonus (r'.scene l) phi (b',y) :=
    Ward.bonus_congr (fun _ => h _)
  funext a x i
  simp only [fee, decode, eq]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [HullTheory] [WardTool]

theorem filters (ws : Well s) (hr : r.Fine) (hr' : r'.Fine) (hl : Spin s l)
    {c} (hc : FilterMask c) (he : Filters s c r.g r'.g) :
    Filters s c r.corr r'.corr ∧ Filters s c (r.fee l) (r'.fee l) := by
  have run b := archive ws (hr.splice hr' b) hl (hc.proper ws)
    (by
      intro d hd m i k
      refine ⟨tested_plain (hr.splice hr' b) hd m i k, fun z => ?_⟩
      simp only [splice, he hd]
      rfl)
  have left b l y : r.scene l (b,y) = (r.splice r' b).scene l (false,y) := rfl
  have right b l y : r'.scene l (b,y) = (r.splice r' b).scene l (true,y) := rfl
  constructor
  · intro d hd m
    funext b
    rw [Pi.smul_apply, corr_eq (left b _),corr_eq (right b _)]
    funext a x
    apply Matrix.ext
    intro i k
    exact ((run b).corr hd m i k).2 (a,x)
  · intro d hd m
    funext b
    rw [Pi.smul_apply, fee_eq (left b _),fee_eq (right b _)]
    funext a x i
    exact ((run b).fee hd m i).2 (a,x)

end Draw

namespace Draw

omit [Finite σ] in
theorem take_ext {t t' : s.Take σ} (h : t.sky = t'.sky) (g : t.g = t'.g)
    (f : t.f = t'.f) : t = t' := by
  cases t; cases t'; cases h; cases g; cases f; rfl

/-- Apply a filter. -/
def tint (r : Draw s σ A) (c : Ink A → KC) : Draw s σ A :=
  ⟨fun d m => c m • r.g d m⟩

variable {r : Draw s σ A} {c : Ink A → KC}

/-- Passing to a filtered draw. -/
theorem Fine.tint [GenericTheory] (hr : r.Fine) (hc : FilterMask c) : (r.tint c).Fine where
  head b a := by simp [Draw.tint, hc.zero, hr.head]
  sym := fun _ hd m b a x => (hr.sym hd m b a x).smul (c m)
  supp hd hm := by simp [Draw.tint, hr.supp hd hm]
  bounded {d} hd := by
    obtain ⟨p,hp⟩ := (Ink.countZ A d.size).compact_set.exists_price_image (hc.lifts.restrict _)
    obtain ⟨q,hq⟩ := hr.bounded hd
    refine ⟨p+q, fun m => ?_⟩
    change Price _ (c m • _)
    rcases le_or_gt m.card d.size with hm|hm
    · exact (hp _ hm).smul (hq m)
    · rw [hr.supp hd hm, smul_zero]; exact .zero
  uniform hd m b := UniformZ.smul (.const (c m)) (hr.uniform hd m b)
  lifts hd b := (.csmul (.post (.fst .id) hc.lifts) (hr.lifts hd b))

end Draw

/-! ## Width of extracted coefficients -/

theorem uniform_extract [GenericTheory] [IntegrationTheory]
    {w : ℝ} {f : Screen} {b} (hu : UniformZ w (f b)) (s : Studio) (m : Ink A) :
    UniformZ w (extract s m f b) := by
  unfold extract rd
  by_cases hm : m.card ≤ s.cap
  · simp only [ite_eq_left hm]
    apply uniform_integral
    · zmove [@lifts_ph, hu.lifts, lifts_dial] <;> zside
    · intro t
      refine UniformZ.mul' (.const _) (hu.comp (.pair (.pi ?_) (.snd .id)) ?_)
      · rintro (i|j)
        · exact .apply (.fst .id) i
        · exact .const _
      · rintro x y ⟨p,hp,hy⟩
        refine ⟨p,hp,?_,hy.2⟩
        rintro (i|j)
        · exact hy.1 i
        · simp only [dial, Prod.fst_sub, Pi.sub_apply, Sum.elim_inr, sub_self]
          exact Price.zero
  · simp only [ite_eq_right hm]; exact .const _

section

variable [GenericTheory] [IntegrationTheory]
variable {f : Screen} {b} (hf : Lifts (f b)) (s : Studio)
include hf

theorem lifts_extract : Lifts (fun z : Ink A × Sky × K4 =>
    extract s z.1 f b z.2) := by
  unfold extract
  zmove [@lifts_rd, hf, lifts_dial] <;> zside

theorem price_extract {p} (hp : Price p (f b)) (m : Ink A) :
    Price p (extract s m f b) := by
  intro z
  exact price_rd _ (by zmove [hf, lifts_dial] <;> zside) (fun _ => hp _) _

end

namespace Draw

variable [GenericTheory] [IntegrationTheory] [ElemTheory]
variable {r : Draw s σ A} (ws : Well s) (hr : r.Fine)
include ws hr

theorem uniform_frames [RawTheory] [Logic.Theory] (hl : Spin s l)
    {d} (hd : d.size ≤ s.cap) (i k b) :
    UniformZ s.w (r.frames l d i k b) :=
  let v := valid ws hr hl
  ((ws.works.joint v.fine v.mild).corr hd b).entry i k

theorem uniform_framesB [WardTool] (hl : Spin s l)
    {d} (hd : d.size ≤ s.cap) (i b) :
    UniformZ s.w (r.framesB l d i b) :=
  (((valid ws hr hl).law.wide hd).bonus phi b).apply i

theorem sym_corr : Sym s r.corr := by
  have v := valid ws hr (Spin.zero s)
  intro d hd m b a x
  apply Matrix.ext
  intro i k
  simp only [Matrix.transpose_apply, corr, Matrix.of_apply, decode]
  congr 1
  funext t
  exact ((ws.works.symm (v.fine.at_seat _) (scene_sym hr _ _)).corr hd x).apply i k

variable [WardTool] (hl : Spin s l)
include hl

theorem no_wave [BonusTheory] {d} (hd : d.size ≤ s.cap)
    (hz : s.count s.wave d = 0) : r.corr d = 0 ∧ r.fee l d = 0 := by
  constructor
  · have z := fun j => (ws.works.no_wave
      ((valid ws hr (Spin.zero s)).fine.at_seat j) hd hz).2
    funext m b a x
    apply Matrix.ext; intro i k
    simp [corr, decode, z]
  · funext m b a x i
    simp [fee, decode, (valid ws hr hl).law.no_wave hd hz]

theorem quiet {b a}
    (h : ∀ ⦃d⦄, d.size ≤ s.cap → ∀ ⦃m⦄, m ≠ 0 → r.g d m b a = 0)
    (d m) : r.fee l d m b a = 0 := by
  have z t u : r.scene l (Ward.shift phi (b,dial a 0 t) u) = r.scene l (b,dial a 0 t) := by
    rw [shift_phi_dial]
    refine take_ext (Eq.refl (still a)) ?_ (Eq.refl 0)
    apply Series.ext; intro e
    by_cases he : e.size ≤ s.cap
    · rw [scene_single _ hl he, scene_single _ hl he]
      · rfl
      all_goals exact fun _ ne => h he ne
    · simp [scene_g, he]
  funext x i
  have b0 := fun t => ((valid ws hr hl).law.constant (z t) d x).bonus
  simp [fee, decode, b0]

end Draw

/-! ## Price recovery

To estimate a coefficient at a single multiset, apply a filter
that prunes to the finite set of its letters, simultaneously
multiplying by an exponential weight. Then we may do ordinary
price accounting. In particular, the encoding integral on the
filtered input has **no** cost from mass.
-/

def prune (w : Ink A → ℝ) (m n : Ink A) : KC :=
  (n.map (fun a => if a ∈ m then mon (-w {a}) else 0)).prod

theorem filter_prune (w : Ink A → ℝ) (m) : FilterMask (prune w m) where
  zero := by simp [prune]
  add := by simp [prune]
  lifts := by
    refine .ofK (LiftsOn.id.ms_prod ?_)
    have e a : (if a ∈ m then mon (-w {a}) else 0) =
        ∑ b ∈ m.toFinset, (if a = b then mon (-w {b}) else 0) := by simp
    simp_rw [e]
    exact .sum fun _ _ => .if_then_else (.eq (.snd .id) (.const _)) (.const _) (.const _)

omit [Reps A R] [Tabular A] in
theorem exact_prune {w : Ink A → ℝ} (hw : ∀ m n, w (m+n) = w m + w n)
    {m n} (h : n ⊆ m) : ExactPrice (-w n) (prune w m n) := by
  induction n using Multiset.induction_on with
  | empty =>
    have h0 : w 0 = 0 := by simpa using hw 0 0
    simpa [prune, h0] using ExactPrice.one (A := KC)
  | cons a n ih =>
    simp only [prune, Multiset.map_cons, Multiset.prod_cons, KC.ofK_mul,
      ite_eq_left (h (Multiset.mem_cons_self ..))]
    rw [← Multiset.singleton_add, hw, neg_add]
    exact (ExactPrice.mon _).ofK.mul (ih (fun _ hb => h (Multiset.mem_cons_of_mem hb)))

omit [Reps A R] [Tabular A] in
theorem prune_zero (w : Ink A → ℝ) {m n} (h : ¬ n ⊆ m) : prune w m n = 0 := by
  obtain ⟨a,ha,hb⟩ : ∃ a, a ∈ n ∧ a ∉ m := by
    by_contra! e; exact h (fun _ => e _)
  unfold prune
  rw [Multiset.prod_eq_zero, KC.ofK_zero]
  exact Multiset.mem_map.mpr ⟨a,ha,ite_eq_right hb⟩

omit [Zoom] [Reps A R] [Tabular A] in
theorem finite_prune (m : Ink A) (cap : ℕ) :
    Set.Finite {n | Multiset.card n ≤ cap ∧ n ⊆ m} := by
  induction cap with
  | zero =>
    exact (Set.finite_singleton 0).subset (fun n h => by simpa using h.1)
  | succ cap ih =>
    refine (((m.toFinset.finite_toSet.prod ih).image
      (fun p => Multiset.cons p.1 p.2)).insert 0).subset ?_
    intro n hn
    induction n using Multiset.induction_on with
    | empty => exact Or.inl rfl
    | cons a n _ =>
      exact Or.inr ⟨(a,n),
        ⟨Multiset.mem_toFinset.mpr (hn.2 (Multiset.mem_cons_self ..)),
          by simpa using hn.1, fun _ h => hn.2 (Multiset.mem_cons_of_mem h)⟩, rfl⟩

namespace Draw

variable [GenericTheory]
variable {p : MI (s.Tag σ) → ℝ} {w : Ink A → ℝ} {v e : ℝ} {r r' : Draw s σ A}
variable (hw : ∀ m n, w (m+n) = w m + w n)
include hw

theorem tint_price (l : Ink A → K) {F : Card s σ A KM} (h : Salary s p w e F)
    (m j) {d} (hd : d.size ≤ s.cap) (hne : d ≠ 0) :
    Price (p d + s.fee + e) (encode s l (fun n => prune w m n • F d n) j) := by
  intro x
  unfold encode
  have fs := finite_prune m s.cap
  rw [Ink.countZ_eq_sum (s := fs.toFinset) (fun _ hn => (fs.mem_toFinset.mp hn).1)]
  · refine Price.sum (fun n hn => ?_)
    simp only [Pi.smul_apply]
    have q := (price_twist s l n j.2).smul
      ((exact_prune hw (fs.mem_toFinset.mp hn).2).price.smul
        (h hd hne n j.1 (sky j.2) x))
    exact q.mono (by apply le_of_eq; abel)
  · intro n hc hn
    simp [prune_zero w (fun h => hn (fs.mem_toFinset.mpr ⟨hc,h⟩))]

theorem tint_paid (hs : s.Silent) (bp : s.Budget p) (ur : Salary s p w 0 r.g)
    (l m j) : ((r.tint (prune w m)).scene l j).Paid p where
  budget := bp
  f i := (hs.false i).elim
  g hd hn := by
    rw [scene_g_le _ _ hd, ← add_zero (p _ + _)]
    exact tint_price hw l ur m j hd hn

theorem tint_shift (hs : s.Silent)
    (u : Salary s p w e (fun d n b a => r.g d n b a - r'.g d n b a)) (l m j) :
    ((r.tint (prune w m)).scene l j).Shift
      ((r'.tint (prune w m)).scene l j) p e where
  sky := Eq.refl (view j)
  f i := (hs.false i).elim
  g := by
    intro d hd hn x
    simpa only [Series.sub_apply, scene_g_le _ _ hd, tint, encode, Pi.smul_apply,
      Pi.sub_apply, smul_sub, integralZ_sub] using tint_price hw l u m j hd hn x

variable [IntegrationTheory]

omit [Finite σ] in
/-- Recover price of one coefficient by reading a frame on
a filtered scene. -/
theorem retrieve {d m} {target q : ℝ} {f : Screen} {b a x} {z : KC}
    (le : p d + s.fee + target ≤ q)
    (hf : Lifts (f b)) (hp : Price q (f b))
    (eq : extract s m f b (a,x) = prune w m m * z) :
    Price (p d + s.fee + w m + target) z := by
  have h := price_extract hf s hp m (a,x)
  rw [eq] at h
  have hc := exact_prune hw (m := m) (n := m) (fun _ => id)
  have g := hc.inv.price.mul h
  rw [inv_mul_cancel_left₀ hc.ne_zero] at g
  exact g.mono (by linarith only [le])

omit hw [GenericTheory] [IntegrationTheory] in
theorem extract_sub (s : Studio) (m : Ink A) (f g : Screen) :
    extract s m (f-g) = extract s m f - extract s m g :=
  funext fun _ => funext fun _ => rd_sub ..

variable [ElemTheory] [HullTheory] [WardTool]
variable [RawTheory] [Logic.Theory] [BonusTheory]
variable (ws : Well s) (hr : r.Fine) (hl : Spin s l)

include ws hr hl

theorem receipt (bp : s.Budget p) (ur : Salary s p w 0 r.g) (hv : s.Premium p v) :
    r.Receipt l p w v := by
  let c := prune w
  have hc (m) : FilterMask (c m) := filter_prune ..
  have tint_eq (r : Draw s σ A) (m) : Filters s (c m) r.g (r.tint (c m)).g :=
    fun _ _ _ => rfl
  have fr m := hr.tint (hc m)
  have link m := filters ws hr (fr m) hl (hc m) (tint_eq r m)
  have vld m := valid ws (fr m) hl
  have seats m := (vld m).fine.at_seat
  have paid := tint_paid hw ws.silent bp ur l
  have wpos := ws.works.w_pos
  constructor
  · intro d hd hn m b a x i k
    apply retrieve hw _ (uniform_frames ws (fr m) hl hd i k b).lifts
      (fun z => (ws.works.bonus (seats m (b,z.1)) (paid m _) hv).2 hd hn z.2 i k)
      (a := a) (x := x)
    · rw [extract_frames, (link m).1 hd]; rfl
    · linarith only [wpos]
  · intro d hd hn m b a x i
    have p0 (j) := ((vld m).law.price (i := phi) (j := j) (fun _ => paid m _) hd).bonus hv
    apply retrieve hw _ (uniform_framesB ws (fr m) hl hd i b).lifts
      (fun z => p0 (b,z.1) z.2 i) (a := a) (x := x)
    · rw [extract_framesB, (link m).2 hd]; rfl
    · rw [Ward.quote_of_ne p hn]; exact le_of_eq (by abel)
  · intro r' e hr' ur' u
    have fr' m := hr'.tint (hc m)
    have link' m := filters ws hr' (fr' m) hl (hc m) (tint_eq r' m)
    have vld' m := valid ws (fr' m) hl
    have paid' := tint_paid hw ws.silent bp ur' l
    have sh := tint_shift hw ws.silent u l
    constructor
    · intro d hd hn m b a x i k
      have p0 j := (ws.works.bonus_lip (seats m j) ((vld' m).fine.at_seat j)
        (paid m _) (paid' m _) (sh m _) hv).2 hd hn
      apply retrieve hw _
        (f := (r.tint (c m)).frames l d i k - (r'.tint (c m)).frames l d i k)
        ((uniform_frames ws (fr m) hl hd i k b).lifts.sub
          (uniform_frames ws (fr' m) hl hd i k b).lifts)
        (fun z => p0 (b,z.1) z.2 i k) (b := b) (a := a) (x := x)
      · rw [extract_sub, extract_frames, extract_frames, (link m).1 hd, (link' m).1 hd]
        exact (mul_sub ..).symm
      · linarith only [wpos]
    · intro d hd hn m b a x i
      have p0 j := (((vld m).law.compare (vld' m)).lip (i := phi) (i' := phi)
        (j := j) (j' := j) (fun _ => paid m _) (fun _ => paid' m _) (fun _ => sh m _) hd).bonus hv
      apply retrieve hw _
        (f := (r.tint (c m)).framesB l d i - (r'.tint (c m)).framesB l d i)
        ((uniform_framesB ws (fr m) hl hd i b).lifts.sub
          (uniform_framesB ws (fr' m) hl hd i b).lifts)
        (fun z => p0 (b,z.1) z.2 i) (b := b) (a := a) (x := x)
      · rw [extract_sub, extract_framesB, extract_framesB, (link m).2 hd, (link' m).2 hd]
        exact (mul_sub ..).symm
      · rw [Ward.quote_of_ne p hn]; exact le_of_eq (by abel)

end Draw

/-! ## Crude bounds and regularity -/

omit [Reps A R] [Tabular A] in
theorem low_budget {Z : Type} (F : Z → Card s σ A KM)
    (h : ∀ ⦃d⦄, d.size ≤ s.cap → ∃ q, ∀ z, Price q (F z d)) :
    ∃ p, s.Budget p ∧ ∀ z, Salary s p 0 0 (F z) := by
  choose! q hq using @h
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => s.cost i - 2*s.fee)).bddBelow
  obtain ⟨b,hb⟩ := ((MI.cap s.cap).finite_toSet.image (fun d => @q d - s.fee)).bddBelow
  let c := min 0 (min a b)
  refine ⟨fun d => c * d.size, ⟨?_, ?_⟩, ?_⟩
  · intros; simp [mul_add]
  · intro i _
    simp only [MI.size_basis, Nat.cast_one, mul_one]
    exact add_le_of_le_sub_right (((min_le_right ..).trans (min_le_left ..)).trans
      (ha (Set.mem_range_self i)))
  · intro z d hd hn m
    simp only [Pi.zero_apply, add_zero]
    apply (hq hd z m).mono
    have h1 : (1:ℝ) ≤ d.size := by exact_mod_cast MI.size_pos.mpr hn
    have hc := mul_le_mul_of_nonpos_left h1 (show c ≤ 0 from min_le_left ..)
    rw [mul_one] at hc
    apply add_le_of_le_sub_right
    apply hc.trans
    exact ((min_le_right ..).trans (min_le_right ..)).trans (hb ⟨d,MI.mem_cap.mpr hd,rfl⟩)

namespace Draw

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [HullTheory]
variable [WardTool] [RawTheory] [Logic.Theory] [BonusTheory]
variable (ws : Well s)
include ws

theorem bounds {Z : Type} (r : Z → Draw s σ A)
    (hr : ∀ z, (r z).Fine) (h : ∀ ⦃d⦄, d.size ≤ s.cap → ∃ q, ∀ z, Price q ((r z).g d))
    (l : Z → Ink A → K) (hl : ∀ z, Spin s (l z)) {d} (hd : d.size ≤ s.cap) :
    (∃ q, ∀ z, Price q ((r z).corr d)) ∧
    (∃ q, ∀ z, Price q ((r z).fee (l z) d)) := by
  by_cases hn : d = 0
  · subst d
    have h0 z := no_wave ws (hr z) (hl z) hd (s.count_zero _)
    exact ⟨⟨0,fun z => (h0 z).1 ▸ Price.zero⟩, ⟨0,fun z => (h0 z).2 ▸ Price.zero⟩⟩
  obtain ⟨p,bp,u⟩ := low_budget _ h
  have hv : s.Premium p 0 := by intro i hi; simpa using bp.wave hi
  have recp z := receipt (fun _ _ => (zero_add _).symm) ws (hr z) (hl z) bp (u z) hv
  exact ⟨⟨_,fun z m => (recp z).corr hd hn m⟩,
    ⟨_,fun z m => (recp z).fee hd hn m⟩⟩

variable {r : Draw s σ A} (hr : r.Fine) (hl : Spin s l)
include hr hl

theorem regular : Regular s s.w r.corr ∧ Regular s s.w (r.fee l) := by
  have h d := bounds (d := d) ws (fun _ : Unit => r)
    (fun _ => hr) (fun _ hd => (hr.bounded hd).imp fun _ hh _ => hh)
    (fun _ => l) (fun _ => hl)
  exact ⟨{
    supp := fun hd => corr_supp ws hr hd
    bounded := fun hd => (h _ hd).1.imp fun _ hh => hh ()
    uniform := fun hd m b => UniformZ.matrix fun i k =>
      uniform_extract (uniform_frames ws hr (Spin.zero s) hd i k b) s m
    lifts := fun hd b => LiftsOn.matrix fun i k =>
      lifts_extract (uniform_frames ws hr (Spin.zero s) hd i k b).lifts s
  }, {
    supp := fun hd => fee_supp ws hr hl hd
    bounded := fun hd => (h _ hd).2.imp fun _ hh => hh ()
    uniform := fun hd m b => UniformZ.pi fun i =>
      uniform_extract (uniform_framesB ws hr hl hd i b) s m
    lifts := fun hd b => LiftsOn.pi fun i =>
      lifts_extract (uniform_framesB ws hr hl hd i b).lifts s
  }⟩

end Draw

/-! ## Covariance -/

section

variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V]
  [Cart V] [Module KC V] [IsScalarTower K KC V]

def vectorRead (s : Studio) (m : Ink A) (f : K → V) : V :=
  if m.card ≤ s.cap then
    ∫ᶻ t : K, ph s.cap m (-(span A s.cap * t)) • f (span A s.cap * t) ∂unitZ
  else 0

theorem map_read {W : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W]
    [Cart W] [Module KC W] [IsScalarTower K KC W]
    (s : Studio) (m : Ink A) (f : K → V) (L : V →ₗ[KC] W) :
    L (vectorRead s m f) = vectorRead s m (fun t => L (f t)) := by
  unfold vectorRead; split
  · simp only [map_integralZ_c, map_smul]
  · exact map_zero _

end

def turn (e : Rotate.Iso) : KM →ₗ[KC] KM :=
  (LinearMap.mulRight KC e.mc).comp (LinearMap.mulLeft KC e.mc.transpose)

namespace Draw

variable {r : Draw s σ A}

theorem corr_read (r : Draw s σ A) (d m b a x) :
    r.corr d m b a x =
      vectorRead s m (fun t => (r.scene 0 (b, dial a 0 t)).corr d x) :=
  Matrix.ext fun i k => (map_read s m (fun t => (r.scene 0 (b, dial a 0 t)).corr d x)
    (Matrix.entryLinearMap KC KC i k)).symm

theorem fee_read (r : Draw s σ A) (l d m b a x) :
    r.fee l d m b a x =
      vectorRead s m (fun t => Ward.bonus (r.scene l) phi (b, dial a 0 t) d x) :=
  funext fun i => (map_read (W := KC) s m
    (fun t => Ward.bonus (r.scene l) phi (b,dial a 0 t) d x) (LinearMap.proj i)).symm

theorem scene_cov (ws : Well s) {a a' e} (hg : Cov s a a' e r.g)
    (l b p t) :
    (r.scene l (b, dial a p t)).Cov (r.scene l (b, dial a' p t)) e where
  f i := (ws.silent.false i).elim
  g {d} hd := by
    simp only [scene_g_le _ _ hd]
    funext x
    change encode .. = turn e (encode s l _ _ (e.pos x))
    simp only [encode, sky_dial, map_integralZ_c, map_smul, twist, dial_key, dial_phi]
    exact integralZ_congr fun _ _ => by rw [hg hd]; rfl

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [WardTool]

theorem cov (ws : Well s) (hr : r.Fine) (hl : Spin s l)
    {a a' e} (hs : s.Sync (still a) (still a') e) (hg : Cov s a a' e r.g) :
    Cov s a a' e r.corr ∧
      ∀ ⦃d⦄, d.size ≤ s.cap → ∀ m b, r.fee l d m b a = Ward.pull e (r.fee l d m b a') := by
  constructor
  · intro d hd m b
    funext x
    change _ = turn e (r.corr d m b a' (e.pos x))
    rw [corr_read, corr_read, map_read]
    congr 1
    funext t
    have hf := (valid ws hr (Spin.zero s)).fine.at_seat
    exact congrFun ((hs.resp (hf _) (hf _) rfl rfl (scene_cov ws hg ..)).corr hd) x
  · intro d hd m b
    funext x
    change _ = Matrix.mulVecLin e.mc.transpose (r.fee l d m b a' (e.pos x))
    rw [fee_read, fee_read, map_read]
    congr 1
    funext t
    have v := valid ws hr hl
    refine congrFun (((v.law.compare v).cov (i := phi) (i' := phi)
      (j := (b,dial a 0 t)) (j' := (b,dial a' 0 t)) (e := e)
      (fun u => ?_) (fun u => ?_) (fun _ => scene_sym hr _ _) hd).bonus) x
    · rw [shift_phi_dial, shift_phi_dial]
      exact hs
    · rw [shift_phi_dial, shift_phi_dial]
      exact scene_cov ws hg ..

end Draw

/-! ## Conjugation

The multiset involution need not have the expected behavior on
the actual serialization variable. Instead we can incorporate
the desired character on one side of the comparison as a filter.
-/

def reversing (s : Studio) (t : K) (m : Ink A) : KC :=
  conj (ph s.cap m.flip t)

theorem filter_reversing (s : Studio) (t) :
    FilterMask (A := A) (reversing s t) where
  lifts := (lifts_ph _ (.ink_flip .id) (.const _)).conj
  zero := by simp [reversing]
  add := by simp [reversing, ph_add]

section
variable [GenericTheory]

theorem mirror_integral {F G : Ink A → KC} {cap : ℕ}
    (hf : Lifts F) (e : ∀ m, conj (F m) = G m.flip) :
    conj (integralZ (Ink.countZ A cap) F) = integralZ (Ink.countZ A cap) G := by
  rw [← Ink.countZ_flip (hf.restrict _), conj_integralZ]
  simp only [e, Ink.flip_flip]

theorem mirror_synth [IntegrationTheory] {F G : Ink A → KC}
    (hf : Lifts F) (hg : Lifts G) {m : Ink A} (hm : m.card ≤ s.cap)
    (h : ∀ t, conj (synth s.cap F t) =
      ∫ᶻ n, reversing s t n * G n ∂Ink.countZ A s.cap) :
    conj (F m) = G m.flip := by
  let J (n : Ink A) := conj (G n.flip)
  have hj : Lifts J := .conj (.post (.ink_flip .id) hg)
  have e : synth s.cap F = synth s.cap J := by
    funext t
    apply (starRingEnd KC).injective
    rw [h]
    symm; unfold synth
    refine mirror_integral ((lifts_ph _ .id (.const _)).mul hj) ?_
    simp [J, reversing]
  rw [← rd_synth_of_le hf hm, e, rd_synth_of_le hj hm]
  exact star_star _

namespace Draw

theorem scene_mirror (ws : Well s) {r : Draw s σ A} (hr : r.Fine)
    (hp : RealPair s r.g) (hl : Spin s l) (ha : ∀ m, l m.flip = -l m)
    (b a p t) :
    (r.scene l (b, dial a p t)).Pair
      ((r.tint (reversing s t)).scene l (b, dial a p 0)) where
  sky := Eq.refl (still a)
  f i := (ws.silent.false i).elim
  g := by
    intro d hd x i k
    rw [scene_g_le _ _ hd, scene_g_le _ _ ((ws.works.size_flip _).trans_le hd),
      encode_entry, encode_entry]
    simp only [sky_dial, tint, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    apply mirror_integral
    · zmove [hl.lifts_twist, hr.lifts hd b] <;> zside
    · intro m
      simp only [twist, dial_key, dial_phi, ph_origin, ha, mul_neg, map_mul, hp hd,
        KC.conj_phase, reversing, Ink.flip_flip, one_mul]
      rw [mul_assoc, mul_left_comm]

variable [IntegrationTheory] [ElemTheory] [HullTheory]
variable [WardTool] [RawTheory] [Logic.Theory] [BonusTheory]
variable (ws : Well s) {r : Draw s σ A} (hr : r.Fine) (hl : Spin s l)
include ws hr hl

theorem real_outputs (hp : RealPair s r.g) (ha : ∀ m, l m.flip = -l m)
    {d} (hd : d.size ≤ s.cap) (m b a x) :
    (∀ i k, conj (r.corr d m b a x i k) = r.corr (s.flip d) m.flip b a x i k) ∧
      (∀ i, conj (r.fee l d m b a x i) = r.fee l (s.flip d) m.flip b a x i) := by
  have hd' := (ws.works.size_flip _).trans_le hd
  obtain ⟨hc,hf⟩ := regular ws hr hl
  rcases le_or_gt m.card s.cap with hm|hm
  swap
  · have h0 := hd.trans_lt hm
    have h0' := hd'.trans_lt (hm.trans_eq (Ink.card_flip m).symm)
    rw [hc.supp hd h0, hf.supp hd h0, hc.supp hd' h0', hf.supp hd' h0']
    simp
  have hr' t := hr.tint (filter_reversing s t)
  have link t := filters ws hr (hr' t) hl (filter_reversing s t) (fun _ _ _ => rfl)
  have v := valid ws hr hl
  have v' t := valid ws (hr' t) hl
  have mir := scene_mirror ws hr hp hl ha b a

  constructor
  · intro i k
    refine mirror_synth (F := fun m => r.corr d m b a x i k)
      (G := fun m => r.corr (s.flip d) m b a x i k) ?_ ?_ hm (fun t => ?_)
    · zmove [hc.lifts hd b]; zside
    · zmove [hc.lifts hd' b]; zside
    · have eq := (ws.works.pair (v.fine.at_seat _) ((v' t).fine.at_seat _) (mir 0 t)).corr hd x i k
      rw [encode_corr ws hr hl hd, encode_corr ws (hr' t) hl hd',
        encode_entry, encode_entry] at eq
      simpa only [synth, twist_dial, ph_origin, sky_dial, (link t).1 hd', one_mul, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul] using eq
  · intro i
    refine mirror_synth (F := fun m => r.fee l d m b a x i)
      (G := fun m => r.fee l (s.flip d) m b a x i) ?_ ?_ hm (fun t => ?_)
    · zmove [hf.lifts hd b]; zside
    · zmove [hf.lifts hd' b]; zside
    · have eq := ((v.law.compare (v' t)).mirror (i := phi) (i' := phi)
        (j := (b,dial a 0 t)) (j' := (b,dial a 0 0))
        (fun u => by rw [shift_phi_dial, shift_phi_dial]; exact mir _ t) hd).bonus x i
      rw [encode_fee ws hr hl hd, encode_fee ws (hr' t) hl hd', encode_apply, encode_apply] at eq
      simpa only [synth, twist_dial, ph_origin, sky_dial, (link t).2 hd', one_mul, Pi.smul_apply,
        smul_eq_mul] using eq

/-! ## Draw law -/

theorem lawful : r.Law l where
  valid := valid ws hr hl
  scene_sym := scene_sym hr _
  vary := vary hr hl
  encode_corr := encode_corr ws hr hl
  encode_fee hd := encode_fee ws hr hl hd
  regular_corr := (regular ws hr hl).1
  regular_fee := (regular ws hr hl).2
  no_wave := no_wave ws hr hl
  quiet h := fun d _ => quiet ws hr hl h d
  sym_corr := sym_corr ws hr
  real_corr h := fun _ hd m b a x =>
    (real_outputs ws hr (Spin.zero s) h (fun _ => (neg_zero).symm) hd m b a x).1
  real_fee h ha := fun _ hd m b a x =>
    (real_outputs ws hr hl h ha hd m b a x).2
  cov := cov ws hr hl
  filters hr' := filters ws hr hr' hl
  receipt bp hw := receipt hw ws hr hl bp
  archive hp test := archive ws hr hl hp test

end Draw
end

/-! ## Simultaneous reads

To secure liftability across a tabular index of calls, we embed
them as slices of a single wider scene. This is just qualitative;
neither tape nor prices are needed on the larger call.
-/

namespace Album

abbrev Wide := Option Axis

def restrict (y : Wide → K) : Axis → K := fun i => y (some i)

def expand (y : Axis → K) (v : K) : Wide → K
  | some i => y i
  | none => v

theorem lifts_expand : Lifts (fun z : (Axis → K) × K => expand z.1 z.2) := by
  refine .pi ?_
  rintro (_|i)
  · exact .snd .id
  · exact .apply (.fst .id) i

theorem lifts_restrict : Lifts restrict := .pi (fun _ => .apply .id _)

def window (u : K) := (1+u).smoothTransition - u.smoothTransition

-- At ± unit and beyond this is zero.

theorem lifts_window : Lifts window :=
  .sub (.smoothTransition (.add (.const _) .id)) (.smoothTransition .id)

@[simp] theorem window_zero : window 0 = 1 := by simp [window]

theorem price_window (u) : Price 0 (window u) :=
  .sub (.smoothTransition _) (.smoothTransition _)

theorem uniform_window [ElemTheory] {w} (hw : 0 ≤ w) (v : K) :
    UniformZ w (fun z : Perch Wide => window (z.1 none - v)) where
  lifts := .post (.sub (.apply (.fst .id) _) (.const _)) lifts_window
  hol x f hf hm := by
    have p t (ht : t ∈ delta) : Price 0 (f t - f 0) := by
      rw [← sub_sub_sub_cancel_right (f t) (f 0) x]
      exact ((High.price (hm ht)).sub (High.price (hm zero_mem_delta))).mono hw
    have ar := (hf.fst.apply none).sub (.const v)
    refine Arc.sub (.smoothTransition (.add (.const _) ar) ?_) (.smoothTransition ar ?_)
    all_goals intro t ht; simpa using (p t ht).1 none

variable {Z T : Type} [Reps Z T] [Tabular Z]

def slot (z : Z) : K := ((exists_sidon Z 1).choose z : K)

theorem lifts_slot : Lifts (fun z : Z => slot z) :=
  Zed.lifts_val_iff.mpr (exists_sidon Z 1).choose_spec.1

theorem window_off {z z' : Z} (hne : z ≠ z') :
    window (slot z - slot z') = 0 := by
  have hz : slot z ≠ slot z' := by
    intro e
    apply hne
    simpa using (exists_sidon Z 1).choose_spec.2.2 {z} {z'} (by simp) (by simp)
      (by simpa using Zed.val_injective e)
  have hi i : IntK (slot (Z := Z) i) := Zed.int _
  unfold window
  rcases lt_or_gt_of_ne hz with lt|gt
  · have h := (hi z).add_one_le (hi z') lt
    rw [K.smoothTransition.zero_of_nonpos (by linarith only [h]),
      K.smoothTransition.zero_of_nonpos (by linarith only [h]), sub_self]
  · have h := (hi z').add_one_le (hi z) gt
    rw [K.smoothTransition.one_of_one_le (by linarith only [h]),
      K.smoothTransition.one_of_one_le (by linarith only [h]), sub_self]

variable (r : Z → Draw s σ A) (l : Z → Ink A → K)

def skyMap (j : Seat Bool Wide) := view (j.1, restrict j.2)

theorem mild : Mild skyMap := mild_pick (fun i => some (.inl i : Axis))

def layer (d : MI (s.Tag σ)) (b : Bool) (x : Perch Wide) (z : Z) : KM :=
  window (x.1 none - slot z) • ((r z).scene (l z) (b,restrict x.1)).g d x.2

def album : s.Scene σ Bool Wide :=
  ⟨fun j => ⟨skyMap j, ⟨fun d =>
    if d = 0 then s.venue (skyMap j) else
      fun x => integralZ (tabZ Z) (layer r l d j.1 (j.2,x))⟩, 0⟩⟩

theorem album_head (j) :
    (album r l j).g 0 = s.venue (skyMap j) := ite_eq_left rfl

theorem album_pos {d} (h : d ≠ 0) (j) :
    (album r l j).g d =
      fun x => integralZ (tabZ Z) (layer r l d j.1 (j.2,x)) := ite_eq_right h

variable [GenericTheory]

variable (ws : Well s) (hr : ∀ z, (r z).Fine) (hl : ∀ z, Spin s (l z))
include hr hl

theorem at_slot (z b y) :
    album r l (b,expand y (slot z)) = (r z).scene (l z) (b,y) := by
  refine Draw.take_ext rfl ?_ rfl
  apply Series.ext
  intro d
  by_cases hd : d = 0
  · subst d; rw [album_head, Draw.scene_head (hr z) (hl z)]; rfl
  rw [album_pos _ _ hd]
  funext x
  rw [tabInt_single z]
  · simp [layer, expand]; rfl
  · intro i ne
    simp [layer, expand, window_off ne.symm]

theorem bonus_slot (z b y) :
    Ward.bonus (album r l) (some phi) (b,expand y (slot z)) =
      Ward.bonus ((r z).scene (l z)) phi (b,y) := by
  apply Ward.bonus_congr
  intro t
  have eq : Ward.shift (some phi) (b,expand y (slot z)) t =
      (b, expand (Ward.shift phi (b,y) t).2 (slot z)) := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> simp [Ward.shift, expand, Pi.single_apply]
  rw [eq, at_slot r l hr hl]; rfl

variable [IntegrationTheory] [ElemTheory]
variable (hg : Joint s (fun z => (r z).g))
variable (h : Lifts (fun u : Z × Ink A => l u.1 u.2))
include ws hg h

attribute [local zmove] LiftsOn.csmul

theorem valid : Ward.Valid (album r l) := by
  have h0 {d} (hd : d.size ≤ s.cap) b : Lifts (Function.uncurry (layer r l d b)) := by
    unfold Function.uncurry layer
    simp_rw [Draw.scene_g_le _ _ hd, encode, twist]
    refine LiftsOn.smul (.post (.sub (.apply (.fst (.fst .id)) _)
      (.post (.snd .id) lifts_slot)) lifts_window) (.integralZ_finite ?_)
    zmove [@lifts_ph, lifts_restrict, h, lifts_sky, hg.lifts hd b] <;> zside
  refine ⟨ws.works, ?_, mild⟩
  refine ⟨album_head r l, ?_, fun i => (ws.silent.false i).elim, ?_,
    fun i => (ws.silent.false i).elim⟩
  · intro d hd b
    by_cases hz : d = 0
    · simp_rw [hz, album_head]
      exact ws.works.venue_joint mild b
    simp_rw [album_pos _ _ hz]
    apply uniform_integral (h0 hd b)
    intro z
    unfold layer
    apply UniformZ.ksmul (uniform_window ws.works.room_nonneg (slot z))
    have hu {scene : s.Scene σ Bool Axis} (hf : scene.Fine) : UniformZ s.room
        (fun x : Perch Wide => (scene (b,restrict x.1)).g d x.2) := by
      refine (hf.g_uniform hd b).comp (f := fun x : Perch Wide => (restrict x.1, x.2))
        (.pair (.pi (fun _ => .apply (.fst .id) _)) (.snd .id)) ?_
      rintro x y ⟨p,hp,hy⟩
      exact ⟨p,hp,fun _ => hy.1 _,hy.2⟩
    exact hu (Draw.valid ws (hr z) (hl z)).fine
  · intro d hd
    by_cases hz : d = 0
    · simp_rw [hz, album_head]
      exact ⟨_, fun _ => ws.works.venue_price _⟩
    simp_rw [album_pos _ _ hz]
    obtain ⟨_,hc⟩ := exists_price (tabCard Z)
    obtain ⟨_,hp⟩ := exists_price (Ink.countZ A s.cap).mass
    obtain ⟨_,hq⟩ := hg.bounded hd
    exact ⟨_, fun j x => price_tabInt (f := layer r l d j.1 (j.2,x)) hc
      ((h0 hd j.1).comp (f := fun z => ((j.2,x),z)) (.pair (.const (j.2,x)) .id) (Set.mapsTo_univ ..))
      (fun z => (price_window (j.2 none - slot z)).smul
        (Draw.scene_bound (hr z) (hl z) hd hp (hq z) (j.1, restrict j.2) x))⟩

variable [HullTheory] [WardTool] [RawTheory] [Logic.Theory] [BonusTheory]

theorem joint :
    Joint s (fun z => (r z).corr) ∧ Joint s (fun z => (r z).fee (l z)) := by
  have bd {d} := Draw.bounds ws r hr (fun _ => hg.bounded) l hl (d := d)
  have v := valid r l ws hr hl hg h
  refine ⟨⟨fun hd => (bd hd).1, ?_⟩, ⟨fun hd => (bd hd).2, ?_⟩⟩
  · intro d hd b
    apply LiftsOn.matrix
    intro i k
    have e z m a x : (r z).corr d m b a x i k =
        rd s.cap (fun t =>
          (album r l (b,expand (dial a 0 t) (slot z))).corr d x i k) m := by
      simp_rw [at_slot r l hr hl, Draw.scene_dial (r z) (l z)]; rfl
    simp_rw [e]
    have u := ((ws.works.joint v.fine v.mild).corr hd b).lifts
    apply lifts_rd _ (.fst (.snd .id))
    zmove [u, lifts_dial, lifts_expand, lifts_slot (Z := Z)] <;> zside
  · intro d hd b
    apply LiftsOn.pi
    intro i
    have u := ((v.law.wide hd).bonus (some phi) b).lifts
    unfold Draw.fee decode
    simp_rw [← bonus_slot r l hr hl]
    apply lifts_rd _ (.fst (.snd .id))
    zmove [u, lifts_dial, lifts_expand, lifts_slot (Z := Z)] <;> zside

end Album
end Ghost

theorem makeGhostTheory [GenericTheory] [IntegrationTheory] [ElemTheory]
    [HullTheory] [WardTool] [RawTheory] [Logic.Theory] [BonusTheory] :
    GhostTheory where
  law ws _ hr _ hl := Ghost.Draw.lawful ws hr hl
  joint ws r hr hg l hl h := Ghost.Album.joint r l ws hr hl hg h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeGhostTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
