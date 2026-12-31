module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Duo

/-!
# Parity and rotation

Two compatibilities of the carrier operator. We use the full screen
negation to isolate the pin sector. Also longitude rotations allow
transporting inversions, including rotation of the pin coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

variable {T : Troupe} {U : Tray T} {i : Clr}
variable {x y z : Vars} {l : Bool} {p : Camp T}

/-! ## Screen reflections -/

def prism (T : Troupe) (k : Fin 2) (z : Vars) : Vars :=
  { z with
    u := fun i j ψ => (T.role i).axisParity k • mirror k (z.u i j ψ)
    geo := fun i m => axisSign k (pinAxis m) * z.geo i m }

variable (k : Fin 2)

theorem Tray.Holds.prismatic (h : U.Holds z) : U.Holds (prism T k z) where
  off hi := by
    obtain ⟨m,f,u,n⟩ := h.off hi
    exact ⟨m,f,funext fun j => funext fun ψ => by simp [prism,u],n⟩
  harm := h.harm
  geo_off hi := funext fun _ => by simp [prism,h.geo_off hi]

theorem mirror_band {u : Orbital} {q} (h : Band q u) : Band q (mirror k u) :=
  let o := orth_axis k
  h.precomp o.equiv.toLinearMap (fun _ => o.price_iff.mp) (fun _ => o.price_iff.mpr)

theorem Tray.Room.prismatic {q} (h : U.Room q z) : U.Room q (prism T k z) :=
  { toHolds := h.toHolds.prismatic k
    m := h.m, f := h.f, mean := h.mean
    pm := h.pm, pf := h.pf, lm := h.lm, lf := h.lf
    u := fun i j ψ => by
      simp only [Wing,prism,(h.u i j ψ).eq,mirror_smul,mirror_comm 1 k]
      rw [smul_comm]
    lace := fun i j => {
      periodic := fun ψ _ hk => by simp only [prism,(h.lace i j).periodic ψ hk]
      lifts :=
        have a : Lifts (fun x : K × Y => axis k x.2) :=
          .pi fun _ => .mul (.const _) (.apply (.snd .id) _)
        .smul (.const ((T.role i).axisParity k))
          ((h.lace i j).lifts.comp (.pair (.fst .id) a) (fun _ _ => trivial))
      band := fun ψ => (mirror_band k (h.band i j ψ)).const_smul ((T.role i).axisParity k) } }

namespace Camp.Standard
variable (a : p.Standard)
include a

local notation "Tint" => fun i => Wing k (Species.axisParity (T.role i) k)
theorem tint (hi : T.Play i) (ψ) : Tint i (p.u i ψ) (p.u i ψ) :=
  Wing.centered k (a.centered hi ψ)

omit a in
theorem tint_sq (T : Troupe) (i) : ((T.role i).axisParity k)^2 = 1 := by
  rw [sq,Species.axisParity_mul]

theorem tint_pole (hi : T.Play i) (ψ m) :
    Tint i (p.pole i ψ m (p.u i ψ))
      (axisSign k (pinAxis m) • p.pole i ψ m (p.u i ψ)) := by
  change Wing _ _ _ _
  rw [Wing, Camp.pole,Troupe.dial,
    mirror_pinLead _ _ _ _ _ _ (a.soft hi ψ),(a.centered hi ψ).mirror_eq,
    pinLead_smul _ _ _ _ _ (a.soft hi ψ),smul_comm (axisSign ..) ((T.role i).axisParity k),
    smul_smul ((T.role i).axisParity k),Species.axisParity_mul,one_smul]

theorem tint_click (hi : T.Play i) (z : Vars) (ψ) :
    Tint i (p.click z.geo i ψ) (p.click (prism T k z).geo i ψ) := by
  unfold Camp.click Troupe.press
  refine Wing.sum fun m _ => ?_
  simp only [prism,mul_comm (axisSign ..),mul_smul]
  exact (a.tint_pole k hi ψ m).smul _

/-- Feeding source waves through a tint. -/
def Dyed (T : Troupe) (k : Fin 2) (v w : Swarm) :=
  ∀ i, T.Live i → ∀ j ψ, SoftZ (v i j ψ) ∧
    Wing k ((T.role i).axisParity k) (v i j ψ) (w i j ψ)

theorem dyed : Dyed T k p.uu p.uu :=
  fun _ hi _ ψ => ⟨a.soft hi.play ψ,a.tint k hi.play ψ⟩

theorem dye (hi : T.Play i) (d m ψ) {v v' w w' : Swarm} {u u'}
    (hu : SoftZ u) (t : Tint i u u') (g : Dyed T k v v') (h : Dyed T k w w') :
    Tint i (p.onSlot d m v w i ψ u) (p.onSlot d m v' w' i ψ u') := by
  have t : Wing _ _ _ _ := t
  unfold onSlot
  have b := (a.wpos hi ψ).ne'
  generalize p.width i ψ = q at *
  nth_rw 2 [←add_zero ψ]
  refine t.mass d _ ψ (.refl _) b hu (fun r hr j φ => ?_)
  rw [add_zero]
  have s := (T.mem_live _).mp hr
  exact ⟨(a.wpos s.play φ).ne',(g r s j φ).1,(h r s j φ).1,rfl,rfl,(g r s j φ).2,(h r s j φ).2⟩

theorem tint_wall (hi : T.Play i) (ψ d) :
    Tint i (p.wall d i ψ (p.u i ψ)) (p.wall d i ψ (p.u i ψ)) :=
  a.dye k hi _ _ _ (a.soft hi ψ) (a.tint k hi ψ) (a.dyed k) (a.dyed k)

variable (h : U.Room 1 z)
include h

local notation "vz" => p.tangent z.u
local notation "vz'" => p.tangent (Vars.u (prism T k z))

theorem feather (hi : T.Play i) (j ψ) : SoftZ (vz i j ψ) :=
  ((h.tangent a hi).clasp j ψ).band.softZ

theorem tint_tangent (hi : T.Play i) (j ψ) :
    Tint i (vz i j ψ) (vz' i j ψ) :=
  (a.tint k hi ψ).across rfl (tint_sq k T i) (a.soft hi ψ) (h.band i j ψ).softZ

theorem tint_source (hi : T.Play i) (ψ d) :
    Tint i (p.source z.m z.f vz d i ψ) (p.source z.m z.f vz' d i ψ) :=
  let g : Dyed T k vz vz' := fun _ r j φ =>
    ⟨a.feather h r.play j φ,a.tint_tangent k h r.play j φ⟩
  let b := a.dyed k
  let u := a.soft hi ψ
  let t := a.tint k hi ψ
  Wing.add (Wing.add (a.dye k hi _ _ _ u t b b) (a.dye k hi _ _ _ u t b b))
    (Wing.add (a.dye k hi _ _ _ u t g b) (a.dye k hi _ _ _ u t b g))

theorem tint_voice (hi : T.Play i) (ψ d) :
    p.voice z.m z.f vz' d i ψ = p.voice z.m z.f vz d i ψ :=
  congrArg KC.re ((a.tint k hi ψ).kip (a.tint_source k h hi ψ d) (tint_sq k T i)
    (a.soft hi ψ) (h.source a hi d ψ).band.softZ)

theorem tint_echo (hi : T.Play i) (j ψ) :
    p.echoWidth z.m z.f vz' i j ψ = p.echoWidth z.m z.f vz i j ψ := by
  rw [Camp.echoWidth,Camp.echoWidth,a.tint_voice k h hi,
    (a.tint_tangent k h hi j ψ).kip (a.tint_wall k hi ψ _) (tint_sq k T i) (a.feather h hi j ψ)
      (a.wall_clasp _ hi ψ (a.clasp hi ψ)).band.softZ]

theorem tint_state (hi : T.Play i) (j ψ) :
    Tint i (p.stateRow z.m z.f vz z.geo i j ψ)
      (p.stateRow z.m z.f vz' (prism T k z).geo i j ψ) := by
  have g := ((a.click_clasp hi z.geo ψ).sub (h.source a hi [] ψ)).sub
    (a.target_clasp hi (h.return_f i) [] j ψ)
  have t := a.tint_tangent k h hi j ψ
  exact Wing.sub ((a.tint k hi ψ).across
    (((a.tint_click k hi z ψ).sub (a.tint_source k h hi ψ [])).sub
      ((a.tint_wall k hi ψ _).smul _)) (tint_sq k T i) (a.soft hi ψ) g.band.softZ)
    ((a.dye k hi _ _ _ (a.feather h hi j ψ) t (a.dyed k) (a.dyed k)).sub (t.smul _))

omit h in
theorem pole_soft (hi : T.Play i) (ψ m) : SoftZ (p.pole i ψ m (p.u i ψ)) :=
  ((a.shade.pinned hi m).band stillSkid.x ψ).softZ

theorem tint_glance (hi : T.Play i) (m) :
    p.glance vz' i m = axisSign k (pinAxis m) * p.glance vz i m := by
  rw [Camp.glance,Camp.glance,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←integralZ_const_mul]
  refine integralZ_congr fun ψ _ => ?_
  rw [← (a.tint_pole k hi ψ m).kip (a.tint_tangent k h hi j ψ) (tint_sq k T i)
    (a.pole_soft hi ψ m) (a.feather h hi j ψ),kip2_real_left]
  unfold axisSign; split <;> simp

theorem tint_read :
    p.readout z.m z.f vz' = p.readout z.m z.f vz := by
  unfold Camp.readout
  refine congrArg (fun x => crowd T.live z.m / 2 +
    (audience T.live z.m p.centered + x) / p.total) ?_
  unfold audience
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun _ _ =>
    integralZ_congr fun ψ _ => by
      dsimp only
      rw [Camp.arrival,Camp.arrival,pitchfork,pitchfork,
        a.tint_voice k h ((T.mem_live _).mp hi).play]

open Principal.Tray

theorem prismatic (l) :
    U.mark p l (prism T k z) = prism T k (U.mark p l z) := by
  refine (U.marked ..).ext ((U.marked ..).prismatic k) (fun i hi => ?_)
    (fun i hi => funext fun j => ?_) (fun i hi => ?_) (fun i hi => ?_) ?_ (fun c => ?_)
  · change _ = (U.mark ..).m i
    rw [mark_m _ _ _ _ hi, mark_m _ _ _ _ hi]
    change p.massRow z.m z.f vz' z.nu z.b i = _
    funext j ψ
    rw [massRow,massRow,pitchfork,pitchfork,a.tint_voice k h (U.play hi)]
  · change _ = (U.mark ..).f i j
    rw [mark_f _ _ _ _ hi, mark_f _ _ _ _ hi]
    apply congrArg nc
    change p.clockRow z.m z.f vz' z.nu i j = _
    funext ψ
    rw [clockRow,clockRow,routed,routed,a.tint_echo k h (U.play hi)]
  · funext j ψ
    change Wing k _ ((U.mark ..).u i j ψ) _
    rw [mark_u _ _ _ _ hi, mark_u _ _ _ _ hi]
    have s := U.play hi
    exact (a.tint_state k h s j ψ).add ((a.tint k s ψ).alongside rfl (tint_sq k T i)
      (a.soft s ψ) (h.band i j ψ).softZ)
  · change _ = (U.mark ..).nu i
    rw [mark_nu _ _ _ _ hi,mark_nu _ _ _ _ hi]
    rfl
  · change z.b - (if l = true then p.readout z.m z.f vz' else 0) = _
    rw [a.tint_read k h]; rfl
  · have s : T.Pin (T.pin c) := ⟨c,rfl⟩
    funext m
    change _ = axisSign _ _ * (U.mark ..).geo (T.pin c) m
    rw [mark_geo _ _ _ _ s, mark_geo _ _ _ _ s]
    exact a.tint_glance k h s.live.play m

end Camp.Standard

/-- Both reflections. For odd data also switch sign. -/
def shadeSign (odd : Bool) : K := if odd then -1 else 1

def glass (T : Troupe) (odd : Bool) (z : Vars) :=
  shadeSign odd • prism T 1 (prism T 0 z)

variable {odd : Bool}

theorem glass_wave (T : Troupe) (odd : Bool) (z : Vars) (i j ψ y) :
    (glass T odd z).u i j ψ (-y) =
      (if odd then -(T.role i).parity else (T.role i).parity) • z.u i j ψ y := by
  have a : axis 0 (axis 1 (-y)) = y := by
    funext k; fin_cases k <;> simp [axis,axisSign]
  simp only [glass,Vars.smul_u,prism,Pi.smul_apply,axisParity0,axisParity1,one_smul,mirror_apply,
    a,smul_smul,shadeSign]
  split <;> simp

theorem glass_geo (T : Troupe) (odd : Bool) (z : Vars) :
    (glass T odd z).geo = -(shadeSign odd • z.geo) := by
  have a (k) : axisSign 1 k * axisSign 0 k = -1 := by
    fin_cases k <;> simp [axisSign]
  funext i m
  simp only [glass,Vars.smul_geo,prism,Pi.smul_apply,Pi.neg_apply,
    ←mul_assoc (axisSign ..),a,neg_one_mul,smul_neg]

theorem parity_of_glass (h : glass T odd z = z) : Parity T odd z where
  wave {i} _ j ψ y := by simpa only [h] using glass_wave T odd z i j ψ y
  geo o := by simpa [glass_geo,shadeSign,o,neg_eq_self] using congrArg Vars.geo h
  scalar o := by
    refine ⟨?_,?_,?_,?_⟩
    · funext i j ψ
      simpa [glass,prism,shadeSign,o,neg_eq_self] using congrArg (fun v => v.m i j ψ) h
    · funext i j ψ
      simpa [glass,prism,shadeSign,o,neg_eq_self] using congrArg (fun v => v.f i j ψ) h
    · simpa [glass,prism,shadeSign,o,neg_eq_self] using congrArg Vars.nu h
    · simpa [glass,prism,shadeSign,o,neg_eq_self] using congrArg Vars.b h

theorem Parity.glass_eq (a : Parity T odd z) (g : U.Holds z) : glass T odd z = z := by
  refine (((g.prismatic 0).prismatic 1).smul _).toCut.ext g.toCut ?_ ?_ (fun i hi => ?_) ?_ ?_ ?_
  · cases odd <;> simp [prism,shadeSign]
    simp [(a.scalar rfl).1]
  · cases odd <;> simp [prism,shadeSign]
    simp [(a.scalar rfl).2.1]
  · funext j ψ y
    rw [←neg_neg y, a.wave (U.play hi)]
    exact glass_wave T odd z i j ψ (-y)
  · cases odd <;> simp [prism,shadeSign]
    simp [(a.scalar rfl).2.2.1]
  · cases odd <;> simp [prism,shadeSign]
    simp [(a.scalar rfl).2.2.2]
  · change (glass ..).geo = _
    cases odd <;> simp [glass_geo,shadeSign]
    rw [a.geo rfl,neg_zero]

namespace Tray.Answer

theorem parity (h : U.Answer p l y z) (a : p.Standard)
    (only : ∀ w, U.Answer p l y w → w = z) (g : Parity T odd y) : Parity T odd z :=
  parity_of_glass (only _ {
    room := ((h.room.prismatic 0).prismatic 1).smul _
    eq := by
      rw [glass,mark_smul,a.prismatic _ (h.room.prismatic _),a.prismatic _ h.room,h.eq]
      exact g.glass_eq (U := U) (by rw [←h.eq]; exact U.marked ..)
  })

end Tray.Answer

/-! ## Longitude rotations -/

/-- Rotation for the pin slots. -/
def compass (θ : K) :=
  arr4 (arr4 1 0 0 0) (arr4 0 1 0 0)
    (arr4 0 0 θ.cos (-θ.sin)) (arr4 0 0 θ.sin θ.cos)

theorem compass_neg (θ m n) : compass (-θ) m n = compass θ n m := by
  fin_cases m <;> fin_cases n <;> try rfl
  all_goals simp [compass]

theorem compass_turn (θ g i m) :
    GeoVec.turn θ g i m = ∑ n, compass θ m n * g i n := by
  fin_cases m <;> simp [GeoVec.turn,compass,Fin.sum_univ_four,sub_eq_add_neg]

theorem compass_pin (R σ d ψ θ m u) :
    pinLead R σ d (ψ+θ) m u =
      ∑ n, compass θ m n • pinLead R σ d ψ n u := by
  fin_cases m <;> simp [compass,pinLead,Fin.sum_univ_four,K.sin_add,K.cos_add]
  all_goals module

theorem Troupe.press_turn (T : Troupe) (i d ψ θ g u) :
    T.press i d ψ (GeoVec.turn (-θ) g i) u = T.press i d (ψ+θ) (g i) u := by
  simp only [press,dial,compass_pin,compass_turn,compass_neg,Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (compass ..)]

def ahead (δ : K) (z : Vars) : Vars :=
  { z with
    m := fun i j ψ => z.m i j (ψ+δ)
    f := fun i j ψ => z.f i j (ψ+δ)
    u := fun i j ψ => z.u i j (ψ+δ)
    geo := GeoVec.turn (-δ) z.geo
    harm := fun w j ψ => z.harm w j (ψ+δ) }

theorem turn_eq (δ : K) (z : Vars) : z.turn (-δ) = ahead δ z := by
  simp only [Vars.turn,sub_neg_eq_add,ahead]

theorem Returns.ahead {m} (h : Returns m) (δ) :
    Returns (fun j ψ => m j (ψ+δ)) :=
  fun j ψ => by dsimp only; rw [add_right_comm,h]

theorem Wings.ahead {s w} (h : Wings s w) (δ) :
    Wings s (fun j ψ => w j (ψ+δ)) :=
  fun j ψ => by dsimp only; rw [add_right_comm ψ K.pi]; exact h j _

namespace Tray

theorem Holds.advance (h : U.Holds z) (δ) : U.Holds (ahead δ z) where
  off hi := by
    obtain ⟨m,f,u,n⟩ := h.off hi
    simp only [ahead,m,f,u]
    exact ⟨rfl,rfl,rfl,n⟩
  harm := by simp [ahead,h.harm]; rfl
  geo_off hi := funext fun m => by simp [ahead,compass_turn,h.geo_off hi]

theorem Room.advance {q} (h : U.Room q z) (δ) : U.Room q (ahead δ z) where
  toHolds := h.toHolds.advance δ
  m i := (h.m i).ahead δ
  f i := (h.f i).ahead δ
  u i := (h.u i).ahead δ
  mean i j := (circleZ_translate δ (h.pf i j) (h.lf i j)).trans (h.mean i j)
  pm i j := (h.pm i j).translate δ
  pf i j := (h.pf i j).translate δ
  lm i j := (h.lm i j).comp (.add .id (.const δ)) (fun _ _ => trivial)
  lf i j := (h.lf i j).comp (.add .id (.const δ)) (fun _ _ => trivial)
  lace i j :=
    ⟨(h.lace i j).periodic.translate δ,
     (h.lace i j).lifts.comp (.pair (.add (.fst .id) (.const δ)) (.snd .id)) (fun _ _ => trivial),
     fun _ => h.band ..⟩

theorem Room.energy_ahead {q} (h : U.Room q z) (δ i) :
    (ahead δ z).energy i = z.energy i :=
  Finset.sum_congr rfl fun j _ => circleZ_translate δ (h.pm i j) (h.lm i j)

end Tray

namespace Camp.Shifted
variable {p' : Camp T} {δ : K} (w : p.Shifted δ p')
include w

theorem wide (hi : T.Play i) (ψ) :
    p'.width i ψ = p.width i (ψ+δ) := by rw [width,width,w.f hi]

theorem span (hi : T.Play i) (ψ) :
    p'.D i ψ = p.D i (ψ+δ) := by rw [D,D,w.f hi]

def Trail (T : Troupe) (δ : K) {A : Type} (g' g : Clr → Fin 2 → K → A) :=
  ∀ i, T.Play i → ∀ j ψ, g' i j ψ = g i j (ψ+δ)

theorem trail_mm : Trail T δ p'.mm p.mm := fun _ hi _ => w.m hi
theorem trail_uu : Trail T δ p'.uu p.uu := fun _ hi _ => w.u hi

theorem mass (d) {m' m g' g v' v} (hm : Trail T δ m' m)
    (hg : Trail T δ g' g) (hv : Trail T δ v' v) (l r ψ u) :
    T.massOp T.live d p'.ww m' g' v' l r ψ u =
      T.massOp T.live d p.ww m g v l r (ψ+δ) u := by
  rw [←T.mass_shift]
  refine T.mass_congr _ _ _ _ _ _ (fun i hi _ => ?_)
  have s := ((T.mem_live i).mp hi).play
  exact ⟨funext fun _ => funext (w.wide s),funext fun j => funext (hm i s j),
    funext fun j => funext (hg i s j),funext fun j => funext (hv i s j)⟩

theorem slot (hi : T.Play i) (d) {m' m g' g v' v} (hm : Trail T δ m' m)
    (hg : Trail T δ g' g) (hv : Trail T δ v' v) (ψ u) :
    p'.onSlot d m' g' v' i ψ u = p.onSlot d m g v i (ψ+δ) u := by
  rw [onSlot,onSlot,w.wide hi,w.mass d hm hg hv]

theorem sky (d l r ψ u) : p'.field d l r ψ u = p.field d l r (ψ+δ) u :=
  w.mass d w.trail_mm w.trail_uu w.trail_uu _ _ _ _

theorem wall_turn (hi : T.Play i) (d ψ u) :
    p'.wall d i ψ u = p.wall d i (ψ+δ) u :=
  w.slot hi d w.trail_mm w.trail_uu w.trail_uu _ _

theorem expect_turn (hi : T.Play i) (d ψ) :
    p'.expect d i ψ = p.expect d i (ψ+δ) := by
  rw [expect,expect,w.u hi,w.wall_turn hi]

theorem bump_turn (hi : T.Play i) (ψ) :
    p'.bump i ψ = p.bump i (ψ+δ) := by rw [bump,bump,w.expect_turn hi]

theorem raised_turn (hi : T.Play i) (ψ) :
    p'.raised i ψ = p.raised i (ψ+δ) := by rw [raised,raised,w.h hi,w.bump_turn hi]

section
variable (z)

local notation "z'" => ahead δ z
local notation "vz" => p.tangent z.u
local notation "vz'" => p'.tangent (Vars.u z')

theorem v_turn : Trail T δ vz' vz := by
  intro i hi j ψ
  rw [tangent,tangent,w.u hi]; rfl

theorem ratio_turn (hi : T.Play i) (j ψ) :
    p'.ratio (z').f i j ψ = p.ratio z.f i j (ψ+δ) := by
  rw [ratio,ratio,w.f hi]; rfl

theorem shrink_turn (hi : T.Play i) (j ψ) :
    p'.shrink (z').f i j ψ = p.shrink z.f i j (ψ+δ) := by
  rw [shrink,shrink,w.ratio_turn z hi]

theorem source_turn (hi : T.Play i) (d ψ) :
    p'.source (z').m (z').f vz' d i ψ = p.source z.m z.f vz d i (ψ+δ) := by
  unfold source knock trade
  rw [w.u hi]
  have tx : Trail T δ (z').m z.m := fun _ _ _ _ => rfl
  have ts : Trail T δ (p'.mm * p'.shrink (z').f) (p.mm * p.shrink z.f) :=
    fun i s j φ => congrArg₂ (·*·) (w.trail_mm i s j φ) (w.shrink_turn z s j φ)
  rw [w.slot hi _ tx w.trail_uu w.trail_uu,
    w.slot hi _ ts w.trail_uu w.trail_uu,
    w.slot hi _ w.trail_mm (w.v_turn z) w.trail_uu,
    w.slot hi _ w.trail_mm w.trail_uu (w.v_turn z)]

theorem voice_turn (hi : T.Play i) (d ψ) :
    p'.voice (z').m (z').f vz' d i ψ = p.voice z.m z.f vz d i (ψ+δ) := by
  rw [voice,voice,w.u hi,w.source_turn z hi]

theorem echo_turn (hi : T.Play i) (j ψ) :
    p'.echoWidth (z').m (z').f vz' i j ψ = p.echoWidth z.m z.f vz i j (ψ+δ) := by
  rw [echoWidth,echoWidth,w.voice_turn z hi,w.shrink_turn z hi,w.expect_turn hi,
    w.v_turn z i hi,w.u hi,w.wall_turn hi]

theorem clock_turn (hi : T.Play i) (j ψ) :
    p'.clockRow (z').m (z').f vz' (z').nu i j ψ =
      p.clockRow z.m z.f vz z.nu i j (ψ+δ) := by
  rw [clockRow,clockRow,routed,routed,w.echo_turn z hi,w.ratio_turn z hi,
    w.raised_turn hi,w.h hi,w.m hi,w.f hi]
  rfl

theorem click_turn (hi : T.Play i) (ψ) :
    p'.click (z').geo i ψ = p.click z.geo i (ψ+δ) := by
  rw [click,click,w.span hi,w.u hi]
  exact T.press_turn ..

theorem state_turn (hi : T.Play i) (j ψ) :
    p'.stateRow (z').m (z').f vz' (z').geo i j ψ =
      p.stateRow z.m z.f vz z.geo i j (ψ+δ) := by
  simp only [stateRow,target,diagonal,cost,w.u hi,w.click_turn z hi,w.source_turn z hi,
    w.shrink_turn z hi,w.wall_turn hi,w.expect_turn hi,w.v_turn z i hi]

variable {z} (r : U.Room 1 z)
include r

theorem chorus_turn (l ψ) :
    p'.chorus T.live (z').m l ψ = p.chorus T.live z.m l (ψ+δ) := by
  unfold chorus
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [←congrFun (p.classic_shift _ _ (r.pm i j) (r.lm i j) δ) ψ]
  rw [classic,classic,w.key]
  rfl

theorem pitch_turn (hi : T.Play i) (ψ) :
    p'.pitchfork (z').m (z').f vz' i ψ = p.pitchfork z.m z.f vz i (ψ+δ) := by
  rw [pitchfork,pitchfork,w.chorus_turn r,w.voice_turn z hi]

theorem arrival_turn (hi : T.Play i) (j ψ) :
    p'.arrival (z').m (z').f vz' i j ψ = p.arrival z.m z.f vz i j (ψ+δ) := by
  rw [arrival,arrival,w.pitch_turn r hi,w.ratio_turn z hi,w.bump_turn hi]

end

end Camp.Shifted

def RoundTrip (f : K → K) := PeriodicAngle f ∧ Lifts f

theorem RoundTrip.translate {f g} {δ} (h : RoundTrip f) (e : ∀ ψ, g ψ = f (ψ+δ)) :
    integralZ circleZ g = integralZ circleZ f := by rw [funext e,circleZ_translate δ h.1 h.2]

theorem RoundTrip.mul {f g} (h : RoundTrip f) (k : RoundTrip g) :
    RoundTrip (fun ψ => f ψ * g ψ) := ⟨h.1.mul k.1,h.2.mul k.2⟩

namespace Camp

def wink (p : Camp T) (v : Swarm) (i j m ψ) :=
  (kip2 (p.pole i ψ m (p.u i ψ)) (v i j ψ)).re

/-- Qualitative hypotheses for the rotation argument. -/
structure Circle (p : Camp T) (U : Tray T) (z : Vars) : Prop extends U.Room 1 z where
  base {i : Clr} : T.Play i → RoundTrip (p.m i)
  clock {i : Clr} : U.has i → ∀ j, RoundTrip (p.clockRow z.m z.f (p.tangent z.u) z.nu i j)
  center {i : Clr} : T.Live i → ∀ j, RoundTrip (p.centered i j)
  arrive {i : Clr} : T.Live i → ∀ j, RoundTrip (p.arrival z.m z.f (p.tangent z.u) i j)
  wink {i : Clr} : T.Pin i → ∀ j m, RoundTrip (p.wink (p.tangent z.u) i j m)

namespace Shifted
variable {p' : Camp T} {δ : K} (w : p.Shifted δ p') (r : p.Circle U z)
include w r

local notation "z'" => ahead δ z
local notation "vz" => p.tangent z.u
local notation "vz'" => p'.tangent (Vars.u z')

theorem total_turn : p'.total = p.total := by
  unfold total
  refine Finset.sum_congr rfl fun i hi => congrArg (2 * ·) ?_
  have s := ((T.mem_live _).mp hi).play
  exact (r.base s).translate (w.m s)

theorem center_turn (hi : T.Play i) (j ψ) :
    p'.centered i j ψ = p.centered i j (ψ+δ) := by
  rw [centered,centered,w.total_turn r,w.relative hi]

omit w in
theorem crowd_turn (δ : K) :
    crowd T.live (ahead δ z).m = crowd T.live z.m :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    circleZ_translate δ (r.pm i j) (r.lm i j)

theorem cheap_turn :
    audience T.live (z').m p'.centered = audience T.live z.m p.centered := by
  unfold audience
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  have s := (T.mem_live _).mp hi
  have m : RoundTrip (z.m i j) := ⟨r.pm i j,r.lm i j⟩
  exact (m.mul (r.center s j)).translate (δ := δ)
    (fun ψ => congrArg₂ (·*·) rfl (w.center_turn r s.play j ψ))

theorem high_turn :
    audience T.live p'.mm (p'.arrival (z').m (z').f vz') =
      audience T.live p.mm (p.arrival z.m z.f vz) := by
  unfold audience
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  have s := (T.mem_live _).mp hi
  exact ((r.base s.play).mul (r.arrive s j)).translate (δ := δ)
    (fun ψ => congrArg₂ (·*·) (w.m s.play ψ) (w.arrival_turn r.toRoom s.play j ψ))

theorem read_turn : p'.readout (z').m (z').f vz' = p.readout z.m z.f vz := by
  rw [readout,readout,w.total_turn r,crowd_turn r δ,w.cheap_turn r,w.high_turn r]

omit r in
theorem pole_turn (hi : T.Play i) (ψ m v) :
    p'.pole i ψ m v =
      ∑ n, compass (-δ) m n • p.pole i (ψ+δ) n v := by
  unfold pole Troupe.dial
  rw [w.span hi,←compass_pin,add_neg_cancel_right]

omit r in
theorem wink_turn (hi : T.Play i) (j m ψ) :
    p'.wink vz' i j m ψ =
      ∑ n, compass (-δ) m n * p.wink vz i j n (ψ+δ) := by
  simp only [wink,w.u hi,w.pole_turn hi,w.v_turn z i hi,kip2_sum_left,
    kip2_real_left,KC.re_sum,KC.smul_re]

theorem glance_turn (hi : T.Pin i) (m) :
    p'.glance vz' i m =
      ∑ n, compass (-δ) m n * p.glance vz i n := by
  let f j n ψ := p.m i ψ * (2 * p.wink vz i j n ψ)
  have s := hi.live.play
  have g (j n) : RoundTrip (f j n) := (r.base s).mul
    (.mul (f := fun _ => 2) ⟨.const _,.const _⟩ (r.wink hi j n))
  unfold glance
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin 4)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∫ᶻ ψ, p'.m i ψ * (2 * p'.wink vz' i j m ψ) ∂circleZ) =
    ∑ n, compass (-δ) m n * integralZ circleZ (f j n)
  trans ∫ᶻ ψ, ∑ n, compass (-δ) m n * f j n (ψ+δ) ∂circleZ
  · refine integralZ_congr fun ψ _ => ?_
    rw [w.m s,w.wink_turn s,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [f]; ring
  · rw [integralZ_sum _ _ (fun n ψ => compass (-δ) m n * f j n (ψ+δ))]
    exact Finset.sum_congr rfl fun n _ => by
      rw [integralZ_const_mul,circleZ_translate δ (g j n).1 (g j n).2]

open Principal.Tray

theorem advance_mark (l) :
    U.mark p' l z' = ahead δ (U.mark p l z) := by
  refine (U.marked ..).ext ((U.marked ..).advance _) (fun i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) ?_ (fun c => ?_)
  · funext j ψ
    change _ = (U.mark ..).m i j _
    have s := U.play hi
    rw [mark_m _ _ _ _ hi, mark_m _ _ _ _ hi,massRow,massRow,
      w.pitch_turn r.toRoom s,w.raised_turn s,w.f s]; rfl
  · funext j ψ
    change _ = (U.mark ..).f i j _
    rw [mark_f _ _ _ _ hi, mark_f _ _ _ _ hi,funext (w.clock_turn z (U.play hi) j),
      nc_shift (r.clock hi j).1 (r.clock hi j).2]
  · funext j ψ
    change _ = (U.mark ..).u i j _
    have s := U.play hi
    simp only [mark_u _ _ _ _ hi,Pi.add_apply,w.state_turn z s,parallel,w.u s]
    rfl
  · change _ = (U.mark ..).nu i
    rw [mark_nu _ _ _ _ hi,mark_nu _ _ _ _ hi,r.toRoom.energy_ahead]
  · change _ = (U.mark ..).b
    rw [mark_b,mark_b,w.read_turn r]; rfl
  · funext m
    change _ = GeoVec.turn _ _ _ _
    have s : T.Pin (T.pin c) := ⟨c,rfl⟩
    simp only [compass_turn,mark_geo _ _ _ _ s,w.glance_turn r s]

theorem answer (h : U.Answer p l y z) :
    U.Answer p' l (y.turn (-δ)) (z.turn (-δ)) := by
  rw [turn_eq,turn_eq]
  exact ⟨h.room.advance δ, by rw [w.advance_mark r,h.eq]⟩

end Shifted
end Camp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
