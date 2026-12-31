module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Course
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# The court

Optics used in probing. We work with a gallery and a "real" metric
agreeing with the site's I metric in the keyhole. Everything at
non-positive gap is automatically here. Track shadows between the
two metrics, in particular the tracks required by mark privacy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb hiding Phase Program
open Geometry Cal Code Bichar Set Stab Filter Topology

structure Court where
  env : Env
  s : Site
  G : Gallery
  g : Met
  geo : MarkedGeo env.circuit s.P Sector.R s.i s.shell.sheet s.shell.src s.shell.sink s.program
  marks : IsMarked (env.job s.P) s.i s.program
  band : IBand s.shell.sheet
  grand : Grand env true s G
  beams : BeamLaws env.farm (cap true) s.shell
  eqOn : EqOn s.i g keyhole

namespace Court

variable (l : Court)
abbrev i := l.s.i
abbrev c := l.env.circuit
abbrev p := l.s.program
abbrev H := l.s.shell.sheet
abbrev P := l.s.P
abbrev dag := l.geo.dag

def ofSite [SiteCore] [SiteData] [SiteAssets] [HeaderFace] [BeamAPI]
    {env : Env} {s : Site} {G : Gallery} {g : Met}
    (h : SiteGood env true s) (k : Grand env true s G) (e : EqOn s.i g keyhole) : Court :=
  ⟨_, _, _, _, h.geo, h.marked, h.header.front.band, k, h.header.beams, e⟩

lemma key {y} (h : l.H.gap y ≤ 0) : y ∈ keyhole :=
  lt_of_le_of_lt (sub_nonpos.mp h) ((l.band _ _).2.trans (by norm_num))

lemma open_keyhole : IsOpen keyhole :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

structure Shadow (t : ℝ) (z : Phase) (u : ℝ) : Prop where
  src : Through l.i keyhole t z u
  dst : Through l.g keyhole t z u
  ray_eq : ray l.i t z u = ray l.g t z u

variable {l} {t u : ℝ} {z : Phase}

lemma Shadow.pRay (h : l.Shadow t z u) : pRay l.i t z u = pRay l.g t z u :=
  congrArg normed h.ray_eq

lemma shadow (h : Lives l.i t z u)
    (b : ∀ v ∈ uIcc t u, l.H.gap (tx v (ray l.i t z v).1) ≤ 0) :
    l.Shadow t z u := by
  have hs : Through l.i keyhole t z u := ⟨h, fun v hv => l.key (b v hv)⟩
  have hh := hs.congr (g' := l.g)
    (fun _ hy => Eventually.mono (open_keyhole.mem_nhds hy) (fun _ hx => (l.eqOn hx).symm))
  exact ⟨hs, hh.1, hh.2.symm⟩

lemma course {d : Course} (h : d.Good l.env l.s l.G) (hu : u ∈ uIcc d.A d.B) :
    l.Shadow d.A d.z u :=
  shadow (h.lives.sub hu) fun v hv => (h.gap v (uIcc_subset_uIcc_left hu hv)).le

variable (l)

lemma bridge [EndAPI] {n} (hn : n ∈ l.c.nodes) (u : ℝ) :
    l.Shadow 0 (l.p.bridge n) u :=
  shadow ((l.dag.closedRay hn).complete _) fun v _ => (l.dag.inside _ hn v).le

lemma redGap [DAGAPI] (v) : l.H.gap (tx v (ray l.i 0 l.p.source v).1) = 0 := by
  change l.H.gap (tx v (pRay l.i 0 l.p.source v).1) = 0
  rw [(l.geo.red_all v).2]
  exact l.dag.setting.valid.gap_pt ..

lemma red [DAGAPI] (u) : l.Shadow 0 l.p.source u :=
  shadow (l.geo.red_all u).1 fun v _ => (l.redGap v).le

lemma redPoint [DAGAPI] (u) : l.s.shell.redPoint u = Frame.point l.g l.p.source u := by
  unfold Frame.point
  rw [← (l.red u).ray_eq]
  exact congrArg (fun z => tx u z.1) (l.geo.red_all u).2.symm

def socket (x : Socket) (times : Set ℝ) : Fiber :=
  ⟨l.p.time x.cord, l.p.ray x.cord, times⟩

lemma half_iff (x : Socket) :
    u ∈ l.p.half x ↔ signed x.side (l.p.time x.cord) ≤ signed x.side u := by
  change 0 ≤ signed x.side _ ↔ _
  cases x.side <;> simp [signed]

lemma half_closed (x : Socket) : IsClosed (l.p.half x) := by
  apply isClosed_le continuous_const
  cases x.side <;> unfold signed <;> dsimp <;> fun_prop

variable {l} {x : Socket} {T : Set ℝ}

lemma socket_end (hx : x ∈ l.c.sockets) :
    EndsAt l.i x.side (l.p.bridge (x.bridge l.c)) (l.p.time x.cord) (l.p.ray x.cord) :=
  (l.geo.marks.socket _ hx).toEndsAt

lemma bridge_mem (hx : x ∈ l.c.sockets) : x.bridge l.c ∈ l.c.nodes :=
  l.geo.valid.socket_bridge hx

lemma slotShadow [DAGAPI] (hx : x ∈ l.c.sockets) (hu : u ∈ l.p.half x) :
    l.Shadow (l.p.time x.cord) (l.p.ray x.cord) u := by
  replace hu := (l.half_iff x).mp hu
  refine shadow ((socket_end hx).lives _ hu) (fun v hv => (l.geo.socket hx).gap ?_)
  revert hu
  cases x.side <;> simp only [signed, neg_le_neg_iff] <;> intro h
  · rw [uIcc_of_le h] at hv
    exact hv.1
  · rw [uIcc_of_ge h] at hv
    exact hv.2

lemma socket_good [DAGAPI] (hx : x ∈ l.c.sockets) (hs : T ⊆ l.p.half x) (hc : IsClosed T) :
    (l.socket x T).Good l.env l.s where
  closed := hc
  lives _ hu := (slotShadow hx (hs hu)).src.lives
  gap _ hu := (l.geo.socket hx).gap ((l.half_iff x).mp (hs hu))
  past := by
    have he := socket_end hx
    cases e : x.side
    · left
      refine ⟨l.p.time x.cord, fun u hu => ?_⟩
      simpa only [e, signed] using (l.half_iff x).mp (hs hu)
    · rw [e] at he
      exact .inr (.inl ⟨_, bridge_mem hx, he⟩)
  future := by
    have he := socket_end hx
    cases e : x.side
    · rw [e] at he
      exact .inr (.inl ⟨_, bridge_mem hx, he⟩)
    · left
      refine ⟨l.p.time x.cord, fun u hu => ?_⟩
      simpa only [e, signed, neg_le_neg_iff] using (l.half_iff x).mp (hs hu)

lemma logicEvent_eq (l : Court) {a} (ha : a ∈ l.c.emitters) :
    logicEvent l.p.knob a = l.p.event (outCord a) := by
  obtain ⟨_, ha₁⟩ := l.c.mem_emitters.mp ha
  obtain ⟨z, r, h, k⟩ := l.marks.realized
  let x := Socket.arm (.away a)
  have hx : x ∈ l.c.sockets := by simpa [x] using ha
  have event := congrArg sp (h.event _ hx)
  change sp (tx _ (r.direction _ _ _).1) = sp (gateAt _ _ _ a) at event
  rw [k.ray x hx, gateAt, ite_eq_right ha₁, logicEvent, sp_tx, sp_tx] at event
  apply congrArg (tx _)
  exact .trans (funext fun i => (k.compatible (.gatePos a i)
    ((Job.mem_keys _).mpr (.inr ha)) id).symm) event.symm

variable [DAGAPI] {d : Course} {S : Set (V 4)}

lemma socket_mem (k : d.Rest l.env l.s S) (hx : x ∈ l.c.sockets)
    (hf : l.socket x T ∈ d.fibers) (hu : u ∈ l.p.half x) (ht : u ∈ T) :
    l.p.point l.g x.cord u ∈ S := by
  rw [Hb.Program.point, ← (slotShadow hx hu).ray_eq]
  exact k.fibers _ hf ⟨u, ht, rfl⟩

lemma cover [EndAPI] (k : d.Rest l.env l.s S) {W : Set Socket}
    (arms : ∀ a ∈ l.c.emitters, .arm (.away a) ∈ W)
    (sock : ∀ x ∈ l.c.sockets, x ∈ W → l.socket x (l.p.half x) ∈ d.fibers) :
    Cover (l.env.job l.P) l.p W l.g S := by
  have hs : ∀ x ∈ l.c.sockets, x ∈ W → ∀ t ∈ l.p.half x, l.p.point l.g x.cord t ∈ S :=
    fun x hx hx' _ ht => socket_mem k hx (sock x hx hx') ht ht
  refine ⟨?_, fun t => l.redPoint t ▸ k.red t, ?_, hs⟩
  · intro n hn t
    unfold Hb.Program.bridgePoint Frame.point
    rw [← (l.bridge hn t).ray_eq]
    exact k.bridge n hn t
  · intro a ha
    change a ∈ l.c.emitters at ha
    rw [l.logicEvent_eq ha]
    have hx : Socket.arm (.away a) ∈ l.c.sockets := by simpa using ha
    have hb := hs _ hx (arms a ha) _ ((l.half_iff _).mpr le_rfl)
    rw [Hb.Program.point, ray_self] at hb
    exact hb

end Court

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick
