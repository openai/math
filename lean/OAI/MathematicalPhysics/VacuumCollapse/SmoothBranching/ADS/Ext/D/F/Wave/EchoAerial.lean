module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.EchoSignal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoWalls
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Glider-leg echoes of a packet

Glider echoes move along an annulus at unchanged depth.
Only G labels can occur here by the aperture condition.
Geometry controls variation of their phase *increment*.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

open Clip Geo.Echo

variable {f : Gateway} (g : f.Usable) {n : ℕ} (hn : n ≤ f.c.wall)
variable {u : K4} {a : KV 3} {ℓ : f.register.Label}

abbrev neighborhood (f : Gateway) (u : K4) := (f.road.width .regular u).cart u

include g hn in
theorem stage (hu : u ∈ f.c.box) (h : f.road.Active n ℓ a u) :
    f.RigStage ℓ (f.c.place a u) where
  radial := by rw [mul_comm]; exact hu.2
  live := h.mono (g.won.braided ..) le_rfl hn

include g hn in
theorem phase_hol (hu : u ∈ f.c.box) (h : f.road.Active n ℓ a u) (a') :
    Hol (f.road.phase ℓ a') (neighborhood f u) := by
  have r := g.rig.here (stage g hn hu h)
  rw [show f.road.phase ℓ a' = (f.road.chirp ℓ).phase f.c a' from
    funext fun _ => (f.road.chirp_phase ..).symm]
  exact Chirp.phase_hol r.space
    (fun _ hx => Road.cell_anti (Road.tail_cell hx)) _ _

/-- Restoration test along a fixed gap. -/
structure Trace (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (a : KV 3)
    (u : K4) (b : K4 → K4) : Prop where
  box : b u ∈ f.c.box
  active : f.road.Active n ℓ a (b u)
  maps : Set.MapsTo b (neighborhood f u) (neighborhood f (b u))
  phase : ∀ x ∈ neighborhood f u,
    Price 0 (leap f.road ℓ x (b x) - leap f.road ℓ u (b u))

namespace Mic

variable [IntegrationTheory] [GenericTheory] [FourierTheory] [ElemTheory] [ArcTheory]
variable {B : Type} {E : Move B} (M : Mic f.road E)
include g hn

omit g hn [Request] [Design] [Forecast] [IntegrationTheory] [GenericTheory] [FourierTheory] [ArcTheory] in
private theorem phase_diff (P : K4 → K) (b : K4 → K4) (U V : Set K4) (c : K)
    (x : Hol P U) (y : Hol P V) (a : Hol b U) (h : Set.MapsTo b U V)
    (k : ∀ v ∈ U, Price 0 (P (b v) - P v - c)) :
    Hol (fun v => KC.phase (P (b v) - P v)) U :=
  fun _ hp hm => (((y.comp a h).sub x) hp hm).phase fun _ hs =>
    (k _ (hm hs)).sub_trans (k _ (hm zero_mem_delta)).sub_symm

theorem trace {F : Road.Song} (l : Lifts F) (w : f.road.Sings n F)
    (hu : u ∈ f.c.box) (h : f.road.Active n ℓ a u) (rows : neighborhood f u ⊆ M.p.rows)
    (t : ∀ z ∈ (f.road.width .regular u).slab a u,
      z.2 ∈ f.c.box → f.road.Active n ℓ z.1 z.2 → neighborhood f z.2 ⊆ M.p.rows →
      ∀ k, M.m.weight z.2 k ≠ 0 → Trace f n ℓ z.1 z.2 (M.m.child · k))
    (b θ) :
    Hol (f.road.env (xfer E b F) ℓ θ) ((f.road.width .regular u).slab a u) := by
  refine M.hol_fixed l rows (fun z hz k hk => ?_)
  have box := Road.slab_box (R := f.road) g.valid hu hz
  have act := (g.won.slab_active g.valid hn hz).mpr h
  have rz : neighborhood f z.2 ⊆ M.p.rows := by
    unfold neighborhood
    rw [Road.width_eq (R := f.road) g.valid hz.2, ApertWidth.cart_eq hz.2]
    exact rows
  have b' := t z hz box act rz k hk
  rw [← Road.slab_eq (R := f.road) g.valid hz]
  refine M.article_hol w (act.toAllowed.mono hn) rz hk b'.box b'.maps ?_ _
  have hol : Hol (M.m.child · k) (neighborhood f z.2) :=
    (M.spec.child_hol (Ping.near (rows hz.2) hk)).comp (Hol.id.pair (.const k))
      (fun _ hy => ⟨rz hy, mem_disc_self⟩)
  exact phase_diff _ _ _ _ _ (phase_hol g hn box act 0)
    (phase_hol g hn b'.box b'.active 0) hol b'.maps b'.phase

end Mic

variable {s : Slip} (S : Step f.c s)

namespace GlidePath

include g S hn
variable (h : f.road.Active n ℓ a u)
  (away : ¬ s.dial.Ap f.c.b 500 (u 3))
include h away

theorem glides : ℓ.D = 0 ∧ ℓ.E = 0 := by
  rw [S.dial] at away
  by_contra e
  exact away ((g.won.ap_live hn h (not_and_or.mp e)).mono f.c.Δ_pos.le (by norm_num))

theorem moves {v : K4} (hv : v 2 = u 2) : f.road.Active n ℓ a v := by
  obtain ⟨d, e⟩ := glides g hn S h away
  refine ⟨h.toAllowed, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f.road.pay.code_of_D d, e]
  · simp [e]
  · simp [d]
  · simp [d]
  · rw [hv]; exact h.halo

theorem increment {x u' x' : K4} {k} (hx : x ∈ neighborhood f u)
    (p : CheckA f.c.b u k u') (q : CheckA f.c.b x k x') :
    Price 0 (leap f.road ℓ x x' - leap f.road ℓ u u') := by
  obtain ⟨d, e⟩ := glides g hn S h away
  have phase v : f.road.phase ℓ 0 v = ℓ.G.dot (fun j => (f.g j).phase f.c 0 v) := by
    rw [Road.phase, Score.read, d, e]
    simp; rfl
  simp only [leap, phase, Rivets.sum_sub]
  refine Rivets.price_sum _ (fun j hj => High.price (g.geometry.echo (h.halo hj) ?_ ?_ p q))
  · have hg : ℓ.G ≠ 0 := fun e => hj (by rw [e]; rfl)
    have a := (g.won.middle_live g.valid h hg).transverse
    refine High.mono hx.2.2.1 (le_trans ?_ (le_max_left ..))
    rw [Chance.normalWidth, ite_eq_left a]
  · exact Road.cell_yCore (Road.tail_cell hx)

end GlidePath

structure AReceiver (f : Gateway) (s : Slip) {B : Type} (E : Move B) where
  m : Ping
  p : Stool
  H : ℝ
  long : m.Long f.c.b.pocketChart p (ζA s) H (legA f.c.b s) (CheckA f.c.b) E

namespace AReceiver
open scoped XPay

variable {B : Type} {E : Move B} (A : AReceiver f s E) {k : K}

abbrev mic : Mic f.road E :=
  ⟨_, _, _, _, _, A.long.toSpec⟩

theorem choose (good : AGood f.c.b s E) (hu : InRange s (u 2)) :
    ∃ A : AReceiver f s E, u ∈ A.p.rows ∧ A.p = alcove f.c.b s (u 2) (u 3) := by
  obtain ⟨_, h⟩ := good
  obtain ⟨_, m⟩ := h _ (u 3) hu
  exact ⟨⟨_, _, _, m⟩, alcove_center .., rfl⟩

theorem x (r : u ∈ A.p.rows) (hk : A.m.weight u k ≠ 0) :
    A.m.child u k 2 = u 2 := A.long.x r (Ping.near r hk)

theorem jump (r : u ∈ A.p.rows) (hk : A.m.weight u k ≠ 0) :
    Jump f.c s u (A.m.child u k) :=
  .inr ⟨(A.x r hk).symm, A.long.legal r hk, k, A.long.y r (Ping.near r hk),
    A.long.valid r (Ping.near r hk)⟩

include g S

theorem box (r : u ∈ A.p.rows) (hu : u ∈ f.c.box) (hk : A.m.weight u k ≠ 0) :
    A.m.child u k ∈ f.c.box :=
  S.legA_box g.valid (A.long.legal r hk) (A.x r hk) hu

theorem moves (rows : neighborhood f u ⊆ A.p.rows) (hk : A.m.weight u k ≠ 0) :
    Set.MapsTo (A.m.child · k) (neighborhood f u) (neighborhood f (A.m.child u k)) := by
  intro v hv
  have r := rows ApertWidth.cart_self
  have ne := Ping.near (ζ := ζA s) (H := A.H) r hk
  have width : f.road.width .regular (A.m.child u k) = f.road.width .regular u :=
    S.legA_width g.valid (A.long.legal r hk) (A.x r hk) _ _
  have d : High (2 * f.c.η) ((A.m.child v k - v) - (A.m.child u k - u)) := by
    have h : High (0.2 * f.c.ω - ζA s) _ :=
      A.long.variation r (rows hv) ne (High.mono hv.2.2.1
        (le_trans (by xpay f.c.y.pos []) (g.valid.radial_ge ..)))
        (High.mono hv.2.2.2 (g.valid.angular_ge ..))
    exact h.mono (by rw [ζA, S.fee, S.menu]; xpay f.c.y.pos [])
  rw [sub_sub_sub_comm] at d
  have e := d.add (g.valid.cart_disc _ _ _ hv)
  rw [sub_add_cancel] at e
  dsimp only
  rw [neighborhood, width]
  refine ⟨e.apply 0, e.apply 1, ?_, ?_⟩
  · rw [A.long.x (rows hv) ne, A.long.x r ne]; exact hv.2.2.1
  · rw [A.long.y (rows hv) ne, A.long.y r ne, mem_disc, add_sub_add_right_eq_sub]
    exact hv.2.2.2

include hn

theorem trace (rows : neighborhood f u ⊆ A.p.rows)
    (hu : u ∈ f.c.box) (h : f.road.Active n ℓ a u) (hk : A.m.weight u k ≠ 0) :
    Trace f n ℓ a u (A.m.child · k) := by
  have r := rows ApertWidth.cart_self
  have ne := Ping.near (ζ := ζA s) (H := A.H) r hk
  have away := (A.long.legal r hk).1
  exact ⟨A.box g S r hu hk, GlidePath.moves g hn S h away (A.x r hk), A.moves g S rows hk,
    fun _ hv => GlidePath.increment g hn S h away hv (A.long.valid r ne)
      (A.long.valid (rows hv) ne)⟩

variable [IntegrationTheory] [GenericTheory] [FourierTheory] [ElemTheory] [ArcTheory]

theorem restores (rows : neighborhood f u ⊆ A.p.rows)
    (hu : u ∈ f.c.box) {F} (l : Lifts F) (w : f.road.Sings n F) (b) :
    A.mic.Restores n b F u := by
  have r := rows ApertWidth.cart_self
  have into : A.mic.Receives F u := fun _ hk _ => A.box g S r hu hk
  refine ⟨r, into, fun hl h => ?_⟩
  obtain ⟨_, hk, -, act⟩ := A.mic.source_active l w g.won.keyed hn r into hl h
  have e := GlidePath.moves g hn S act (A.long.legal r hk).2.1 (A.x r hk).symm
  exact ⟨e, A.mic.trace g hn l w hu e rows
    (fun _ _ hz az rz _ hk => A.trace g hn S rz hz az hk) _ _⟩

end AReceiver

variable [IntegrationTheory] [GenericTheory]
variable {B : Type} {E : Move B} (good : AGood f.c.b s E) {F : Road.Song}
include good

include S in
omit [IntegrationTheory] [GenericTheory] in
private theorem quiet (l : Lifts F) (d : Sheath f s F) (b)
    (hu : InRange s (u 2)) (θ a) : xfer E b F (f.road.point θ a u) = 0 := by
  obtain ⟨A, r, -⟩ := AReceiver.choose (f := f) good hu
  by_contra h
  obtain ⟨k, hk, t⟩ := A.mic.source l r h
  have reg : InRange s (A.m.child u k 2) := (A.x r hk).symm ▸ hu
  have away := (A.long.legal r hk).2.1
  rw [S.dial] at away
  exact away ((d.inside reg t).2.mono f.c.Δ_pos.le (by norm_num))

include g S

theorem hears_A [FourierTheory] [ElemTheory] [ArcTheory] :
    HearsEcho f s E where
  passive l h X b := by
    obtain ⟨v, hv, rfl⟩ := X
    obtain ⟨A, r, -⟩ := AReceiver.choose (f := f) good hv
    exact A.mic.passive l r (fun k hk =>
      h _ ⟨_, show InRange s (A.m.child v k 2) from (A.x r hk).symm ▸ hv, rfl⟩) b
  early l e b u θ a hu h := by
    obtain ⟨A, r, -⟩ := AReceiver.choose (f := f) good hu
    obtain ⟨_, hk, t⟩ := A.mic.source (b := b) l r h
    rw [← A.x r hk]
    exact e ((A.x r hk).symm ▸ hu) t
  fresh hn l w _ b := by
    refine Mic.fresh g.valid l w hn (fun v hv => ?_)
    obtain ⟨A, r, p⟩ := AReceiver.choose (f := f) good (S.box_range hv)
    refine ⟨A.mic, A.restores g hn S ?_ hv l w b⟩
    rw [p]
    exact (S.box_alcove g.valid _ _ v).trans (Stool.box_subset (alcove_center ..))
  armor _ l _ _ _ _ _ _ _ hu h := by
    obtain ⟨A, r, -⟩ := AReceiver.choose (f := f) good (S.box_range hu)
    obtain ⟨_, hk, e⟩ := A.mic.mode_source l r h
    exact ⟨_, A.box g S r hu hk, A.jump r hk, e⟩
  sheath _ l _ d b := by
    refine ⟨fun _ hu θ a => ?_, fun hv ne => (ne (quiet S good l d b hv ..)).elim⟩
    exact not_ne_iff.mp fun h => by
      obtain ⟨_, _, ne⟩ := seen_mode h
      exact ne (quiet S good l d b (S.box_range hu) ..)
  tight_step _ l _ d _ _ _ _ hu h := (h (quiet S good l d _ hu ..)).elim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
