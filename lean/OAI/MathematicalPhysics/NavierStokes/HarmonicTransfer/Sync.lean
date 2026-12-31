module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket

/-!
# Synchronizing fields on time overlaps

We use different tiles on successive stages of Paper II (even caps can vary).
At a seam, fields from both constructions *agree* on specified time slices.
This relation compares fields without having to restrict to a new tile, e.g.,
agreement can be imposed on all Early times even if those times wouldn't be
suitable to cut out a tile.

`TrigonometricField.Sync s f g` tests all times in `s` and on the overlap of both domains;
thus to test all times in a seam take care they are actually contained in both.
For packets we test agreement coefficient by coefficient.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

private theorem map_inverse {A B F : Type} [MonoidWithZero A] [MonoidWithZero B]
    [FunLike F A B] [MonoidHomClass F A B] (f : F) {a : A} (h : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) :=
  left_inv_eq_right_inv
    (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map f))

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {a b c : Tile X} {s s' : Set 𝓡}

/-- Match on the overlap, at times in `s`. -/
def TrigonometricField.Sync (s : Set 𝓡) (f : TrigonometricField a)
    (g : TrigonometricField b) : Prop :=
  ∀ x ∈ a.dom, x ∈ b.dom → Frame.t x ∈ s → f x = g x

/-- Match packets coefficient-wise (as in `TrigonometricField.Sync`). -/
def Packet.Sync (s : Set 𝓡) (f : Packet a) (g : Packet b) : Prop :=
  ∀ i, TrigonometricField.Sync s (f i) (g i)

namespace TrigonometricField.Sync

variable {f f' : TrigonometricField a} {g g' : TrigonometricField b}

theorem refl : Sync s f f := fun _ _ _ _ => rfl

theorem mono (h : Sync s f g) (hs : s' ⊆ s) : Sync s' f g :=
  fun x ax bx hx => h x ax bx (hs hx)

theorem symm (h : Sync s f g) : Sync s g f :=
  fun x bx ax hx => (h x ax bx hx).symm

theorem trans {e : TrigonometricField c} (h : Sync s f g) (k : Sync s g e)
    (hd : ∀ x ∈ a.dom, x ∈ c.dom → Frame.t x ∈ s → x ∈ b.dom) :
    Sync s f e := by
  intro x ax cx hx
  have bx := hd x ax cx hx
  exact (h x ax bx hx).trans (k x bx cx hx)

theorem left (h : Sync s f f') (k : Sync s f' g) : Sync s f g :=
  h.trans k (fun _ ax _ _ => ax)

theorem right (h : Sync s f g) (k : Sync s g g') : Sync s f g' :=
  h.trans k (fun _ _ bx _ => bx)

theorem union (h : Sync s f g) (h' : Sync s' f g) : Sync (s ∪ s') f g :=
  fun x ax bx hx => hx.elim (h x ax bx) (h' x ax bx)

theorem of_eq (h : f = f') : Sync s f f' := h ▸ refl

theorem eq (h : Sync s f f') (hs : MapsTo Frame.t a.dom s) : f = f' :=
  TrigonometricField.ext fun x hx => h x hx hx (hs hx)

theorem eq_of_univ (h : Sync univ f f') : f = f' :=
  h.eq (mapsTo_univ ..)

theorem eventuallyEq (h : Sync s f g) (hs : IsOpen s)
    {x : X} (ax : x ∈ a.dom) (bx : x ∈ b.dom) (hx : Frame.t x ∈ s) :
    f =ᶠ[𝓝 x] g := by
  filter_upwards [a.isOpen.mem_nhds ax, b.isOpen.mem_nhds bx,
    (hs.preimage Frame.t.continuous).mem_nhds hx] using h

theorem pd (h : Sync s f g) (hs : IsOpen s) (v : X) :
    Sync s (pd v f) (pd v g) := by
  intro x ax bx hx
  rw [pd_apply _ _ ax, pd_apply _ _ bx]
  exact dirDerivWithin_congr_near (h.eventuallyEq hs ax bx hx) _

theorem dt (h : Sync s f g) (hs : IsOpen s) : Sync s (dt f) (dt g) :=
  h.pd hs _

/-- For spatial derivatives, a single time slice suffices. -/
theorem pd_spatial (h : Sync s f g) {v : X} (hv : Frame.t v = 0) :
    Sync s (TrigonometricField.pd v f) (TrigonometricField.pd v g) := by
  intro x ax bx hx
  have ht : Tendsto (fun t : 𝓡 => x + t • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : 𝓡 => x + t • v) := by fun_prop
    simpa using hc.tendsto 0
  have he : (fun t : 𝓡 => f (x + t • v)) =ᶠ[𝓝 0] fun t => g (x + t • v) := by
    filter_upwards [ht.eventually (a.isOpen.mem_nhds ax), ht.eventually (b.isOpen.mem_nhds bx)]
      with t ha hb
    exact h _ ha hb (by simpa [hv])
  rw [pd_apply _ _ ax, pd_apply _ _ bx]
  have hf := hasDerivAt_dirDerivWithin_line (f.reg.regAt (a.isOpen.mem_nhds ax)).diff v
  have hg := hasDerivAt_dirDerivWithin_line (g.reg.regAt (b.isOpen.mem_nhds bx)).diff v
  exact hf.unique (hg.congr_of_eventuallyEq he)

theorem dz (h : Sync s f g) : Sync s (dz f) (dz g) :=
  h.pd_spatial Frame.t_ez

theorem zero : Sync s (0 : TrigonometricField a) (0 : TrigonometricField b) := fun _ _ _ _ => rfl

theorem one : Sync s (1 : TrigonometricField a) (1 : TrigonometricField b) := fun _ _ _ _ => rfl

theorem ofNat (n : ℕ) [n.AtLeastTwo] :
    Sync s (ofNat(n) : TrigonometricField a) (ofNat(n) : TrigonometricField b) :=
  fun _ _ _ _ => rfl

theorem const (k : 𝓒) : Sync s (const k : TrigonometricField a) (const k : TrigonometricField b) :=
  fun _ _ _ _ => rfl

theorem neg (h : Sync s f g) : Sync s (-f) (-g) :=
  fun x ax bx hx => congrArg Neg.neg (h x ax bx hx)

theorem star (h : Sync s f g) : Sync s (star f) (star g) :=
  fun x ax bx hx => congrArg Star.star (h x ax bx hx)

theorem add (h : Sync s f g) (k : Sync s f' g') : Sync s (f + f') (g + g') :=
  fun x ax bx hx => congrArg₂ (· + ·) (h x ax bx hx) (k x ax bx hx)

theorem sub (h : Sync s f g) (k : Sync s f' g') : Sync s (f - f') (g - g') :=
  fun x ax bx hx => congrArg₂ (· - ·) (h x ax bx hx) (k x ax bx hx)

theorem mul (h : Sync s f g) (k : Sync s f' g') : Sync s (f * f') (g * g') :=
  fun x ax bx hx => congrArg₂ (· * ·) (h x ax bx hx) (k x ax bx hx)

theorem pow (h : Sync s f g) (k : ℕ) : Sync s (f ^ k) (g ^ k) :=
  fun x ax bx hx => congrArg (· ^ k) (h x ax bx hx)

theorem smul {R : Type} [CommSemiring R] [Algebra R 𝓒] (h : Sync s f g) (r : R) :
    Sync s (r • f) (r • g) :=
  fun x ax bx hx => congrArg (r • ·) (h x ax bx hx)

theorem inverse (h : Sync s f g) (hf : IsUnit f) (hg : IsUnit g) :
    Sync s (Ring.inverse f) (Ring.inverse g) := by
  intro x ax bx hx
  change ev x (Ring.inverse f) = ev x (Ring.inverse g)
  have hfg : ev x f = ev x g := h x ax bx hx
  rw [map_inverse _ hf, map_inverse _ hg, hfg]

end TrigonometricField.Sync

namespace Packet.Sync

variable {f f' : Packet a} {g g' : Packet b}

theorem refl : Sync s f f := fun _ => TrigonometricField.Sync.refl

theorem mono (h : Sync s f g) (hs : s' ⊆ s) : Sync s' f g := fun i => (h i).mono hs

theorem symm (h : Sync s f g) : Sync s g f := fun i => (h i).symm

theorem trans {e : Packet c} (h : Sync s f g) (k : Sync s g e)
    (hd : ∀ x ∈ a.dom, x ∈ c.dom → Frame.t x ∈ s → x ∈ b.dom) :
    Sync s f e :=
  fun i => (h i).trans (k i) hd

theorem left (h : Sync s f f') (k : Sync s f' g) : Sync s f g :=
  fun i => (h i).left (k i)

theorem right (h : Sync s f g) (k : Sync s g g') : Sync s f g' :=
  fun i => (h i).right (k i)

theorem union (h : Sync s f g) (h' : Sync s' f g) : Sync (s ∪ s') f g :=
  fun i => (h i).union (h' i)

theorem of_eq (h : f = f') : Sync s f f' := h ▸ refl

theorem eq (h : Sync s f f') (hs : MapsTo Frame.t a.dom s) : f = f' :=
  Pack.ext fun i => (h i).eq hs

theorem eq_of_univ (h : Sync univ f f') : f = f' :=
  h.eq (mapsTo_univ ..)

theorem ev_eq (h : Sync s f g) (x : X) (ax : x ∈ a.dom) (bx : x ∈ b.dom) (hx : Frame.t x ∈ s) :
    ev x f = ev x g :=
  Pack.ext fun i => h i x ax bx hx

theorem of_ev (h : ∀ x ∈ a.dom, x ∈ b.dom → Frame.t x ∈ s → ev x f = ev x g) :
    Sync s f g :=
  fun i x ax bx hx => DFunLike.congr_fun (h x ax bx hx) i

theorem pd (h : Sync s f g) (hs : IsOpen s) (v : X) : Sync s (pd v f) (pd v g) :=
  fun i => (h i).pd hs v

theorem dt (h : Sync s f g) (hs : IsOpen s) : Sync s (dt f) (dt g) :=
  h.pd hs _

theorem pd_spatial (h : Sync s f g) {v : X} (hv : Frame.t v = 0) :
    Sync s (Packet.pd v f) (Packet.pd v g) :=
  fun i => (h i).pd_spatial hv

theorem dz (h : Sync s f g) : Sync s (dz f) (dz g) :=
  h.pd_spatial Frame.t_ez

theorem da (h : Sync s f g) : Sync s (da f) (da g) :=
  fun i => (h i).smul _

theorem star (h : Sync s f g) : Sync s (star f) (star g) :=
  fun i => (h (-i)).star

theorem smul {R : Type} [NormedField R] [NormedAlgebra R 𝓒] (h : Sync s f g) (r : R) :
    Sync s (r • f) (r • g) :=
  fun i => (h i).smul r

theorem zero : Sync s (0 : Packet a) (0 : Packet b) :=
  of_ev fun _ _ _ _ => (map_zero _).trans (map_zero _).symm

theorem one : Sync s (1 : Packet a) (1 : Packet b) :=
  of_ev fun _ _ _ _ => (map_one _).trans (map_one _).symm

theorem ofNat (n : ℕ) [n.AtLeastTwo] :
    Sync s (ofNat(n) : Packet a) (ofNat(n) : Packet b) :=
  of_ev fun _ _ _ _ => (map_ofNat _ _).trans (map_ofNat _ _).symm

theorem neg (h : Sync s f g) : Sync s (-f) (-g) :=
  fun i => (h i).neg

theorem add (h : Sync s f g) (k : Sync s f' g') : Sync s (f + f') (g + g') :=
  fun i => (h i).add (k i)

theorem sub (h : Sync s f g) (k : Sync s f' g') : Sync s (f - f') (g - g') :=
  fun i => (h i).sub (k i)

theorem mul (h : Sync s f g) (k : Sync s f' g') : Sync s (f * f') (g * g') :=
  of_ev fun x ax bx hx => by rw [map_mul, map_mul, h.ev_eq x ax bx hx, k.ev_eq x ax bx hx]

theorem pow (h : Sync s f g) (k : ℕ) : Sync s (f ^ k) (g ^ k) :=
  of_ev fun x ax bx hx => by rw [map_pow, map_pow, h.ev_eq x ax bx hx]

theorem inverse (h : Sync s f g) (hf : IsUnit f) (hg : IsUnit g) :
    Sync s (Ring.inverse f) (Ring.inverse g) :=
  of_ev fun x ax bx hx => by
    rw [map_inverse _ hf, map_inverse _ hg, h.ev_eq x ax bx hx]

theorem part (h : Sync s f g) (p) : Sync s (Pack.part p f) (Pack.part p g) := by
  classical
  intro i
  rw [Pack.part_apply, Pack.part_apply]
  split
  · exact h i
  · exact .zero

theorem mean (h : Sync s f g) : Sync s (Packet.mean f) (Packet.mean g) :=
  h.part _

theorem pane (h : Sync s f g) : Sync s (Packet.pane f) (Packet.pane g) :=
  h.part _

theorem boost (h : Sync s f g) : Sync s (Packet.boost f) (Packet.boost g) :=
  fun i => (h i).smul (Label.cr i)

theorem relax (h : Sync s f g) : Sync s (Packet.relax f) (Packet.relax g) :=
  fun i => (h i).smul (Label.cr i)⁻¹

theorem red (h : Sync s f g) : Sync s (Packet.red f) (Packet.red g) := by
  rw [red_eq, red_eq]
  exact h.mean.dz.relax.add h.pane

theorem gz (h : Sync s f g) : Sync s (Packet.gz f) (Packet.gz g) := by
  rw [gz_eq, gz_eq]
  exact h.mean.boost.add h.pane.dz

end Packet.Sync

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
